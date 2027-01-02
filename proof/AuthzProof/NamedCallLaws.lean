module
public import AuthzProof.Chain
public import AuthzProof.ResolvePath
public import AuthzProof.BinderConditions

/-! Exact specification and totality for `Pin::named_call` and `NamedCall::texts` (§4.2, §4.3). -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option autoImplicit false
set_option linter.deprecated.syntax false

namespace AuthzProof.NamedCallLaws
open Chain BindingReads RequestPaths RequestSegments

private theorem echo_empty_eq {shown : Str} (h : Diagnostic.Echo (Str.ofBytes []).bytes.val shown.bytes.val) :
    shown = pb%"" := by
  have h0 : Diagnostic.Echo [] [] := .inl ⟨by decide, rfl⟩
  have hbytes : shown.bytes.val = [] := h.unique h0
  cases shown with
  | mk bs => exact congrArg Str.mk (Slice.val_inj hbytes)

private theorem empty_refusal (pin : server.Pin) :
    ∃ st, server.point.Pin.refusal pin (Str.ofBytes []) (Str.ofBytes []) = .ok st ∧ PinRefusal pin st := by
  have emptyValid : Utf8Valid (Str.ofBytes []).bytes.val := by
    show Utf8Valid []; exact .nil
  have emptySmall : (Str.ofBytes []).bytes.val.length ≤ Storage.userEnd := by decide
  obtain ⟨st, _, run, rfl, law⟩ := PointCheck.refusal pin (Str.ofBytes []) (Str.ofBytes []) emptySmall emptyValid
  obtain ⟨base, ⟨shown, echo, fmt⟩, eq⟩ := (law st).mpr rfl
  rw [echo_empty_eq echo] at fmt
  exact ⟨st, run, ⟨base, fmt, eq⟩⟩

private theorem empty_denied_base (domain : Str) :
    ∃ base, server.Status.denied domain (Str.ofBytes []) (Str.ofBytes []) = .ok base ∧
      Denial.Formatted domain pb%"" pb%"" base := by
  have emptyValid : Utf8Valid (Str.ofBytes []).bytes.val := by show Utf8Valid []; exact .nil
  have emptySmall : (Str.ofBytes []).bytes.val.length ≤ Storage.userEnd := by decide
  obtain ⟨base, _, run, rfl, law⟩ := Denial.denied domain (Str.ofBytes []) (Str.ofBytes []) emptyValid emptySmall
  obtain ⟨shown, echo, fmt⟩ := (law base).mpr rfl
  rw [echo_empty_eq echo] at fmt
  exact ⟨base, run, fmt⟩

private theorem parse_text_opt_total (bs : Slice Std.U8) :
    ∃ o, request.parse_text_opt bs = .ok o := by
  unfold request.parse_text_opt
  rw [StringBytes.copy, bind_ok]
  rcases StringBytes.parse_total bs with ⟨_, hok⟩ | ⟨_, e, herr⟩
  · exact ⟨some ⟨bs⟩, by rw [hok, bind_ok]⟩
  · exact ⟨none, by rw [herr, bind_ok]⟩

private theorem push_texts_loop_total (xs : List request.Value) (found : Vec Str)
    (room : found.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ res, request.push_texts_loop ⟨xs⟩ found = .ok res ∧
      res.2.val.length ≤ found.val.length + xs.length := by
  induction xs generalizing found with
  | nil =>
    refine ⟨(true, found), ?_, by simp⟩
    unfold request.push_texts_loop
    exact SchemaRules.iterate_done (by simp [request.push_texts_loop.body])
  | cons v vs ih =>
    unfold request.push_texts_loop
    cases v with
    | Word _ =>
      refine ⟨(false, found), ?_, by simp⟩
      exact SchemaRules.iterate_done (by simp [request.push_texts_loop.body])
    | Message _ =>
      refine ⟨(false, found), ?_, by simp⟩
      exact SchemaRules.iterate_done (by simp [request.push_texts_loop.body])
    | Bytes bs =>
      obtain ⟨opt, hopt⟩ := parse_text_opt_total bs
      cases opt with
      | none =>
        refine ⟨(false, found), ?_, by simp⟩
        exact SchemaRules.iterate_done (by simp [request.push_texts_loop.body, Vec.deref_eq, hopt])
      | some text =>
        have hlt : found.val.length + 1 < UScalarTy.Usize.size :=
          Nat.lt_of_le_of_lt (by rw [List.length_cons]; omega) room
        let found1 : Vec Str := ⟨found.val ++ [text], by simpa using hlt⟩
        have hpush : Vec.push found text = .ok found1 := Vec.push_of_lt found text hlt
        have hstep : request.push_texts_loop.body ⟨request.Value.Bytes bs :: vs⟩ found =
            .ok (.cont (⟨vs⟩, found1)) := by
          simp [request.push_texts_loop.body, Vec.deref_eq, hopt, hpush]
        have hf1 : found1.val.length = found.val.length + 1 := by simp [found1]
        obtain ⟨res, hrun, hlen⟩ := ih found1 (by
          rw [hf1]; exact Nat.lt_of_le_of_lt (by rw [List.length_cons]; omega) room)
        refine ⟨res, ?_, ?_⟩
        · change iterate (fun x => request.push_texts_loop.body x.1 x.2) (vs.length + 1 + 1) _ = _
          rw [SchemaRules.iterate_step hstep]
          exact hrun
        · rw [List.length_cons]; omega

private theorem push_texts_total (field : Option request.Field) (always_set : Bool)
    (found : Vec Str) (cap : Nat)
    (hcap : ∀ f, field = some f → f.values.val.length ≤ cap)
    (hpos : 1 ≤ cap)
    (room : found.val.length + cap < UScalarTy.Usize.size) :
    ∃ res, request.push_texts field always_set found = .ok res ∧
      res.2.val.length ≤ found.val.length + cap := by
  unfold request.push_texts
  cases field with
  | none =>
    cases always_set with
    | false => exact ⟨(true, found), rfl, Nat.le_add_right _ _⟩
    | true =>
      have hlt : found.val.length + 1 < UScalarTy.Usize.size :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left hpos _) room
      let found1 : Vec Str := ⟨found.val ++ [Str.ofBytes []], by simpa using hlt⟩
      have hpush : Vec.push found (Str.ofBytes []) = .ok found1 :=
        Vec.push_of_lt found (Str.ofBytes []) hlt
      refine ⟨(true, found1), ?_, ?_⟩
      · simp only [ite_true, show alloc.string.String.new = .ok (Str.ofBytes []) from rfl, bind_ok, hpush]
      · show (found.val ++ [Str.ofBytes []]).length ≤ found.val.length + cap
        rw [List.length_append, List.length_singleton]; omega
  | some f =>
    have hf : f.values.val.length ≤ cap := hcap f rfl
    obtain ⟨res, hrun, hlen⟩ := push_texts_loop_total f.values.val found
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hf _) room)
    exact ⟨res, by simpa [core.slice.Slice.iter] using hrun, by omega⟩

private theorem field_values_le_sound {m : request.Message} (sound : Sound m)
    {r : request.Row} (hr : r ∈ m.rows.val) {f : request.Field} (hf : f ∈ r.fields.val) :
    f.values.val.length ≤ 268435456 := by
  have h1 : f.values.val.length ≤ RequestBinaryBound.fieldWeight f := by
    unfold RequestBinaryBound.fieldWeight; omega
  have h2 : RequestBinaryBound.fieldWeight f ≤ (r.fields.val.map RequestBinaryBound.fieldWeight).sum :=
    sum_mem RequestBinaryBound.fieldWeight hf
  have h3 : RequestBinaryBound.rowWeight r ≤ (m.rows.val.map RequestBinaryBound.rowWeight).sum :=
    sum_mem RequestBinaryBound.rowWeight hr
  have h4 : RequestBinaryBound.rowWeight r = 1 + (r.fields.val.map RequestBinaryBound.fieldWeight).sum := rfl
  have h5 := sound.few
  omega

private theorem rows_length_le_sound {m : request.Message} (sound : Sound m) :
    m.rows.val.length ≤ 268435456 := by
  have hlen : m.rows.val.length ≤ (m.rows.val.map RequestBinaryBound.rowWeight).sum :=
    sum_len RequestBinaryBound.rowWeight m.rows.val (fun r => by unfold RequestBinaryBound.rowWeight; omega)
  exact Nat.le_trans hlen sound.few

private theorem texts_loop_total (m : request.Message) (sound : Sound m) (always_set : Bool)
    (name1 : Slice Std.U8) (rs : List Std.Usize) (found : Vec Str)
    (hmem : ∀ r ∈ rs, r.val < m.rows.val.length)
    (hroom : found.val.length + rs.length * 268435456 < UScalarTy.Usize.size) :
    ∃ out, request.texts_loop ⟨rs⟩ m always_set name1 found = .ok out := by
  induction rs generalizing found with
  | nil =>
    refine ⟨some found, ?_⟩
    unfold request.texts_loop
    exact SchemaRules.iterate_done (by simp [request.texts_loop.body])
  | cons r rest ih =>
    have hr_lt : r.val < m.rows.val.length := hmem r List.mem_cons_self
    let row := m.rows.val[r.val]'hr_lt
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Row) m.rows r = .ok row :=
      ShapeBound.index_eq m.rows r hr_lt
    obtain ⟨fld, hfld_run, hfld_eq⟩ := Triple.total (RequestPaths.field_spec row name1) trivial
    have hcap : ∀ f, fld = some f → f.values.val.length ≤ 268435456 := by
      intro f hf
      rw [hfld_eq] at hf
      have hf_mem : f ∈ row.fields.val := List.mem_of_find?_eq_some hf
      exact field_values_le_sound sound (List.getElem_mem hr_lt) hf_mem
    have hstep_room : found.val.length + 268435456 < UScalarTy.Usize.size :=
      Nat.lt_of_le_of_lt (by rw [List.length_cons, Nat.succ_mul]; omega) hroom
    obtain ⟨⟨ok_, found1⟩, hpush, hlen⟩ :=
      push_texts_total fld always_set found 268435456 hcap (by decide) hstep_room
    have hbody : request.texts_loop.body m always_set name1 ⟨r :: rest⟩ found =
        if ok_ then .ok (.cont (⟨rest⟩, found1)) else .ok (.done none) := by
      simp only [request.texts_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
        hidx, hfld_run, hpush]
    unfold request.texts_loop
    cases ok_ with
    | false =>
      have hdone : request.texts_loop.body m always_set name1 ⟨r :: rest⟩ found = .ok (.done none) := by
        simpa using hbody
      exact ⟨none, SchemaRules.iterate_done hdone⟩
    | true =>
      have hcont : request.texts_loop.body m always_set name1 ⟨r :: rest⟩ found = .ok (.cont (⟨rest⟩, found1)) := by
        simpa using hbody
      dsimp only at hlen
      have hnext_room : found1.val.length + rest.length * 268435456 < UScalarTy.Usize.size :=
        Nat.lt_of_le_of_lt (by rw [List.length_cons, Nat.succ_mul]; omega) hroom
      obtain ⟨out, hout⟩ := ih found1 (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hnext_room
      refine ⟨out, ?_⟩
      change iterate (fun x => request.texts_loop.body m always_set name1 x.1 x.2) (rest.length + 1 + 1) _ = _
      rw [SchemaRules.iterate_step hcont]
      exact hout

private theorem texts_total (m : request.Message) (sound : Sound m) (path : Str)
    (valid : Utf8Valid path.bytes.val) (live : path.bytes.val.length ≤ Storage.userEnd)
    (always_set : Bool) :
    ∃ found, request.texts m path always_set = .ok found := by
  have hpathRoom : path.bytes.val.length + 1 < UScalarTy.Usize.size :=
    split_room_of_live_str path (Nat.le_trans live (by decide))
  obtain ⟨segs, hsegs, hmap, _, _⟩ := split path valid hpathRoom
  have hsegs_ne : segs.val ≠ [] := by
    intro hnil
    rw [hnil] at hmap
    have hsplit : path.bytes.val.splitOn dot ≠ [] := List.splitOn_ne_nil dot path.bytes.val
    have hlen := congrArg List.length hmap
    simp only [List.map_nil, List.length_nil, List.length_map] at hlen
    exact hsplit (List.eq_nil_of_length_eq_zero hlen.symm)
  have hsegs_pos : 0 < segs.val.length := List.length_pos_iff.mpr hsegs_ne
  let lastIdx : Std.Usize := ⟨segs.val.length - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) segs.bound⟩
  have hsub : (Vec.len segs - (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok lastIdx :=
    UScalar.sub_eq_ok_iff.mpr (by rw [Vec.len_val]; show segs.val.length - 1 + 1 = segs.val.length; omega)
  have hlast_lt : lastIdx.val < segs.val.length := by show segs.val.length - 1 < segs.val.length; omega
  let lastSeg := segs.val[lastIdx.val]'hlast_lt
  have hidxSeg : Vec.index (core.slice.index.SliceIndexUsizeSlice Str) segs lastIdx = .ok lastSeg :=
    ShapeBound.index_eq segs lastIdx hlast_lt
  have hrowsRoom : m.rows.val.length + 1 < UScalarTy.Usize.size := by
    have := rows_length_le_sound sound
    change _ < 18446744073709551616
    omega
  obtain ⟨rows, _, hrows_run, rfl, hrows_law⟩ :=
    Binder.item_rows_for_path_exact m ⟨0, by decide⟩ segs.deref sound.tree sound.tree.root hrowsRoom
  have hrows_valid : Rows m rows.val := ((hrows_law rows).mpr rfl).2
  have hrows_len : rows.val.length ≤ 268435456 :=
    Nat.le_trans hrows_valid.length_le (rows_length_le_sound sound)
  have hloop_room : (Vec.new Str).val.length + rows.val.length * 268435456 < UScalarTy.Usize.size := by
    simp only [Vec.new, List.length_nil, Nat.zero_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hrows_len) (by decide)
  obtain ⟨found, hfound⟩ := texts_loop_total m sound always_set lastSeg.bytes rows.val (Vec.new Str)
    (fun r hr => hrows_valid.inside r hr) hloop_room
  refine ⟨found, ?_⟩
  unfold request.texts
  rw [show alloc.string.String.deref path = .ok path from rfl, bind_ok, hsegs, bind_ok]
  dsimp only
  rw [hsub, bind_ok, hidxSeg, bind_ok,
    show alloc.string.String.as_bytes lastSeg = .ok lastSeg.bytes from rfl, bind_ok,
    hrows_run, bind_ok,
    show core.slice.Slice.iter (Vec.deref rows) = .ok ⟨rows.val⟩ from rfl, bind_ok, hfound]

private theorem spellings_exact (xs : Slice Str) :
    ∃ sp, server.named.spellings xs = .ok sp ∧ sp.val.map (·.text) = xs.val := by
  suffices aux : ∀ (rem : List Str) (acc : Vec server.named.ReportSpelling),
      acc.val.length + rem.length < UScalarTy.Usize.size →
      ∃ sp, server.named.spellings_loop ⟨rem⟩ acc = .ok sp ∧
        sp.val.map (·.text) = acc.val.map (·.text) ++ rem by
    obtain ⟨sp, hrun, hmap⟩ := aux xs.val (Vec.new _) (by simpa [Vec.new] using xs.bound)
    exact ⟨sp, by simpa [server.named.spellings, core.slice.iter.into_iter_eq_ok] using hrun,
      by simpa [Vec.new] using hmap⟩
  intro rem
  induction rem with
  | nil =>
    intro acc _
    refine ⟨acc, ?_, by simp⟩
    unfold server.named.spellings_loop
    exact SchemaRules.iterate_done (by simp [server.named.spellings_loop.body])
  | cons s rest ih =>
    intro acc room
    have hlt : acc.val.length + 1 < UScalarTy.Usize.size :=
      Nat.lt_of_le_of_lt (by rw [List.length_cons]; omega) room
    let elem : server.named.ReportSpelling := { text := s }
    let acc1 : Vec server.named.ReportSpelling := ⟨acc.val ++ [elem], by simpa using hlt⟩
    have hpush : Vec.push acc elem = .ok acc1 := Vec.push_of_lt acc elem hlt
    have hstep : server.named.spellings_loop.body ⟨s :: rest⟩ acc = .ok (.cont (⟨rest⟩, acc1)) := by
      simp [server.named.spellings_loop.body, textClone, hpush, elem]
    have ha1 : acc1.val.length = acc.val.length + 1 := by simp [acc1]
    obtain ⟨sp, hrun, hmap⟩ := ih acc1 (by
      rw [ha1]; exact Nat.lt_of_le_of_lt (by rw [List.length_cons]; omega) room)
    refine ⟨sp, ?_, ?_⟩
    · unfold server.named.spellings_loop
      change iterate (fun x => server.named.spellings_loop.body x.1 x.2) (rest.length + 1 + 1) _ = _
      rw [SchemaRules.iterate_step hstep]
      exact hrun
    · simpa [acc1, elem, List.map_append, List.append_assoc] using hmap

private theorem text_always_set_total (cat : descriptor.Catalog) [NameTables.Indexed cat.schema]
    (m : descriptor.Method) (path : Str) :
    ∃ opt, descriptor.register.Catalog.text_always_set cat m path = .ok opt := by
  unfold descriptor.register.Catalog.text_always_set
  obtain ⟨mi, hmi, _⟩ := Lookup.message cat.schema m.input
  rw [show alloc.string.String.deref m.input = .ok m.input from rfl, bind_ok, hmi, bind_ok]
  cases mi with
  | none => exact ⟨none, rfl⟩
  | some input =>
    obtain ⟨r, _, hrun, rfl, _⟩ := SchemaRules.resolve_path_gives cat.schema input path
    dsimp only
    rw [hrun, bind_ok]
    cases r with
    | Err _ => exact ⟨none, rfl⟩
    | Ok p =>
      rcases p with ⟨resolved, _⟩
      by_cases hk : resolved.field.kind != (⟨9, by decide⟩ : Std.U8)
      · exact ⟨none, by simp [hk]⟩
      · cases he : resolved.field.explicit
        · exact ⟨some (!resolved.field.repeated), by simp [hk, he]⟩
        · exact ⟨some false, by simp [hk, he]⟩

private theorem decode_exact (cat : descriptor.Catalog) [NameTables.Indexed cat.schema]
    (m : descriptor.Method) (call : request.Call) :
    ∃ r, request.decode cat m call = .ok r ∧
      (∀ msg, r = .Ok msg → Binder.ReadsBody Binder.JsonBody cat.schema m call msg ∧ Sound msg) ∧
      (∀ e, r = .Err e → ¬ ∃ msg, Binder.ReadsBody Binder.JsonBody cat.schema m call msg) := by
  unfold request.decode Binder.ReadsBody
  cases henc : call.encoding with
  | Protobuf =>
    obtain ⟨r, opt, hrun, hdec, hlaw⟩ := Binder.binary cat.schema m call.body
    refine ⟨r, hrun, ?_, ?_⟩
    · intro msg hok
      subst hok
      cases hdec
      have hreads : BinaryRules.Reads cat.schema m call.body.val msg := (hlaw (some msg)).mpr rfl
      obtain ⟨rb, hrb, hspec⟩ := Triple.total (DecodedSound.binary_spec cat.schema m call.body) trivial
      have hsound : Sound msg := hspec msg (Result.ok.inj (hrb.symm.trans hrun))
      exact ⟨hreads, hsound⟩
    · intro e herr ⟨msg, hreads⟩
      subst herr
      cases hdec
      have hno : ∀ msg, ¬ BinaryRules.Reads cat.schema m call.body.val msg := (hlaw none).mpr rfl
      exact hno msg hreads
  | ProtoJson =>
    obtain ⟨r, opt, hrun, hdec, hlaw⟩ := Binder.json_exact cat.schema m call.body
    refine ⟨r, hrun, ?_, ?_⟩
    · intro msg hok
      subst hok
      cases hdec
      have hreads : Binder.JsonBody cat.schema m call.body msg := (hlaw (some msg)).mpr rfl
      exact ⟨hreads, Binder.json_sound hreads⟩
    · intro e herr ⟨msg, hreads⟩
      subst herr
      cases hdec
      have hno : ∀ msg, ¬ Binder.JsonBody cat.schema m call.body msg := (hlaw none).mpr rfl
      exact hno msg hreads

/-- **`Pin::named_call` and `NamedCall::texts` satisfy `Chain.NamedCallSpec`.** -/
theorem named_call_spec (pin : server.Pin) [NameTables.Indexed pin.server.store.catalog.schema]
    (call : request.Call) : NamedCallSpec pin call := by
  obtain ⟨optM, hmeth, hlook⟩ := Lookup.rpc pin.server.store.catalog call.rpc
  have hcat : store.Store.impl.catalog pin.server.store = .ok pin.server.store.catalog := rfl
  have hdom : server.Server.impl.domain pin.server = .ok (Grants.Domain pin.server) := rfl
  have halerts : alloc.vec.CloneVec.clone policy.Alert.Insts.CoreCloneClone pin.authority.alerts =
      .ok pin.authority.alerts := Handler.alerts_clone _
  cases optM with
  | none =>
    obtain ⟨st, href, hpinref⟩ := empty_refusal pin
    refine ⟨.Err st, ?_, ?_, ?_⟩
    · simp only [server.named.Pin.named_call, hcat, bind_ok, hmeth, href]
    · intro m hm
      cases hlook.unique hm
    · intro _; exact ⟨st, rfl, hpinref⟩
  | some m =>
    have hfault_res : ∃ st, (do
        let s ← server.Server.impl.domain pin.server
        let status ← server.Status.fault s
        let v ← alloc.vec.CloneVec.clone policy.Alert.Insts.CoreCloneClone pin.authority.alerts
        Result.ok (core.result.Result.Err { status with alerts := v } : core.result.Result server.named.NamedCall server.Status)) =
        .ok (.Err st) ∧ PinFault pin st := by
      refine ⟨⟨.Single .ServerFault, Grants.Domain pin.server, pin.authority.alerts⟩, ?_, rfl⟩
      simp only [hdom, Handler.fault, Handler.unavailable, halerts, bind_ok]
    have hnamed_branch :
        ∃ res, (do
          let r ← request.decode pin.server.store.catalog m call
          match r with
          | .Ok message =>
            let s ← server.Server.impl.domain pin.server
            let v ← alloc.vec.CloneVec.clone policy.Alert.Insts.CoreCloneClone pin.authority.alerts
            Result.ok (core.result.Result.Ok
              ({ catalog := pin.server.store.catalog, method := m, domain := s, alerts := v, message } : server.named.NamedCall))
          | .Err _ =>
            let s ← server.point.Pin.refusal pin (Str.ofBytes []) (Str.ofBytes [])
            Result.ok (core.result.Result.Err s)) = .ok res ∧
        (¬ (∃ msg, Binder.ReadsBody Binder.JsonBody pin.server.store.catalog.schema m call msg) →
          ∃ st, res = .Err st ∧ PinRefusal pin st) ∧
        (∀ msg, Binder.ReadsBody Binder.JsonBody pin.server.store.catalog.schema m call msg →
          ∃ nc, res = .Ok nc ∧ ∀ pathRaw : Bytes, pathRaw.val.length ≤ Storage.userEnd →
            ∃ mp, Made.make (α := Str) pathRaw = .ok mp ∧ ∀ path, mp = some path →
              ∃ tr, server.named.NamedCall.texts nc path = .ok tr ∧
                ∃ opt, descriptor.register.Catalog.text_always_set nc.catalog nc.method path = .ok opt ∧
                  match opt with
                  | none => ∃ st, tr = .Err st ∧ PinFault pin st
                  | some always_set => ∃ found, request.texts nc.message path always_set = .ok found ∧
                      match found with
                      | none => ∃ st, tr = .Err st ∧ PinRefusal pin st
                      | some xs => ∃ spellings, tr = .Ok spellings ∧ spellings.val.map (·.text) = xs.val) := by
      obtain ⟨dec, hdec, hok_dec, herr_dec⟩ := decode_exact pin.server.store.catalog m call
      cases dec with
      | Err e =>
        obtain ⟨st, href, hpinref⟩ := empty_refusal pin
        refine ⟨.Err st, ?_, fun _ => ⟨st, rfl, hpinref⟩, fun msg hmsg => (herr_dec e rfl ⟨msg, hmsg⟩).elim⟩
        simp only [hdec, bind_ok, href]
      | Ok msg =>
        obtain ⟨hreads, hsound⟩ := hok_dec msg rfl
        let nc : server.named.NamedCall :=
          { catalog := pin.server.store.catalog, method := m, domain := Grants.Domain pin.server,
            alerts := pin.authority.alerts, message := msg }
        refine ⟨.Ok nc, ?_, fun hno => (hno ⟨msg, hreads⟩).elim, fun _ _ => ?_⟩
        · simp only [hdec, hdom, halerts, bind_ok, nc]
        · refine ⟨nc, rfl, fun pathRaw hraw => ?_⟩
          rcases core.str.converts.from_utf8_spec pathRaw with ⟨hutf, hvalid⟩ | ⟨e, hbad, _⟩
          · refine ⟨some ⟨pathRaw⟩, by simp only [Made.make, hutf, bind_ok]; rfl, ?_⟩
            intro path hpath
            cases Option.some.inj hpath
            have hlive : (⟨pathRaw⟩ : Str).bytes.val.length ≤ Storage.userEnd := hraw
            obtain ⟨opt, hopt⟩ := text_always_set_total nc.catalog nc.method ⟨pathRaw⟩
            have hfrom : alloc.string.String.from_str ⟨pathRaw⟩ = .ok ⟨pathRaw⟩ := rfl
            cases opt with
            | none =>
              let st : server.Status := ⟨.Single .ServerFault, Grants.Domain pin.server, pin.authority.alerts⟩
              refine ⟨.Err st, ?_, none, hopt, ⟨st, rfl, rfl⟩⟩
              simp only [server.named.NamedCall.texts, hfrom, hopt, bind_ok,
                Handler.fault, Handler.unavailable, server.named.NamedCall.report, halerts, nc, st]
            | some always_set =>
              obtain ⟨found, hfound⟩ := texts_total nc.message hsound ⟨pathRaw⟩ hvalid hlive always_set
              cases found with
              | none =>
                obtain ⟨base, hbase, hfmt⟩ := empty_denied_base (Grants.Domain pin.server)
                let st : server.Status := { base with alerts := pin.authority.alerts }
                refine ⟨.Err st, ?_, some always_set, hopt, none, hfound, ⟨st, rfl, ⟨base, hfmt, rfl⟩⟩⟩
                simp only [server.named.NamedCall.texts, hfrom, hopt, hfound, bind_ok,
                  hbase, server.named.NamedCall.report, halerts, nc, st]
              | some xs =>
                obtain ⟨sp, hsp, hsp_map⟩ := spellings_exact xs.deref
                refine ⟨.Ok sp, ?_, some always_set, hopt, some xs, hfound, ⟨sp, rfl, hsp_map⟩⟩
                simp only [server.named.NamedCall.texts, hfrom, hopt, hfound, bind_ok, hsp]
          · refine ⟨none, by simp only [Made.make, hbad, bind_ok]; rfl, fun _ h => by cases h⟩
    cases hdisp : m.disposition with
    | Requirements =>
      obtain ⟨st, hrun, hpf⟩ := hfault_res
      refine ⟨.Err st, ?_, ?_, fun h => by cases hlook.unique h⟩
      · simp only [server.named.Pin.named_call, hcat, hmeth, hdisp, bind_ok]
        exact hrun
      · intro m' hm'
        cases Option.some.inj (hlook.unique hm')
        rw [hdisp]; exact ⟨st, rfl, hpf⟩
    | Unimplemented =>
      obtain ⟨st, hrun, hpf⟩ := hfault_res
      refine ⟨.Err st, ?_, ?_, fun h => by cases hlook.unique h⟩
      · simp only [server.named.Pin.named_call, hcat, hmeth, hdisp, bind_ok]
        exact hrun
      · intro m' hm'
        cases Option.some.inj (hlook.unique hm')
        rw [hdisp]; exact ⟨st, rfl, hpf⟩
    | HandlerPolicy name =>
      obtain ⟨res, hrun, hno, hyes⟩ := hnamed_branch
      refine ⟨res, ?_, ?_, fun h => by cases hlook.unique h⟩
      · simp only [server.named.Pin.named_call, hcat, hmeth, hdisp, bind_ok]
        exact hrun
      · intro m' hm'
        cases Option.some.inj (hlook.unique hm')
        rw [hdisp]; exact ⟨hno, hyes⟩
    | Undeclared =>
      obtain ⟨res, hrun, hno, hyes⟩ := hnamed_branch
      refine ⟨res, ?_, ?_, fun h => by cases hlook.unique h⟩
      · simp only [server.named.Pin.named_call, hcat, hmeth, hdisp, bind_ok]
        exact hrun
      · intro m' hm'
        cases Option.some.inj (hlook.unique hm')
        rw [hdisp]; exact ⟨hno, hyes⟩

#print axioms named_call_spec
end AuthzProof.NamedCallLaws
