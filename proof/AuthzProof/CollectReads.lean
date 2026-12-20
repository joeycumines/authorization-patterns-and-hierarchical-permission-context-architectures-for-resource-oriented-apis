module
public import AuthzProof.CollectRules
public import AuthzProof.ResourceReads
public import AuthzProof.CatalogReady

/-! Service options and resources are collected exactly as a schema declares them. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter (Iter)

namespace AuthzProof.SchemaRules
open Gives DescriptorSize
variable {γ : Type}

theorem service_options_word : ascii "google.protobuf.ServiceOptions" =
    [⟨103, by decide⟩, ⟨111, by decide⟩, ⟨111, by decide⟩, ⟨103, by decide⟩, ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨46, by decide⟩, ⟨112, by decide⟩, ⟨114, by decide⟩, ⟨111, by decide⟩, ⟨116, by decide⟩, ⟨111, by decide⟩, ⟨98, by decide⟩, ⟨117, by decide⟩, ⟨102, by decide⟩, ⟨46, by decide⟩, ⟨83, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨118, by decide⟩, ⟨105, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩, ⟨79, by decide⟩, ⟨112, by decide⟩, ⟨116, by decide⟩, ⟨105, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩, ⟨115, by decide⟩] := by
  decide
theorem service_authz_word : ascii "authz.v1.ServiceAuthz" =
    [⟨97, by decide⟩, ⟨117, by decide⟩, ⟨116, by decide⟩, ⟨104, by decide⟩, ⟨122, by decide⟩, ⟨46, by decide⟩, ⟨118, by decide⟩, ⟨49, by decide⟩, ⟨46, by decide⟩, ⟨83, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨118, by decide⟩, ⟨105, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩, ⟨65, by decide⟩, ⟨117, by decide⟩, ⟨116, by decide⟩, ⟨104, by decide⟩, ⟨122, by decide⟩] := by
  decide
theorem message_options_word : ascii "google.protobuf.MessageOptions" =
    [⟨103, by decide⟩, ⟨111, by decide⟩, ⟨111, by decide⟩, ⟨103, by decide⟩, ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨46, by decide⟩, ⟨112, by decide⟩, ⟨114, by decide⟩, ⟨111, by decide⟩, ⟨116, by decide⟩, ⟨111, by decide⟩, ⟨98, by decide⟩, ⟨117, by decide⟩, ⟨102, by decide⟩, ⟨46, by decide⟩, ⟨77, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨115, by decide⟩, ⟨97, by decide⟩, ⟨103, by decide⟩, ⟨101, by decide⟩, ⟨79, by decide⟩, ⟨112, by decide⟩, ⟨116, by decide⟩, ⟨105, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩, ⟨115, by decide⟩] := by
  decide
theorem resource_descriptor_word : ascii "google.api.ResourceDescriptor" =
    [⟨103, by decide⟩, ⟨111, by decide⟩, ⟨111, by decide⟩, ⟨103, by decide⟩, ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨46, by decide⟩, ⟨97, by decide⟩, ⟨112, by decide⟩, ⟨105, by decide⟩, ⟨46, by decide⟩, ⟨82, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨111, by decide⟩, ⟨117, by decide⟩, ⟨114, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩, ⟨68, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨99, by decide⟩, ⟨114, by decide⟩, ⟨105, by decide⟩, ⟨112, by decide⟩, ⟨116, by decide⟩, ⟨111, by decide⟩, ⟨114, by decide⟩] := by
  decide
theorem file_options_word : ascii "google.protobuf.FileOptions" =
    [⟨103, by decide⟩, ⟨111, by decide⟩, ⟨111, by decide⟩, ⟨103, by decide⟩, ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨46, by decide⟩, ⟨112, by decide⟩, ⟨114, by decide⟩, ⟨111, by decide⟩, ⟨116, by decide⟩, ⟨111, by decide⟩, ⟨98, by decide⟩, ⟨117, by decide⟩, ⟨102, by decide⟩, ⟨46, by decide⟩, ⟨70, by decide⟩, ⟨105, by decide⟩, ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨79, by decide⟩, ⟨112, by decide⟩, ⟨116, by decide⟩, ⟨105, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩, ⟨115, by decide⟩] := by
  decide

theorem within_gives {V : γ → Ans β → Prop} {x : Result γ} {s : Schema} {file : Std.Usize} {f} {K : descriptor.schema.File → Ans β → Prop}
    (here : s.files.val[file.val]? = some f) (h : Gives V x (K f)) : Gives V x (Within s file K) :=
  h.same fun _ => ⟨fun ⟨_, e, k⟩ => by cases here.symm.trans e; exact k, fun k => ⟨f, here, k⟩⟩

theorem option_fit {r v : Record} {n} (h : ClientGatewayLaws.RecordOption.Meaning r n (.Ok (some v))) : Fit v := by
  unfold ClientGatewayLaws.RecordOption.Meaning at h
  cases h with
  | some _ _ _ e => have := SchemaTotalBound.record_parse_bound e; exact Nat.le_trans this.2 this.1

theorem annotation_fit {s f o t n m} {v : Record} (h : Annotation s f o t n m (.Ok (some v))) : Fit v := by
  obtain ⟨a, ha, h⟩ := Then.ok h
  cases a with
  | none => cases h
  | some w =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h; exact option_fit ha
    · cases h

/-! ## Service options -/

theorem split_gives (t) : Gives Eq (descriptor.register.split_imported_method t) (CatalogInterpret.SplitMeaning t) := by
  refine of_total (CatalogRegisterPhases.split_imported_method_exact t) fun a b ha hb => ?_
  have one : ∀ {a b a' b'}, CatalogInterpret.SplitWitness t a b → CatalogInterpret.SplitWitness t a' b' → a = a' ∧ b = b' := by
    rintro a b a' b' ⟨p, q, e, _, _, np, _, _, _, _, _, hp, hq⟩ ⟨p', q', e', _, _, np', _, _, _, _, _, hp', hq'⟩
    have same := e.symm.trans e'
    have split := congrArg (List.splitOn CatalogInterpret.slashByte) same
    rw [List.splitOn_append_cons_self_of_not_mem np, List.splitOn_append_cons_self_of_not_mem np'] at split
    cases (List.cons.inj split).1
    have : q = q' := by simpa using same
    exact ⟨Slice.val_inj (hp.trans hp'.symm), Slice.val_inj (hq.trans (this ▸ hq'.symm))⟩
  cases a with
  | Ok a =>
    cases b with
    | Ok b => obtain ⟨h, h'⟩ := one ha hb; exact congrArg _ (Prod.ext h h')
    | Err _ => exact (hb.2 _ _ ha).elim
  | Err _ =>
    cases b with
    | Ok b => exact (ha.2 _ _ hb).elim
    | Err _ => rw [ha.1, hb.1]

theorem import_duplicate_known (es : Vec ImportedEntry) (m : Text) : ∃ b, descriptor.register.Schema.service_options_loop0_loop0 ⟨es.val⟩ m = .ok b ∧
    (b = true ↔ ∃ e ∈ es.val, e.method = m) := by
  refine Scan.any (descriptor.register.Schema.service_options_loop0_loop0.body m) (fun e => e.method = m) rfl (fun e es => ?_) es.val
  by_cases h : e.method = m
  · exact .inl ⟨h, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, textEquality _ _, ite_eq_left (decide_eq_true h)⟩⟩⟩
  · exact .inr ⟨h, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, textEquality _ _, ite_eq_right (mt of_decide_eq_true h)⟩⟩⟩

theorem flag (r : Record) (n : Std.U32) : decide (num r n ≠ 0) = (SchemaDecodeFieldsExact.numberVal r n != (⟨0, by decide⟩ : Std.U64)) := by
  unfold num
  by_cases h : (SchemaDecodeFieldsExact.numberVal r n).val = 0
  · have : SchemaDecodeFieldsExact.numberVal r n = (⟨0, by decide⟩ : Std.U64) := (is _ _ _).mpr h
    simp [this]
  · have : SchemaDecodeFieldsExact.numberVal r n ≠ (⟨0, by decide⟩ : Std.U64) := fun e => h ((is _ _ _).mp e)
    simp [h, this]

/-- The end of reading one entry, which the translation repeats for each way to reach it. -/
macro "entry_rest" : tactic => `(tactic|
  exact tries (split_gives _) (fun _ _ => known rfl (pick_test (import_duplicate_known _ _) (fun _ => ret (.err rfl)) fun _ =>
    push_gives (by dsimp only; omega) fun _ _ => ret .on)) (by passes))

theorem service_options_give {s : Schema} (linked : Linked s) {service : Service} (placed : service.file.val < s.files.val.length) :
    Gives Eq (descriptor.register.Schema.service_options s service) (ServiceDeclares s service) := by
  have here : s.files.val[service.file.val]? = some s.files.val[service.file.val] := List.getElem?_eq_getElem placed
  refine within_gives here ?_
  rw [service_options_word, service_authz_word]
  refine known rfl (known rfl (tries (annotation_gives linked here _ _ _ _) (fun v hv => ?_) (by passes)))
  cases v with
  | none => exact known (textFrom _) (ret rfl)
  | some v =>
    have fit := annotation_fit hv
    refine tries (kids_gives v _) (fun entries he => known rfl ?_) (by passes)
    have count : entries.val.length ≤ 16777216 := Nat.le_trans (kids_count he) (Nat.le_trans (SchemaTotalBound.allCostAt_le_allCost _ _) fit)
    have big : (16777216 : Nat) + 1 < UScalarTy.Usize.size := by decide
    refine each (body := fun x => descriptor.register.Schema.service_options_loop0.body v x.1 x.2)
      (fun xs s => s.val.length + xs.length ≤ 16777216) (fun es _ => ?_) (fun r rs es inv => ⟨?_, ?_⟩) entries.val _ (by simpa using count)
    · refine known rfl (tries (string_gives _ _) (fun api _ => known (number_known _ _) ?_) (fun e => ⟨_, rfl, .done rfl⟩))
      rw [flag]; exact ret (.done rfl)
    · simp at inv
      refine known rfl (tries (string_gives _ _) (fun method _ => ?_) (by passes))
      refine tries (option_gives _ _) (fun authz _ => known (number_known _ _) (known (number_known _ _) (known (textIsEmpty _) ?_))) (by passes)
      rw [flag, flag]
      by_cases empty : method.val = []
      · rw [pick_true (.inl empty)]; exact becomes (ite_eq_left (decide_eq_true empty)) (ret (.err rfl))
      refine becomes (ite_eq_right (mt of_decide_eq_true empty)) ?_
      have f3 := flag r (tag 3)
      have f4 := flag r (tag 4)
      by_cases absent : num r (tag 4) = 0
      · have off : ¬ (SchemaDecodeFieldsExact.numberVal r (tag 4) != (⟨0, by decide⟩ : Std.U64)) = true := by rw [← f4]; simp [absent]
        rw [pick_false (by simp [empty, absent])]
        refine becomes (ite_eq_right off) (becomes (ite_eq_right off) ?_)
        cases authz with
        | none => rw [pick_true ⟨absent, rfl⟩]; exact becomes (ite_eq_left rfl) (ret (.err rfl))
        | some a => rw [pick_false (by simp)]; refine becomes (ite_eq_right (by simp [core.option.Option.is_none])) ?_; entry_rest
      · have on : (SchemaDecodeFieldsExact.numberVal r (tag 4) != (⟨0, by decide⟩ : Std.U64)) = true := by rw [← f4]; simp [absent]
        refine becomes (ite_eq_left on) ?_
        cases authz with
        | some a => rw [pick_true (.inr ⟨absent, .inl (by simp)⟩)]; exact becomes (ite_eq_left rfl) (ret (.err rfl))
        | none =>
          refine becomes (ite_eq_right (by simp [core.option.Option.is_some])) ?_
          by_cases pure : num r (tag 3) = 0
          · rw [pick_false (by simp [empty, pure]), pick_false (by simp [absent])]
            refine becomes (ite_eq_right (by rw [← f3]; simp [pure])) (becomes (ite_eq_left on) ?_)
            entry_rest
          · rw [pick_true (.inr ⟨absent, .inr pure⟩)]; exact becomes (ite_eq_left (by rw [← f3]; simp [pure])) (ret (.err rfl))
    · intro es' h
      obtain ⟨_, _, h⟩ := Then.ok h
      obtain ⟨_, _, h⟩ := Then.ok h
      rcases h with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · cases h
      · cases h
      obtain ⟨_, _, ⟨_, h⟩ | ⟨_, w, hw, e⟩⟩ := Then.ok h
      · cases h
      · cases e; rw [hw]; simp at inv ⊢; omega

/-! ## The service's own resources -/

theorem string_field_gives (m t) : Gives Eq (descriptor.register.Message.string_field m t) (CatalogRegisterPhases.StringFieldMeaning m t) := by
  refine of_total (CatalogRegisterPhases.message_string_field_exact m t) fun a b ha hb => ?_
  have first : ∀ {xs ys xs' ys' : List descriptor.schema.Column} {x y}, xs ++ x :: ys = xs' ++ y :: ys' →
      (∀ c ∈ xs, c.name.val ≠ t.val) → x.name.val = t.val → (∀ c ∈ xs', c.name.val ≠ t.val) → y.name.val = t.val → x = y := by
    intro xs; induction xs with
    | nil =>
      intro ys xs' ys' x y e _ hx h' _
      cases xs' with
      | nil => exact (List.cons.inj e).1
      | cons c cs => cases (List.cons.inj e).1; exact (h' _ (by simp) hx).elim
    | cons c cs ih =>
      intro ys xs' ys' x y e h hx h' hy
      cases xs' with
      | nil => cases (List.cons.inj e).1; exact (h _ (by simp) hy).elim
      | cons d ds => exact ih (List.cons.inj e).2 (fun c m => h c (by simp [m])) hx (fun c m => h' c (by simp [m])) hy
  have clash : ∀ {x e}, CatalogRegisterPhases.StringFieldMeaning m t (.Ok x) → CatalogRegisterPhases.StringFieldMeaning m t (.Err e) → False := by
    rintro x e ⟨p, q, eq, np, hx, k, rep⟩ ⟨_, none | ⟨p', y, q', eq', np', hy, bad⟩⟩
    · exact none x (by rw [eq]; simp) hx
    · cases first (eq.symm.trans eq') np hx np' hy
      rcases bad with bad | bad
      · exact bad k
      · rw [rep] at bad; cases bad
  cases a with
  | Ok a =>
    cases b with
    | Ok b =>
      obtain ⟨_, _, e, n, h, _⟩ := ha; obtain ⟨_, _, e', n', h', _⟩ := hb
      exact congrArg _ (first (e.symm.trans e') n h n' h')
    | Err _ => exact (clash ha hb).elim
  | Err _ =>
    cases b with
    | Ok b => exact (clash hb ha).elim
    | Err _ => rw [ha.1, hb.1]

theorem ne_default (a b : Text) : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b = .ok (decide (a ≠ b)) := ne_known a b

theorem local_gives' {s : Schema} (linked : Linked s) (package : Text) :
    Gives Eq (descriptor.register.Schema.local_resources s package) (LocalResources s package) := by
  have few : s.messages.val.length ≤ 1099511627776 := linked.wide.messages
  have big : 2049 < UScalarTy.Usize.size := by decide
  refine known rfl (each (body := fun x => descriptor.register.Schema.local_resources_loop.body s.files s.messages s.enums s.services s.extensions package x.1 x.2)
    (fun xs rs => (∀ m ∈ xs, m.file.val < s.files.val.length) ∧ rs.val.length ≤ 2048) (fun _ _ => known rfl (ret (.done rfl)))
    (fun m ms rs inv => ⟨?_, ?_⟩) s.messages.val _ ⟨linked.placed.messages, by simp⟩)
  · have placed := inv.1 m (by simp)
    have here : s.files.val[m.file.val]? = some s.files.val[m.file.val] := List.getElem?_eq_getElem placed
    refine within_gives here (known rfl (known (index_known here) (known (ne_default _ _) ?_)))
    by_cases same : s.files.val[m.file.val].package = package
    · rw [pick_true same]
      unfold ResourceOption; rw [message_options_word, resource_descriptor_word]
      refine becomes (ite_eq_right (by simp [same])) (known rfl (known rfl (tries (annotation_gives linked here _ _ _ _) (fun v hv => ?_) (by passes))))
      cases v with
      | none => exact ret .on
      | some v =>
        refine pick_iff (usize_is _ _ _) (fun _ => ret (.err rfl)) fun _ => ?_
        refine tries (resource_gives m.name (annotation_fit hv) true) (fun r _ => ?_) (by passes)
        refine tries (string_field_gives _ _) (fun _ _ => ?_) (by passes)
        exact tries (distinct_gives _ _) (fun _ _ => push_gives (by have := inv.2; dsimp only; omega) fun _ _ => ret .on) (by passes)
    · rw [pick_false same]; exact becomes (ite_eq_left (by simp [same])) (ret .on)
  · rintro rs' ⟨f, _, ⟨_, h⟩ | ⟨_, h⟩⟩
    · obtain ⟨v, _, h⟩ := Then.ok h
      cases v with
      | none => cases h; exact ⟨fun m h => inv.1 m (by simp [h]), inv.2⟩
      | some v =>
        rcases h with ⟨_, h⟩ | ⟨lt, h⟩
        · cases h
        obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, w, hw, e⟩ := Then.ok h
        cases e
        exact ⟨fun m h => inv.1 m (by simp [h]), by rw [hw]; have := inv.2; simp; omega⟩
    · cases h; exact ⟨fun m h => inv.1 m (by simp [h]), inv.2⟩

end AuthzProof.SchemaRules
