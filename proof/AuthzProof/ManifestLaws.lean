module
public import AuthzProof.Chain
public import AuthzProof.ContextJsonWriter
public import AuthzProof.RawJsonBody
public import AuthzProof.CanonicalExact
public import AuthzProof.IdField

/-! §4.2. **The interpretation manifest**: `Catalog::manifest` and `Server::manifest`
    always terminate and produce valid UTF-8 JSON carrying `schemaVersion: 1`,
    `descriptorEtag`, `service`, and every required catalog section, returning `none`
    if and only if the serialized manifest exceeds 64 MiB (67,108,864 bytes). -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false
set_option autoImplicit false
set_option linter.dupNamespace false

namespace AuthzProof.ManifestLaws
open ContextJson (Bytes Means Entry Bare Held Spelled At comma commas behind quoted escaped
  quotedByte flag_spelled quoted_spelled integer_spelled leaf_spelled array_spelled object_spelled
  quoted_adds decimal_adds push_adds utf8_append)
open ContextProto (Adds extend_adds)
open Etag

/-! ## Basic predicates and sequence helpers -/

abbrev AnyVal : Means := fun _ _ => True

/-- The last byte is neither `{` (123) nor `[` (91), so `Manifest::next` appends a comma. -/
def EndsClosed (bs : Bytes) : Prop :=
  ∃ init last, bs = init ++ [last] ∧ last.val ≠ 123 ∧ last.val ≠ 91

/-- Either empty or ending in `{` (123) or `[` (91), so `Manifest::next` appends nothing. -/
def Fresh (bs : Bytes) : Prop :=
  bs = [] ∨ ∃ init last, bs = init ++ [last] ∧ (last.val = 123 ∨ last.val = 91)

/-- Buffer is `pre ++ [brk] ++ commas items`, inside an open `{` or `[`. -/
def InSeq (pre : Bytes) (brk : Std.U8) (items : List Bytes) (bs : Bytes) : Prop :=
  (brk.val = 123 ∨ brk.val = 91) ∧ (∀ x ∈ items, EndsClosed x) ∧ bs = pre ++ [brk] ++ commas items

/-- A well-formed JSON value of depth `≤ h` ending in a non-open byte. -/
def JsonVal (h : Nat) (bs : Bytes) : Prop :=
  Spelled h bs AnyVal ∧ EndsClosed bs

/-- An object entry whose key is bare ASCII and whose value is spelled at depth `≤ h`. -/
def EntryOk (h : Nat) (e : Entry) : Prop :=
  Bare e.key ∧ Spelled h e.bytes e.means ∧ EndsClosed e.bytes

private theorem mkEntryOk {h : Nat} {k val : Bytes} {P : Means} (hk : Bare k) (hsp : Spelled h val P) (hcl : EndsClosed val) :
    EntryOk h ⟨k, val, P⟩ := ⟨hk, hsp, hcl⟩

private theorem EntryOk.deep {h k : Nat} {e : Entry} (he : EntryOk h e) (le : h ≤ k) : EntryOk k e :=
  ⟨he.1, he.2.1.deep le, he.2.2⟩

private theorem mem_le_sum : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have := mem_le_sum h'; simp; omega

private theorem commas_append_singleton (xs : List Bytes) (y : Bytes) :
    commas (xs ++ [y]) = if xs = [] then y else commas xs ++ (comma :: y) := by
  cases xs with
  | nil => simp [commas, behind]
  | cons x xs => simp [commas, behind]

private theorem endsClosed_append {pre x : Bytes} (hx : EndsClosed x) : EndsClosed (pre ++ x) := by
  obtain ⟨init, last, rfl, h1, h2⟩ := hx
  exact ⟨pre ++ init, last, by simp, h1, h2⟩

private theorem commas_endsClosed {xs : List Bytes} (ne : xs ≠ []) (h : ∀ x ∈ xs, EndsClosed x) :
    EndsClosed (commas xs) := by
  induction xs with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => simpa [commas, behind] using h x (by simp)
    | cons y ys =>
      have ht : commas (x :: y :: ys) = (x ++ [comma]) ++ commas (y :: ys) := by simp [commas, behind]
      rw [ht]
      exact endsClosed_append (ih (by simp) fun z hz => h z (by simp [hz]))

private theorem quoted_bare {k : Bytes} (h : Bare k) :
    quoted k = (⟨34, by decide⟩ : Std.U8) :: (k ++ [⟨34, by decide⟩]) := by
  suffices hflat : k.flatMap escaped = k by simp [quoted, hflat]
  induction k with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have h1 : escaped b = [b] := by
      unfold escaped quotedByte
      repeat rw [ite_eq_right (by omega)]
      exact congrArg (fun x => [x]) (UScalar.val_inj (Nat.mod_eq_of_lt (by omega)))
    rw [List.flatMap_cons, h1, ih (fun c hc => h c (by simp [hc]))]
    rfl

private theorem quoted_length_le (bs : Bytes) : (quoted bs).length ≤ 6 * bs.length + 2 := by
  have hflat : (bs.flatMap escaped).length ≤ 6 * bs.length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have h1 : (escaped b).length ≤ 6 := by
        unfold escaped quotedByte
        repeat' split
        all_goals simp
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  rw [quoted, List.length_cons, List.length_append, List.length_singleton]
  omega

private theorem quoted_endsClosed (bs : Bytes) : EndsClosed (quoted bs) :=
  ⟨(⟨34, by decide⟩ : Std.U8) :: bs.flatMap escaped, ⟨34, by decide⟩, by simp [quoted], by decide, by decide⟩

private theorem flag_endsClosed (b : Bool) :
    EndsClosed (if b then (bytes% "true").val else (bytes% "false").val) := by
  cases b
  · exact ⟨[⟨102, by decide⟩, ⟨97, by decide⟩, ⟨108, by decide⟩, ⟨115, by decide⟩], ⟨101, by decide⟩, rfl, by decide, by decide⟩
  · exact ⟨[⟨116, by decide⟩, ⟨114, by decide⟩, ⟨117, by decide⟩], ⟨101, by decide⟩, rfl, by decide, by decide⟩

private theorem exists_snoc {α : Type} : ∀ {xs : List α}, xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => (h rfl).elim
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: zs, _ => by
    obtain ⟨init, last, heq⟩ := exists_snoc (xs := y :: zs) (by simp)
    exact ⟨x :: init, last, by simp [heq]⟩

private theorem decimal_endsClosed (v : Std.I32) : EndsClosed (ContextJson.decimal v.val) := by
  have hne : ContextJson.decimal v.val ≠ [] := by
    unfold ContextJson.decimal
    intro h
    have h0 := (List.append_eq_nil_iff.mp h).2
    by_cases z : v.val.natAbs = 0
    · rw [z, FreshnessComplete.decimalBytesSpec_zero] at h0; cases h0
    · rw [FreshnessComplete.decimalBytesSpec_pos z] at h0
      obtain ⟨_, _, lead⟩ := FreshnessComplete.digits_mean v.val.natAbs
      obtain ⟨b, t, heq, _⟩ := lead z
      rw [heq] at h0; cases h0
  obtain ⟨init, last, heq⟩ := exists_snoc hne
  have hdig : ∀ x ∈ ContextJson.decimal v.val, x.val = 45 ∨ (48 ≤ x.val ∧ x.val ≤ 57) := by
    intro x hx
    unfold ContextJson.decimal at hx
    rcases List.mem_append.mp hx with h1 | h2
    · split at h1
      · cases List.mem_singleton.mp h1; left; rfl
      · cases h1
    · by_cases z : v.val.natAbs = 0
      · rw [z, FreshnessComplete.decimalBytesSpec_zero] at h2
        cases List.mem_singleton.mp h2; right; decide
      · rw [FreshnessComplete.decimalBytesSpec_pos z] at h2
        obtain ⟨_, digits, _⟩ := FreshnessComplete.digits_mean v.val.natAbs
        right; exact digits x h2
  have hl := hdig last (heq ▸ by simp)
  exact ⟨init, last, heq, by omega, by omega⟩

private theorem array_endsClosed (xs : List Bytes) :
    EndsClosed ((⟨91, by decide⟩ : Std.U8) :: (commas xs ++ [⟨93, by decide⟩])) :=
  ⟨(⟨91, by decide⟩ : Std.U8) :: commas xs, ⟨93, by decide⟩, by simp, by decide, by decide⟩

private theorem object_endsClosed (xs : List Bytes) :
    EndsClosed ((⟨123, by decide⟩ : Std.U8) :: (commas xs ++ [⟨125, by decide⟩])) :=
  ⟨(⟨123, by decide⟩ : Std.U8) :: commas xs, ⟨125, by decide⟩, by simp, by decide, by decide⟩

private theorem one_spelled :
    Spelled 0 [⟨49, by decide⟩] (fun doc i => At doc i (.Number (pb%"1").bytes)) := by
  refine leaf_spelled ⟨⟨49, by decide⟩, [], rfl, by decide, by decide⟩ (.of_ascii (by decide))
    (fun rest ends => ?_) (by simp)
  refine .number (raw := (pb%"1").bytes) ?_ rfl
  refine ⟨_, _, _, .none (fun c u h => by cases h; decide), ?_,
    .none (fun b t h => (ends b t h).2.1), .none (fun b t h => (ends b t h).2.2)⟩
  have h1 := JsonRules.Whole.more (b := ⟨49, by decide⟩) (rest := rest) (by decide) (by decide)
  have hdrop : JsonRules.digits rest = rest := by
    cases rest with
    | nil => rfl
    | cons b t =>
      have := (ends b t rfl).1
      simp [JsonRules.digits, this]
  rwa [hdrop] at h1

private theorem sha256_quoted_utf8 {tag : Str} {m : List Nat}
    (h : Sha256.nats tag.bytes.val = Sha256.quoted m) : Utf8Valid tag.bytes.val := by
  refine Utf8Valid.of_ascii fun b hb => ?_
  have hmem : b.val ∈ Sha256.quoted m := h ▸ List.mem_map_of_mem hb
  unfold Sha256.quoted at hmem
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap] at hmem
  rcases hmem with h1 | ⟨w, _, hw⟩ | h3
  · omega
  · unfold Sha256.hex at hw
    obtain ⟨d, hd, hdb⟩ := List.mem_map.mp hw
    unfold Sha256.digits at hd
    obtain ⟨i, _, hid⟩ := List.mem_map.mp hd
    have hlt : w.toNat / 16 ^ (8 - 1 - i) % 16 < 16 := Nat.mod_lt _ (by decide)
    rw [← hdb, ← hid]
    unfold Sha256.hexDigit
    split <;> omega
  · simp at h3; omega

private theorem slice_as_bytes_ok (s : Str) : alloc.string.String.as_bytes s = .ok s.bytes := rfl

private theorem kind_ascii (n : Std.U8) :
    ∃ s, server.manifest.kind n = .ok s ∧ Utf8Valid s.val ∧ s.val.length ≤ 8 := by
  unfold server.manifest.kind
  split <;> exact ⟨_, rfl, .of_ascii (by decide), by decide⟩

/-- Helper to coerce any `Array.to_slice (Array.make ...)` literal to `(pb%"...").bytes`. -/
private theorem slice_eq_pb {s : Slice Std.U8} {t : Str} (h : s.val = t.bytes.val) : s = t.bytes :=
  Slice.val_inj h

/-! ## Low-level `Manifest` stepping lemmas -/

private theorem next_fresh (m : server.manifest.Manifest) (hf : Fresh m.bytes.val) :
    server.manifest.Manifest.next m = .ok m := by
  unfold server.manifest.Manifest.next
  rcases hf with hemp | ⟨init, last, heq, hopen⟩
  · have hlen : (alloc.vec.Vec.len m.bytes).val = 0 := by rw [alloc.vec.Vec.len_val, hemp]; rfl
    have hgt : ¬ alloc.vec.Vec.len m.bytes > (⟨0, by decide⟩ : Std.Usize) := by
      change ¬ (alloc.vec.Vec.len m.bytes).val > 0; omega
    simp [hgt]
  · have hlen : (alloc.vec.Vec.len m.bytes).val = init.length + 1 := by
      rw [alloc.vec.Vec.len_val, heq]; simp
    have hgt : alloc.vec.Vec.len m.bytes > (⟨0, by decide⟩ : Std.Usize) := by
      change (alloc.vec.Vec.len m.bytes).val > 0; omega
    let idx : Std.Usize := ⟨init.length, by have := m.bytes.bound; rw [heq] at this; simp at this; omega⟩
    have hsub : alloc.vec.Vec.len m.bytes - (⟨1, by decide⟩ : Std.Usize) = Result.ok idx :=
      UScalar.sub_eq_ok_iff.mpr (by change init.length + 1 = (alloc.vec.Vec.len m.bytes).val; omega)
    have hat : m.bytes.val[idx.val]? = some last := by
      rw [heq]; change (init ++ [last])[init.length]? = some last
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hidx := SchemaRules.index_known (v := m.bytes) (i := idx) (x := last) hat
    simp only [hgt, ↓reduceIte, hsub, bind_ok, hidx]
    rcases hopen with h123 | h91
    · have hl : last = ⟨123, by decide⟩ := UScalar.val_inj h123
      simp [hl]
    · have hl : last = ⟨91, by decide⟩ := UScalar.val_inj h91
      simp [hl]

private theorem next_closed (m : server.manifest.Manifest) (hc : EndsClosed m.bytes.val)
    (room : m.bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∃ v, server.manifest.Manifest.next m = .ok { m with bytes := v } ∧ v.val = m.bytes.val ++ [comma] := by
  obtain ⟨init, last, heq, h123, h91⟩ := hc
  unfold server.manifest.Manifest.next
  have hlen : (alloc.vec.Vec.len m.bytes).val = init.length + 1 := by
    rw [alloc.vec.Vec.len_val, heq]; simp
  have hgt : alloc.vec.Vec.len m.bytes > (⟨0, by decide⟩ : Std.Usize) := by
    change (alloc.vec.Vec.len m.bytes).val > 0; omega
  let idx : Std.Usize := ⟨init.length, by have := m.bytes.bound; rw [heq] at this; simp at this; omega⟩
  have hsub : alloc.vec.Vec.len m.bytes - (⟨1, by decide⟩ : Std.Usize) = Result.ok idx :=
    UScalar.sub_eq_ok_iff.mpr (by change init.length + 1 = (alloc.vec.Vec.len m.bytes).val; omega)
  have hat : m.bytes.val[idx.val]? = some last := by
    rw [heq]; change (init ++ [last])[init.length]? = some last
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hidx := SchemaRules.index_known (v := m.bytes) (i := idx) (x := last) hat
  have hb1 : (last != (⟨123, by decide⟩ : Std.U8)) = true :=
    bne_iff_ne.mpr fun h => h123 (congrArg UScalar.val h)
  have hb2 : (last != (⟨91, by decide⟩ : Std.U8)) = true :=
    bne_iff_ne.mpr fun h => h91 (congrArg UScalar.val h)
  have hpush := alloc.vec.Vec.push_of_lt m.bytes ⟨44, by decide⟩ room
  refine ⟨⟨m.bytes.val ++ [comma], by simpa using room⟩, ?_, rfl⟩
  simp only [hgt, ↓reduceIte, hsub, bind_ok, hidx, hb1, hb2, hpush]
  rfl

private theorem next_inSeq (m : server.manifest.Manifest) {pre : Bytes} {brk : Std.U8} {items : List Bytes}
    (hs : InSeq pre brk items m.bytes.val) (room : m.bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∃ v, server.manifest.Manifest.next m = .ok { m with bytes := v } ∧
      v.val = pre ++ [brk] ++ (if items = [] then [] else commas items ++ [comma]) := by
  obtain ⟨hbrk, hcl, heq⟩ := hs
  cases items with
  | nil =>
    have hf : Fresh m.bytes.val := .inr ⟨pre, brk, by simpa [commas] using heq, hbrk⟩
    exact ⟨m.bytes, next_fresh m hf, by simpa [commas] using heq⟩
  | cons x xs =>
    have hc : EndsClosed m.bytes.val := heq ▸ endsClosed_append (commas_endsClosed (by simp) hcl)
    obtain ⟨v, hrun, hv⟩ := next_closed m hc room
    exact ⟨v, hrun, by simp [hv, heq]⟩

private theorem inSeq_append {pre : Bytes} {brk : Std.U8} {items : List Bytes} {x bs : Bytes}
    (hbrk : brk.val = 123 ∨ brk.val = 91) (hcl : ∀ y ∈ items, EndsClosed y) (hx : EndsClosed x)
    (heq : bs = pre ++ [brk] ++ (if items = [] then [] else commas items ++ [comma]) ++ x) :
    InSeq pre brk (items ++ [x]) bs := by
  refine ⟨hbrk, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.mp hy with h1 | h2
    · exact hcl y h1
    · cases List.mem_singleton.mp h2; exact hx
  · rw [heq, commas_append_singleton]
    split <;> simp

private theorem open_inSeq (m : server.manifest.Manifest) {pre : Bytes} {brk : Std.U8} {items : List Bytes}
    (hs : InSeq pre brk items m.bytes.val) (b : Std.U8) (hb : b.val = 123 ∨ b.val = 91)
    (room : m.bytes.val.length + 2 < UScalarTy.Usize.size) :
    ∃ v, server.manifest.Manifest.open m b = .ok { m with bytes := v } ∧
      InSeq (pre ++ [brk] ++ (if items = [] then [] else commas items ++ [comma])) b [] v.val ∧
      v.val.length ≤ m.bytes.val.length + 2 := by
  obtain ⟨v1, hnext, hv1⟩ := next_inSeq m hs (by omega)
  have hlen1 : v1.val.length ≤ m.bytes.val.length + 1 := by
    rw [hv1, hs.2.2]; split
    · simp [commas]
    · simp; omega
  have hpush := alloc.vec.Vec.push_of_lt v1 b (by omega)
  refine ⟨⟨v1.val ++ [b], by simp; omega⟩, ?_, ⟨hb, by simp, by simp [hv1, commas]⟩, by simp; omega⟩
  simp only [server.manifest.Manifest.open, hnext, bind_ok, hpush]

private theorem text_inSeq (m : server.manifest.Manifest) {pre : Bytes} {brk : Std.U8} {items : List Bytes}
    (hs : InSeq pre brk items m.bytes.val) (t : Slice Std.U8)
    (room : m.bytes.val.length + 6 * t.val.length + 3 < UScalarTy.Usize.size) :
    ∃ v, server.manifest.Manifest.text m t = .ok { m with bytes := v } ∧
      InSeq pre brk (items ++ [quoted t.val]) v.val ∧
      v.val.length ≤ m.bytes.val.length + 6 * t.val.length + 3 := by
  obtain ⟨v1, hnext, hv1⟩ := next_inSeq m hs (by omega)
  have hlen1 : v1.val.length ≤ m.bytes.val.length + 1 := by
    rw [hv1, hs.2.2]; split
    · simp [commas]
    · simp; omega
  have hqlen := quoted_length_le t.val
  let v2 : Vec Std.U8 := ⟨v1.val ++ quoted t.val, by simp; omega⟩
  have hq : json.push_json_string v1 t = .ok v2 := (quoted_adds t v1 v2).mpr rfl
  refine ⟨v2, ?_, inSeq_append hs.1 hs.2.1 (quoted_endsClosed t.val) (by simp [v2, hv1]), by simp [v2]; omega⟩
  simp only [server.manifest.Manifest.text, hnext, bind_ok, hq]

private theorem name_inSeq (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val) (k : Slice Std.U8) (hk : Bare k.val)
    (room : m.bytes.val.length + k.val.length + 4 < UScalarTy.Usize.size) :
    ∃ v, server.manifest.Manifest.name m k = .ok { m with bytes := v } ∧
      v.val = pre ++ [⟨123, by decide⟩] ++
        (if es.map Entry.spell = [] then [] else commas (es.map Entry.spell) ++ [comma]) ++
        ((⟨34, by decide⟩ : Std.U8) :: (k.val ++ [⟨34, by decide⟩, ⟨58, by decide⟩])) ∧
      v.val.length ≤ m.bytes.val.length + k.val.length + 4 := by
  obtain ⟨v1, hnext, hv1⟩ := next_inSeq m hs (by omega)
  have hlen1 : v1.val.length ≤ m.bytes.val.length + 1 := by
    rw [hv1, hs.2.2]; split
    · simp [commas]
    · simp; omega
  have hqb := quoted_bare hk
  have hqlen : (quoted k.val).length = k.val.length + 2 := by rw [hqb]; simp
  let v2 : Vec Std.U8 := ⟨v1.val ++ quoted k.val, by simp; omega⟩
  have hq : json.push_json_string v1 k = .ok v2 := (quoted_adds k v1 v2).mpr rfl
  have hpush := alloc.vec.Vec.push_of_lt v2 ⟨58, by decide⟩ (by simp [v2]; omega)
  refine ⟨⟨v2.val ++ [⟨58, by decide⟩], by simp [v2]; omega⟩, ?_, ?_, by simp [v2]; omega⟩
  · simp only [server.manifest.Manifest.name, server.manifest.Manifest.text, hnext, bind_ok, hq, hpush]
  · simp [v2, hv1, hqb]

private theorem entry_finish {pre : Bytes} {es : List Entry} {k : Bytes} {val : Bytes} {P : Means} {bs : Bytes}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) bs)
    {out : Bytes} (hv : out = pre ++ [⟨123, by decide⟩] ++
      (if es.map Entry.spell = [] then [] else commas (es.map Entry.spell) ++ [comma]) ++
      ((⟨34, by decide⟩ : Std.U8) :: (k ++ [⟨34, by decide⟩, ⟨58, by decide⟩])) ++ val)
    (he : EndsClosed val) :
    InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk k val P]).map Entry.spell) out := by
  rw [List.map_append, List.map_singleton]
  have hcl : EndsClosed (Entry.spell ⟨k, val, P⟩) := by
    obtain ⟨init, last, eq, h1, h2⟩ := he
    exact ⟨(⟨34, by decide⟩ : Std.U8) :: (k ++ (⟨34, by decide⟩ : Std.U8) :: (⟨58, by decide⟩ : Std.U8) :: init), last,
      by simp [Entry.spell, eq], h1, h2⟩
  refine inSeq_append hs.1 hs.2.1 hcl ?_
  rw [hv]; simp [Entry.spell]

private theorem word_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (k : Slice Std.U8) (hk : Bare k.val) (val : Slice Std.U8) (hv : Utf8Valid val.val)
    (room : m.bytes.val.length + k.val.length + 6 * val.val.length + 6 < UScalarTy.Usize.size) :
    ∃ v, server.manifest.Manifest.word m k val = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk k.val (quoted val.val) (fun doc i => At doc i (.String ⟨val⟩))]).map Entry.spell) v.val ∧
      EntryOk 0 ⟨k.val, quoted val.val, fun doc i => At doc i (.String ⟨val⟩)⟩ ∧
      v.val.length ≤ m.bytes.val.length + k.val.length + 6 * val.val.length + 6 := by
  obtain ⟨v1, hname, hv1, hlen1⟩ := name_inSeq m hs k hk (by omega)
  have hql := quoted_length_le val.val
  let v2 : Vec Std.U8 := ⟨v1.val ++ quoted val.val, by simp; omega⟩
  have hq : json.push_json_string v1 val = .ok v2 := (quoted_adds val v1 v2).mpr rfl
  refine ⟨v2, ?_, entry_finish hs (by simp [v2, hv1]) (quoted_endsClosed val.val),
    ⟨hk, quoted_spelled (t := ⟨val⟩) hv, quoted_endsClosed val.val⟩, by simp [v2]; omega⟩
  simp only [server.manifest.Manifest.word, hname, bind_ok, hq]

private theorem member_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (k : Slice Std.U8) (hk : Bare k.val) (val : Str) (hv : Utf8Valid val.bytes.val)
    (room : m.bytes.val.length + k.val.length + 6 * val.bytes.val.length + 6 < UScalarTy.Usize.size) :
    ∃ v, server.manifest.Manifest.member m k val = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk k.val (quoted val.bytes.val) (fun doc i => At doc i (.String val))]).map Entry.spell) v.val ∧
      EntryOk 0 ⟨k.val, quoted val.bytes.val, fun doc i => At doc i (.String val)⟩ ∧
      v.val.length ≤ m.bytes.val.length + k.val.length + 6 * val.bytes.val.length + 6 := by
  obtain ⟨v, hrun, hseq, hok, hlen⟩ := word_step m hs k hk val.bytes hv room
  exact ⟨v, by simpa only [server.manifest.Manifest.member, server.manifest.Manifest.word, slice_as_bytes_ok, bind_ok] using hrun, hseq, hok, hlen⟩

private theorem optional_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (k : Slice Std.U8) (hk : Bare k.val) (val : Option Str)
    (hv : ∀ s, val = some s → Utf8Valid s.bytes.val)
    (room : m.bytes.val.length + k.val.length + 6 * StorageCost.optional StorageCost.text val + 6 < UScalarTy.Usize.size) :
    ∃ v added, server.manifest.Manifest.optional m k val = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ added).map Entry.spell) v.val ∧
      (∀ e ∈ added, EntryOk 0 e) ∧ added.length ≤ 1 ∧
      v.val.length ≤ m.bytes.val.length + k.val.length + 6 * StorageCost.optional StorageCost.text val + 6 := by
  cases val with
  | none => exact ⟨m.bytes, [], rfl, by simpa using hs, by simp, by simp, by omega⟩
  | some s =>
    obtain ⟨v, hrun, hseq, hok, hlen⟩ := member_step m hs k hk s (hv s rfl) room
    exact ⟨v, [_], hrun, hseq, by simpa using hok, by simp, hlen⟩

private theorem flag_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (k : Slice Std.U8) (hk : Bare k.val) (b : Bool)
    (room : m.bytes.val.length + k.val.length + 9 < UScalarTy.Usize.size) :
    ∃ v, server.manifest.Manifest.flag m k b = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk k.val (if b then (bytes% "true").val else (bytes% "false").val) AnyVal]).map Entry.spell) v.val ∧
      EntryOk 0 ⟨k.val, if b then (bytes% "true").val else (bytes% "false").val, AnyVal⟩ ∧
      v.val.length ≤ m.bytes.val.length + k.val.length + 9 := by
  obtain ⟨v1, hname, hv1, hlen1⟩ := name_inSeq m hs k hk (by omega)
  cases b
  · have hfl : (bytes% "false").val.length = 5 := rfl
    let v2 : Vec Std.U8 := ⟨v1.val ++ (bytes% "false").val, by simp [hfl]; omega⟩
    have hext : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 (bytes% "false") = .ok v2 := (extend_adds _ v1 v2).mpr rfl
    refine ⟨v2, ?_, entry_finish hs (by simp [v2, hv1]) (flag_endsClosed false),
      ⟨hk, (flag_spelled false).imp (fun _ _ _ => trivial), flag_endsClosed false⟩, by simp [v2, hfl]; omega⟩
    unfold server.manifest.Manifest.flag
    simp only [hname, bind_ok, Bool.false_eq_true, ↓reduceIte, lift]
    rw [show Array.to_slice (Array.make (⟨5, by decide⟩ : Std.Usize)
      [⟨102, by decide⟩, ⟨97, by decide⟩, ⟨108, by decide⟩, ⟨115, by decide⟩, ⟨101, by decide⟩]) = (bytes% "false") from Slice.val_inj rfl, hext]
    rfl
  · have htl : (bytes% "true").val.length = 4 := rfl
    let v2 : Vec Std.U8 := ⟨v1.val ++ (bytes% "true").val, by simp [htl]; omega⟩
    have hext : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 (bytes% "true") = .ok v2 := (extend_adds _ v1 v2).mpr rfl
    refine ⟨v2, ?_, entry_finish hs (by simp [v2, hv1]) (flag_endsClosed true),
      ⟨hk, (flag_spelled true).imp (fun _ _ _ => trivial), flag_endsClosed true⟩, by simp [v2, htl]; omega⟩
    unfold server.manifest.Manifest.flag
    simp only [hname, bind_ok, ↓reduceIte, lift]
    rw [show Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize)
      [⟨116, by decide⟩, ⟨114, by decide⟩, ⟨117, by decide⟩, ⟨101, by decide⟩]) = (bytes% "true") from Slice.val_inj rfl, hext]
    rfl

private theorem close_array {pre : Bytes} {items : List Bytes} {h : Nat} {v : Vec Std.U8}
    (hs : InSeq pre ⟨91, by decide⟩ items v.val) (hall : ∀ x ∈ items, JsonVal h x)
    (room : v.val.length + 1 < UScalarTy.Usize.size) :
    ∃ v' arr, alloc.vec.Vec.push v ⟨93, by decide⟩ = .ok v' ∧
      v'.val = pre ++ arr ∧ JsonVal (h + 1) arr ∧ v'.val.length = v.val.length + 1 := by
  have hpush := alloc.vec.Vec.push_of_lt v ⟨93, by decide⟩ room
  let arr : Bytes := (⟨91, by decide⟩ : Std.U8) :: (commas items ++ [⟨93, by decide⟩])
  have hsp : Spelled (h + 1) arr AnyVal := by
    have ha := array_spelled (spell := id) (P := fun _ => AnyVal) items (fun x hx => (hall x hx).1)
    rw [List.map_id] at ha
    exact ha.imp (fun _ _ _ => trivial)
  refine ⟨⟨v.val ++ [⟨93, by decide⟩], by simpa using room⟩, arr, hpush, ?_, ⟨hsp, array_endsClosed items⟩, by simp⟩
  simp [hs.2.2, arr]

private theorem close_object {pre : Bytes} {e0 : Entry} {es : List Entry} {h : Nat} {v : Vec Std.U8}
    (hs : InSeq pre ⟨123, by decide⟩ ((e0 :: es).map Entry.spell) v.val)
    (hall : ∀ e ∈ e0 :: es, EntryOk h e) (hfew : es.length < 4096)
    (room : v.val.length + 1 < UScalarTy.Usize.size) :
    ∃ v' obj, alloc.vec.Vec.push v ⟨125, by decide⟩ = .ok v' ∧
      v'.val = pre ++ obj ∧
      Spelled (h + 1) obj (fun doc i => ∃ pairs, At doc i (.Object pairs) ∧ List.Forall₂ (Held doc) pairs.val (e0 :: es)) ∧
      EndsClosed obj ∧ v'.val.length = v.val.length + 1 := by
  have hpush := alloc.vec.Vec.push_of_lt v ⟨125, by decide⟩ room
  let obj : Bytes := (⟨123, by decide⟩ : Std.U8) :: (commas ((e0 :: es).map Entry.spell) ++ [⟨125, by decide⟩])
  have hsp := object_spelled e0 es (fun e he => ⟨(hall e he).1, (hall e he).2.1⟩) hfew
  refine ⟨⟨v.val ++ [⟨125, by decide⟩], by simpa using room⟩, obj, hpush, ?_, hsp, object_endsClosed _, by simp⟩
  simp [hs.2.2, obj]

/-! ## `list` and `patterns` helpers -/

private theorem list_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (k : Slice Std.U8) (hk : Bare k.val) (texts : Slice Str)
    (hv : ∀ t ∈ texts.val, Utf8Valid t.bytes.val)
    (room : m.bytes.val.length + k.val.length + 6 * StorageCost.items StorageCost.text texts.val + 10 < UScalarTy.Usize.size) :
    ∃ v val, server.manifest.Manifest.list m k texts = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk k.val val AnyVal]).map Entry.spell) v.val ∧
      EntryOk 1 ⟨k.val, val, AnyVal⟩ ∧
      v.val.length ≤ m.bytes.val.length + k.val.length + 6 * StorageCost.items StorageCost.text texts.val + 10 := by
  obtain ⟨v1, hname, hv1, hlen1⟩ := name_inSeq m hs k hk (by omega)
  have hpush0 := alloc.vec.Vec.push_of_lt v1 ⟨91, by decide⟩ (by omega)
  let v2 : Vec Std.U8 := ⟨v1.val ++ [⟨91, by decide⟩], by simp; omega⟩
  have hloop : ∀ (xs : List Str) (cur : Vec Std.U8) (items : List Bytes),
      InSeq v1.val ⟨91, by decide⟩ items cur.val →
      (∀ x ∈ items, JsonVal 0 x) →
      (∀ t ∈ xs, Utf8Valid t.bytes.val) →
      cur.val.length + 6 * StorageCost.items StorageCost.text xs + 4 < UScalarTy.Usize.size →
      ∃ out more, server.manifest.Manifest.list_loop ⟨xs⟩ { m with bytes := cur } = .ok { m with bytes := out } ∧
        InSeq v1.val ⟨91, by decide⟩ (items ++ more) out.val ∧
        (∀ x ∈ more, JsonVal 0 x) ∧
        out.val.length ≤ cur.val.length + 6 * StorageCost.items StorageCost.text xs := by
    intro xs
    induction xs with
    | nil =>
      intro cur items hseq _ _ _
      refine ⟨cur, [], ?_, by simpa using hseq, by simp, by simp [StorageCost.items]⟩
      unfold server.manifest.Manifest.list_loop; change iterate _ 1 _ = _; rfl
    | cons t ts ih =>
      intro cur items hseq hall htv hrm
      have hcost : StorageCost.items StorageCost.text (t :: ts) =
          1 + StorageCost.text t + StorageCost.items StorageCost.text ts := by simp [StorageCost.items]; omega
      have htl : StorageCost.text t = t.bytes.val.length := rfl
      obtain ⟨v', ht, hseq', hlen'⟩ := text_inSeq { m with bytes := cur } hseq t.bytes (by dsimp only; omega)
      have hitem : JsonVal 0 (quoted t.bytes.val) :=
        ⟨(quoted_spelled (htv t (by simp))).imp (fun _ _ _ => trivial), quoted_endsClosed _⟩
      obtain ⟨out, more, hrun, hseq2, hmore, hlen2⟩ :=
        ih v' (items ++ [quoted t.bytes.val]) hseq'
          (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hall x h1; cases List.mem_singleton.mp h2; exact hitem)
          (fun u hu => htv u (by simp [hu])) (by dsimp only at hlen'; omega)
      refine ⟨out, quoted t.bytes.val :: more, ?_, by simpa [List.append_assoc] using hseq2,
        fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hitem; exact hmore x h2,
        by dsimp only at hlen'; omega⟩
      unfold server.manifest.Manifest.list_loop
      change iterate _ (ts.length + 1 + 1) _ = _; rw [iterate]
      simp only [server.manifest.Manifest.list_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
        slice_as_bytes_ok, ht]
      exact hrun
  obtain ⟨v3, items, hrun, hseq3, hall3, hlen3⟩ :=
    hloop texts.val v2 [] ⟨.inr rfl, by simp, by simp [v2, commas]⟩ (by simp) hv (by simp [v2]; omega)
  rw [List.nil_append] at hseq3
  obtain ⟨v4, arr, hclose, hv4, hjv, hlen4⟩ := close_array hseq3 hall3 (by simp [v2] at hlen3; omega)
  refine ⟨v4, arr, ?_, entry_finish hs (by rw [hv4, hv1]) hjv.2, ⟨hk, hjv.1, hjv.2⟩, by simp [v2] at hlen3; omega⟩
  simp only [server.manifest.Manifest.list, hname, bind_ok, hpush0, core.slice.iter.iter_eq_ok]
  change (server.manifest.Manifest.list_loop ⟨texts.val⟩ { m with bytes := v2 } >>= _) = _
  rw [hrun, bind_ok, hclose]; rfl

private theorem pattern_atom_utf8 {a : domain.Atom} (h : Utf8Valid (match a with | .Id s | .Literal s => s.bytes.val)) :
    Utf8Valid (Canonical.atom a) := by
  cases a with
  | Literal s => exact h
  | Id s =>
    exact utf8_append (a := [⟨123, by decide⟩]) (.of_ascii (by decide))
      (utf8_append h (.of_ascii (by decide)))

private theorem pattern_utf8 {p : domain.Pattern}
    (h : ∀ a ∈ p.atoms.val, Utf8Valid (match a with | .Id s | .Literal s => s.bytes.val)) :
    Utf8Valid (Canonical.pattern p) := by
  suffices hgo : ∀ xs : List Bytes, (∀ x ∈ xs, Utf8Valid x) → Utf8Valid ([Canonical.slash].intercalate xs) by
    exact hgo (p.atoms.val.map Canonical.atom) fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact pattern_atom_utf8 (h a ha)
  intro xs
  induction xs with
  | nil => intro _; exact .nil
  | cons x xs ih =>
    intro hx
    cases xs with
    | nil => simpa [List.intercalate] using hx x (by simp)
    | cons y ys =>
      rw [List.intercalate_cons_cons]
      exact utf8_append (utf8_append (hx x (by simp)) (.of_ascii (by decide))) (ih fun z hz => hx z (by simp [hz]))

private theorem pattern_length_le (p : domain.Pattern) :
    (Canonical.pattern p).length ≤ 4 * StorageCost.pat p := by
  suffices hgo : ∀ xs : List domain.Atom,
      ([Canonical.slash].intercalate (xs.map Canonical.atom)).length ≤ 4 * StorageCost.items StorageCost.atom xs from
    hgo p.atoms.val
  intro xs
  induction xs with
  | nil => simp [StorageCost.items, List.intercalate]
  | cons a xs ih =>
    have ha : (Canonical.atom a).length ≤ StorageCost.atom a + 2 := by
      cases a <;> simp [Canonical.atom, StorageCost.atom, StorageCost.text]
    have hcost : StorageCost.items StorageCost.atom (a :: xs) =
        1 + StorageCost.atom a + StorageCost.items StorageCost.atom xs := by simp [StorageCost.items]; omega
    cases xs with
    | nil =>
      simp only [List.map_singleton, List.intercalate, List.intersperse, List.flatten_cons, List.flatten_nil, List.append_nil]
      omega
    | cons b ys =>
      rw [List.map_cons, List.map_cons, List.intercalate_cons_cons, List.length_append, List.length_append, List.length_singleton]
      rw [List.map_cons] at ih
      omega

private theorem patterns_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (ps : Slice domain.Pattern)
    (hv : ∀ p ∈ ps.val, ∀ a ∈ p.atoms.val, Utf8Valid (match a with | .Id s | .Literal s => s.bytes.val))
    (room : m.bytes.val.length + 32 * StorageCost.domainCost ps + 20 < UScalarTy.Usize.size) :
    ∃ v val, server.manifest.Manifest.patterns m ps = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "patterns").val val AnyVal]).map Entry.spell) v.val ∧
      EntryOk 1 ⟨(bytes% "patterns").val, val, AnyVal⟩ ∧
      v.val.length ≤ m.bytes.val.length + 32 * StorageCost.domainCost ps + 20 := by
  have hklen : (bytes% "patterns").val.length = 8 := rfl
  obtain ⟨v1, hname, hv1, hlen1⟩ := name_inSeq m hs (bytes% "patterns") (by decide) (by omega)
  have hpush0 := alloc.vec.Vec.push_of_lt v1 ⟨91, by decide⟩ (by omega)
  let v2 : Vec Std.U8 := ⟨v1.val ++ [⟨91, by decide⟩], by simp; omega⟩
  have hloop : ∀ (xs : List domain.Pattern) (cur : Vec Std.U8) (items : List Bytes),
      InSeq v1.val ⟨91, by decide⟩ items cur.val →
      (∀ x ∈ items, JsonVal 0 x) →
      (∀ p ∈ xs, ∀ a ∈ p.atoms.val, Utf8Valid (match a with | .Id s | .Literal s => s.bytes.val)) →
      cur.val.length + 32 * StorageCost.items StorageCost.pat xs + 4 < UScalarTy.Usize.size →
      ∃ out more, server.manifest.Manifest.patterns_loop ⟨xs⟩ { m with bytes := cur } = .ok { m with bytes := out } ∧
        InSeq v1.val ⟨91, by decide⟩ (items ++ more) out.val ∧
        (∀ x ∈ more, JsonVal 0 x) ∧
        out.val.length ≤ cur.val.length + 32 * StorageCost.items StorageCost.pat xs := by
    intro xs
    induction xs with
    | nil =>
      intro cur items hseq _ _ _
      refine ⟨cur, [], ?_, by simpa using hseq, by simp, by simp [StorageCost.items]⟩
      unfold server.manifest.Manifest.patterns_loop; change iterate _ 1 _ = _; rfl
    | cons p ps ih =>
      intro cur items hseq hall htv hrm
      have hcost : StorageCost.items StorageCost.pat (p :: ps) =
          1 + StorageCost.pat p + StorageCost.items StorageCost.pat ps := by simp [StorageCost.items]; omega
      have hplen := pattern_length_le p
      obtain ⟨sp, hsp, hspeq⟩ := Canonical.spelled p (by omega)
      obtain ⟨v', ht, hseq', hlen'⟩ := text_inSeq { m with bytes := cur } hseq sp.bytes (by dsimp only; rw [hspeq]; omega)
      have hitem : JsonVal 0 (quoted sp.bytes.val) :=
        ⟨(quoted_spelled (t := sp) (hspeq ▸ pattern_utf8 (htv p (by simp)))).imp (fun _ _ _ => trivial), quoted_endsClosed _⟩
      obtain ⟨out, more, hrun, hseq2, hmore, hlen2⟩ :=
        ih v' (items ++ [quoted sp.bytes.val]) hseq'
          (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hall x h1; cases List.mem_singleton.mp h2; exact hitem)
          (fun q hq => htv q (by simp [hq])) (by dsimp only at hlen'; rw [hspeq] at hlen'; omega)
      refine ⟨out, quoted sp.bytes.val :: more, ?_, by simpa [List.append_assoc] using hseq2,
        fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hitem; exact hmore x h2,
        by dsimp only at hlen'; rw [hspeq] at hlen'; omega⟩
      unfold server.manifest.Manifest.patterns_loop
      change iterate _ (ps.length + 1 + 1) _ = _; rw [iterate]
      simp only [server.manifest.Manifest.patterns_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
        hsp, slice_as_bytes_ok, ht]
      exact hrun
  have hdc : StorageCost.domainCost ps = StorageCost.items StorageCost.pat ps.val := rfl
  obtain ⟨v3, items, hrun, hseq3, hall3, hlen3⟩ :=
    hloop ps.val v2 [] ⟨.inr rfl, by simp, by simp [v2, commas]⟩ (by simp) hv (by simp [v2]; omega)
  rw [List.nil_append] at hseq3
  obtain ⟨v4, arr, hclose, hv4, hjv, hlen4⟩ := close_array hseq3 hall3 (by simp [v2] at hlen3 ⊢; omega)
  refine ⟨v4, arr, ?_, entry_finish hs (by rw [hv4, hv1]) hjv.2, mkEntryOk (by decide) hjv.1 hjv.2,
    by simp [v2] at hlen3 ⊢; omega⟩
  unfold server.manifest.Manifest.patterns
  simp only [lift, bind_ok]
  rw [show Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize)
    [⟨112, by decide⟩, ⟨97, by decide⟩, ⟨116, by decide⟩, ⟨116, by decide⟩,
     ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨110, by decide⟩, ⟨115, by decide⟩]) = (bytes% "patterns") from Slice.val_inj rfl]
  simp only [hname, bind_ok, hpush0, core.slice.iter.iter_eq_ok]
  change (server.manifest.Manifest.patterns_loop ⟨ps.val⟩ { m with bytes := v2 } >>= _) = _
  rw [hrun, bind_ok, hclose]; rfl

/-! ## `Pool`, `StateOk`, `CatalogUtf8`, and `Manifestable` -/

/-- Every type name that `Manifest::reach` can ever record for `cat`. -/
def Pool (cat : descriptor.Catalog) : List Bytes :=
  cat.methods.val.map (·.input.bytes.val) ++
    (cat.schema.messages.val.flatMap fun msg =>
      msg.fields.val.filterMap fun col => col.type_name.map (·.bytes.val))

private theorem pool_length_le (cat : descriptor.Catalog) :
    (Pool cat).length ≤ StorageCost.live cat := by
  have h1 : (cat.methods.val.map (·.input.bytes.val)).length ≤ StorageCost.items StorageCost.method cat.methods.val := by
    simp [StorageCost.items]
  have h2 : (cat.schema.messages.val.flatMap fun msg =>
      msg.fields.val.filterMap fun col => col.type_name.map (·.bytes.val)).length ≤
      StorageCost.items StorageCost.message cat.schema.messages.val := by
    suffices ∀ ms : List descriptor.schema.Message,
        (ms.flatMap fun msg => msg.fields.val.filterMap fun col => col.type_name.map (·.bytes.val)).length ≤
        StorageCost.items StorageCost.message ms from this cat.schema.messages.val
    intro ms
    induction ms with
    | nil => simp [StorageCost.items]
    | cons msg ms ih =>
      have hf : (msg.fields.val.filterMap fun col => col.type_name.map (·.bytes.val)).length ≤ msg.fields.val.length :=
        List.length_filterMap_le _ _
      simp only [List.flatMap_cons, List.length_append, StorageCost.items, List.length_cons, List.map_cons,
        List.sum_cons, StorageCost.message] at ih ⊢
      omega
  simp only [Pool, List.length_append, StorageCost.live, StorageCost.types]
  omega

private theorem nodup_subset_length {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.mp hnd
    have hx : x ∈ ys := hsub x (by simp)
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
      (List.mem_erase_of_ne (fun heq => hnotin (by subst heq; exact hz))).mpr (hsub z (by simp [hz]))
    have ih := nodup_subset_length hnd' hsub'
    have herase : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hx]
      have hpos : 0 < ys.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
      omega
    simp only [List.length_cons]
    omega

/-- Invariant on `Manifest`'s deduplication table `reached` and queue `types`. -/
structure StateOk (cat : descriptor.Catalog) (m : server.manifest.Manifest) : Prop where
  numbers : NameTables.Numbers m.reached (m.types.val.map (·.bytes.val))
  subset : ∀ s ∈ m.types.val, s.bytes.val ∈ Pool cat

private theorem StateOk.types_le {cat : descriptor.Catalog} {m : server.manifest.Manifest}
    (h : StateOk cat m) : m.types.val.length ≤ (Pool cat).length := by
  have hnd : (m.types.val.map (·.bytes.val)).Nodup := h.numbers.distinct
  have hsub : ∀ x ∈ m.types.val.map (·.bytes.val), x ∈ Pool cat := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact h.subset s hs
  simpa using nodup_subset_length hnd hsub

private theorem reach_step {cat : descriptor.Catalog} (m : server.manifest.Manifest)
    (h : StateOk cat m) (s : Str) (hmem : s.bytes.val ∈ Pool cat)
    (hlive : StorageCost.live cat ≤ Storage.userEnd) (hshort : Table.Short s.bytes.val) :
    ∃ m', server.manifest.Manifest.reach m s = .ok m' ∧ m'.bytes = m.bytes ∧ StateOk cat m' := by
  have hpool := pool_length_le cat
  have hlen := h.types_le
  have hroom : 2 * (m.types.val.map (·.bytes.val)).length + 1 < UScalarTy.Usize.size := by
    have hbig : 2 * Storage.userEnd + 2 < UScalarTy.Usize.size := by decide
    simp; omega
  unfold server.manifest.Manifest.reach
  simp only [slice_as_bytes_ok, bind_ok]
  by_cases hold : s.bytes.val ∈ m.types.val.map (·.bytes.val)
  · obtain ⟨i, hins⟩ := NameTables.insert_known h.numbers s.bytes hold
    exact ⟨{ m with reached := m.reached }, by simp [hins], rfl, h⟩
  · obtain ⟨i, t', hins, hnum'⟩ := NameTables.insert_new h.numbers s.bytes hold hroom hshort
    have hbig : Storage.userEnd + 2 < UScalarTy.Usize.size := by decide
    have hlt : m.types.val.length + 1 < UScalarTy.Usize.size := by omega
    have hpush := alloc.vec.Vec.push_of_lt m.types s hlt
    refine ⟨{ m with reached := t', types := ⟨m.types.val ++ [s], by simpa using hlt⟩ },
      ?_, rfl, ?_, ?_⟩
    · simp only [hins, bind_ok, ↓reduceIte, alloc.string.String.clone, hpush]
    · simpa [List.map_append] using hnum'
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact h.subset x h1
      · cases List.mem_singleton.mp h2; exact hmem

/-- Every string in `cat` that `Manifest` serializes is valid UTF-8. -/
structure CatalogUtf8 (cat : descriptor.Catalog) : Prop where
  selected : Utf8Valid cat.selected.bytes.val
  service : ∀ s, cat.service = some s → Utf8Valid s.bytes.val
  resources : ∀ r ∈ cat.resources.val,
    Utf8Valid r.resource_type.bytes.val ∧ Utf8Valid r.plural.bytes.val ∧
    ∀ p ∈ r.patterns.val, ∀ a ∈ p.atoms.val, Utf8Valid (match a with | .Id s | .Literal s => s.bytes.val)
  keys : ∀ k ∈ cat.keys.val,
    Utf8Valid k.permission.key.bytes.val ∧ Utf8Valid k.permission.resource_type.bytes.val ∧
    Utf8Valid k.permission.operation.bytes.val ∧
    ∀ p ∈ k.patterns.val, ∀ a ∈ p.atoms.val, Utf8Valid (match a with | .Id s | .Literal s => s.bytes.val)
  methods : ∀ m ∈ cat.methods.val,
    Utf8Valid m.rpc.bytes.val ∧ Utf8Valid m.input.bytes.val ∧
    (∀ h, m.disposition = .HandlerPolicy h → Utf8Valid h.bytes.val) ∧
    (∀ req ∈ m.requirements.val,
      Utf8Valid req.permission.key.bytes.val ∧
      (∀ s, req.binding.target = .Resource s ∨ req.binding.target = .Parent s ∨ req.binding.target = .ParentOf s → Utf8Valid s.bytes.val) ∧
      (∀ p ∈ req.binding.patterns.val, ∀ a ∈ p.atoms.val, Utf8Valid (match a with | .Id s | .Literal s => s.bytes.val)) ∧
      (∀ w ∈ req.binding.wildcard_variables.val, Utf8Valid w.bytes.val) ∧
      (∀ c, req.condition = some c → Utf8Valid c.bytes.val)) ∧
    (∀ p, m.item_filter = some p → Utf8Valid p.key.bytes.val) ∧
    (∀ a, m.address = some a →
      Utf8Valid a.resource_type.bytes.val ∧
      (∀ s, a.binding.target = .Resource s ∨ a.binding.target = .Parent s ∨ a.binding.target = .ParentOf s → Utf8Valid s.bytes.val) ∧
      (∀ p ∈ a.binding.patterns.val, ∀ a' ∈ p.atoms.val, Utf8Valid (match a' with | .Id s | .Literal s => s.bytes.val)) ∧
      (∀ w ∈ a.binding.wildcard_variables.val, Utf8Valid w.bytes.val)) ∧
    (∀ b, m.batch = some b →
      Utf8Valid b.items.bytes.val ∧
      (∀ pb, b.parent = some pb →
        (∀ s, pb.target = .Resource s ∨ pb.target = .Parent s ∨ pb.target = .ParentOf s → Utf8Valid s.bytes.val) ∧
        (∀ p ∈ pb.patterns.val, ∀ a' ∈ p.atoms.val, Utf8Valid (match a' with | .Id s | .Literal s => s.bytes.val)) ∧
        (∀ w ∈ pb.wildcard_variables.val, Utf8Valid w.bytes.val)) ∧
      (∀ h ∈ b.hoisted.val, Utf8Valid h.bytes.val) ∧
      (∀ id, b.item_id = some id → Utf8Valid id.bytes.val)) ∧
    (∀ w, m.writer = some w →
      Utf8Valid w.body.bytes.val ∧
      (∀ s, w.binding.target = .Resource s ∨ w.binding.target = .Parent s ∨ w.binding.target = .ParentOf s → Utf8Valid s.bytes.val) ∧
      (∀ p ∈ w.binding.patterns.val, ∀ a' ∈ p.atoms.val, Utf8Valid (match a' with | .Id s | .Literal s => s.bytes.val)) ∧
      (∀ v ∈ w.binding.wildcard_variables.val, Utf8Valid v.bytes.val) ∧
      (∀ row ∈ w.shape.messages.val, ∀ f ∈ row.val,
        Utf8Valid f.name.bytes.val ∧ (∀ o, f.oneof = some o → Utf8Valid o.bytes.val) ∧
        (∀ g, f.guard = some g → Utf8Valid g.key.bytes.val)))
  messages : ∀ msg ∈ cat.schema.messages.val,
    Utf8Valid msg.name.bytes.val ∧
    ∀ col ∈ msg.fields.val,
      Utf8Valid col.name.bytes.val ∧ Utf8Valid col.json_name.bytes.val ∧
      (∀ t, col.type_name = some t → Utf8Valid t.bytes.val) ∧
      (∀ o, col.real_oneof = some o → Utf8Valid o.bytes.val)
  enums : ∀ en ∈ cat.schema.enums.val,
    Utf8Valid en.name.bytes.val ∧ ∀ v ∈ en.values.val, Utf8Valid v.1.bytes.val

/-- Everything `Catalog::manifest` needs from a catalog (all established by registration + memory). -/
structure Manifestable (cat : descriptor.Catalog) : Prop where
  spell : Canonical.Spellable cat
  selected_len : cat.selected.bytes.val.length ≤ Storage.userEnd
  utf8 : CatalogUtf8 cat

/-! ## Section object helpers -/

/-- Uniform wrapper for `member_step` when the key is a literal `Array.to_slice (Array.make ...)`. -/
private theorem member_lit (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (k : Slice Std.U8) (hk : Bare k.val) (klen : Nat) (hkl : k.val.length = klen)
    (val : Str) (hv : Utf8Valid val.bytes.val)
    (room : m.bytes.val.length + klen + 6 * val.bytes.val.length + 6 < UScalarTy.Usize.size) :
    ∃ v, server.manifest.Manifest.member m k val = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk k.val (quoted val.bytes.val) (fun doc i => At doc i (.String val))]).map Entry.spell) v.val ∧
      EntryOk 0 ⟨k.val, quoted val.bytes.val, fun doc i => At doc i (.String val)⟩ ∧
      v.val.length ≤ m.bytes.val.length + klen + 6 * val.bytes.val.length + 6 := by
  subst hkl
  exact member_step m hs k hk val hv room

private theorem word_lit (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (k : Slice Std.U8) (hk : Bare k.val) (klen : Nat) (hkl : k.val.length = klen)
    (val : Slice Std.U8) (hv : Utf8Valid val.val) (vlen : Nat) (hvl : val.val.length ≤ vlen)
    (room : m.bytes.val.length + klen + 6 * vlen + 6 < UScalarTy.Usize.size) :
    ∃ v, server.manifest.Manifest.word m k val = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk k.val (quoted val.val) (fun doc i => At doc i (.String ⟨val⟩))]).map Entry.spell) v.val ∧
      EntryOk 0 ⟨k.val, quoted val.val, fun doc i => At doc i (.String ⟨val⟩)⟩ ∧
      v.val.length ≤ m.bytes.val.length + klen + 6 * vlen + 6 := by
  obtain ⟨v, hrun, hseq, hok, hlen⟩ := word_step m hs k hk val hv (by omega)
  exact ⟨v, hrun, hseq, hok, by omega⟩

private theorem flag_lit (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (k : Slice Std.U8) (hk : Bare k.val) (klen : Nat) (hkl : k.val.length = klen) (b : Bool)
    (room : m.bytes.val.length + klen + 9 < UScalarTy.Usize.size) :
    ∃ v, server.manifest.Manifest.flag m k b = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk k.val (if b then (bytes% "true").val else (bytes% "false").val) AnyVal]).map Entry.spell) v.val ∧
      EntryOk 0 ⟨k.val, if b then (bytes% "true").val else (bytes% "false").val, AnyVal⟩ ∧
      v.val.length ≤ m.bytes.val.length + klen + 9 := by
  subst hkl
  exact flag_step m hs k hk b room

private theorem optional_lit (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (k : Slice Std.U8) (hk : Bare k.val) (klen : Nat) (hkl : k.val.length = klen)
    (val : Option Str) (hv : ∀ s, val = some s → Utf8Valid s.bytes.val)
    (room : m.bytes.val.length + klen + 6 * StorageCost.optional StorageCost.text val + 6 < UScalarTy.Usize.size) :
    ∃ v added, server.manifest.Manifest.optional m k val = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ added).map Entry.spell) v.val ∧
      (∀ e ∈ added, EntryOk 0 e) ∧ added.length ≤ 1 ∧
      v.val.length ≤ m.bytes.val.length + klen + 6 * StorageCost.optional StorageCost.text val + 6 := by
  subst hkl
  exact optional_step m hs k hk val hv room

private theorem permission_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (p : descriptor.Permission)
    (hv : Utf8Valid p.key.bytes.val ∧ Utf8Valid p.resource_type.bytes.val ∧ Utf8Valid p.operation.bytes.val)
    (room : m.bytes.val.length + 32 * StorageCost.perm p + 140 < UScalarTy.Usize.size) :
    ∃ v added, server.manifest.Manifest.permission m p = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ added).map Entry.spell) v.val ∧
      (∀ e ∈ added, EntryOk 0 e) ∧ added.length = 5 ∧
      v.val.length ≤ m.bytes.val.length + 32 * StorageCost.perm p + 140 := by
  have hp : StorageCost.perm p = p.key.bytes.val.length + p.resource_type.bytes.val.length + p.operation.bytes.val.length := rfl
  obtain ⟨v1, h1, hs1, ho1, hl1⟩ := member_lit m hs (bytes% "key") (by decide) 3 rfl p.key hv.1 (by omega)
  obtain ⟨v2, h2, hs2, ho2, hl2⟩ := member_lit { m with bytes := v1 } hs1 (bytes% "resourceType") (by decide) 12 rfl p.resource_type hv.2.1 (by dsimp only; omega)
  obtain ⟨v3, h3, hs3, ho3, hl3⟩ := member_lit { m with bytes := v2 } hs2 (bytes% "operation") (by decide) 9 rfl p.operation hv.2.2 (by dsimp only at hl2 ⊢; omega)
  have htail : ∀ (cls : Slice Std.U8), Utf8Valid cls.val → cls.val.length ≤ 7 →
      ∃ v5 e4 e5,
        (do
          let s4 ← server.manifest.Manifest.word { m with bytes := v3 } (bytes% "accessClass") cls
          server.manifest.Manifest.flag s4 (bytes% "explicitGrantOnly") p.explicit_only) = .ok { m with bytes := v5 } ∧
        InSeq pre ⟨123, by decide⟩ ((es ++
          [Entry.mk (bytes% "key").val (quoted p.key.bytes.val) (fun doc i => At doc i (.String p.key)),
           Entry.mk (bytes% "resourceType").val (quoted p.resource_type.bytes.val) (fun doc i => At doc i (.String p.resource_type)),
           Entry.mk (bytes% "operation").val (quoted p.operation.bytes.val) (fun doc i => At doc i (.String p.operation)),
           e4, e5]).map Entry.spell) v5.val ∧
        EntryOk 0 e4 ∧ EntryOk 0 e5 ∧
        v5.val.length ≤ m.bytes.val.length + 32 * StorageCost.perm p + 140 := by
    intro cls hcv hcl
    obtain ⟨v4, h4, hs4, ho4, hl4⟩ := word_lit { m with bytes := v3 } hs3 (bytes% "accessClass") (by decide) 11 rfl cls hcv 7 hcl (by dsimp only at hl2 hl3 ⊢; omega)
    obtain ⟨v5, h5, hs5, ho5, hl5⟩ := flag_lit { m with bytes := v4 } hs4 (bytes% "explicitGrantOnly") (by decide) 17 rfl p.explicit_only (by dsimp only at hl2 hl3 hl4 ⊢; omega)
    refine ⟨v5, _, _, by simp [h4, h5], by simpa [List.append_assoc] using hs5, ho4, ho5, by dsimp only at hl2 hl3 hl4 hl5; omega⟩
  unfold server.manifest.Manifest.permission
  simp only [lift, bind_ok]
  rw [show Array.to_slice (Array.make (⟨3, by decide⟩ : Std.Usize) [⟨107, by decide⟩, ⟨101, by decide⟩, ⟨121, by decide⟩]) = (bytes% "key") from Slice.val_inj rfl, h1, bind_ok]
  rw [show Array.to_slice (Array.make (⟨12, by decide⟩ : Std.Usize) [⟨114, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨111, by decide⟩,
    ⟨117, by decide⟩, ⟨114, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩, ⟨84, by decide⟩, ⟨121, by decide⟩, ⟨112, by decide⟩, ⟨101, by decide⟩]) = (bytes% "resourceType") from Slice.val_inj rfl, h2, bind_ok]
  rw [show Array.to_slice (Array.make (⟨9, by decide⟩ : Std.Usize) [⟨111, by decide⟩, ⟨112, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩,
    ⟨97, by decide⟩, ⟨116, by decide⟩, ⟨105, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩]) = (bytes% "operation") from Slice.val_inj rfl, h3, bind_ok]
  rw [show Array.to_slice (Array.make (⟨11, by decide⟩ : Std.Usize) [⟨97, by decide⟩, ⟨99, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩,
    ⟨115, by decide⟩, ⟨115, by decide⟩, ⟨67, by decide⟩, ⟨108, by decide⟩, ⟨97, by decide⟩, ⟨115, by decide⟩, ⟨115, by decide⟩]) = (bytes% "accessClass") from Slice.val_inj rfl]
  have hgo : ∀ (cls : Slice Std.U8), Utf8Valid cls.val → cls.val.length ≤ 7 →
      ∃ v added,
        (do
          let s4 ← server.manifest.Manifest.word { m with bytes := v3 } (bytes% "accessClass") cls
          server.manifest.Manifest.flag s4 (bytes% "explicitGrantOnly") p.explicit_only) = .ok { m with bytes := v } ∧
        InSeq pre ⟨123, by decide⟩ ((es ++ added).map Entry.spell) v.val ∧
        (∀ e ∈ added, EntryOk 0 e) ∧ added.length = 5 ∧
        v.val.length ≤ m.bytes.val.length + 32 * StorageCost.perm p + 140 := by
    intro cls hcv hcl
    obtain ⟨v5, e4, e5, hrun, hs5, ho4, ho5, hl5⟩ := htail cls hcv hcl
    refine ⟨v5, [_, _, _, e4, e5], hrun, hs5, ?_, rfl, hl5⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl | rfl | rfl) <;> assumption
  have hlit_eg : Array.to_slice (Array.make (⟨17, by decide⟩ : Std.Usize) [⟨101, by decide⟩, ⟨120, by decide⟩, ⟨112, by decide⟩, ⟨108, by decide⟩,
      ⟨105, by decide⟩, ⟨99, by decide⟩, ⟨105, by decide⟩, ⟨116, by decide⟩, ⟨71, by decide⟩, ⟨114, by decide⟩, ⟨97, by decide⟩,
      ⟨110, by decide⟩, ⟨116, by decide⟩, ⟨79, by decide⟩, ⟨110, by decide⟩, ⟨108, by decide⟩, ⟨121, by decide⟩]) = (bytes% "explicitGrantOnly") :=
    Slice.val_inj rfl
  cases p.class
  · rw [hlit_eg, show Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize) [⟨82, by decide⟩, ⟨69, by decide⟩, ⟨65, by decide⟩, ⟨68, by decide⟩]) = (bytes% "READ") from Slice.val_inj rfl]
    exact hgo (bytes% "READ") (.of_ascii (by decide)) (by decide)
  · rw [hlit_eg, show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨67, by decide⟩, ⟨82, by decide⟩, ⟨69, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩]) = (bytes% "CREATE") from Slice.val_inj rfl]
    exact hgo (bytes% "CREATE") (.of_ascii (by decide)) (by decide)
  · rw [hlit_eg, show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨85, by decide⟩, ⟨80, by decide⟩, ⟨68, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩]) = (bytes% "UPDATE") from Slice.val_inj rfl]
    exact hgo (bytes% "UPDATE") (.of_ascii (by decide)) (by decide)
  · rw [hlit_eg, show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨68, by decide⟩, ⟨69, by decide⟩, ⟨76, by decide⟩, ⟨69, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩]) = (bytes% "DELETE") from Slice.val_inj rfl]
    exact hgo (bytes% "DELETE") (.of_ascii (by decide)) (by decide)
  · rw [hlit_eg, show Array.to_slice (Array.make (⟨5, by decide⟩ : Std.Usize) [⟨65, by decide⟩, ⟨68, by decide⟩, ⟨77, by decide⟩, ⟨73, by decide⟩, ⟨78, by decide⟩]) = (bytes% "ADMIN") from Slice.val_inj rfl]
    exact hgo (bytes% "ADMIN") (.of_ascii (by decide)) (by decide)
  · rw [hlit_eg, show Array.to_slice (Array.make (⟨7, by decide⟩ : Std.Usize) [⟨69, by decide⟩, ⟨88, by decide⟩, ⟨69, by decide⟩, ⟨67, by decide⟩, ⟨85, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩]) = (bytes% "EXECUTE") from Slice.val_inj rfl]
    exact hgo (bytes% "EXECUTE") (.of_ascii (by decide)) (by decide)

private theorem binding_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (k : Slice Std.U8) (hk : Bare k.val) (klen : Nat) (hkl : k.val.length = klen) (b : descriptor.Binding)
    (ht : ∀ s, b.target = .Resource s ∨ b.target = .Parent s ∨ b.target = .ParentOf s → Utf8Valid s.bytes.val)
    (hp : ∀ p ∈ b.patterns.val, ∀ a ∈ p.atoms.val, Utf8Valid (match a with | .Id s | .Literal s => s.bytes.val))
    (hw : ∀ w ∈ b.wildcard_variables.val, Utf8Valid w.bytes.val)
    (room : m.bytes.val.length + klen + 32 * StorageCost.bindCost b + 120 < UScalarTy.Usize.size) :
    ∃ v val, server.manifest.Manifest.binding m k b = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk k.val val AnyVal]).map Entry.spell) v.val ∧
      EntryOk 2 ⟨k.val, val, AnyVal⟩ ∧
      v.val.length ≤ m.bytes.val.length + klen + 32 * StorageCost.bindCost b + 120 := by
  subst hkl
  have hbc : StorageCost.bindCost b = StorageCost.target b.target + StorageCost.domainCost b.patterns +
      StorageCost.items StorageCost.text b.wildcard_variables.val := rfl
  have hdp : StorageCost.domainCost b.patterns.deref = StorageCost.domainCost b.patterns := rfl
  have hdw : b.wildcard_variables.deref.val = b.wildcard_variables.val := rfl
  obtain ⟨v1, hname, hv1, hl1⟩ := name_inSeq m hs k hk (by omega)
  obtain ⟨v2, hp0, hv2⟩ : ∃ v2 : Vec Std.U8, alloc.vec.Vec.push v1 ⟨123, by decide⟩ = .ok v2 ∧ v2.val = v1.val ++ [⟨123, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v1 ⟨123, by decide⟩ (by omega), rfl⟩
  have hseq2 : InSeq v1.val ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) v2.val :=
    ⟨.inl rfl, by simp, by simp [hv2, commas]⟩
  have hktl : (bytes% "target").val.length = 6 := rfl
  obtain ⟨v3, htn, hv3, hl3⟩ := name_inSeq { m with bytes := v2 } hseq2 (bytes% "target") (by decide) (by rw [hv2]; simp; omega)
  dsimp only at hl3
  obtain ⟨v4, hp1, hv4⟩ : ∃ v4 : Vec Std.U8, alloc.vec.Vec.push v3 ⟨123, by decide⟩ = .ok v4 ∧ v4.val = v3.val ++ [⟨123, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v3 ⟨123, by decide⟩ (by rw [hv2] at hl3; simp at hl3; omega), rfl⟩
  have hseq4 : InSeq v3.val ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) v4.val :=
    ⟨.inl rfl, by simp, by simp [hv4, commas]⟩
  obtain ⟨v5, et, htarget, hseq5, ho5, hl5⟩ : ∃ (v5 : Vec Std.U8) (et : Entry),
      (match b.target with
      | .Root => server.manifest.Manifest.flag { m with bytes := v4 } (bytes% "serviceRoot") true
      | .Resource path => server.manifest.Manifest.member { m with bytes := v4 } (bytes% "resource") path
      | .Parent path => server.manifest.Manifest.member { m with bytes := v4 } (bytes% "parent") path
      | .ParentOf path => server.manifest.Manifest.member { m with bytes := v4 } (bytes% "parentOf") path) = Result.ok { m with bytes := v5 } ∧
      InSeq v3.val ⟨123, by decide⟩ ([et].map Entry.spell) v5.val ∧
      EntryOk 0 et ∧ v5.val.length ≤ v4.val.length + 6 * StorageCost.target b.target + 20 := by
    cases hb : b.target with
    | Root =>
      obtain ⟨v5, hrun, hseq, hok, hl⟩ := flag_lit { m with bytes := v4 } hseq4 (bytes% "serviceRoot") (by decide) 11 rfl true
        (by rw [hv4]; simp; rw [hv2] at hl3; simp at hl3; omega)
      exact ⟨v5, _, hrun, hseq, hok, by dsimp only at hl; simp [StorageCost.target]; omega⟩
    | Resource path =>
      have htb : StorageCost.target b.target = path.bytes.val.length := by rw [hb]; rfl
      obtain ⟨v5, hrun, hseq, hok, hl⟩ := member_lit { m with bytes := v4 } hseq4 (bytes% "resource") (by decide) 8 rfl path (ht path (.inl hb))
        (by rw [hv4]; simp; rw [hv2] at hl3; simp at hl3; omega)
      exact ⟨v5, _, hrun, hseq, hok, by dsimp only at hl; simp [StorageCost.target, StorageCost.text]; omega⟩
    | Parent path =>
      have htb : StorageCost.target b.target = path.bytes.val.length := by rw [hb]; rfl
      obtain ⟨v5, hrun, hseq, hok, hl⟩ := member_lit { m with bytes := v4 } hseq4 (bytes% "parent") (by decide) 6 rfl path (ht path (.inr (.inl hb)))
        (by rw [hv4]; simp; rw [hv2] at hl3; simp at hl3; omega)
      exact ⟨v5, _, hrun, hseq, hok, by dsimp only at hl; simp [StorageCost.target, StorageCost.text]; omega⟩
    | ParentOf path =>
      have htb : StorageCost.target b.target = path.bytes.val.length := by rw [hb]; rfl
      obtain ⟨v5, hrun, hseq, hok, hl⟩ := member_lit { m with bytes := v4 } hseq4 (bytes% "parentOf") (by decide) 8 rfl path (ht path (.inr (.inr hb)))
        (by rw [hv4]; simp; rw [hv2] at hl3; simp at hl3; omega)
      exact ⟨v5, _, hrun, hseq, hok, by dsimp only at hl; simp [StorageCost.target, StorageCost.text]; omega⟩
  obtain ⟨v6, tobj, hclt, hv6, hsp6, hec6, hl6⟩ := close_object hseq5 (by simpa using ho5) (by decide)
    (by rw [hv4] at hl5; simp at hl5; rw [hv2] at hl3; simp at hl3; omega)
  let etEntry : Entry := ⟨(bytes% "target").val, tobj, AnyVal⟩
  have hseq6 : InSeq v1.val ⟨123, by decide⟩ ([etEntry].map Entry.spell) v6.val :=
    entry_finish hseq2 (by rw [hv6, hv3]) hec6
  have hetOk : EntryOk 1 etEntry := mkEntryOk (by decide) (hsp6.imp (fun _ _ _ => trivial)) hec6
  obtain ⟨v7, pval, hpat, hseq7, hop7, hl7⟩ := patterns_step { m with bytes := v6 } hseq6 b.patterns.deref hp
    (by rw [hdp]; rw [hv4] at hl5; simp at hl5; rw [hv2] at hl3; simp at hl3; dsimp only; omega)
  rw [hdp] at hl7; dsimp only at hl7
  obtain ⟨v8, hfl, hseq8, hof8, hl8⟩ := flag_lit { m with bytes := v7 } hseq7 (bytes% "perItem") (by decide) 7 rfl b.per_item
    (by rw [hv4] at hl5; simp at hl5; rw [hv2] at hl3; simp at hl3; dsimp only; omega)
  dsimp only at hl8
  have hwvl : (bytes% "wildcardVariables").val.length = 17 := rfl
  obtain ⟨v9, wval, hwl, hseq9, how9, hl9⟩ := list_step { m with bytes := v8 } hseq8 (bytes% "wildcardVariables") (by decide) b.wildcard_variables.deref hw
    (by rw [hdw]; rw [hv4] at hl5; simp at hl5; rw [hv2] at hl3; simp at hl3; dsimp only; omega)
  rw [hdw] at hl9; dsimp only at hl9
  obtain ⟨v10, bobj, hclb, hv10, hsp10, hec10, hl10⟩ := close_object hseq9 (h := 1)
    (by intro e he
        simp only [List.append_eq, List.mem_append, List.mem_cons, List.not_mem_nil, false_or, or_false] at he
        rcases he with rfl | ((rfl | rfl) | rfl)
        · exact hetOk
        · exact hop7
        · exact hof8.deep (by omega)
        · exact how9)
    (by simp) (by rw [hv4] at hl5; simp at hl5; rw [hv2] at hl3; simp at hl3; omega)
  refine ⟨v10, bobj, ?_, entry_finish hs (by rw [hv10, hv1]) hec10, ⟨hk, hsp10.imp (fun _ _ _ => trivial), hec10⟩,
    by rw [hv4] at hl5; simp at hl5; rw [hv2] at hl3; simp at hl3; omega⟩
  unfold server.manifest.Manifest.binding
  simp only [hname, bind_ok, hp0, lift]
  rw [show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize)
    [⟨116, by decide⟩, ⟨97, by decide⟩, ⟨114, by decide⟩, ⟨103, by decide⟩, ⟨101, by decide⟩, ⟨116, by decide⟩]) = (bytes% "target") from Slice.val_inj rfl,
    htn, bind_ok, hp1, bind_ok]
  have hrest : ∀ (s : server.manifest.Manifest), s = { m with bytes := v5 } →
      (do
        let v2 ← alloc.vec.Vec.push s.bytes ⟨125, by decide⟩
        let s4 ← server.manifest.Manifest.patterns { s with bytes := v2 } b.patterns.deref
        let s3 ← lift (Array.to_slice (Array.make (α := Std.U8) (⟨7, by decide⟩ : Std.Usize)
          [⟨112, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨73, by decide⟩, ⟨116, by decide⟩, ⟨101, by decide⟩, ⟨109, by decide⟩]))
        let s5 ← server.manifest.Manifest.flag s4 s3 b.per_item
        let s6 ← lift (Array.to_slice (Array.make (α := Std.U8) (⟨17, by decide⟩ : Std.Usize)
          [⟨119, by decide⟩, ⟨105, by decide⟩, ⟨108, by decide⟩, ⟨100, by decide⟩, ⟨99, by decide⟩, ⟨97, by decide⟩, ⟨114, by decide⟩,
            ⟨100, by decide⟩, ⟨86, by decide⟩, ⟨97, by decide⟩, ⟨114, by decide⟩, ⟨105, by decide⟩, ⟨97, by decide⟩, ⟨98, by decide⟩,
            ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩]))
        let s7 ← server.manifest.Manifest.list s5 s6 b.wildcard_variables.deref
        let v3 ← alloc.vec.Vec.push s7.bytes ⟨125, by decide⟩
        Result.ok { s7 with bytes := v3 }) = Result.ok { m with bytes := v10 } := by
    rintro _ rfl
    simp only [hclt, bind_ok, hpat, lift]
    rw [show Array.to_slice (Array.make (α := Std.U8) (⟨7, by decide⟩ : Std.Usize) [⟨112, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨73, by decide⟩,
      ⟨116, by decide⟩, ⟨101, by decide⟩, ⟨109, by decide⟩]) = (bytes% "perItem") from Slice.val_inj rfl, hfl, bind_ok]
    rw [show Array.to_slice (Array.make (α := Std.U8) (⟨17, by decide⟩ : Std.Usize) [⟨119, by decide⟩, ⟨105, by decide⟩, ⟨108, by decide⟩, ⟨100, by decide⟩,
      ⟨99, by decide⟩, ⟨97, by decide⟩, ⟨114, by decide⟩, ⟨100, by decide⟩, ⟨86, by decide⟩, ⟨97, by decide⟩, ⟨114, by decide⟩,
      ⟨105, by decide⟩, ⟨97, by decide⟩, ⟨98, by decide⟩, ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩]) = (bytes% "wildcardVariables") from Slice.val_inj rfl, hwl, bind_ok, hclb]
    rfl
  cases hb : b.target <;> rw [hb] at htarget <;> dsimp only at htarget ⊢
  · rw [show Array.to_slice (Array.make (α := Std.U8) (⟨11, by decide⟩ : Std.Usize) [⟨115, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨118, by decide⟩,
      ⟨105, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩, ⟨82, by decide⟩, ⟨111, by decide⟩, ⟨111, by decide⟩, ⟨116, by decide⟩]) = (bytes% "serviceRoot") from Slice.val_inj rfl,
      htarget, bind_ok]
    exact hrest _ rfl
  · rw [show Array.to_slice (Array.make (α := Std.U8) (⟨8, by decide⟩ : Std.Usize) [⟨114, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨111, by decide⟩,
      ⟨117, by decide⟩, ⟨114, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩]) = (bytes% "resource") from Slice.val_inj rfl,
      htarget, bind_ok]
    exact hrest _ rfl
  · rw [show Array.to_slice (Array.make (α := Std.U8) (⟨6, by decide⟩ : Std.Usize) [⟨112, by decide⟩, ⟨97, by decide⟩, ⟨114, by decide⟩, ⟨101, by decide⟩,
      ⟨110, by decide⟩, ⟨116, by decide⟩]) = (bytes% "parent") from Slice.val_inj rfl,
      htarget, bind_ok]
    exact hrest _ rfl
  · rw [show Array.to_slice (Array.make (α := Std.U8) (⟨8, by decide⟩ : Std.Usize) [⟨112, by decide⟩, ⟨97, by decide⟩, ⟨114, by decide⟩, ⟨101, by decide⟩,
      ⟨110, by decide⟩, ⟨116, by decide⟩, ⟨79, by decide⟩, ⟨102, by decide⟩]) = (bytes% "parentOf") from Slice.val_inj rfl,
      htarget, bind_ok]
    exact hrest _ rfl

private theorem id_field_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (rt : Str) (resources : Slice descriptor.Resource)
    (room : m.bytes.val.length + 12 * StorageCost.items StorageCost.resource resources.val + 40 < UScalarTy.Usize.size) :
    ∃ v added, server.manifest.Manifest.id_field m rt resources = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ added).map Entry.spell) v.val ∧
      (∀ e ∈ added, EntryOk 0 e) ∧ added.length ≤ 1 ∧
      v.val.length ≤ m.bytes.val.length + 12 * StorageCost.items StorageCost.resource resources.val + 40 := by
  have hloop : ∀ (rs : List descriptor.Resource),
      m.bytes.val.length + 12 * StorageCost.items StorageCost.resource rs + 40 < UScalarTy.Usize.size →
      ∃ v added, server.manifest.Manifest.id_field_loop ⟨rs⟩ m rt = .ok { m with bytes := v } ∧
        InSeq pre ⟨123, by decide⟩ ((es ++ added).map Entry.spell) v.val ∧
        (∀ e ∈ added, EntryOk 0 e) ∧ added.length ≤ 1 ∧
        v.val.length ≤ m.bytes.val.length + 12 * StorageCost.items StorageCost.resource rs + 40 := by
    intro rs
    induction rs with
    | nil =>
      intro _
      refine ⟨m.bytes, [], ?_, by simpa using hs, by simp, by simp, by omega⟩
      unfold server.manifest.Manifest.id_field_loop; change iterate _ 1 _ = _; rfl
    | cons r rs ih =>
      intro hrm
      have hcost : StorageCost.items StorageCost.resource (r :: rs) =
          1 + StorageCost.resource r + StorageCost.items StorageCost.resource rs := by simp [StorageCost.items]; omega
      have hnoun : r.noun.bytes.val.length ≤ StorageCost.resource r := by unfold StorageCost.resource StorageCost.text; omega
      obtain ⟨eqb, heq⟩ : ∃ b, alloc.string.String.eq r.resource_type rt = .ok b := ⟨_, rfl⟩
      cases eqb
      · obtain ⟨v, added, hrun, hseq, hok, hlen, hbl⟩ := ih (by omega)
        refine ⟨v, added, ?_, hseq, hok, hlen, by omega⟩
        unfold server.manifest.Manifest.id_field_loop
        change iterate _ (rs.length + 1 + 1) _ = _; rw [iterate]
        simp only [server.manifest.Manifest.id_field_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
          heq, Bool.false_eq_true, ↓reduceIte]
        exact hrun
      · obtain ⟨idf, _, hidf, rfl, hname⟩ := IdField.id_field_name_gives r.noun (by omega)
        obtain ⟨out, ⟨pre_, hsp, hout⟩, hval⟩ := (hname idf).mpr rfl
        have hlen_pre := IdField.spelled_length hsp
        have hidf_utf8 : Utf8Valid idf.bytes.val := by
          rcases hval with ⟨hu, he⟩ | ⟨_, he⟩
          · exact he ▸ hu
          · rw [he]; exact .nil
        have hidf_len : idf.bytes.val.length ≤ 2 * r.noun.bytes.val.length + 3 := by
          rcases hval with ⟨_, he⟩ | ⟨_, he⟩
          · rw [he, hout]; simp; omega
          · rw [he]; simp
        obtain ⟨v, hm, hseq, hok, hbl⟩ := member_lit m hs (bytes% "idField") (by decide) 7 rfl idf hidf_utf8 (by omega)
        refine ⟨v, [_], ?_, hseq, by simpa using hok, by simp, by omega⟩
        unfold server.manifest.Manifest.id_field_loop
        change iterate _ (rs.length + 1 + 1) _ = _; rw [iterate]
        simp only [server.manifest.Manifest.id_field_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
          heq, ↓reduceIte, lift, hidf]
        rw [show Array.to_slice (Array.make (⟨7, by decide⟩ : Std.Usize) [⟨105, by decide⟩, ⟨100, by decide⟩, ⟨70, by decide⟩,
          ⟨105, by decide⟩, ⟨101, by decide⟩, ⟨108, by decide⟩, ⟨100, by decide⟩]) = (bytes% "idField") from Slice.val_inj rfl, hm]
        rfl
  unfold server.manifest.Manifest.id_field
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  exact hloop resources.val room

private theorem address_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (a : descriptor.Address) (resources : Slice descriptor.Resource)
    (hrt : Utf8Valid a.resource_type.bytes.val)
    (ht : ∀ s, a.binding.target = .Resource s ∨ a.binding.target = .Parent s ∨ a.binding.target = .ParentOf s → Utf8Valid s.bytes.val)
    (hp : ∀ p ∈ a.binding.patterns.val, ∀ a' ∈ p.atoms.val, Utf8Valid (match a' with | .Id s | .Literal s => s.bytes.val))
    (hw : ∀ w ∈ a.binding.wildcard_variables.val, Utf8Valid w.bytes.val)
    (room : m.bytes.val.length + 32 * StorageCost.addr a + 12 * StorageCost.items StorageCost.resource resources.val + 340 < UScalarTy.Usize.size) :
    ∃ v val, server.manifest.Manifest.address m a resources = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "address").val val AnyVal]).map Entry.spell) v.val ∧
      EntryOk 3 ⟨(bytes% "address").val, val, AnyVal⟩ ∧
      v.val.length ≤ m.bytes.val.length + 32 * StorageCost.addr a + 12 * StorageCost.items StorageCost.resource resources.val + 340 := by
  have hac : StorageCost.addr a = a.resource_type.bytes.val.length + StorageCost.bindCost a.binding := rfl
  have hkal : (bytes% "address").val.length = 7 := rfl
  obtain ⟨v1, hname, hv1, hl1⟩ := name_inSeq m hs (bytes% "address") (by decide) (by omega)
  obtain ⟨v2, hp0, hv2⟩ : ∃ v2 : Vec Std.U8, alloc.vec.Vec.push v1 ⟨123, by decide⟩ = .ok v2 ∧ v2.val = v1.val ++ [⟨123, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v1 ⟨123, by decide⟩ (by omega), rfl⟩
  have hseq2 : InSeq v1.val ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) v2.val :=
    ⟨.inl rfl, by simp, by simp [hv2, commas]⟩
  have hbody : ∀ (op : Slice Std.U8) (withId : Bool), Utf8Valid op.val → op.val.length ≤ 12 →
      ∃ v3 obj,
        (do
          let s2 ← server.manifest.Manifest.word { m with bytes := v2 } (bytes% "operation") op
          let s3 ← server.manifest.Manifest.member s2 (bytes% "resourceType") a.resource_type
          let s4 ← server.manifest.Manifest.binding s3 (bytes% "binding") a.binding
          let s5 ← if withId then server.manifest.Manifest.id_field s4 a.resource_type resources else Result.ok s4
          let vf ← alloc.vec.Vec.push s5.bytes ⟨125, by decide⟩
          Result.ok { s5 with bytes := vf }) = .ok { m with bytes := v3 } ∧
        v3.val = v1.val ++ obj ∧ JsonVal 3 obj ∧
        v3.val.length ≤ m.bytes.val.length + 32 * StorageCost.addr a + 12 * StorageCost.items StorageCost.resource resources.val + 340 := by
    intro op withId hopv hopl
    obtain ⟨v3, h3, hs3, ho3, hl3⟩ := word_lit { m with bytes := v2 } hseq2 (bytes% "operation") (by decide) 9 rfl op hopv 12 hopl (by rw [hv2]; simp; omega)
    dsimp only at hl3
    obtain ⟨v4, h4, hs4, ho4, hl4⟩ := member_lit { m with bytes := v3 } hs3 (bytes% "resourceType") (by decide) 12 rfl a.resource_type hrt (by rw [hv2] at hl3; simp at hl3; dsimp only; omega)
    dsimp only at hl4
    obtain ⟨v5, bv, h5, hs5, ho5, hl5⟩ := binding_step { m with bytes := v4 } hs4 (bytes% "binding") (by decide) 7 rfl a.binding ht hp hw (by rw [hv2] at hl3; simp at hl3; dsimp only; omega)
    dsimp only at hl5
    let eOp : Entry := ⟨(bytes% "operation").val, quoted op.val, fun doc i => At doc i (.String ⟨op⟩)⟩
    let eRt : Entry := ⟨(bytes% "resourceType").val, quoted a.resource_type.bytes.val, fun doc i => At doc i (.String a.resource_type)⟩
    let eBd : Entry := ⟨(bytes% "binding").val, bv, AnyVal⟩
    obtain ⟨v6, added, h6, hs6, ho6, halen, hl6⟩ : ∃ (v6 : Vec Std.U8) (added : List Entry),
        (if withId then server.manifest.Manifest.id_field { m with bytes := v5 } a.resource_type resources else Result.ok { m with bytes := v5 }) =
          Result.ok { m with bytes := v6 } ∧
        InSeq v1.val ⟨123, by decide⟩ ((eOp :: eRt :: eBd :: added).map Entry.spell) v6.val ∧
        (∀ e ∈ added, EntryOk 0 e) ∧ added.length ≤ 1 ∧
        v6.val.length ≤ v5.val.length + 12 * StorageCost.items StorageCost.resource resources.val + 40 := by
      cases withId
      · exact ⟨v5, [], rfl, by simpa [eOp, eRt, eBd, List.append_assoc] using hs5, by simp, by simp, by omega⟩
      · obtain ⟨v6, added, hrun, hseq, hok, halen, hl⟩ := id_field_step { m with bytes := v5 } hs5 a.resource_type resources
          (by rw [hv2] at hl3; simp at hl3; dsimp only; omega)
        exact ⟨v6, added, hrun, by simpa [eOp, eRt, eBd, List.append_assoc] using hseq, hok, halen, by dsimp only at hl; exact hl⟩
    obtain ⟨v7, obj, hcl, hv7, hsp, hec, hl7⟩ := close_object hs6 (h := 2)
      (by intro e he; simp only [List.mem_cons] at he
          rcases he with rfl | rfl | rfl | hrest
          · exact ho3.deep (by omega)
          · exact ho4.deep (by omega)
          · exact ho5
          · exact (ho6 e hrest).deep (by omega))
      (by simp only [List.length_cons]; omega) (by rw [hv2] at hl3; simp at hl3; omega)
    refine ⟨v7, obj, ?_, hv7, ⟨hsp.imp (fun _ _ _ => trivial), hec⟩,
      by rw [hv2] at hl3; simp at hl3; omega⟩
    simp only [h3, h4, h5, bind_ok]
    cases withId
    · simp only [Bool.false_eq_true, ↓reduceIte] at h6 ⊢
      have hv56 : v5 = v6 := by injection h6 with h; exact congrArg server.manifest.Manifest.bytes h
      subst hv56; rw [hcl]; rfl
    · simp only [↓reduceIte] at h6 ⊢
      rw [h6, bind_ok, hcl]; rfl
  have hgo : ∀ (op : Slice Std.U8) (withId : Bool), Utf8Valid op.val → op.val.length ≤ 12 →
      ∃ v val,
        (do
          let s2 ← server.manifest.Manifest.word { m with bytes := v2 } (bytes% "operation") op
          let s3 ← server.manifest.Manifest.member s2 (bytes% "resourceType") a.resource_type
          let s4 ← server.manifest.Manifest.binding s3 (bytes% "binding") a.binding
          let s5 ← if withId then server.manifest.Manifest.id_field s4 a.resource_type resources else Result.ok s4
          let vf ← alloc.vec.Vec.push s5.bytes ⟨125, by decide⟩
          Result.ok { s5 with bytes := vf }) = .ok { m with bytes := v } ∧
        InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "address").val val AnyVal]).map Entry.spell) v.val ∧
        EntryOk 3 ⟨(bytes% "address").val, val, AnyVal⟩ ∧
        v.val.length ≤ m.bytes.val.length + 32 * StorageCost.addr a + 12 * StorageCost.items StorageCost.resource resources.val + 340 := by
    intro op withId hopv hopl
    obtain ⟨v3, obj, hrun, hv3, hjv, hl3⟩ := hbody op withId hopv hopl
    exact ⟨v3, obj, hrun, entry_finish hs (by rw [hv3, hv1]) hjv.2, mkEntryOk (by decide) hjv.1 hjv.2, hl3⟩
  have hlit_rt : Array.to_slice (Array.make (⟨12, by decide⟩ : Std.Usize) [⟨114, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨111, by decide⟩,
      ⟨117, by decide⟩, ⟨114, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩, ⟨84, by decide⟩, ⟨121, by decide⟩, ⟨112, by decide⟩, ⟨101, by decide⟩]) = (bytes% "resourceType") :=
    Slice.val_inj rfl
  have hlit_bd : Array.to_slice (Array.make (⟨7, by decide⟩ : Std.Usize) [⟨98, by decide⟩, ⟨105, by decide⟩, ⟨110, by decide⟩, ⟨100, by decide⟩,
      ⟨105, by decide⟩, ⟨110, by decide⟩, ⟨103, by decide⟩]) = (bytes% "binding") := Slice.val_inj rfl
  unfold server.manifest.Manifest.address
  simp only [lift, bind_ok]
  rw [show Array.to_slice (Array.make (⟨7, by decide⟩ : Std.Usize) [⟨97, by decide⟩, ⟨100, by decide⟩, ⟨100, by decide⟩, ⟨114, by decide⟩,
    ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨115, by decide⟩]) = (bytes% "address") from Slice.val_inj rfl, hname, bind_ok, hp0, bind_ok]
  rw [show Array.to_slice (Array.make (⟨9, by decide⟩ : Std.Usize) [⟨111, by decide⟩, ⟨112, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩,
    ⟨97, by decide⟩, ⟨116, by decide⟩, ⟨105, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩]) = (bytes% "operation") from Slice.val_inj rfl]
  cases a.operation
  · rw [hlit_rt, hlit_bd, show Array.to_slice (Array.make (⟨3, by decide⟩ : Std.Usize) [⟨71, by decide⟩, ⟨69, by decide⟩, ⟨84, by decide⟩]) = (bytes% "GET") from Slice.val_inj rfl]
    exact hgo (bytes% "GET") false (.of_ascii (by decide)) (by decide)
  · rw [hlit_rt, hlit_bd, show Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize) [⟨76, by decide⟩, ⟨73, by decide⟩, ⟨83, by decide⟩, ⟨84, by decide⟩]) = (bytes% "LIST") from Slice.val_inj rfl]
    exact hgo (bytes% "LIST") false (.of_ascii (by decide)) (by decide)
  · rw [hlit_rt, hlit_bd, show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨67, by decide⟩, ⟨82, by decide⟩, ⟨69, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩]) = (bytes% "CREATE") from Slice.val_inj rfl]
    exact hgo (bytes% "CREATE") true (.of_ascii (by decide)) (by decide)
  · rw [hlit_rt, hlit_bd, show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨85, by decide⟩, ⟨80, by decide⟩, ⟨68, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩]) = (bytes% "UPDATE") from Slice.val_inj rfl]
    exact hgo (bytes% "UPDATE") false (.of_ascii (by decide)) (by decide)
  · rw [hlit_rt, hlit_bd, show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨68, by decide⟩, ⟨69, by decide⟩, ⟨76, by decide⟩, ⟨69, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩]) = (bytes% "DELETE") from Slice.val_inj rfl]
    exact hgo (bytes% "DELETE") false (.of_ascii (by decide)) (by decide)
  · rw [hlit_rt, hlit_bd, show Array.to_slice (Array.make (⟨9, by decide⟩ : Std.Usize) [⟨66, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨67, by decide⟩, ⟨72, by decide⟩, ⟨95, by decide⟩, ⟨71, by decide⟩, ⟨69, by decide⟩, ⟨84, by decide⟩]) = (bytes% "BATCH_GET") from Slice.val_inj rfl]
    exact hgo (bytes% "BATCH_GET") false (.of_ascii (by decide)) (by decide)
  · rw [hlit_rt, hlit_bd, show Array.to_slice (Array.make (⟨12, by decide⟩ : Std.Usize) [⟨66, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨67, by decide⟩, ⟨72, by decide⟩, ⟨95, by decide⟩, ⟨67, by decide⟩, ⟨82, by decide⟩, ⟨69, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩]) = (bytes% "BATCH_CREATE") from Slice.val_inj rfl]
    exact hgo (bytes% "BATCH_CREATE") false (.of_ascii (by decide)) (by decide)
  · rw [hlit_rt, hlit_bd, show Array.to_slice (Array.make (⟨12, by decide⟩ : Std.Usize) [⟨66, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨67, by decide⟩, ⟨72, by decide⟩, ⟨95, by decide⟩, ⟨85, by decide⟩, ⟨80, by decide⟩, ⟨68, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩]) = (bytes% "BATCH_UPDATE") from Slice.val_inj rfl]
    exact hgo (bytes% "BATCH_UPDATE") false (.of_ascii (by decide)) (by decide)
  · rw [hlit_rt, hlit_bd, show Array.to_slice (Array.make (⟨12, by decide⟩ : Std.Usize) [⟨66, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨67, by decide⟩, ⟨72, by decide⟩, ⟨95, by decide⟩, ⟨68, by decide⟩, ⟨69, by decide⟩, ⟨76, by decide⟩, ⟨69, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩]) = (bytes% "BATCH_DELETE") from Slice.val_inj rfl]
    exact hgo (bytes% "BATCH_DELETE") false (.of_ascii (by decide)) (by decide)

private theorem batch_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (b : descriptor.Batch)
    (hi : Utf8Valid b.items.bytes.val)
    (hpar : ∀ pb, b.parent = some pb →
      (∀ s, pb.target = .Resource s ∨ pb.target = .Parent s ∨ pb.target = .ParentOf s → Utf8Valid s.bytes.val) ∧
      (∀ p ∈ pb.patterns.val, ∀ a' ∈ p.atoms.val, Utf8Valid (match a' with | .Id s | .Literal s => s.bytes.val)) ∧
      (∀ w ∈ pb.wildcard_variables.val, Utf8Valid w.bytes.val))
    (hho : ∀ h ∈ b.hoisted.val, Utf8Valid h.bytes.val)
    (hid : ∀ id, b.item_id = some id → Utf8Valid id.bytes.val)
    (room : m.bytes.val.length + 32 * StorageCost.batchCost b + 320 < UScalarTy.Usize.size) :
    ∃ v val, server.manifest.Manifest.batch m b = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "batch").val val AnyVal]).map Entry.spell) v.val ∧
      EntryOk 3 ⟨(bytes% "batch").val, val, AnyVal⟩ ∧
      v.val.length ≤ m.bytes.val.length + 32 * StorageCost.batchCost b + 320 := by
  have hbc : StorageCost.batchCost b = StorageCost.text b.items + StorageCost.optional StorageCost.bindCost b.parent +
      StorageCost.items StorageCost.text b.hoisted.val + StorageCost.optional StorageCost.text b.item_id +
      StorageCost.text b.all_failed := rfl
  have hbit : StorageCost.text b.items = b.items.bytes.val.length := rfl
  have hkbl : (bytes% "batch").val.length = 5 := rfl
  obtain ⟨v1, hname, hv1, hl1⟩ := name_inSeq m hs (bytes% "batch") (by decide) (by omega)
  obtain ⟨v2, hp0, hv2⟩ : ∃ v2 : Vec Std.U8, alloc.vec.Vec.push v1 ⟨123, by decide⟩ = .ok v2 ∧ v2.val = v1.val ++ [⟨123, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v1 ⟨123, by decide⟩ (by omega), rfl⟩
  have hseq2 : InSeq v1.val ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) v2.val :=
    ⟨.inl rfl, by simp, by simp [hv2, commas]⟩
  obtain ⟨v3, h3, hs3, ho3, hl3⟩ := member_lit { m with bytes := v2 } hseq2 (bytes% "items") (by decide) 5 rfl b.items hi
    (by dsimp only; rw [hv2]; simp; omega)
  dsimp only at hl3
  have hdh : b.hoisted.deref.val = b.hoisted.val := rfl
  let eItems : Entry := ⟨(bytes% "items").val, quoted b.items.bytes.val, fun doc i => At doc i (.String b.items)⟩
  obtain ⟨v4, parEs, h4, hs4, ho4, hparlen, hl4⟩ : ∃ (v4 : Vec Std.U8) (parEs : List Entry),
      (match b.parent with
      | none => Result.ok { m with bytes := v3 }
      | some parent => server.manifest.Manifest.binding { m with bytes := v3 } (bytes% "parent") parent) =
        Result.ok { m with bytes := v4 } ∧
      InSeq v1.val ⟨123, by decide⟩ ((eItems :: parEs).map Entry.spell) v4.val ∧
      (∀ e ∈ parEs, EntryOk 2 e) ∧ parEs.length ≤ 1 ∧
      v4.val.length ≤ v3.val.length + 32 * StorageCost.optional StorageCost.bindCost b.parent + 130 := by
    cases hpb : b.parent with
    | none => exact ⟨v3, [], rfl, by simpa [eItems] using hs3, by simp, by simp, by omega⟩
    | some pb =>
      obtain ⟨ht, hp, hw⟩ := hpar pb hpb
      rw [hpb] at hbc
      have hpo : StorageCost.optional StorageCost.bindCost (some pb) = StorageCost.bindCost pb := rfl
      obtain ⟨v4, val, hrun, hseq, hok, hl⟩ := binding_step { m with bytes := v3 } hs3 (bytes% "parent") (by decide) 6 rfl pb ht hp hw
        (by dsimp only; rw [hv2] at hl3; simp at hl3; omega)
      exact ⟨v4, [_], hrun, by simpa [eItems] using hseq, by simpa using hok, by simp, by dsimp only at hl; omega⟩
  have hhol : (bytes% "hoistedFields").val.length = 13 := rfl
  obtain ⟨v5, hval, h5, hs5, ho5, hl5⟩ := list_step { m with bytes := v4 } hs4 (bytes% "hoistedFields") (by decide) b.hoisted.deref hho
    (by dsimp only; rw [hdh]; rw [hv2] at hl3; simp at hl3; omega)
  rw [hdh] at hl5; dsimp only at hl5
  have htail : ∀ (ps : Slice Std.U8), Utf8Valid ps.val → ps.val.length ≤ 16 →
      ∃ v8 obj,
        (do
          let s5 ← server.manifest.Manifest.word { m with bytes := v5 } (bytes% "partialSuccess") ps
          let s6' ← server.manifest.Manifest.optional s5 (bytes% "itemId") b.item_id
          let vf ← alloc.vec.Vec.push s6'.bytes ⟨125, by decide⟩
          Result.ok { s6' with bytes := vf }) = .ok { m with bytes := v8 } ∧
        InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "batch").val obj AnyVal]).map Entry.spell) v8.val ∧
        EntryOk 3 ⟨(bytes% "batch").val, obj, AnyVal⟩ ∧
        v8.val.length ≤ m.bytes.val.length + 32 * StorageCost.batchCost b + 320 := by
    intro ps hpsv hpsl
    obtain ⟨v6, h6, hs6, ho6, hl6⟩ := word_lit { m with bytes := v5 } hs5 (bytes% "partialSuccess") (by decide) 14 rfl ps hpsv 16 hpsl
      (by dsimp only; rw [hv2] at hl3; simp at hl3; omega)
    dsimp only at hl6
    obtain ⟨v7, idEs, h7, hs7, ho7, hidlen, hl7⟩ := optional_lit { m with bytes := v6 } hs6 (bytes% "itemId") (by decide) 6 rfl b.item_id hid
      (by dsimp only; rw [hv2] at hl3; simp at hl3; omega)
    dsimp only at hl7
    obtain ⟨v8, obj, hcl, hv8, hsp, hec, hl8⟩ := close_object hs7 (h := 2)
      (by intro e he
          simp only [List.append_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | (((h1 | rfl) | rfl) | h2)
          · exact ho3.deep (by omega)
          · exact ho4 e h1
          · exact ho5.deep (by omega)
          · exact ho6.deep (by omega)
          · exact (ho7 e h2).deep (by omega))
      (by simp -implicitDefEqProofs only [List.append_eq, List.length_cons, List.length_append, List.length_nil]; omega) (by rw [hv2] at hl3; simp at hl3; omega)
    refine ⟨v8, obj, by simp only [h6, h7, hcl, bind_ok], entry_finish hs (by rw [hv8, hv1]) hec,
      mkEntryOk (by decide) (hsp.imp (fun _ _ _ => trivial)) hec, by rw [hv2] at hl3; simp at hl3; omega⟩
  have hlit_id : Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨105, by decide⟩, ⟨116, by decide⟩, ⟨101, by decide⟩, ⟨109, by decide⟩, ⟨73, by decide⟩, ⟨100, by decide⟩]) = (bytes% "itemId") :=
    Slice.val_inj rfl
  have hpart : ∀ (s : server.manifest.Manifest), s = { m with bytes := v4 } →
      ∃ v val,
        (do
          let s2 ← lift (Array.to_slice (Array.make (α := Std.U8) (⟨13, by decide⟩ : Std.Usize) [⟨104, by decide⟩, ⟨111, by decide⟩, ⟨105, by decide⟩, ⟨115, by decide⟩,
            ⟨116, by decide⟩, ⟨101, by decide⟩, ⟨100, by decide⟩, ⟨70, by decide⟩, ⟨105, by decide⟩, ⟨101, by decide⟩, ⟨108, by decide⟩, ⟨100, by decide⟩, ⟨115, by decide⟩]))
          let self4 ← server.manifest.Manifest.list s s2 b.hoisted.deref
          let s4 ← lift (Array.to_slice (Array.make (α := Std.U8) (⟨14, by decide⟩ : Std.Usize) [⟨112, by decide⟩, ⟨97, by decide⟩, ⟨114, by decide⟩, ⟨116, by decide⟩,
            ⟨105, by decide⟩, ⟨97, by decide⟩, ⟨108, by decide⟩, ⟨83, by decide⟩, ⟨117, by decide⟩, ⟨99, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨115, by decide⟩]))
          let self5 ← match b.partial with
            | .Never => do
                let s5 ← lift (Array.to_slice (Array.make (α := Std.U8) (⟨5, by decide⟩ : Std.Usize) [⟨78, by decide⟩, ⟨69, by decide⟩, ⟨86, by decide⟩, ⟨69, by decide⟩, ⟨82, by decide⟩]))
                server.manifest.Manifest.word self4 s4 s5
            | .Always => do
                let s5 ← lift (Array.to_slice (Array.make (α := Std.U8) (⟨6, by decide⟩ : Std.Usize) [⟨65, by decide⟩, ⟨76, by decide⟩, ⟨87, by decide⟩, ⟨65, by decide⟩, ⟨89, by decide⟩, ⟨83, by decide⟩]))
                server.manifest.Manifest.word self4 s4 s5
            | .RequestSelected => do
                let s5 ← lift (Array.to_slice (Array.make (α := Std.U8) (⟨16, by decide⟩ : Std.Usize) [⟨82, by decide⟩, ⟨69, by decide⟩, ⟨81, by decide⟩, ⟨85, by decide⟩, ⟨69, by decide⟩, ⟨83, by decide⟩, ⟨84, by decide⟩, ⟨95, by decide⟩, ⟨83, by decide⟩, ⟨69, by decide⟩, ⟨76, by decide⟩, ⟨69, by decide⟩, ⟨67, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩, ⟨68, by decide⟩]))
                server.manifest.Manifest.word self4 s4 s5
          let s5 ← lift (Array.to_slice (Array.make (α := Std.U8) (⟨6, by decide⟩ : Std.Usize) [⟨105, by decide⟩, ⟨116, by decide⟩, ⟨101, by decide⟩, ⟨109, by decide⟩, ⟨73, by decide⟩, ⟨100, by decide⟩]))
          let self6 ← server.manifest.Manifest.optional self5 s5 b.item_id
          let v1 ← alloc.vec.Vec.push self6.bytes ⟨125, by decide⟩
          Result.ok { self6 with bytes := v1 }) = Result.ok { m with bytes := v } ∧
        InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "batch").val val AnyVal]).map Entry.spell) v.val ∧
        EntryOk 3 ⟨(bytes% "batch").val, val, AnyVal⟩ ∧
        v.val.length ≤ m.bytes.val.length + 32 * StorageCost.batchCost b + 320 := by
    rintro _ rfl
    simp only [lift, bind_ok]
    rw [show Array.to_slice (Array.make (α := Std.U8) (⟨13, by decide⟩ : Std.Usize) [⟨104, by decide⟩, ⟨111, by decide⟩, ⟨105, by decide⟩, ⟨115, by decide⟩,
      ⟨116, by decide⟩, ⟨101, by decide⟩, ⟨100, by decide⟩, ⟨70, by decide⟩, ⟨105, by decide⟩, ⟨101, by decide⟩, ⟨108, by decide⟩, ⟨100, by decide⟩, ⟨115, by decide⟩]) = (bytes% "hoistedFields") from Slice.val_inj rfl,
      h5, bind_ok]
    rw [show Array.to_slice (Array.make (α := Std.U8) (⟨14, by decide⟩ : Std.Usize) [⟨112, by decide⟩, ⟨97, by decide⟩, ⟨114, by decide⟩, ⟨116, by decide⟩,
      ⟨105, by decide⟩, ⟨97, by decide⟩, ⟨108, by decide⟩, ⟨83, by decide⟩, ⟨117, by decide⟩, ⟨99, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨115, by decide⟩]) = (bytes% "partialSuccess") from Slice.val_inj rfl,
      hlit_id]
    cases b.partial
    · rw [show Array.to_slice (Array.make (α := Std.U8) (⟨5, by decide⟩ : Std.Usize) [⟨78, by decide⟩, ⟨69, by decide⟩, ⟨86, by decide⟩, ⟨69, by decide⟩, ⟨82, by decide⟩]) = (bytes% "NEVER") from Slice.val_inj rfl]
      exact htail (bytes% "NEVER") (.of_ascii (by decide)) (by decide)
    · rw [show Array.to_slice (Array.make (α := Std.U8) (⟨6, by decide⟩ : Std.Usize) [⟨65, by decide⟩, ⟨76, by decide⟩, ⟨87, by decide⟩, ⟨65, by decide⟩, ⟨89, by decide⟩, ⟨83, by decide⟩]) = (bytes% "ALWAYS") from Slice.val_inj rfl]
      exact htail (bytes% "ALWAYS") (.of_ascii (by decide)) (by decide)
    · rw [show Array.to_slice (Array.make (α := Std.U8) (⟨16, by decide⟩ : Std.Usize) [⟨82, by decide⟩, ⟨69, by decide⟩, ⟨81, by decide⟩, ⟨85, by decide⟩, ⟨69, by decide⟩, ⟨83, by decide⟩, ⟨84, by decide⟩, ⟨95, by decide⟩, ⟨83, by decide⟩, ⟨69, by decide⟩, ⟨76, by decide⟩, ⟨69, by decide⟩, ⟨67, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩, ⟨68, by decide⟩]) = (bytes% "REQUEST_SELECTED") from Slice.val_inj rfl]
      exact htail (bytes% "REQUEST_SELECTED") (.of_ascii (by decide)) (by decide)
  unfold server.manifest.Manifest.batch
  simp only [lift, bind_ok]
  rw [show Array.to_slice (Array.make (⟨5, by decide⟩ : Std.Usize) [⟨98, by decide⟩, ⟨97, by decide⟩, ⟨116, by decide⟩, ⟨99, by decide⟩, ⟨104, by decide⟩]) = (bytes% "batch") from Slice.val_inj rfl,
    hname, bind_ok, hp0, bind_ok]
  rw [show Array.to_slice (Array.make (⟨5, by decide⟩ : Std.Usize) [⟨105, by decide⟩, ⟨116, by decide⟩, ⟨101, by decide⟩, ⟨109, by decide⟩, ⟨115, by decide⟩]) = (bytes% "items") from Slice.val_inj rfl,
    h3, bind_ok]
  cases hpb : b.parent <;> rw [hpb] at h4 <;> dsimp only at h4 ⊢
  · injection h4 with h; exact hpart _ h
  · rw [show Array.to_slice (Array.make (α := Std.U8) (⟨6, by decide⟩ : Std.Usize)
      [⟨112, by decide⟩, ⟨97, by decide⟩, ⟨114, by decide⟩, ⟨101, by decide⟩, ⟨110, by decide⟩, ⟨116, by decide⟩]) = (bytes% "parent") from Slice.val_inj rfl,
      h4, bind_ok]
    exact hpart _ rfl

private theorem write_field_step (m : server.manifest.Manifest) {pre : Bytes} {items : List Bytes}
    (hs : InSeq pre ⟨91, by decide⟩ items m.bytes.val)
    (f : descriptor.WriteField)
    (hv : Utf8Valid f.name.bytes.val ∧ (∀ o, f.oneof = some o → Utf8Valid o.bytes.val) ∧
      (∀ g, f.guard = some g → Utf8Valid g.key.bytes.val))
    (room : m.bytes.val.length + 32 * StorageCost.field f + 120 < UScalarTy.Usize.size) :
    ∃ v obj, server.manifest.Manifest.write_field m f = .ok { m with bytes := v } ∧
      InSeq pre ⟨91, by decide⟩ (items ++ [obj]) v.val ∧ JsonVal 1 obj ∧
      v.val.length ≤ m.bytes.val.length + 32 * StorageCost.field f + 120 := by
  have hfc : StorageCost.field f = StorageCost.text f.name + StorageCost.optional StorageCost.text f.oneof +
      StorageCost.optional StorageCost.perm f.guard := rfl
  have hfn : StorageCost.text f.name = f.name.bytes.val.length := rfl
  obtain ⟨v1, hopen, hseq1, hl1⟩ := open_inSeq m hs ⟨123, by decide⟩ (.inl rfl) (by omega)
  let pre1 := pre ++ [⟨91, by decide⟩] ++ if items = [] then [] else commas items ++ [comma]
  have hseq1' : InSeq pre1 ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) v1.val := hseq1
  obtain ⟨v2, h2, hs2, ho2, hl2⟩ := member_lit { m with bytes := v1 } hseq1' (bytes% "name") (by decide) 4 rfl f.name hv.1
    (by dsimp only; omega)
  dsimp only at hl2
  let eName : Entry := ⟨(bytes% "name").val, quoted f.name.bytes.val, fun doc i => At doc i (.String f.name)⟩
  obtain ⟨v3, chEs, h3, hs3, ho3, hclen, hl3⟩ : ∃ (v3 : Vec Std.U8) (chEs : List Entry),
      (match f.child with
      | none => { m with bytes := v2 } = { m with bytes := v3 }
      | some child => ∃ s4 v,
          server.manifest.Manifest.name { m with bytes := v2 } (bytes% "child") = Result.ok s4 ∧
          context.codec.push_i32_decimal s4.bytes (UScalar.hcast .I32 child) = Result.ok v ∧
          { s4 with bytes := v } = { m with bytes := v3 }) ∧
      InSeq pre1 ⟨123, by decide⟩ ((eName :: chEs).map Entry.spell) v3.val ∧
      (∀ e ∈ chEs, EntryOk 0 e) ∧ chEs.length ≤ 1 ∧ v3.val.length ≤ v2.val.length + 24 := by
    cases f.child with
    | none => exact ⟨v2, [], rfl, by simpa [eName] using hs2, by simp, by simp, by omega⟩
    | some child =>
      have hcl : (bytes% "child").val.length = 5 := rfl
      obtain ⟨vn, hn, hvn, hln⟩ := name_inSeq { m with bytes := v2 } hs2 (bytes% "child") (by decide)
        (by dsimp only; omega)
      dsimp only at hln
      let di : Std.I32 := UScalar.hcast .I32 child
      have hdl := ContextJson.decimal_length di
      let vd : Vec Std.U8 := ⟨vn.val ++ ContextJson.decimal di.val, by simp; omega⟩
      have hd : context.codec.push_i32_decimal vn di = .ok vd := (decimal_adds di vn vd).mpr rfl
      exact ⟨vd, [Entry.mk (bytes% "child").val (ContextJson.decimal di.val) AnyVal], ⟨{ m with bytes := vn }, vd, hn, hd, rfl⟩,
        by simpa [eName] using entry_finish hs2 (by simp [vd, hvn]) (decimal_endsClosed di),
        by simp; exact mkEntryOk (by decide) ((integer_spelled di).imp (fun _ _ _ => trivial)) (decimal_endsClosed di),
        by simp, by simp [vd]; omega⟩
  obtain ⟨v4, h4, hs4, ho4, hl4⟩ := flag_lit { m with bytes := v3 } hs3 (bytes% "collection") (by decide) 10 rfl f.collection
    (by dsimp only; omega)
  dsimp only at hl4
  obtain ⟨v5, h5, hs5, ho5, hl5⟩ := flag_lit { m with bytes := v4 } hs4 (bytes% "writable") (by decide) 8 rfl (Bool.not f.excluded)
    (by dsimp only; omega)
  dsimp only at hl5
  obtain ⟨v6, oneEs, h6, hs6, ho6, honelen, hl6⟩ := optional_lit { m with bytes := v5 } hs5 (bytes% "oneof") (by decide) 5 rfl f.oneof hv.2.1
    (by dsimp only; omega)
  dsimp only at hl6
  let eColl : Entry := ⟨(bytes% "collection").val, if f.collection then (bytes% "true").val else (bytes% "false").val, AnyVal⟩
  let eWri : Entry := ⟨(bytes% "writable").val, if Bool.not f.excluded then (bytes% "true").val else (bytes% "false").val, AnyVal⟩
  obtain ⟨v7, gEs, h7, hs7, ho7, hglen, hl7⟩ : ∃ (v7 : Vec Std.U8) (gEs : List Entry),
      (match f.guard with
      | none => Result.ok { m with bytes := v6 }
      | some g => server.manifest.Manifest.member { m with bytes := v6 } (bytes% "guard") g.key) = Result.ok { m with bytes := v7 } ∧
      InSeq pre1 ⟨123, by decide⟩ ((eName :: (chEs ++ [eColl, eWri] ++ oneEs ++ gEs)).map Entry.spell) v7.val ∧
      (∀ e ∈ gEs, EntryOk 0 e) ∧ gEs.length ≤ 1 ∧
      v7.val.length ≤ v6.val.length + 6 * StorageCost.optional StorageCost.perm f.guard + 12 := by
    cases hg : f.guard with
    | none => exact ⟨v6, [], rfl, by simpa [eName, eColl, eWri, List.append_assoc] using hs6, by simp, by simp, by omega⟩
    | some g =>
      rw [hg] at hfc
      have hgk : g.key.bytes.val.length ≤ StorageCost.perm g := by unfold StorageCost.perm StorageCost.text; omega
      have hgo : StorageCost.optional StorageCost.perm (some g) = StorageCost.perm g := rfl
      obtain ⟨v7, hrun, hseq, hok, hl⟩ := member_lit { m with bytes := v6 } hs6 (bytes% "guard") (by decide) 5 rfl g.key (hv.2.2 g hg)
        (by dsimp only; omega)
      exact ⟨v7, [_], hrun, by simpa [eName, eColl, eWri, List.append_assoc] using hseq, by simpa using hok, by simp,
        by dsimp only at hl; omega⟩
  have hv7_room : v7.val.length + 1 < UScalarTy.Usize.size := by
    have : v7.val.length ≤ m.bytes.val.length + 32 * StorageCost.field f + 110 := by
      clear hs7 hs6 hs5 hs4 hs3 hs2 hseq1 hseq1' ho7 ho6 ho5 ho4 ho3 ho2 h7 h6 h5 h4 h3 h2 hopen eName eColl eWri pre1 hs
      omega
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right this 1) (Nat.lt_of_le_of_lt (by omega) room)
  have hlen7_len : (eName :: (chEs ++ [eColl, eWri] ++ oneEs ++ gEs)).length ≤ 4096 := by
    rw [List.length_cons, List.length_append, List.length_append, List.length_append, List.length_cons, List.length_cons, List.length_nil]
    exact Nat.le_trans (by omega : chEs.length + 2 + oneEs.length + gEs.length + 1 ≤ 6) (by decide)
  obtain ⟨v8, obj, hcl, hv8, hsp, hec, hl8⟩ := close_object hs7 (h := 0)
    (by intro e he
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
        rcases he with rfl | (((h1 | rfl | rfl) | h2) | h3)
        · exact ho2
        · exact ho3 e h1
        · exact ho4
        · exact ho5
        · exact ho6 e h2
        · exact ho7 e h3)
    hlen7_len hv7_room
  refine ⟨v8, obj, ?_, inSeq_append hs.1 hs.2.1 hec hv8, ⟨hsp.imp (fun _ _ _ => trivial), hec⟩, by
    clear hlen7_len hs7 hs6 hs5 hs4 hs3 hs2 hseq1 hseq1' ho7 ho6 ho5 ho4 ho3 ho2 h7 h6 h5 h4 h3 h2 hopen eName eColl eWri pre1 hs hsp hec hv8 hcl
    omega⟩
  unfold server.manifest.Manifest.write_field
  rw [hopen, bind_ok]
  have hlit_n : lift (Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize) [⟨110, by decide⟩, ⟨97, by decide⟩, ⟨109, by decide⟩, ⟨101, by decide⟩])) = .ok (bytes% "name") :=
    congrArg Result.ok (Slice.val_inj rfl)
  rw [hlit_n, bind_ok, h2, bind_ok]
  extract_lets -underBinder +onlyGivenNames jp1
  suffices hjp1 : jp1 { m with bytes := v3 } = Result.ok { m with bytes := v8 } by
    cases hc : f.child <;> rw [hc] at h3 <;> dsimp only at h3 ⊢
    · rw [bind_ok]; exact h3 ▸ hjp1
    · obtain ⟨s4, v, hs4, hv, heq⟩ := h3
      have hlit_c : lift (Array.to_slice (Array.make (⟨5, by decide⟩ : Std.Usize) [⟨99, by decide⟩, ⟨104, by decide⟩, ⟨105, by decide⟩, ⟨108, by decide⟩, ⟨100, by decide⟩])) = .ok (bytes% "child") :=
        congrArg Result.ok (Slice.val_inj rfl)
      rw [hlit_c, bind_ok, hs4, bind_ok, lift, bind_ok, hv, bind_ok, bind_ok, heq]
      exact hjp1
  dsimp only [jp1]
  have hlit_col : lift (Array.to_slice (Array.make (⟨10, by decide⟩ : Std.Usize) [⟨99, by decide⟩, ⟨111, by decide⟩, ⟨108, by decide⟩, ⟨108, by decide⟩,
    ⟨101, by decide⟩, ⟨99, by decide⟩, ⟨116, by decide⟩, ⟨105, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩])) = .ok (bytes% "collection") :=
    congrArg Result.ok (Slice.val_inj rfl)
  rw [hlit_col, bind_ok, h4, bind_ok]
  have hlit_wri : lift (Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize) [⟨119, by decide⟩, ⟨114, by decide⟩, ⟨105, by decide⟩, ⟨116, by decide⟩,
    ⟨97, by decide⟩, ⟨98, by decide⟩, ⟨108, by decide⟩, ⟨101, by decide⟩])) = .ok (bytes% "writable") :=
    congrArg Result.ok (Slice.val_inj rfl)
  rw [hlit_wri, bind_ok, h5, bind_ok]
  have hlit_one : lift (Array.to_slice (Array.make (⟨5, by decide⟩ : Std.Usize) [⟨111, by decide⟩, ⟨110, by decide⟩, ⟨101, by decide⟩, ⟨111, by decide⟩, ⟨102, by decide⟩])) = .ok (bytes% "oneof") :=
    congrArg Result.ok (Slice.val_inj rfl)
  rw [hlit_one, bind_ok, h6, bind_ok]
  cases hg : f.guard <;> rw [hg] at h7 <;> dsimp only at h7 ⊢
  · injection h7 with h7'; rw [bind_ok, h7', hcl, bind_ok]
  · have hlit_g : lift (Array.to_slice (Array.make (⟨5, by decide⟩ : Std.Usize) [⟨103, by decide⟩, ⟨117, by decide⟩, ⟨97, by decide⟩, ⟨114, by decide⟩, ⟨100, by decide⟩])) = .ok (bytes% "guard") :=
      congrArg Result.ok (Slice.val_inj rfl)
    rw [hlit_g, bind_ok, h7, bind_ok, hcl, bind_ok]

private theorem writer_inner_loop
    (inner : Iter descriptor.WriteField → server.manifest.Manifest → Result server.manifest.Manifest)
    (hstep : ∀ (f : descriptor.WriteField) (fs : List descriptor.WriteField) (cur : server.manifest.Manifest),
      inner ⟨f :: fs⟩ cur = (server.manifest.Manifest.write_field cur f >>= fun s1 => inner ⟨fs⟩ s1))
    (hdone : ∀ cur, inner ⟨[]⟩ cur = .ok cur)
    {pre : Bytes} (fs : List descriptor.WriteField) (m : server.manifest.Manifest) (items : List Bytes)
    (hs : InSeq pre ⟨91, by decide⟩ items m.bytes.val)
    (hall : ∀ x ∈ items, JsonVal 1 x)
    (hv : ∀ f ∈ fs, Utf8Valid f.name.bytes.val ∧ (∀ o, f.oneof = some o → Utf8Valid o.bytes.val) ∧
      (∀ g, f.guard = some g → Utf8Valid g.key.bytes.val))
    (room : m.bytes.val.length + 128 * StorageCost.items StorageCost.field fs + 4 < UScalarTy.Usize.size) :
    ∃ v more, inner ⟨fs⟩ m = .ok { m with bytes := v } ∧
      InSeq pre ⟨91, by decide⟩ (items ++ more) v.val ∧ (∀ x ∈ more, JsonVal 1 x) ∧
      v.val.length ≤ m.bytes.val.length + 128 * StorageCost.items StorageCost.field fs := by
  induction fs generalizing m items with
  | nil => exact ⟨m.bytes, [], hdone m, by simpa using hs, by simp, by simp [StorageCost.items]⟩
  | cons f fs ih =>
    have hcost : StorageCost.items StorageCost.field (f :: fs) =
        1 + StorageCost.field f + StorageCost.items StorageCost.field fs := by simp [StorageCost.items]; omega
    obtain ⟨v1, obj, hwf, hs1, hjv, hl1⟩ := write_field_step m hs f (hv f (by simp)) (by omega)
    obtain ⟨v2, more, hrun, hs2, hmore, hl2⟩ := ih { m with bytes := v1 } (items ++ [obj]) hs1
      (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hall x h1; cases List.mem_singleton.mp h2; exact hjv)
      (fun g hg => hv g (by simp [hg])) (by dsimp only; omega)
    refine ⟨v2, obj :: more, by rw [hstep, hwf, bind_ok]; exact hrun, by simpa [List.append_assoc] using hs2,
      fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hjv; exact hmore x h2, by dsimp only at hl2; omega⟩

private theorem writer_outer_loop
    (outer : Iter (Vec descriptor.WriteField) → Vec Std.U8 → descriptor.schema.table.Table → Vec Str →
      Result (Vec Std.U8 × descriptor.schema.table.Table × Vec Str))
    (inner : Iter descriptor.WriteField → server.manifest.Manifest → Result server.manifest.Manifest)
    (houter_done : ∀ v t ts, outer ⟨[]⟩ v t ts = .ok (v, t, ts))
    (houter_cons : ∀ row rows v t ts, outer ⟨row :: rows⟩ v t ts = (do
      let s0 ← server.manifest.Manifest.open { bytes := v, reached := t, types := ts } ⟨91, by decide⟩
      let s1 ← inner ⟨row.val⟩ s0
      let v2 ← alloc.vec.Vec.push s1.bytes ⟨93, by decide⟩
      outer ⟨rows⟩ v2 s1.reached s1.types))
    (hinner_step : ∀ (f : descriptor.WriteField) (fs : List descriptor.WriteField) (cur : server.manifest.Manifest),
      inner ⟨f :: fs⟩ cur = (server.manifest.Manifest.write_field cur f >>= fun s1 => inner ⟨fs⟩ s1))
    (hinner_done : ∀ cur, inner ⟨[]⟩ cur = .ok cur)
    {pre : Bytes} (rows : List (Vec descriptor.WriteField)) (m : server.manifest.Manifest) (items : List Bytes)
    (hs : InSeq pre ⟨91, by decide⟩ items m.bytes.val)
    (hall : ∀ x ∈ items, JsonVal 2 x)
    (hv : ∀ row ∈ rows, ∀ f ∈ row.val, Utf8Valid f.name.bytes.val ∧ (∀ o, f.oneof = some o → Utf8Valid o.bytes.val) ∧
      (∀ g, f.guard = some g → Utf8Valid g.key.bytes.val))
    (room : m.bytes.val.length + 128 * StorageCost.items StorageCost.rowCost rows + 8 < UScalarTy.Usize.size) :
    ∃ v more, outer ⟨rows⟩ m.bytes m.reached m.types = .ok (v, m.reached, m.types) ∧
      InSeq pre ⟨91, by decide⟩ (items ++ more) v.val ∧ (∀ x ∈ more, JsonVal 2 x) ∧
      v.val.length ≤ m.bytes.val.length + 128 * StorageCost.items StorageCost.rowCost rows := by
  induction rows generalizing m items with
  | nil => exact ⟨m.bytes, [], houter_done _ _ _, by simpa using hs, by simp, by simp [StorageCost.items]⟩
  | cons row rows ih =>
    have hcost : StorageCost.items StorageCost.rowCost (row :: rows) =
        1 + StorageCost.rowCost row + StorageCost.items StorageCost.rowCost rows := by simp [StorageCost.items]; omega
    have hrc : StorageCost.rowCost row = StorageCost.items StorageCost.field row.val := rfl
    obtain ⟨v1, hopen, hseq1, hl1⟩ := open_inSeq m hs ⟨91, by decide⟩ (.inr rfl) (by omega)
    obtain ⟨v2, innerItems, hinner, hseq2, hmore2, hl2⟩ :=
      writer_inner_loop inner hinner_step hinner_done row.val { m with bytes := v1 } [] hseq1 (by simp)
        (hv row (by simp)) (by dsimp only; omega)
    dsimp only at hl2
    rw [List.nil_append] at hseq2
    obtain ⟨v3, arr, hcl, hv3, hjv, hl3⟩ := close_array hseq2 hmore2 (by omega)
    have hseq3 : InSeq pre ⟨91, by decide⟩ (items ++ [arr]) v3.val := inSeq_append hs.1 hs.2.1 hjv.2 hv3
    obtain ⟨v4, more, hrun, hs4, hmore4, hl4⟩ := ih { m with bytes := v3 } (items ++ [arr]) hseq3
      (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hall x h1; cases List.mem_singleton.mp h2; exact hjv)
      (fun r hr => hv r (by simp [hr])) (by dsimp only; omega)
    dsimp only at hl4
    refine ⟨v4, arr :: more, ?_, by simpa [List.append_assoc] using hs4,
      fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hjv; exact hmore4 x h2,
      by omega⟩
    rw [houter_cons, hopen, bind_ok, hinner, bind_ok, hcl, bind_ok]
    exact hrun

private theorem writer_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (w : descriptor.Writer)
    (hbody : Utf8Valid w.body.bytes.val)
    (ht : ∀ s, w.binding.target = .Resource s ∨ w.binding.target = .Parent s ∨ w.binding.target = .ParentOf s → Utf8Valid s.bytes.val)
    (hp : ∀ p ∈ w.binding.patterns.val, ∀ a' ∈ p.atoms.val, Utf8Valid (match a' with | .Id s | .Literal s => s.bytes.val))
    (hwv : ∀ v ∈ w.binding.wildcard_variables.val, Utf8Valid v.bytes.val)
    (hrows : ∀ row ∈ w.shape.messages.val, ∀ f ∈ row.val, Utf8Valid f.name.bytes.val ∧ (∀ o, f.oneof = some o → Utf8Valid o.bytes.val) ∧
      (∀ g, f.guard = some g → Utf8Valid g.key.bytes.val))
    (room : m.bytes.val.length + 128 * StorageCost.writerCost w + 260 < UScalarTy.Usize.size) :
    ∃ v val, server.manifest.Manifest.writer m w = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "writer").val val AnyVal]).map Entry.spell) v.val ∧
      EntryOk 4 ⟨(bytes% "writer").val, val, AnyVal⟩ ∧
      v.val.length ≤ m.bytes.val.length + 128 * StorageCost.writerCost w + 260 := by
  have hwc : StorageCost.writerCost w = StorageCost.text w.body + StorageCost.bindCost w.binding +
      StorageCost.items StorageCost.rowCost w.shape.messages.val := rfl
  have hkwl : (bytes% "writer").val.length = 6 := rfl
  obtain ⟨v1, hname, hv1, hl1⟩ := name_inSeq m hs (bytes% "writer") (by decide) (by omega)
  obtain ⟨v2, hp0, hv2⟩ : ∃ v2 : Vec Std.U8, alloc.vec.Vec.push v1 ⟨123, by decide⟩ = .ok v2 ∧ v2.val = v1.val ++ [⟨123, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v1 ⟨123, by decide⟩ (by omega), rfl⟩
  have hseq2 : InSeq v1.val ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) v2.val :=
    ⟨.inl rfl, by simp, by simp [hv2, commas]⟩
  have hbranch : ∀ (op : Slice Std.U8)
      (outer : Iter (Vec descriptor.WriteField) → Vec Std.U8 → descriptor.schema.table.Table → Vec Str →
        Result (Vec Std.U8 × descriptor.schema.table.Table × Vec Str))
      (inner : Iter descriptor.WriteField → server.manifest.Manifest → Result server.manifest.Manifest),
      Utf8Valid op.val → op.val.length ≤ 7 →
      (∀ v t ts, outer ⟨[]⟩ v t ts = .ok (v, t, ts)) →
      (∀ row rows v t ts, outer ⟨row :: rows⟩ v t ts = (do
        let s0 ← server.manifest.Manifest.open { bytes := v, reached := t, types := ts } ⟨91, by decide⟩
        let s1 ← inner ⟨row.val⟩ s0
        let v2 ← alloc.vec.Vec.push s1.bytes ⟨93, by decide⟩
        outer ⟨rows⟩ v2 s1.reached s1.types)) →
      (∀ f fs cur, inner ⟨f :: fs⟩ cur = (server.manifest.Manifest.write_field cur f >>= fun s1 => inner ⟨fs⟩ s1)) →
      (∀ cur, inner ⟨[]⟩ cur = .ok cur) →
      ∃ vf obj,
        (do
          let s2 ← server.manifest.Manifest.word { m with bytes := v2 } (bytes% "operation") op
          let s3 ← server.manifest.Manifest.member s2 (bytes% "body") w.body
          let s4 ← server.manifest.Manifest.flag s3 (bytes% "allowMissing") w.upsert_declared
          let s5 ← server.manifest.Manifest.binding s4 (bytes% "binding") w.binding
          let s6 ← server.manifest.Manifest.name s5 (bytes% "messages")
          let va ← alloc.vec.Vec.push s6.bytes ⟨91, by decide⟩
          let (vb, t, ts) ← outer ⟨w.shape.messages.val⟩ va s6.reached s6.types
          let vc ← alloc.vec.Vec.push vb ⟨93, by decide⟩
          let vd ← alloc.vec.Vec.push vc ⟨125, by decide⟩
          Result.ok ({ bytes := vd, reached := t, types := ts } : server.manifest.Manifest)) = .ok { m with bytes := vf } ∧
        vf.val = v1.val ++ obj ∧ JsonVal 4 obj ∧
        vf.val.length ≤ m.bytes.val.length + 128 * StorageCost.writerCost w + 260 := by
    intro op outer inner hopv hopl hod hoc his hid
    obtain ⟨v3, h3, hs3, ho3, hl3⟩ := word_lit { m with bytes := v2 } hseq2 (bytes% "operation") (by decide) 9 rfl op hopv 7 hopl (by rw [hv2]; simp; omega)
    dsimp only at hl3
    obtain ⟨v4, h4, hs4, ho4, hl4⟩ := member_lit { m with bytes := v3 } hs3 (bytes% "body") (by decide) 4 rfl w.body hbody (by dsimp only; rw [hv2] at hl3; simp at hl3; unfold StorageCost.text at hwc; omega)
    dsimp only at hl4
    obtain ⟨v5, h5, hs5, ho5, hl5⟩ := flag_lit { m with bytes := v4 } hs4 (bytes% "allowMissing") (by decide) 12 rfl w.upsert_declared (by dsimp only; rw [hv2] at hl3; simp at hl3; unfold StorageCost.text at hwc; omega)
    dsimp only at hl5
    obtain ⟨v6, bv, h6, hs6, ho6, hl6⟩ := binding_step { m with bytes := v5 } hs5 (bytes% "binding") (by decide) 7 rfl w.binding ht hp hwv (by dsimp only; rw [hv2] at hl3; simp at hl3; unfold StorageCost.text at hwc; omega)
    dsimp only at hl6
    have hmsgl : (bytes% "messages").val.length = 8 := rfl
    obtain ⟨v7, h7, hv7, hl7⟩ := name_inSeq { m with bytes := v6 } hs6 (bytes% "messages") (by decide) (by dsimp only; rw [hv2] at hl3; simp at hl3; unfold StorageCost.text at hwc; omega)
    dsimp only at hl7
    obtain ⟨va, hpa, hva⟩ : ∃ va : Vec Std.U8, alloc.vec.Vec.push v7 ⟨91, by decide⟩ = .ok va ∧ va.val = v7.val ++ [⟨91, by decide⟩] :=
      ⟨_, alloc.vec.Vec.push_of_lt v7 ⟨91, by decide⟩ (by rw [hv2] at hl3; simp at hl3; unfold StorageCost.text at hwc; omega), rfl⟩
    have hseqa : InSeq v7.val ⟨91, by decide⟩ [] va.val := ⟨.inr rfl, by simp, by simp [hva, commas]⟩
    obtain ⟨vb, mItems, hrun, hseqb, hmb, hlb⟩ :=
      writer_outer_loop outer inner hod hoc his hid w.shape.messages.val { m with bytes := va } [] hseqa (by simp) hrows
        (by rw [hva]; simp; rw [hv2] at hl3; simp at hl3; unfold StorageCost.text at hwc; omega)
    dsimp only at hlb
    rw [List.nil_append] at hseqb
    obtain ⟨vc, arr, hcla, hvc, hjva, hlc⟩ := close_array hseqb hmb
      (by rw [hva] at hlb; simp at hlb; rw [hv2] at hl3; simp at hl3; unfold StorageCost.text at hwc; omega)
    have hseqc := entry_finish (P := AnyVal) hs6 (hvc.trans (by rw [hv7])) hjva.2
    obtain ⟨vd, obj, hclo, hvd, hsp, hec, hld⟩ := close_object hseqc (h := 3)
      (by intro e he
          simp only [List.append_eq, List.mem_append, List.mem_cons, List.not_mem_nil, false_or, or_false] at he
          rcases he with rfl | (((rfl | rfl) | rfl) | rfl)
          · exact ho3.deep (by omega)
          · exact ho4.deep (by omega)
          · exact ho5.deep (by omega)
          · exact ho6.deep (by omega)
          · exact mkEntryOk (by decide) hjva.1 hjva.2)
      (by simp) (by rw [hva] at hlb; simp at hlb; rw [hv2] at hl3; simp at hl3; unfold StorageCost.text at hwc; omega)
    refine ⟨vd, obj, ?_, hvd, ⟨hsp.imp (fun _ _ _ => trivial), hec⟩,
      by rw [hva] at hlb; simp at hlb; rw [hv2] at hl3; simp at hl3; unfold StorageCost.text at hwc; omega⟩
    simp only [h3, h4, h5, h6, h7, hpa, hrun, hcla, hclo, bind_ok]
  have hgo : ∀ (op : Slice Std.U8)
      (outer : Iter (Vec descriptor.WriteField) → Vec Std.U8 → descriptor.schema.table.Table → Vec Str →
        Result (Vec Std.U8 × descriptor.schema.table.Table × Vec Str))
      (inner : Iter descriptor.WriteField → server.manifest.Manifest → Result server.manifest.Manifest),
      Utf8Valid op.val → op.val.length ≤ 7 →
      (∀ v t ts, outer ⟨[]⟩ v t ts = .ok (v, t, ts)) →
      (∀ row rows v t ts, outer ⟨row :: rows⟩ v t ts = (do
        let s0 ← server.manifest.Manifest.open { bytes := v, reached := t, types := ts } ⟨91, by decide⟩
        let s1 ← inner ⟨row.val⟩ s0
        let v2 ← alloc.vec.Vec.push s1.bytes ⟨93, by decide⟩
        outer ⟨rows⟩ v2 s1.reached s1.types)) →
      (∀ f fs cur, inner ⟨f :: fs⟩ cur = (server.manifest.Manifest.write_field cur f >>= fun s1 => inner ⟨fs⟩ s1)) →
      (∀ cur, inner ⟨[]⟩ cur = .ok cur) →
      ∃ v val,
        (do
          let s2 ← server.manifest.Manifest.word { m with bytes := v2 } (bytes% "operation") op
          let s3 ← server.manifest.Manifest.member s2 (bytes% "body") w.body
          let s4 ← server.manifest.Manifest.flag s3 (bytes% "allowMissing") w.upsert_declared
          let s5 ← server.manifest.Manifest.binding s4 (bytes% "binding") w.binding
          let s6 ← server.manifest.Manifest.name s5 (bytes% "messages")
          let v1 ← alloc.vec.Vec.push s6.bytes ⟨91, by decide⟩
          let (v2, t, v3) ← outer ⟨w.shape.messages.val⟩ v1 s6.reached s6.types
          let v4 ← alloc.vec.Vec.push v2 ⟨93, by decide⟩
          let v5 ← alloc.vec.Vec.push v4 ⟨125, by decide⟩
          Result.ok ({ bytes := v5, reached := t, types := v3 } : server.manifest.Manifest)) = .ok { m with bytes := v } ∧
        InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "writer").val val AnyVal]).map Entry.spell) v.val ∧
        EntryOk 4 ⟨(bytes% "writer").val, val, AnyVal⟩ ∧
        v.val.length ≤ m.bytes.val.length + 128 * StorageCost.writerCost w + 260 := by
    intro op outer inner hopv hopl hod hoc his hid
    obtain ⟨vf, obj, hrun, hvf, hjv, hl⟩ := hbranch op outer inner hopv hopl hod hoc his hid
    exact ⟨vf, obj, hrun, entry_finish hs (by rw [hvf, hv1]) hjv.2, mkEntryOk (by decide) hjv.1 hjv.2, hl⟩
  have hlit_bo : Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize) [⟨98, by decide⟩, ⟨111, by decide⟩, ⟨100, by decide⟩, ⟨121, by decide⟩]) = (bytes% "body") := Slice.val_inj rfl
  have hlit_am : Array.to_slice (Array.make (⟨12, by decide⟩ : Std.Usize) [⟨97, by decide⟩, ⟨108, by decide⟩, ⟨108, by decide⟩, ⟨111, by decide⟩,
      ⟨119, by decide⟩, ⟨77, by decide⟩, ⟨105, by decide⟩, ⟨115, by decide⟩, ⟨115, by decide⟩, ⟨105, by decide⟩, ⟨110, by decide⟩, ⟨103, by decide⟩]) = (bytes% "allowMissing") := Slice.val_inj rfl
  have hlit_bd : Array.to_slice (Array.make (⟨7, by decide⟩ : Std.Usize) [⟨98, by decide⟩, ⟨105, by decide⟩, ⟨110, by decide⟩, ⟨100, by decide⟩,
      ⟨105, by decide⟩, ⟨110, by decide⟩, ⟨103, by decide⟩]) = (bytes% "binding") := Slice.val_inj rfl
  have hlit_ms : Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize) [⟨109, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨115, by decide⟩,
      ⟨97, by decide⟩, ⟨103, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩]) = (bytes% "messages") := Slice.val_inj rfl
  unfold server.manifest.Manifest.writer
  simp only [lift, bind_ok]
  rw [show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨119, by decide⟩, ⟨114, by decide⟩, ⟨105, by decide⟩, ⟨116, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩]) = (bytes% "writer") from Slice.val_inj rfl,
    hname, bind_ok, hp0, bind_ok]
  rw [show Array.to_slice (Array.make (⟨9, by decide⟩ : Std.Usize) [⟨111, by decide⟩, ⟨112, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩,
    ⟨97, by decide⟩, ⟨116, by decide⟩, ⟨105, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩]) = (bytes% "operation") from Slice.val_inj rfl]
  cases w.operation
  · rw [show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨67, by decide⟩, ⟨82, by decide⟩, ⟨69, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩]) = (bytes% "CREATE") from Slice.val_inj rfl,
      hlit_bo, hlit_am, hlit_bd, hlit_ms, core.slice.iter.iter_eq_ok]
    simp only [bind_ok]
    exact hgo (bytes% "CREATE") server.manifest.Manifest.writer_loop0 server.manifest.Manifest.writer_loop0_loop0
      (.of_ascii (by decide)) (by decide)
      (fun _ _ _ => by unfold server.manifest.Manifest.writer_loop0; change iterate _ 1 _ = _; rfl)
      (fun row rows v t ts => by
        unfold server.manifest.Manifest.writer_loop0; change iterate _ (rows.length + 1 + 1) _ = _; rw [iterate]
        simp only [server.manifest.Manifest.writer_loop0.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, core.slice.iter.iter_eq_ok]
        have hdv : row.deref.val = row.val := rfl
        cases server.manifest.Manifest.open { bytes := v, reached := t, types := ts } ⟨91, by decide⟩ with
        | ok s0 =>
          simp only [bind_ok]; rw [hdv]
          cases server.manifest.Manifest.writer_loop0_loop0 ⟨row.val⟩ s0 with
          | ok s1 =>
            simp only [bind_ok]
            cases alloc.vec.Vec.push s1.bytes ⟨93, by decide⟩ with
            | ok v2 => rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl)
      (fun f fs cur => by
        unfold server.manifest.Manifest.writer_loop0_loop0; change iterate _ (fs.length + 1 + 1) _ = _; rw [iterate]
        simp only [server.manifest.Manifest.writer_loop0_loop0.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
        cases server.manifest.Manifest.write_field cur f <;> rfl)
      (fun _ => by unfold server.manifest.Manifest.writer_loop0_loop0; change iterate _ 1 _ = _; rfl)
  · rw [show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨85, by decide⟩, ⟨80, by decide⟩, ⟨68, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨69, by decide⟩]) = (bytes% "UPDATE") from Slice.val_inj rfl,
      hlit_bo, hlit_am, hlit_bd, hlit_ms, core.slice.iter.iter_eq_ok]
    simp only [bind_ok]
    exact hgo (bytes% "UPDATE") server.manifest.Manifest.writer_loop1 server.manifest.Manifest.writer_loop1_loop0
      (.of_ascii (by decide)) (by decide)
      (fun _ _ _ => by unfold server.manifest.Manifest.writer_loop1; change iterate _ 1 _ = _; rfl)
      (fun row rows v t ts => by
        unfold server.manifest.Manifest.writer_loop1; change iterate _ (rows.length + 1 + 1) _ = _; rw [iterate]
        simp only [server.manifest.Manifest.writer_loop1.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, core.slice.iter.iter_eq_ok]
        have hdv : row.deref.val = row.val := rfl
        cases server.manifest.Manifest.open { bytes := v, reached := t, types := ts } ⟨91, by decide⟩ with
        | ok s0 =>
          simp only [bind_ok]; rw [hdv]
          cases server.manifest.Manifest.writer_loop1_loop0 ⟨row.val⟩ s0 with
          | ok s1 =>
            simp only [bind_ok]
            cases alloc.vec.Vec.push s1.bytes ⟨93, by decide⟩ with
            | ok v2 => rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl)
      (fun f fs cur => by
        unfold server.manifest.Manifest.writer_loop1_loop0; change iterate _ (fs.length + 1 + 1) _ = _; rw [iterate]
        simp only [server.manifest.Manifest.writer_loop1_loop0.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
        cases server.manifest.Manifest.write_field cur f <;> rfl)
      (fun _ => by unfold server.manifest.Manifest.writer_loop1_loop0; change iterate _ 1 _ = _; rfl)
  · rw [show Array.to_slice (Array.make (⟨7, by decide⟩ : Std.Usize) [⟨82, by decide⟩, ⟨69, by decide⟩, ⟨80, by decide⟩, ⟨76, by decide⟩, ⟨65, by decide⟩, ⟨67, by decide⟩, ⟨69, by decide⟩]) = (bytes% "REPLACE") from Slice.val_inj rfl,
      hlit_bo, hlit_am, hlit_bd, hlit_ms, core.slice.iter.iter_eq_ok]
    simp only [bind_ok]
    exact hgo (bytes% "REPLACE") server.manifest.Manifest.writer_loop2 server.manifest.Manifest.writer_loop2_loop0
      (.of_ascii (by decide)) (by decide)
      (fun _ _ _ => by unfold server.manifest.Manifest.writer_loop2; change iterate _ 1 _ = _; rfl)
      (fun row rows v t ts => by
        unfold server.manifest.Manifest.writer_loop2; change iterate _ (rows.length + 1 + 1) _ = _; rw [iterate]
        simp only [server.manifest.Manifest.writer_loop2.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, core.slice.iter.iter_eq_ok]
        have hdv : row.deref.val = row.val := rfl
        cases server.manifest.Manifest.open { bytes := v, reached := t, types := ts } ⟨91, by decide⟩ with
        | ok s0 =>
          simp only [bind_ok]; rw [hdv]
          cases server.manifest.Manifest.writer_loop2_loop0 ⟨row.val⟩ s0 with
          | ok s1 =>
            simp only [bind_ok]
            cases alloc.vec.Vec.push s1.bytes ⟨93, by decide⟩ with
            | ok v2 => rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl)
      (fun f fs cur => by
        unfold server.manifest.Manifest.writer_loop2_loop0; change iterate _ (fs.length + 1 + 1) _ = _; rw [iterate]
        simp only [server.manifest.Manifest.writer_loop2_loop0.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
        cases server.manifest.Manifest.write_field cur f <;> rfl)
      (fun _ => by unfold server.manifest.Manifest.writer_loop2_loop0; change iterate _ 1 _ = _; rfl)

private theorem requirements_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (reqs : Slice descriptor.Requirement)
    (hv : ∀ req ∈ reqs.val,
      Utf8Valid req.permission.key.bytes.val ∧
      (∀ s, req.binding.target = .Resource s ∨ req.binding.target = .Parent s ∨ req.binding.target = .ParentOf s → Utf8Valid s.bytes.val) ∧
      (∀ p ∈ req.binding.patterns.val, ∀ a ∈ p.atoms.val, Utf8Valid (match a with | .Id s | .Literal s => s.bytes.val)) ∧
      (∀ w ∈ req.binding.wildcard_variables.val, Utf8Valid w.bytes.val) ∧
      (∀ c, req.condition = some c → Utf8Valid c.bytes.val))
    (room : m.bytes.val.length + 200 * StorageCost.items StorageCost.req reqs.val + 24 < UScalarTy.Usize.size) :
    ∃ v val, server.manifest.Manifest.requirements m reqs = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "requirements").val val AnyVal]).map Entry.spell) v.val ∧
      EntryOk 4 ⟨(bytes% "requirements").val, val, AnyVal⟩ ∧
      v.val.length ≤ m.bytes.val.length + 200 * StorageCost.items StorageCost.req reqs.val + 24 := by
  have hkrl : (bytes% "requirements").val.length = 12 := rfl
  obtain ⟨v1, hname, hv1, hl1⟩ := name_inSeq m hs (bytes% "requirements") (by decide) (by omega)
  have hp0 := alloc.vec.Vec.push_of_lt v1 ⟨91, by decide⟩ (by omega)
  let v2 : Vec Std.U8 := ⟨v1.val ++ [⟨91, by decide⟩], by simp; omega⟩
  have hloop : ∀ (xs : List descriptor.Requirement) (cur : Vec Std.U8) (items : List Bytes),
      InSeq v1.val ⟨91, by decide⟩ items cur.val →
      (∀ x ∈ items, JsonVal 3 x) →
      (∀ req ∈ xs, Utf8Valid req.permission.key.bytes.val ∧
        (∀ s, req.binding.target = .Resource s ∨ req.binding.target = .Parent s ∨ req.binding.target = .ParentOf s → Utf8Valid s.bytes.val) ∧
        (∀ p ∈ req.binding.patterns.val, ∀ a ∈ p.atoms.val, Utf8Valid (match a with | .Id s | .Literal s => s.bytes.val)) ∧
        (∀ w ∈ req.binding.wildcard_variables.val, Utf8Valid w.bytes.val) ∧
        (∀ c, req.condition = some c → Utf8Valid c.bytes.val)) →
      cur.val.length + 200 * StorageCost.items StorageCost.req xs + 4 < UScalarTy.Usize.size →
      ∃ out more, server.manifest.Manifest.requirements_loop ⟨xs⟩ cur m.reached m.types = .ok (out, m.reached, m.types) ∧
        InSeq v1.val ⟨91, by decide⟩ (items ++ more) out.val ∧
        (∀ x ∈ more, JsonVal 3 x) ∧
        out.val.length ≤ cur.val.length + 200 * StorageCost.items StorageCost.req xs := by
    intro xs
    induction xs with
    | nil =>
      intro cur items hseq _ _ _
      exact ⟨cur, [], by unfold server.manifest.Manifest.requirements_loop; change iterate _ 1 _ = _; rfl, by simpa using hseq, by simp, by simp [StorageCost.items]⟩
    | cons req xs ih =>
      intro cur items hseq hall htv hrm
      have hcost : StorageCost.items StorageCost.req (req :: xs) =
          1 + StorageCost.req req + StorageCost.items StorageCost.req xs := by simp [StorageCost.items]; omega
      have hrc : StorageCost.req req = StorageCost.perm req.permission + StorageCost.bindCost req.binding +
          StorageCost.optional StorageCost.text req.condition := rfl
      have hpk : req.permission.key.bytes.val.length ≤ StorageCost.perm req.permission := by unfold StorageCost.perm StorageCost.text; omega
      obtain ⟨hkv, htvb, hpvb, hwvb, hcvb⟩ := htv req (by simp)
      obtain ⟨va, hopen, hseqa, hla⟩ := open_inSeq { m with bytes := cur } hseq ⟨123, by decide⟩ (.inl rfl) (by dsimp only; omega)
      have hseqa' : InSeq _ ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) va.val := hseqa
      obtain ⟨vb, hb, hsb, hob, hlb⟩ := member_lit { m with bytes := va } hseqa' (bytes% "key") (by decide) 3 rfl req.permission.key hkv (by dsimp only at hla ⊢; omega)
      obtain ⟨vc, bval, hc, hsc, hoc, hlc⟩ := binding_step { m with bytes := vb } hsb (bytes% "binding") (by decide) 7 rfl req.binding htvb hpvb hwvb (by dsimp only at hla hlb ⊢; omega)
      obtain ⟨vd, cEs, hd, hsd, hod, hclen, hld⟩ := optional_lit { m with bytes := vc } hsc (bytes% "condition") (by decide) 9 rfl req.condition hcvb (by dsimp only at hla hlb hlc ⊢; omega)
      obtain ⟨ve, obj, hcl, hve, hsp, hec, hle⟩ := close_object hsd (h := 2)
        (by intro e he
            simp only [List.append_eq, List.mem_append, List.mem_cons, List.not_mem_nil, false_or, or_false] at he
            rcases he with rfl | (rfl | hrest)
            · exact hob.deep (by omega)
            · exact hoc
            · exact (hod e hrest).deep (by omega))
        (by simp -implicitDefEqProofs only [List.append_eq, List.length_cons, List.length_append, List.length_nil]; omega) (by dsimp only at hla hlb hlc hld ⊢; omega)
      have hseqe : InSeq v1.val ⟨91, by decide⟩ (items ++ [obj]) ve.val :=
        inSeq_append hseq.1 hseq.2.1 hec (by simpa [List.append_assoc] using hve)
      have hjv : JsonVal 3 obj := ⟨hsp.imp (fun _ _ _ => trivial), hec⟩
      obtain ⟨out, more, hrun, hsout, hmore, hlout⟩ := ih ve (items ++ [obj]) hseqe
        (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hall x h1; cases List.mem_singleton.mp h2; exact hjv)
        (fun r hr => htv r (by simp [hr])) (by dsimp only at hla hlb hlc hld hle; omega)
      refine ⟨out, obj :: more, ?_, by simpa [List.append_assoc] using hsout,
        fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hjv; exact hmore x h2,
        by dsimp only at hla hlb hlc hld hle; omega⟩
      unfold server.manifest.Manifest.requirements_loop
      change iterate _ (xs.length + 1 + 1) _ = _; rw [iterate]
      simp only [server.manifest.Manifest.requirements_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hopen, lift]
      rw [show Array.to_slice (Array.make (⟨3, by decide⟩ : Std.Usize) [⟨107, by decide⟩, ⟨101, by decide⟩, ⟨121, by decide⟩]) = (bytes% "key") from Slice.val_inj rfl, hb, bind_ok]
      rw [show Array.to_slice (Array.make (⟨7, by decide⟩ : Std.Usize) [⟨98, by decide⟩, ⟨105, by decide⟩, ⟨110, by decide⟩, ⟨100, by decide⟩,
        ⟨105, by decide⟩, ⟨110, by decide⟩, ⟨103, by decide⟩]) = (bytes% "binding") from Slice.val_inj rfl, hc, bind_ok]
      rw [show Array.to_slice (Array.make (⟨9, by decide⟩ : Std.Usize) [⟨99, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩, ⟨100, by decide⟩,
        ⟨105, by decide⟩, ⟨116, by decide⟩, ⟨105, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩]) = (bytes% "condition") from Slice.val_inj rfl, hd, bind_ok, hcl, bind_ok]
      exact hrun
  obtain ⟨v3, items, hrun, hseq3, hall3, hl3⟩ :=
    hloop reqs.val v2 [] ⟨.inr rfl, by simp, by simp [v2, commas]⟩ (by simp) hv (by simp [v2]; omega)
  rw [List.nil_append] at hseq3
  obtain ⟨v4, arr, hcl, hv4, hjv, hl4⟩ := close_array hseq3 hall3 (by simp [v2] at hl3 ⊢; omega)
  refine ⟨v4, arr, ?_, entry_finish hs (by rw [hv4, hv1]) hjv.2, mkEntryOk (by decide) hjv.1 hjv.2,
    by simp [v2] at hl3 ⊢; omega⟩
  unfold server.manifest.Manifest.requirements
  simp only [lift, bind_ok]
  rw [show Array.to_slice (Array.make (⟨12, by decide⟩ : Std.Usize) [⟨114, by decide⟩, ⟨101, by decide⟩, ⟨113, by decide⟩, ⟨117, by decide⟩,
    ⟨105, by decide⟩, ⟨114, by decide⟩, ⟨101, by decide⟩, ⟨109, by decide⟩, ⟨101, by decide⟩, ⟨110, by decide⟩, ⟨116, by decide⟩, ⟨115, by decide⟩]) = (bytes% "requirements") from Slice.val_inj rfl,
    hname, bind_ok, hp0, bind_ok, core.slice.iter.iter_eq_ok, bind_ok]
  change (server.manifest.Manifest.requirements_loop ⟨reqs.val⟩ v2 m.reached m.types >>= _) = _
  rw [hrun, bind_ok, hcl]; rfl

private theorem disposition_step (m : server.manifest.Manifest) {pre : Bytes} {es : List Entry}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (d : descriptor.Disposition)
    (hv : ∀ h, d = .HandlerPolicy h → Utf8Valid h.bytes.val)
    (room : m.bytes.val.length + 6 * StorageCost.disp d + 140 < UScalarTy.Usize.size) :
    ∃ v added, server.manifest.Manifest.disposition m d = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ added).map Entry.spell) v.val ∧
      (∀ e ∈ added, EntryOk 0 e) ∧ added.length ≤ 2 ∧
      v.val.length ≤ m.bytes.val.length + 6 * StorageCost.disp d + 140 := by
  unfold server.manifest.Manifest.disposition
  cases d with
  | Requirements =>
    simp only [lift, bind_ok]
    obtain ⟨v, hrun, hseq, hok, hl⟩ := word_lit m hs (bytes% "disposition") (by decide) 11 rfl (bytes% "REQUIREMENTS") (.of_ascii (by decide)) 14 (by decide) (by omega)
    refine ⟨v, [_], ?_, hseq, by simpa using hok, by simp, by omega⟩
    convert hrun using 2 <;> exact Slice.val_inj rfl
  | HandlerPolicy name =>
    simp only [lift, bind_ok]
    obtain ⟨v1, h1, hs1, ho1, hl1⟩ := word_lit m hs (bytes% "disposition") (by decide) 11 rfl (bytes% "HANDLER_POLICY") (.of_ascii (by decide)) 14 (by decide) (by omega)
    obtain ⟨v2, h2, hs2, ho2, hl2⟩ := member_lit { m with bytes := v1 } hs1 (bytes% "handlerPolicy") (by decide) 13 rfl name (hv name rfl)
      (by dsimp only; unfold StorageCost.disp StorageCost.text at room; dsimp only at room; omega)
    refine ⟨v2, [_, _], ?_, by simpa [List.append_assoc] using hs2,
      by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro e (rfl | rfl) <;> assumption,
      by simp, by dsimp only at hl2; unfold StorageCost.disp StorageCost.text; dsimp only; omega⟩
    rw [show Array.to_slice (Array.make (⟨11, by decide⟩ : Std.Usize) [⟨100, by decide⟩, ⟨105, by decide⟩, ⟨115, by decide⟩, ⟨112, by decide⟩,
      ⟨111, by decide⟩, ⟨115, by decide⟩, ⟨105, by decide⟩, ⟨116, by decide⟩, ⟨105, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩]) = (bytes% "disposition") from Slice.val_inj rfl,
      show Array.to_slice (Array.make (⟨14, by decide⟩ : Std.Usize) [⟨72, by decide⟩, ⟨65, by decide⟩, ⟨78, by decide⟩, ⟨68, by decide⟩,
      ⟨76, by decide⟩, ⟨69, by decide⟩, ⟨82, by decide⟩, ⟨95, by decide⟩, ⟨80, by decide⟩, ⟨79, by decide⟩, ⟨76, by decide⟩, ⟨73, by decide⟩,
      ⟨67, by decide⟩, ⟨89, by decide⟩]) = (bytes% "HANDLER_POLICY") from Slice.val_inj rfl, h1, bind_ok]
    convert h2 using 2; exact Slice.val_inj rfl
  | Unimplemented =>
    simp only [lift, bind_ok]
    obtain ⟨v, hrun, hseq, hok, hl⟩ := word_lit m hs (bytes% "disposition") (by decide) 11 rfl (bytes% "UNIMPLEMENTED") (.of_ascii (by decide)) 14 (by decide) (by omega)
    refine ⟨v, [_], ?_, hseq, by simpa using hok, by simp, by omega⟩
    convert hrun using 2 <;> exact Slice.val_inj rfl
  | Undeclared =>
    simp only [lift, bind_ok]
    obtain ⟨v, hrun, hseq, hok, hl⟩ := word_lit m hs (bytes% "disposition") (by decide) 11 rfl (bytes% "UNDECLARED") (.of_ascii (by decide)) 14 (by decide) (by omega)
    refine ⟨v, [_], ?_, hseq, by simpa using hok, by simp, by omega⟩
    convert hrun using 2 <;> exact Slice.val_inj rfl

private theorem method_step {cat : descriptor.Catalog} (m : server.manifest.Manifest) {pre : Bytes} {items : List Bytes}
    (hst : StateOk cat m) (hs : InSeq pre ⟨91, by decide⟩ items m.bytes.val)
    (meth : descriptor.Method) (hm : meth ∈ cat.methods.val)
    (hlive : StorageCost.live cat ≤ Storage.userEnd) (hutf : CatalogUtf8 cat)
    (room : m.bytes.val.length + 256 * StorageCost.method meth + 12 * StorageCost.items StorageCost.resource cat.resources.val + 1400 < UScalarTy.Usize.size) :
    ∃ m' obj, server.manifest.Manifest.method m meth cat.resources.deref = .ok m' ∧
      StateOk cat m' ∧ InSeq pre ⟨91, by decide⟩ (items ++ [obj]) m'.bytes.val ∧ JsonVal 5 obj ∧
      m'.bytes.val.length ≤ m.bytes.val.length + 256 * StorageCost.method meth + 12 * StorageCost.items StorageCost.resource cat.resources.val + 1400 := by
  have hmc : StorageCost.method meth = StorageCost.text meth.rpc + StorageCost.text meth.input + StorageCost.disp meth.disposition +
      StorageCost.items StorageCost.req meth.requirements.val + StorageCost.optional StorageCost.perm meth.item_filter +
      StorageCost.optional StorageCost.batchCost meth.batch + StorageCost.optional StorageCost.addr meth.address +
      StorageCost.optional StorageCost.writerCost meth.writer := rfl
  have hrpcl : StorageCost.text meth.rpc = meth.rpc.bytes.val.length := rfl
  have hinpl : StorageCost.text meth.input = meth.input.bytes.val.length := rfl
  have hmeth_le : StorageCost.method meth ≤ StorageCost.live cat := by
    have h1 : StorageCost.method meth ≤ (cat.methods.val.map StorageCost.method).sum :=
      mem_le_sum (List.mem_map_of_mem hm)
    unfold StorageCost.live StorageCost.items; omega
  have hpool_in : meth.input.bytes.val ∈ Pool cat := List.mem_append_left _ (List.mem_map_of_mem hm)
  have hshort : Table.Short meth.input.bytes.val := by
    have hlen : meth.input.bytes.val.length ≤ Storage.userEnd := by unfold StorageCost.text at hmc; omega
    have hbig : 9 * (Storage.userEnd + 1) < UScalarTy.Usize.size := by decide
    unfold Table.Short; omega
  obtain ⟨m1, hreach, hm1b, hst1⟩ := reach_step m hst meth.input hpool_in hlive hshort
  have hs1 : InSeq pre ⟨91, by decide⟩ items m1.bytes.val := hm1b ▸ hs
  obtain ⟨hrpc, hinp, hdisp, hreqs, hfilt, haddr, hbat, hwri⟩ := hutf.methods meth hm
  obtain ⟨v2, hopen, hseq2, hl2⟩ := open_inSeq m1 hs1 ⟨123, by decide⟩ (.inl rfl) (by rw [hm1b]; omega)
  rw [hm1b] at hl2
  let pre2 := pre ++ [⟨91, by decide⟩] ++ if items = [] then [] else commas items ++ [comma]
  have hseq2' : InSeq pre2 ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) v2.val := hseq2
  have hdreq : meth.requirements.deref.val = meth.requirements.val := rfl
  have hdres : cat.resources.deref.val = cat.resources.val := rfl
  obtain ⟨v3, h3, hs3, ho3, hl3⟩ := member_lit { m1 with bytes := v2 } hseq2' (bytes% "rpc") (by decide) 3 rfl meth.rpc hrpc
    (by dsimp only; omega)
  dsimp only at hl3
  obtain ⟨v4, h4, hs4, ho4, hl4⟩ := member_lit { m1 with bytes := v3 } hs3 (bytes% "input") (by decide) 5 rfl meth.input hinp
    (by dsimp only; omega)
  dsimp only at hl4
  obtain ⟨v5, dEs, h5, hs5, ho5, hdlen, hl5⟩ := disposition_step { m1 with bytes := v4 } hs4 meth.disposition hdisp
    (by dsimp only; omega)
  dsimp only at hl5
  let eRpc : Entry := ⟨(bytes% "rpc").val, quoted meth.rpc.bytes.val, fun doc i => At doc i (.String meth.rpc)⟩
  let eInp : Entry := ⟨(bytes% "input").val, quoted meth.input.bytes.val, fun doc i => At doc i (.String meth.input)⟩
  have htail : ∀ (eff : Slice Std.U8), Utf8Valid eff.val → eff.val.length ≤ 11 →
      ∃ vf obj,
        (do
          let s6 ← server.manifest.Manifest.word { m1 with bytes := v5 } (bytes% "effect") eff
          let s7 ← server.manifest.Manifest.flag s6 (bytes% "serverStreaming") meth.server_streaming
          let s8 ← server.manifest.Manifest.requirements s7 meth.requirements.deref
          let s9 ← match meth.item_filter with
            | none => Result.ok s8
            | some perm => server.manifest.Manifest.member s8 (bytes% "itemFilter") perm.key
          let s10 ← match meth.address with
            | none => Result.ok s9
            | some address => server.manifest.Manifest.address s9 address cat.resources.deref
          let s11 ← match meth.batch with
            | none => Result.ok s10
            | some batch => server.manifest.Manifest.batch s10 batch
          let s12 ← match meth.writer with
            | none => Result.ok s11
            | some writer => server.manifest.Manifest.writer s11 writer
          let v ← alloc.vec.Vec.push s12.bytes ⟨125, by decide⟩
          Result.ok { s12 with bytes := v }) = .ok { m1 with bytes := vf } ∧
        InSeq pre ⟨91, by decide⟩ (items ++ [obj]) vf.val ∧ JsonVal 5 obj ∧
        vf.val.length ≤ m.bytes.val.length + 256 * StorageCost.method meth + 12 * StorageCost.items StorageCost.resource cat.resources.val + 1400 := by
    intro eff heffv heffl
    obtain ⟨v6, h6, hs6, ho6, hl6⟩ := word_lit { m1 with bytes := v5 } hs5 (bytes% "effect") (by decide) 6 rfl eff heffv 11 heffl
      (by dsimp only; omega)
    dsimp only at hl6
    obtain ⟨v7, h7, hs7, ho7, hl7⟩ := flag_lit { m1 with bytes := v6 } hs6 (bytes% "serverStreaming") (by decide) 15 rfl meth.server_streaming
      (by dsimp only; omega)
    dsimp only at hl7
    obtain ⟨v8, rval, h8, hs8, ho8, hl8⟩ := requirements_step { m1 with bytes := v7 } hs7 meth.requirements.deref hreqs
      (by rw [hdreq]; dsimp only; omega)
    rw [hdreq] at hl8; dsimp only at hl8
    let eEff : Entry := ⟨(bytes% "effect").val, quoted eff.val, fun doc i => At doc i (.String ⟨eff⟩)⟩
    let eSs : Entry := ⟨(bytes% "serverStreaming").val, if meth.server_streaming then (bytes% "true").val else (bytes% "false").val, AnyVal⟩
    let eReq : Entry := ⟨(bytes% "requirements").val, rval, AnyVal⟩
    obtain ⟨v9, fEs, h9, hs9, ho9, hflen, hl9⟩ : ∃ (v9 : Vec Std.U8) (fEs : List Entry),
        (match meth.item_filter with
        | none => Result.ok { m1 with bytes := v8 }
        | some perm => server.manifest.Manifest.member { m1 with bytes := v8 } (bytes% "itemFilter") perm.key) = Result.ok { m1 with bytes := v9 } ∧
        InSeq pre2 ⟨123, by decide⟩ ((eRpc :: eInp :: (dEs ++ [eEff, eSs, eReq] ++ fEs)).map Entry.spell) v9.val ∧
        (∀ e ∈ fEs, EntryOk 0 e) ∧ fEs.length ≤ 1 ∧
        v9.val.length ≤ v8.val.length + 6 * StorageCost.optional StorageCost.perm meth.item_filter + 20 := by
      cases hf : meth.item_filter with
      | none => exact ⟨v8, [], rfl, by simpa [eRpc, eInp, eEff, eSs, eReq, List.append_assoc] using hs8, by simp, by simp, by omega⟩
      | some perm =>
        rw [hf] at hmc
        have hpk : perm.key.bytes.val.length ≤ StorageCost.perm perm := by unfold StorageCost.perm StorageCost.text; omega
        have hfo : StorageCost.optional StorageCost.perm (some perm) = StorageCost.perm perm := rfl
        obtain ⟨v9, hrun, hseq, hok, hl⟩ := member_lit { m1 with bytes := v8 } hs8 (bytes% "itemFilter") (by decide) 10 rfl perm.key (hfilt perm hf)
          (by dsimp only; omega)
        exact ⟨v9, [_], hrun, by simpa [eRpc, eInp, eEff, eSs, eReq, List.append_assoc] using hseq, by simpa using hok, by simp, by dsimp only at hl; omega⟩
    obtain ⟨v10, aEs, h10, hs10, ho10, halen, hl10⟩ : ∃ (v10 : Vec Std.U8) (aEs : List Entry),
        (match meth.address with
        | none => Result.ok { m1 with bytes := v9 }
        | some address => server.manifest.Manifest.address { m1 with bytes := v9 } address cat.resources.deref) = Result.ok { m1 with bytes := v10 } ∧
        InSeq pre2 ⟨123, by decide⟩ ((eRpc :: eInp :: (dEs ++ [eEff, eSs, eReq] ++ fEs ++ aEs)).map Entry.spell) v10.val ∧
        (∀ e ∈ aEs, EntryOk 3 e) ∧ aEs.length ≤ 1 ∧
        v10.val.length ≤ v9.val.length + 32 * StorageCost.optional StorageCost.addr meth.address + 12 * StorageCost.items StorageCost.resource cat.resources.val + 340 := by
      cases ha : meth.address with
      | none => exact ⟨v9, [], rfl, by simpa [eRpc, eInp, eEff, eSs, eReq, List.append_assoc] using hs9, by simp, by simp, by omega⟩
      | some a =>
        rw [ha] at hmc
        obtain ⟨hrt, hta, hpa, hwa⟩ := haddr a ha
        have hao : StorageCost.optional StorageCost.addr (some a) = StorageCost.addr a := rfl
        obtain ⟨v10, aval, hrun, hseq, hok, hl⟩ := address_step { m1 with bytes := v9 } hs9 a cat.resources.deref hrt hta hpa hwa
          (by rw [hdres]; dsimp only; omega)
        exact ⟨v10, [_], hrun, by simpa [eRpc, eInp, eEff, eSs, eReq, List.append_assoc] using hseq, by simpa using hok, by simp, by rw [hdres] at hl; dsimp only at hl; omega⟩
    obtain ⟨v11, bEs, h11, hs11, ho11, hblen, hl11⟩ : ∃ (v11 : Vec Std.U8) (bEs : List Entry),
        (match meth.batch with
        | none => Result.ok { m1 with bytes := v10 }
        | some batch => server.manifest.Manifest.batch { m1 with bytes := v10 } batch) = Result.ok { m1 with bytes := v11 } ∧
        InSeq pre2 ⟨123, by decide⟩ ((eRpc :: eInp :: (dEs ++ [eEff, eSs, eReq] ++ fEs ++ aEs ++ bEs)).map Entry.spell) v11.val ∧
        (∀ e ∈ bEs, EntryOk 3 e) ∧ bEs.length ≤ 1 ∧
        v11.val.length ≤ v10.val.length + 32 * StorageCost.optional StorageCost.batchCost meth.batch + 320 := by
      cases hb : meth.batch with
      | none => exact ⟨v10, [], rfl, by simpa [eRpc, eInp, eEff, eSs, eReq, List.append_assoc] using hs10, by simp, by simp, by omega⟩
      | some b =>
        rw [hb] at hmc
        obtain ⟨hi, hpar, hho, hid⟩ := hbat b hb
        have hbo : StorageCost.optional StorageCost.batchCost (some b) = StorageCost.batchCost b := rfl
        obtain ⟨v11, bval, hrun, hseq, hok, hl⟩ := batch_step { m1 with bytes := v10 } hs10 b hi hpar hho hid
          (by dsimp only; omega)
        exact ⟨v11, [_], hrun, by simpa [eRpc, eInp, eEff, eSs, eReq, List.append_assoc] using hseq, by simpa using hok, by simp, by dsimp only at hl; omega⟩
    obtain ⟨v12, wEs, h12, hs12, ho12, hwlen, hl12⟩ : ∃ (v12 : Vec Std.U8) (wEs : List Entry),
        (match meth.writer with
        | none => Result.ok { m1 with bytes := v11 }
        | some writer => server.manifest.Manifest.writer { m1 with bytes := v11 } writer) = Result.ok { m1 with bytes := v12 } ∧
        InSeq pre2 ⟨123, by decide⟩ ((eRpc :: eInp :: (dEs ++ [eEff, eSs, eReq] ++ fEs ++ aEs ++ bEs ++ wEs)).map Entry.spell) v12.val ∧
        (∀ e ∈ wEs, EntryOk 4 e) ∧ wEs.length ≤ 1 ∧
        v12.val.length ≤ v11.val.length + 128 * StorageCost.optional StorageCost.writerCost meth.writer + 260 := by
      cases hw : meth.writer with
      | none => exact ⟨v11, [], rfl, by simpa [eRpc, eInp, eEff, eSs, eReq, List.append_assoc] using hs11, by simp, by simp, by omega⟩
      | some w =>
        rw [hw] at hmc
        obtain ⟨hbod, htw, hpw, hww, hrw⟩ := hwri w hw
        have hwo : StorageCost.optional StorageCost.writerCost (some w) = StorageCost.writerCost w := rfl
        obtain ⟨v12, wval, hrun, hseq, hok, hl⟩ := writer_step { m1 with bytes := v11 } hs11 w hbod htw hpw hww hrw
          (by dsimp only; omega)
        exact ⟨v12, [_], hrun, by simpa [eRpc, eInp, eEff, eSs, eReq, List.append_assoc] using hseq, by simpa using hok, by simp, by dsimp only at hl; omega⟩
    obtain ⟨v13, obj, hcl, hv13, hsp, hec, hl13⟩ := close_object hs12 (h := 4)
      (by intro e he
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | (((((h1 | rfl | rfl | rfl) | h2) | h3) | h4) | h5)
          · exact ho3.deep (by omega)
          · exact ho4.deep (by omega)
          · exact (ho5 e h1).deep (by omega)
          · exact ho6.deep (by omega)
          · exact ho7.deep (by omega)
          · exact ho8
          · exact (ho9 e h2).deep (by omega)
          · exact (ho10 e h3).deep (by omega)
          · exact (ho11 e h4).deep (by omega)
          · exact ho12 e h5)
      (by simp -implicitDefEqProofs only [List.length_cons, List.length_append, List.length_nil]; omega) (by omega)
    refine ⟨v13, obj, ?_,
      inSeq_append hs.1 hs.2.1 hec hv13, ⟨hsp.imp (fun _ _ _ => trivial), hec⟩,
      by omega⟩
    have h8' : server.manifest.Manifest.requirements { m1 with bytes := v7 } meth.requirements.deref = Result.ok { m1 with bytes := v8 } := h8
    rw [h6, bind_ok, h7, bind_ok, h8', bind_ok]
    extract_lets -underBinder +onlyGivenNames jp9
    suffices hjp9 : jp9 { m1 with bytes := v9 } = Result.ok { m1 with bytes := v13 } by
      cases hf : meth.item_filter <;> rw [hf] at h9 <;> dsimp only at h9 ⊢
      · injection h9 with h9'; rw [bind_ok, h9']; exact hjp9
      · rw [h9, bind_ok]; exact hjp9
    dsimp -zetaHave only [jp9]
    extract_lets -underBinder +onlyGivenNames jp10
    suffices hjp10 : jp10 { m1 with bytes := v10 } = Result.ok { m1 with bytes := v13 } by
      cases ha : meth.address <;> rw [ha] at h10 <;> dsimp only at h10 ⊢
      · injection h10 with h10'; rw [bind_ok, h10']; exact hjp10
      · rw [h10, bind_ok]; exact hjp10
    dsimp -zetaHave only [jp10]
    extract_lets -underBinder +onlyGivenNames jp11
    suffices hjp11 : jp11 { m1 with bytes := v11 } = Result.ok { m1 with bytes := v13 } by
      cases hb : meth.batch <;> rw [hb] at h11 <;> dsimp only at h11 ⊢
      · injection h11 with h11'; rw [bind_ok, h11']; exact hjp11
      · rw [h11, bind_ok]; exact hjp11
    dsimp -zetaHave only [jp11]
    extract_lets -underBinder +onlyGivenNames jp12
    suffices hjp12 : jp12 { m1 with bytes := v12 } = Result.ok { m1 with bytes := v13 } by
      cases hw : meth.writer <;> rw [hw] at h12 <;> dsimp only at h12 ⊢
      · injection h12 with h12'; rw [bind_ok, h12']; exact hjp12
      · rw [h12, bind_ok]; exact hjp12
    dsimp -zetaHave only [jp12]
    rw [hcl, bind_ok]
  have hgo : ∀ (eff : Slice Std.U8), Utf8Valid eff.val → eff.val.length ≤ 11 →
      ∃ m' obj,
        (do
          let s6 ← server.manifest.Manifest.word { m1 with bytes := v5 } (bytes% "effect") eff
          let s7 ← server.manifest.Manifest.flag s6 (bytes% "serverStreaming") meth.server_streaming
          let s8 ← server.manifest.Manifest.requirements s7 meth.requirements.deref
          let s9 ← match meth.item_filter with
            | none => Result.ok s8
            | some perm => server.manifest.Manifest.member s8 (bytes% "itemFilter") perm.key
          let s10 ← match meth.address with
            | none => Result.ok s9
            | some address => server.manifest.Manifest.address s9 address cat.resources.deref
          let s11 ← match meth.batch with
            | none => Result.ok s10
            | some batch => server.manifest.Manifest.batch s10 batch
          let s12 ← match meth.writer with
            | none => Result.ok s11
            | some writer => server.manifest.Manifest.writer s11 writer
          let v ← alloc.vec.Vec.push s12.bytes ⟨125, by decide⟩
          Result.ok { s12 with bytes := v }) = .ok m' ∧
        StateOk cat m' ∧ InSeq pre ⟨91, by decide⟩ (items ++ [obj]) m'.bytes.val ∧ JsonVal 5 obj ∧
        m'.bytes.val.length ≤ m.bytes.val.length + 256 * StorageCost.method meth + 12 * StorageCost.items StorageCost.resource cat.resources.val + 1400 := by
    intro eff heffv heffl
    obtain ⟨vf, obj, hrun, hseqf, hjv, hlf⟩ := htail eff heffv heffl
    exact ⟨{ m1 with bytes := vf }, obj, hrun, ⟨hst1.numbers, hst1.subset⟩, hseqf, hjv, hlf⟩
  have hlit_ss : Array.to_slice (Array.make (⟨15, by decide⟩ : Std.Usize) [⟨115, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨118, by decide⟩,
      ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨83, by decide⟩, ⟨116, by decide⟩, ⟨114, by decide⟩, ⟨101, by decide⟩, ⟨97, by decide⟩,
      ⟨109, by decide⟩, ⟨105, by decide⟩, ⟨110, by decide⟩, ⟨103, by decide⟩]) = (bytes% "serverStreaming") := Slice.val_inj rfl
  have hlit_if : Array.to_slice (Array.make (⟨10, by decide⟩ : Std.Usize) [⟨105, by decide⟩, ⟨116, by decide⟩, ⟨101, by decide⟩, ⟨109, by decide⟩,
      ⟨70, by decide⟩, ⟨105, by decide⟩, ⟨108, by decide⟩, ⟨116, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩]) = (bytes% "itemFilter") := Slice.val_inj rfl
  unfold server.manifest.Manifest.method
  simp only [hreach, bind_ok, hopen, lift]
  rw [show Array.to_slice (Array.make (⟨3, by decide⟩ : Std.Usize) [⟨114, by decide⟩, ⟨112, by decide⟩, ⟨99, by decide⟩]) = (bytes% "rpc") from Slice.val_inj rfl, h3, bind_ok]
  rw [show Array.to_slice (Array.make (⟨5, by decide⟩ : Std.Usize) [⟨105, by decide⟩, ⟨110, by decide⟩, ⟨112, by decide⟩, ⟨117, by decide⟩, ⟨116, by decide⟩]) = (bytes% "input") from Slice.val_inj rfl, h4, bind_ok, h5, bind_ok]
  rw [show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨101, by decide⟩, ⟨102, by decide⟩, ⟨102, by decide⟩, ⟨101, by decide⟩, ⟨99, by decide⟩, ⟨116, by decide⟩]) = (bytes% "effect") from Slice.val_inj rfl]
  cases meth.effect
  · rw [hlit_ss, hlit_if, show Array.to_slice (Array.make (⟨9, by decide⟩ : Std.Usize) [⟨82, by decide⟩, ⟨69, by decide⟩, ⟨65, by decide⟩, ⟨68, by decide⟩, ⟨95, by decide⟩, ⟨79, by decide⟩, ⟨78, by decide⟩, ⟨76, by decide⟩, ⟨89, by decide⟩]) = (bytes% "READ_ONLY") from Slice.val_inj rfl]
    exact hgo (bytes% "READ_ONLY") (.of_ascii (by decide)) (by decide)
  · rw [hlit_ss, hlit_if, show Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize) [⟨77, by decide⟩, ⟨85, by decide⟩, ⟨84, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨73, by decide⟩, ⟨78, by decide⟩, ⟨71, by decide⟩]) = (bytes% "MUTATING") from Slice.val_inj rfl]
    exact hgo (bytes% "MUTATING") (.of_ascii (by decide)) (by decide)
  · rw [hlit_ss, hlit_if, show Array.to_slice (Array.make (⟨11, by decide⟩ : Std.Usize) [⟨68, by decide⟩, ⟨69, by decide⟩, ⟨83, by decide⟩, ⟨84, by decide⟩, ⟨82, by decide⟩, ⟨85, by decide⟩, ⟨67, by decide⟩, ⟨84, by decide⟩, ⟨73, by decide⟩, ⟨86, by decide⟩, ⟨69, by decide⟩]) = (bytes% "DESTRUCTIVE") from Slice.val_inj rfl]
    exact hgo (bytes% "DESTRUCTIVE") (.of_ascii (by decide)) (by decide)
  · rw [hlit_ss, hlit_if, show Array.to_slice (Array.make (⟨7, by decide⟩ : Std.Usize) [⟨85, by decide⟩, ⟨78, by decide⟩, ⟨75, by decide⟩, ⟨78, by decide⟩, ⟨79, by decide⟩, ⟨87, by decide⟩, ⟨78, by decide⟩]) = (bytes% "UNKNOWN") from Slice.val_inj rfl]
    exact hgo (bytes% "UNKNOWN") (.of_ascii (by decide)) (by decide)

private theorem column_step {cat : descriptor.Catalog} (m : server.manifest.Manifest) {pre : Bytes} {items : List Bytes}
    (hst : StateOk cat m) (hs : InSeq pre ⟨91, by decide⟩ items m.bytes.val)
    (msg : descriptor.schema.Message) (hmsg : msg ∈ cat.schema.messages.val)
    (col : descriptor.schema.Column) (hcol : col ∈ msg.fields.val)
    (hlive : StorageCost.live cat ≤ Storage.userEnd) (hutf : CatalogUtf8 cat)
    (room : m.bytes.val.length + 32 * StorageCost.column col + 200 < UScalarTy.Usize.size) :
    ∃ m' obj, server.manifest.Manifest.column m col = .ok m' ∧
      StateOk cat m' ∧ InSeq pre ⟨91, by decide⟩ (items ++ [obj]) m'.bytes.val ∧ JsonVal 1 obj ∧
      m'.bytes.val.length ≤ m.bytes.val.length + 32 * StorageCost.column col + 200 := by
  have hcc : StorageCost.column col = StorageCost.text col.name + StorageCost.text col.json_name +
      StorageCost.optional StorageCost.text col.type_name + StorageCost.optional StorageCost.text col.real_oneof := rfl
  have hcnl : StorageCost.text col.name = col.name.bytes.val.length := rfl
  have hcjl : StorageCost.text col.json_name = col.json_name.bytes.val.length := rfl
  obtain ⟨hcn, hcj, hct, hco⟩ := (hutf.messages msg hmsg).2 col hcol
  obtain ⟨v1, hopen, hseq1, hl1⟩ := open_inSeq m hs ⟨123, by decide⟩ (.inl rfl) (by omega)
  let pre1 := pre ++ [⟨91, by decide⟩] ++ if items = [] then [] else commas items ++ [comma]
  have hseq1' : InSeq pre1 ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) v1.val := hseq1
  obtain ⟨v2, h2, hs2, ho2, hl2⟩ := member_lit { m with bytes := v1 } hseq1' (bytes% "name") (by decide) 4 rfl col.name hcn
    (by dsimp only; omega)
  dsimp only at hl2
  obtain ⟨v3, h3, hs3, ho3, hl3⟩ := member_lit { m with bytes := v2 } hs2 (bytes% "jsonName") (by decide) 8 rfl col.json_name hcj
    (by dsimp only; omega)
  dsimp only at hl3
  obtain ⟨ks, hkind, hkv, hkl⟩ := kind_ascii col.kind
  obtain ⟨v4, h4, hs4, ho4, hl4⟩ := word_lit { m with bytes := v3 } hs3 (bytes% "kind") (by decide) 4 rfl ks hkv 8 hkl
    (by dsimp only; omega)
  dsimp only at hl4
  let eName : Entry := ⟨(bytes% "name").val, quoted col.name.bytes.val, fun doc i => At doc i (.String col.name)⟩
  let eJson : Entry := ⟨(bytes% "jsonName").val, quoted col.json_name.bytes.val, fun doc i => At doc i (.String col.json_name)⟩
  let eKind : Entry := ⟨(bytes% "kind").val, quoted ks.val, fun doc i => At doc i (.String ⟨ks⟩)⟩
  obtain ⟨m5, tEs, h5, hst5, hs5, ho5, htlen, hl5⟩ : ∃ (m5 : server.manifest.Manifest) (tEs : List Entry),
      (match col.type_name with
      | none => { m with bytes := v4 } = m5
      | some tn => ∃ s6,
          server.manifest.Manifest.member { m with bytes := v4 } (bytes% "type") tn = Result.ok s6 ∧
          server.manifest.Manifest.reach s6 tn = Result.ok m5) ∧
      StateOk cat m5 ∧ InSeq pre1 ⟨123, by decide⟩ ((eName :: eJson :: eKind :: tEs).map Entry.spell) m5.bytes.val ∧
      (∀ e ∈ tEs, EntryOk 0 e) ∧ tEs.length ≤ 1 ∧
      m5.bytes.val.length ≤ v4.val.length + 6 * StorageCost.optional StorageCost.text col.type_name + 20 := by
    cases htn : col.type_name with
    | none => exact ⟨{ m with bytes := v4 }, [], rfl, ⟨hst.numbers, hst.subset⟩, by simpa [eName, eJson, eKind, List.append_assoc] using hs4, by simp, by simp, by dsimp only; omega⟩
    | some tn =>
      have hto : StorageCost.optional StorageCost.text col.type_name = tn.bytes.val.length := by
        rw [htn]; rfl
      obtain ⟨v5, h5m, hs5m, ho5m, hl5m⟩ := member_lit { m with bytes := v4 } hs4 (bytes% "type") (by decide) 4 rfl tn (hct tn htn)
        (by dsimp only; omega)
      have hpool : tn.bytes.val ∈ Pool cat := by
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨msg, hmsg, List.mem_filterMap.mpr ⟨col, hcol, ?_⟩⟩)
        simp [htn]
      have hshort : Table.Short tn.bytes.val := by
        have hcol_le : StorageCost.column col ≤ StorageCost.live cat := by
          have hc1 : StorageCost.column col ≤ (msg.fields.val.map StorageCost.column).sum :=
            mem_le_sum (List.mem_map_of_mem hcol)
          have hm1 : StorageCost.message msg ≤ (cat.schema.messages.val.map StorageCost.message).sum :=
            mem_le_sum (List.mem_map_of_mem hmsg)
          have hmsg_eq : StorageCost.message msg = StorageCost.text msg.name + StorageCost.items StorageCost.column msg.fields.val := rfl
          have hitems_eq : StorageCost.items StorageCost.column msg.fields.val = msg.fields.val.length + (msg.fields.val.map StorageCost.column).sum := rfl
          have hlive_ge : (cat.schema.messages.val.map StorageCost.message).sum ≤ StorageCost.live cat := by
            unfold StorageCost.live StorageCost.types StorageCost.items; omega
          omega
        have hbig : 9 * (Storage.userEnd + 1) < UScalarTy.Usize.size := by decide
        unfold Table.Short; omega
      obtain ⟨m5, hreach, hm5b, hst5⟩ := reach_step { m with bytes := v5 } ⟨hst.numbers, hst.subset⟩ tn hpool hlive hshort
      have hpn : StorageCost.optional StorageCost.text (some tn) = tn.bytes.val.length := rfl
      exact ⟨m5, [_], ⟨{ m with bytes := v5 }, h5m, hreach⟩, hst5, by rw [hm5b]; simpa [eName, eJson, eKind, List.append_assoc] using hs5m,
        by simpa using ho5m, by simp, by rw [hm5b]; dsimp only at hl5m ⊢; omega⟩
  obtain ⟨v6, h6, hs6, ho6, hl6⟩ := flag_lit m5 hs5 (bytes% "repeated") (by decide) 8 rfl col.repeated
    (by omega)
  obtain ⟨v7, h7, hs7, ho7, hl7⟩ := flag_lit { m5 with bytes := v6 } hs6 (bytes% "explicit") (by decide) 8 rfl col.explicit
    (by dsimp only; omega)
  dsimp only at hl7
  obtain ⟨v8, oEs, h8, hs8, ho8, holen, hl8⟩ := optional_lit { m5 with bytes := v7 } hs7 (bytes% "oneof") (by decide) 5 rfl col.real_oneof hco
    (by dsimp only; omega)
  dsimp only at hl8
  obtain ⟨v9, obj, hcl, hv9, hsp, hec, hl9⟩ := close_object hs8 (h := 0)
    (by intro e he
        simp only [List.append_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | ((((rfl | rfl | h1) | rfl) | rfl) | h2)
        · exact ho2
        · exact ho3
        · exact ho4
        · exact ho5 e h1
        · exact ho6
        · exact ho7
        · exact ho8 e h2)
    (by simp -implicitDefEqProofs only [List.append_eq, List.length_cons, List.length_append, List.length_nil]; omega) (by omega)
  refine ⟨{ m5 with bytes := v9 }, obj, ?_, ⟨hst5.numbers, hst5.subset⟩,
    inSeq_append hs.1 hs.2.1 hec hv9, ⟨hsp.imp (fun _ _ _ => trivial), hec⟩,
    by dsimp only; omega⟩
  unfold server.manifest.Manifest.column
  rw [hopen, bind_ok]
  have hlit_n : lift (Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize) [⟨110, by decide⟩, ⟨97, by decide⟩, ⟨109, by decide⟩, ⟨101, by decide⟩])) = .ok (bytes% "name") :=
    congrArg Result.ok (Slice.val_inj rfl)
  rw [hlit_n, bind_ok, h2, bind_ok]
  have hlit_j : lift (Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize) [⟨106, by decide⟩, ⟨115, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩,
    ⟨78, by decide⟩, ⟨97, by decide⟩, ⟨109, by decide⟩, ⟨101, by decide⟩])) = .ok (bytes% "jsonName") :=
    congrArg Result.ok (Slice.val_inj rfl)
  rw [hlit_j, bind_ok, h3, bind_ok]
  have hlit_k : lift (Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize) [⟨107, by decide⟩, ⟨105, by decide⟩, ⟨110, by decide⟩, ⟨100, by decide⟩])) = .ok (bytes% "kind") :=
    congrArg Result.ok (Slice.val_inj rfl)
  rw [hlit_k, bind_ok, hkind, bind_ok, h4, bind_ok]
  extract_lets -underBinder +onlyGivenNames jp
  suffices hjp : jp m5 = Result.ok { m5 with bytes := v9 } by
    cases htn : col.type_name <;> rw [htn] at h5 <;> dsimp only at h5 ⊢
    · rw [bind_ok, h5]; exact hjp
    · obtain ⟨s6, h6m, h6r⟩ := h5
      have hlit_t : lift (Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize) [⟨116, by decide⟩, ⟨121, by decide⟩, ⟨112, by decide⟩, ⟨101, by decide⟩])) = .ok (bytes% "type") :=
        congrArg Result.ok (Slice.val_inj rfl)
      rw [hlit_t, bind_ok, h6m, bind_ok, h6r, bind_ok]; exact hjp
  dsimp only [jp]
  have hlit_r : lift (Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize) [⟨114, by decide⟩, ⟨101, by decide⟩, ⟨112, by decide⟩, ⟨101, by decide⟩,
    ⟨97, by decide⟩, ⟨116, by decide⟩, ⟨101, by decide⟩, ⟨100, by decide⟩])) = .ok (bytes% "repeated") :=
    congrArg Result.ok (Slice.val_inj rfl)
  rw [hlit_r, bind_ok, h6, bind_ok]
  have hlit_e : lift (Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize) [⟨101, by decide⟩, ⟨120, by decide⟩, ⟨112, by decide⟩, ⟨108, by decide⟩,
    ⟨105, by decide⟩, ⟨99, by decide⟩, ⟨105, by decide⟩, ⟨116, by decide⟩])) = .ok (bytes% "explicit") :=
    congrArg Result.ok (Slice.val_inj rfl)
  rw [hlit_e, bind_ok, h7, bind_ok]
  have hlit_o : lift (Array.to_slice (Array.make (⟨5, by decide⟩ : Std.Usize) [⟨111, by decide⟩, ⟨110, by decide⟩, ⟨101, by decide⟩, ⟨111, by decide⟩, ⟨102, by decide⟩])) = .ok (bytes% "oneof") :=
    congrArg Result.ok (Slice.val_inj rfl)
  rw [hlit_o, bind_ok, h8, bind_ok, hcl, bind_ok]

private theorem message_step {cat : descriptor.Catalog} (m : server.manifest.Manifest) {pre : Bytes} {items : List Bytes}
    (hst : StateOk cat m) (hs : InSeq pre ⟨91, by decide⟩ items m.bytes.val)
    (msg : descriptor.schema.Message) (hmsg : msg ∈ cat.schema.messages.val)
    (hlive : StorageCost.live cat ≤ Storage.userEnd) (hutf : CatalogUtf8 cat)
    (room : m.bytes.val.length + 240 * StorageCost.message msg + 80 < UScalarTy.Usize.size) :
    ∃ m' obj, server.manifest.Manifest.message m msg = .ok m' ∧
      StateOk cat m' ∧ InSeq pre ⟨91, by decide⟩ (items ++ [obj]) m'.bytes.val ∧ JsonVal 3 obj ∧
      m'.bytes.val.length ≤ m.bytes.val.length + 240 * StorageCost.message msg + 80 := by
  have hmc : StorageCost.message msg = StorageCost.text msg.name + StorageCost.items StorageCost.column msg.fields.val := rfl
  obtain ⟨v1, hopen, hseq1, hl1⟩ := open_inSeq m hs ⟨123, by decide⟩ (.inl rfl) (by omega)
  have hseq1' : InSeq _ ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) v1.val := hseq1
  obtain ⟨v2, h2, hs2, ho2, hl2⟩ := member_lit { m with bytes := v1 } hseq1' (bytes% "name") (by decide) 4 rfl msg.name (hutf.messages msg hmsg).1
    (by dsimp only; unfold StorageCost.text at hmc; omega)
  obtain ⟨v3, h3, hs3, ho3, hl3⟩ := flag_lit { m with bytes := v2 } hs2 (bytes% "mapEntry") (by decide) 8 rfl msg.map_entry
    (by dsimp only at hl2 ⊢; unfold StorageCost.text at hmc; omega)
  have hfl : (bytes% "fields").val.length = 6 := rfl
  obtain ⟨v4, h4, hv4, hl4⟩ := name_inSeq { m with bytes := v3 } hs3 (bytes% "fields") (by decide)
    (by dsimp only at hl2 hl3 ⊢; unfold StorageCost.text at hmc; omega)
  have hp0 := alloc.vec.Vec.push_of_lt v4 ⟨91, by decide⟩ (by dsimp only at hl2 hl3 hl4 ⊢; unfold StorageCost.text at hmc; omega)
  let v5 : Vec Std.U8 := ⟨v4.val ++ [⟨91, by decide⟩], by simp; dsimp only at hl2 hl3 hl4; unfold StorageCost.text at hmc; omega⟩
  have hloop : ∀ (cols : List descriptor.schema.Column) (cur : server.manifest.Manifest) (citems : List Bytes),
      StateOk cat cur → InSeq v4.val ⟨91, by decide⟩ citems cur.bytes.val →
      (∀ x ∈ citems, JsonVal 1 x) →
      (∀ c ∈ cols, c ∈ msg.fields.val) →
      cur.bytes.val.length + 240 * StorageCost.items StorageCost.column cols + 6 < UScalarTy.Usize.size →
      ∃ out more, server.manifest.Manifest.message_loop ⟨cols⟩ cur = .ok out ∧
        StateOk cat out ∧ InSeq v4.val ⟨91, by decide⟩ (citems ++ more) out.bytes.val ∧
        (∀ x ∈ more, JsonVal 1 x) ∧
        out.bytes.val.length ≤ cur.bytes.val.length + 240 * StorageCost.items StorageCost.column cols := by
    intro cols
    induction cols with
    | nil =>
      intro cur citems hstc hseqc _ _ _
      exact ⟨cur, [], by unfold server.manifest.Manifest.message_loop; change iterate _ 1 _ = _; rfl, hstc, by simpa using hseqc, by simp, by simp [StorageCost.items]⟩
    | cons col cols ih =>
      intro cur citems hstc hseqc hallc hsub hrm
      have hcost : StorageCost.items StorageCost.column (col :: cols) =
          1 + StorageCost.column col + StorageCost.items StorageCost.column cols := by simp [StorageCost.items]; omega
      obtain ⟨cur1, cobj, hcol, hst1, hseq1, hjvc, hlcol⟩ :=
        column_step cur hstc hseqc msg hmsg col (hsub col (by simp)) hlive hutf (by omega)
      obtain ⟨out, more, hrun, hsto, hsout, hmore, hlout⟩ := ih cur1 (citems ++ [cobj]) hst1 hseq1
        (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hallc x h1; cases List.mem_singleton.mp h2; exact hjvc)
        (fun c hc => hsub c (by simp [hc])) (by omega)
      refine ⟨out, cobj :: more, ?_, hsto, by simpa [List.append_assoc] using hsout,
        fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hjvc; exact hmore x h2, by omega⟩
      unfold server.manifest.Manifest.message_loop
      change iterate _ (cols.length + 1 + 1) _ = _; rw [iterate]
      simp only [server.manifest.Manifest.message_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hcol]
      exact hrun
  obtain ⟨m6, citems, hrun, hst6, hseq6, hall6, hl6⟩ :=
    hloop msg.fields.val { m with bytes := v5 } [] ⟨hst.numbers, hst.subset⟩ ⟨.inr rfl, by simp, by simp [v5, commas]⟩ (by simp)
      (fun _ h => h) (by simp [v5]; dsimp only at hl2 hl3 hl4; unfold StorageCost.text at hmc; omega)
  rw [List.nil_append] at hseq6
  obtain ⟨v7, arr, hcla, hv7, hjva, hl7⟩ := close_array hseq6 hall6 (by simp [v5] at hl6; dsimp only at hl2 hl3 hl4; unfold StorageCost.text at hmc; omega)
  have hseq7 := entry_finish (P := AnyVal) hs3 (hv7.trans (by rw [hv4])) hjva.2
  obtain ⟨v8, obj, hclo, hv8, hsp, hec, hl8⟩ := close_object hseq7 (h := 2)
    (by intro e he
        simp only [List.append_eq, List.mem_append, List.mem_cons, List.not_mem_nil, false_or, or_false] at he
        rcases he with rfl | (rfl | rfl)
        · exact ho2.deep (by omega)
        · exact ho3.deep (by omega)
        · exact mkEntryOk (by decide) hjva.1 hjva.2)
    (by simp) (by simp [v5] at hl6; dsimp only at hl2 hl3 hl4; unfold StorageCost.text at hmc; omega)
  refine ⟨{ m6 with bytes := v8 }, obj, ?_, ⟨hst6.numbers, hst6.subset⟩,
    inSeq_append hs.1 hs.2.1 hec hv8, ⟨hsp.imp (fun _ _ _ => trivial), hec⟩,
    by simp [v5] at hl6; dsimp only at hl2 hl3 hl4 hl7 hl8 ⊢; unfold StorageCost.text at hmc; omega⟩
  unfold server.manifest.Manifest.message
  simp only [hopen, bind_ok, lift]
  rw [show Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize) [⟨110, by decide⟩, ⟨97, by decide⟩, ⟨109, by decide⟩, ⟨101, by decide⟩]) = (bytes% "name") from Slice.val_inj rfl, h2, bind_ok]
  rw [show Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize) [⟨109, by decide⟩, ⟨97, by decide⟩, ⟨112, by decide⟩, ⟨69, by decide⟩,
    ⟨110, by decide⟩, ⟨116, by decide⟩, ⟨114, by decide⟩, ⟨121, by decide⟩]) = (bytes% "mapEntry") from Slice.val_inj rfl, h3, bind_ok]
  rw [show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨102, by decide⟩, ⟨105, by decide⟩, ⟨101, by decide⟩, ⟨108, by decide⟩,
    ⟨100, by decide⟩, ⟨115, by decide⟩]) = (bytes% "fields") from Slice.val_inj rfl, h4, bind_ok, hp0, bind_ok, core.slice.iter.iter_eq_ok, bind_ok]
  change (server.manifest.Manifest.message_loop ⟨msg.fields.val⟩ { m with bytes := v5 } >>= _) = _
  rw [hrun, bind_ok, hcla, bind_ok, hclo]; rfl

private theorem enumeration_step (m : server.manifest.Manifest) {pre : Bytes} {items : List Bytes}
    (hs : InSeq pre ⟨91, by decide⟩ items m.bytes.val)
    (en : descriptor.schema.Enum)
    (hv : Utf8Valid en.name.bytes.val ∧ ∀ v ∈ en.values.val, Utf8Valid v.1.bytes.val)
    (room : m.bytes.val.length + 64 * StorageCost.enumeration en + 80 < UScalarTy.Usize.size) :
    ∃ v obj, server.manifest.Manifest.enumeration m en = .ok { m with bytes := v } ∧
      InSeq pre ⟨91, by decide⟩ (items ++ [obj]) v.val ∧ JsonVal 3 obj ∧
      v.val.length ≤ m.bytes.val.length + 64 * StorageCost.enumeration en + 80 := by
  have hec_cost : StorageCost.enumeration en = StorageCost.text en.name + StorageCost.items StorageCost.value en.values.val := rfl
  obtain ⟨v1, hopen, hseq1, hl1⟩ := open_inSeq m hs ⟨123, by decide⟩ (.inl rfl) (by omega)
  have hseq1' : InSeq _ ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) v1.val := hseq1
  obtain ⟨v2, h2, hs2, ho2, hl2⟩ := member_lit { m with bytes := v1 } hseq1' (bytes% "name") (by decide) 4 rfl en.name hv.1
    (by dsimp only; unfold StorageCost.text at hec_cost; omega)
  obtain ⟨v3, h3, hs3, ho3, hl3⟩ := flag_lit { m with bytes := v2 } hs2 (bytes% "closed") (by decide) 6 rfl en.closed
    (by dsimp only at hl2 ⊢; unfold StorageCost.text at hec_cost; omega)
  have hvl : (bytes% "values").val.length = 6 := rfl
  obtain ⟨v4, h4, hv4, hl4⟩ := name_inSeq { m with bytes := v3 } hs3 (bytes% "values") (by decide)
    (by dsimp only at hl2 hl3 ⊢; unfold StorageCost.text at hec_cost; omega)
  have hp0 := alloc.vec.Vec.push_of_lt v4 ⟨91, by decide⟩ (by dsimp only at hl2 hl3 hl4 ⊢; unfold StorageCost.text at hec_cost; omega)
  let v5 : Vec Std.U8 := ⟨v4.val ++ [⟨91, by decide⟩], by simp; dsimp only at hl2 hl3 hl4; unfold StorageCost.text at hec_cost; omega⟩
  have hloop : ∀ (vs : List (Str × Std.I32)) (cur : Vec Std.U8) (vitems : List Bytes),
      InSeq v4.val ⟨91, by decide⟩ vitems cur.val →
      (∀ x ∈ vitems, JsonVal 1 x) →
      (∀ v ∈ vs, Utf8Valid v.1.bytes.val) →
      cur.val.length + 64 * StorageCost.items StorageCost.value vs + 6 < UScalarTy.Usize.size →
      ∃ out more, server.manifest.Manifest.enumeration_loop ⟨vs⟩ cur m.reached m.types = .ok (out, m.reached, m.types) ∧
        InSeq v4.val ⟨91, by decide⟩ (vitems ++ more) out.val ∧
        (∀ x ∈ more, JsonVal 1 x) ∧
        out.val.length ≤ cur.val.length + 64 * StorageCost.items StorageCost.value vs := by
    intro vs
    induction vs with
    | nil =>
      intro cur vitems hseqv _ _ _
      exact ⟨cur, [], by unfold server.manifest.Manifest.enumeration_loop; change iterate _ 1 _ = _; rfl, by simpa using hseqv, by simp, by simp [StorageCost.items]⟩
    | cons p vs ih =>
      intro cur vitems hseqv hallv hvv hrm
      have hcost : StorageCost.items StorageCost.value (p :: vs) =
          1 + StorageCost.value p + StorageCost.items StorageCost.value vs := by simp [StorageCost.items]; omega
      have hp1l : StorageCost.value p = p.1.bytes.val.length := rfl
      obtain ⟨va, hop, hseqa, hla⟩ := open_inSeq { m with bytes := cur } hseqv ⟨123, by decide⟩ (.inl rfl) (by dsimp only; omega)
      dsimp only at hla
      have hseqa' : InSeq _ ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) va.val := hseqa
      obtain ⟨vb, hb, hsb, hob, hlb⟩ := member_lit { m with bytes := va } hseqa' (bytes% "name") (by decide) 4 rfl p.1 (hvv p (by simp))
        (by dsimp only; omega)
      dsimp only at hlb
      have hnuml : (bytes% "number").val.length = 6 := rfl
      obtain ⟨vc, hc, hvc, hlc⟩ := name_inSeq { m with bytes := vb } hsb (bytes% "number") (by decide)
        (by dsimp only; omega)
      dsimp only at hlc
      have hdl := ContextJson.decimal_length p.2
      let vd : Vec Std.U8 := ⟨vc.val ++ ContextJson.decimal p.2.val, by simp; omega⟩
      have hd : context.codec.push_i32_decimal vc p.2 = .ok vd := (decimal_adds p.2 vc vd).mpr rfl
      have hsd := entry_finish (P := AnyVal) hsb ((show vd.val = vc.val ++ ContextJson.decimal p.2.val from rfl).trans (by rw [hvc])) (decimal_endsClosed p.2)
      obtain ⟨ve, vobj, hcl, hve, hsp, hec, hle⟩ := close_object hsd (h := 0)
        (by intro e he
            simp only [List.append_eq, List.mem_append, List.mem_cons, List.not_mem_nil, false_or, or_false] at he
            rcases he with rfl | rfl
            · exact hob
            · exact mkEntryOk (by decide) ((integer_spelled p.2).imp (fun _ _ _ => trivial)) (decimal_endsClosed p.2))
        (by simp) (by simp [vd]; omega)
      have hseqe : InSeq v4.val ⟨91, by decide⟩ (vitems ++ [vobj]) ve.val := inSeq_append hseqv.1 hseqv.2.1 hec hve
      have hjv : JsonVal 1 vobj := ⟨hsp.imp (fun _ _ _ => trivial), hec⟩
      obtain ⟨out, more, hrun, hsout, hmore, hlout⟩ := ih ve (vitems ++ [vobj]) hseqe
        (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hallv x h1; cases List.mem_singleton.mp h2; exact hjv)
        (fun q hq => hvv q (by simp [hq])) (by simp [vd] at hle; omega)
      refine ⟨out, vobj :: more, ?_, by simpa [List.append_assoc] using hsout,
        fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hjv; exact hmore x h2,
        by simp [vd] at hle; omega⟩
      unfold server.manifest.Manifest.enumeration_loop
      change iterate _ (vs.length + 1 + 1) _ = _; rw [iterate]
      simp only [server.manifest.Manifest.enumeration_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hop, lift]
      rw [show Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize) [⟨110, by decide⟩, ⟨97, by decide⟩, ⟨109, by decide⟩, ⟨101, by decide⟩]) = (bytes% "name") from Slice.val_inj rfl, hb, bind_ok]
      rw [show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨110, by decide⟩, ⟨117, by decide⟩, ⟨109, by decide⟩, ⟨98, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩]) = (bytes% "number") from Slice.val_inj rfl, hc, bind_ok, hd, bind_ok, hcl, bind_ok]
      exact hrun
  obtain ⟨v6, vitems, hrun, hseq6, hall6, hl6⟩ :=
    hloop en.values.val v5 [] ⟨.inr rfl, by simp, by simp [v5, commas]⟩ (by simp) hv.2
      (by simp [v5]; dsimp only at hl2 hl3 hl4; unfold StorageCost.text at hec_cost; omega)
  rw [List.nil_append] at hseq6
  obtain ⟨v7, arr, hcla, hv7, hjva, hl7⟩ := close_array hseq6 hall6 (by simp [v5] at hl6; dsimp only at hl2 hl3 hl4; unfold StorageCost.text at hec_cost; omega)
  have hseq7 := entry_finish (P := AnyVal) hs3 (hv7.trans (by rw [hv4])) hjva.2
  obtain ⟨v8, obj, hclo, hv8, hsp, hec, hl8⟩ := close_object hseq7 (h := 2)
    (by intro e he
        simp only [List.append_eq, List.mem_append, List.mem_cons, List.not_mem_nil, false_or, or_false] at he
        rcases he with rfl | (rfl | rfl)
        · exact ho2.deep (by omega)
        · exact ho3.deep (by omega)
        · exact mkEntryOk (by decide) hjva.1 hjva.2)
    (by simp) (by simp [v5] at hl6; dsimp only at hl2 hl3 hl4; unfold StorageCost.text at hec_cost; omega)
  refine ⟨v8, obj, ?_, inSeq_append hs.1 hs.2.1 hec hv8, ⟨hsp.imp (fun _ _ _ => trivial), hec⟩,
    by simp [v5] at hl6; dsimp only at hl2 hl3 hl4 hl7 hl8; unfold StorageCost.text at hec_cost; omega⟩
  unfold server.manifest.Manifest.enumeration
  simp only [hopen, bind_ok, lift]
  rw [show Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize) [⟨110, by decide⟩, ⟨97, by decide⟩, ⟨109, by decide⟩, ⟨101, by decide⟩]) = (bytes% "name") from Slice.val_inj rfl, h2, bind_ok]
  rw [show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨99, by decide⟩, ⟨108, by decide⟩, ⟨111, by decide⟩, ⟨115, by decide⟩, ⟨101, by decide⟩, ⟨100, by decide⟩]) = (bytes% "closed") from Slice.val_inj rfl, h3, bind_ok]
  rw [show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨118, by decide⟩, ⟨97, by decide⟩, ⟨108, by decide⟩, ⟨117, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩]) = (bytes% "values") from Slice.val_inj rfl, h4, bind_ok, hp0, bind_ok, core.slice.iter.iter_eq_ok, bind_ok]
  change (server.manifest.Manifest.enumeration_loop ⟨en.values.val⟩ v5 m.reached m.types >>= _) = _
  rw [hrun, bind_ok, hcla, bind_ok, hclo]; rfl

private theorem has_guard_total (methods : Slice descriptor.Method)
    (room : StorageCost.items StorageCost.method methods.val < UScalarTy.Usize.size) :
    ∃ b, server.manifest.has_guard methods = .ok b := by
  have hguards_inner : ∀ (fs : List descriptor.WriteField) (acc : Vec descriptor.Permission),
      acc.val.length + fs.length < UScalarTy.Usize.size →
      ∃ out, descriptor.Shape.guards_loop0_loop0 ⟨fs⟩ acc = .ok out ∧ out.val.length ≤ acc.val.length + fs.length := by
    intro fs
    induction fs with
    | nil => intro acc _; exact ⟨acc, by unfold descriptor.Shape.guards_loop0_loop0; change iterate _ 1 _ = _; rfl, by simp⟩
    | cons f fs ih =>
      intro acc hrm
      cases hg : f.guard with
      | none =>
        obtain ⟨out, hrun, hle⟩ := ih acc (by simp at hrm; omega)
        refine ⟨out, ?_, by simp; omega⟩
        unfold descriptor.Shape.guards_loop0_loop0; change iterate _ (fs.length + 1 + 1) _ = _; rw [iterate]
        simp only [descriptor.Shape.guards_loop0_loop0.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hg]
        exact hrun
      | some g =>
        have hclone : descriptor.Permission.Insts.CoreCloneClone.clone g = .ok g := rfl
        have hlt : acc.val.length + 1 < UScalarTy.Usize.size := by simp at hrm; omega
        have hpush := alloc.vec.Vec.push_of_lt acc g hlt
        obtain ⟨out, hrun, hle⟩ := ih ⟨acc.val ++ [g], by simpa using hlt⟩ (by simp at hrm ⊢; omega)
        refine ⟨out, ?_, by simp at hle ⊢; omega⟩
        unfold descriptor.Shape.guards_loop0_loop0; change iterate _ (fs.length + 1 + 1) _ = _; rw [iterate]
        simp only [descriptor.Shape.guards_loop0_loop0.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hg, hclone, hpush]
        exact hrun
  have hguards_outer : ∀ (rows : List (Vec descriptor.WriteField)) (acc : Vec descriptor.Permission),
      acc.val.length + StorageCost.items StorageCost.rowCost rows < UScalarTy.Usize.size →
      ∃ out, descriptor.Shape.guards_loop0 ⟨rows⟩ acc = .ok out := by
    intro rows
    induction rows with
    | nil => intro acc _; exact ⟨acc, by unfold descriptor.Shape.guards_loop0; change iterate _ 1 _ = _; rfl⟩
    | cons row rows ih =>
      intro acc hrm
      have hcost : StorageCost.items StorageCost.rowCost (row :: rows) =
          1 + StorageCost.rowCost row + StorageCost.items StorageCost.rowCost rows := by simp [StorageCost.items]; omega
      have hrow_le : row.val.length ≤ StorageCost.rowCost row := by simp [StorageCost.rowCost, StorageCost.items]
      obtain ⟨acc1, h1, hl1⟩ := hguards_inner row.val acc (by omega)
      obtain ⟨out, h2⟩ := ih acc1 (by omega)
      refine ⟨out, ?_⟩
      unfold descriptor.Shape.guards_loop0; change iterate _ (rows.length + 1 + 1) _ = _; rw [iterate]
      have hdv : row.deref.val = row.val := rfl
      simp only [descriptor.Shape.guards_loop0.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
        core.slice.iter.iter_eq_ok]
      rw [hdv, h1, bind_ok]
      exact h2
  have hloop : ∀ (ms : List descriptor.Method),
      StorageCost.items StorageCost.method ms < UScalarTy.Usize.size →
      ∃ b, server.manifest.has_guard_loop ⟨ms⟩ = .ok b := by
    intro ms
    induction ms with
    | nil => intro _; exact ⟨false, by unfold server.manifest.has_guard_loop; change iterate _ 1 _ = _; rfl⟩
    | cons meth ms ih =>
      intro hrm
      have hcost : StorageCost.items StorageCost.method (meth :: ms) =
          1 + StorageCost.method meth + StorageCost.items StorageCost.method ms := by simp [StorageCost.items]; omega
      obtain ⟨b, hb⟩ := ih (by omega)
      cases hw : meth.writer with
      | none =>
        refine ⟨b, ?_⟩
        unfold server.manifest.has_guard_loop; change iterate _ (ms.length + 1 + 1) _ = _; rw [iterate]
        simp only [server.manifest.has_guard_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hw]
        exact hb
      | some w =>
        have hwl : StorageCost.items StorageCost.rowCost w.shape.messages.val ≤ StorageCost.method meth := by
          have h1 : StorageCost.optional StorageCost.writerCost meth.writer = StorageCost.writerCost w := by rw [hw]; rfl
          unfold StorageCost.method StorageCost.writerCost at *; omega
        obtain ⟨gs, hgs⟩ := hguards_outer w.shape.messages.val (Vec.new _) (by simp; omega)
        have hshape : descriptor.Shape.guards w.shape = .ok gs := by
          simp only [descriptor.Shape.guards, core.slice.iter.iter_eq_ok, bind_ok]
          exact hgs
        obtain ⟨emp, hemp⟩ : ∃ emp, alloc.vec.Vec.is_empty gs = .ok emp := ⟨_, rfl⟩
        cases emp
        · refine ⟨true, ?_⟩
          unfold server.manifest.has_guard_loop; change iterate _ (ms.length + 1 + 1) _ = _; rw [iterate]
          simp only [server.manifest.has_guard_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
            hw, hshape, hemp, Bool.false_eq_true, ↓reduceIte]
        · refine ⟨b, ?_⟩
          unfold server.manifest.has_guard_loop; change iterate _ (ms.length + 1 + 1) _ = _; rw [iterate]
          simp only [server.manifest.has_guard_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
            hw, hshape, hemp, ↓reduceIte]
          exact hb
  unfold server.manifest.has_guard
  exact hloop methods.val room

/-! ## The six outer `is_full()` sections -/

/-- Uniform byte cap across `Manifest::write` (well under `UScalarTy.Usize.size`). -/
private def cap (cat : descriptor.Catalog) (tag : Str) : Nat :=
  67108864 + 1024 * (StorageCost.live cat + cat.selected.bytes.val.length + tag.bytes.val.length) + 8192

private theorem cap_lt_usize {cat : descriptor.Catalog} {tag : Str}
    (hlive : StorageCost.live cat ≤ Storage.userEnd)
    (hsel : cat.selected.bytes.val.length ≤ Storage.userEnd)
    (htag : tag.bytes.val.length ≤ 1024) :
    cap cat tag + 4096 < UScalarTy.Usize.size := by
  have hbig : 67108864 + 1024 * (Storage.userEnd + Storage.userEnd + 1024) + 12288 < UScalarTy.Usize.size := by decide
  unfold cap; omega

private theorem is_full_eq (m : server.manifest.Manifest) :
    server.manifest.Manifest.is_full m = .ok (decide (m.bytes.val.length > 67108864)) := by
  unfold server.manifest.Manifest.is_full server.manifest.max_bytes
  simp only [bind_ok]
  change Result.ok (decide ((alloc.vec.Vec.len m.bytes).val > 67108864)) = _
  rw [alloc.vec.Vec.len_val]

private theorem resources_section {cat : descriptor.Catalog} {tag : Str} (m : server.manifest.Manifest)
    {pre : Bytes} {es : List Entry} {slack : Nat}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (hlive : StorageCost.live cat ≤ Storage.userEnd)
    (hsel : cat.selected.bytes.val.length ≤ Storage.userEnd)
    (htag : tag.bytes.val.length ≤ 1024) (hutf : CatalogUtf8 cat)
    (hcap : m.bytes.val.length ≤ cap cat tag - slack) (hsl : 100 ≤ slack ∧ slack ≤ 1000) :
    ∃ v val, server.manifest.Manifest.resources m cat.resources.deref = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "resources").val val AnyVal]).map Entry.spell) v.val ∧
      EntryOk 6 ⟨(bytes% "resources").val, val, AnyVal⟩ ∧
      v.val.length ≤ cap cat tag - (slack - 40) := by
  have hlt := cap_lt_usize hlive hsel htag
  have hcap_ge : 10000 ≤ cap cat tag := by unfold cap; omega
  have hkrl : (bytes% "resources").val.length = 9 := rfl
  obtain ⟨v1, hname, hv1, hl1⟩ := name_inSeq m hs (bytes% "resources") (by decide) (by omega)
  obtain ⟨v2, hp0, hv2⟩ : ∃ v2 : Vec Std.U8, alloc.vec.Vec.push v1 ⟨91, by decide⟩ = .ok v2 ∧ v2.val = v1.val ++ [⟨91, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v1 ⟨91, by decide⟩ (by omega), rfl⟩
  have hloop : ∀ (rs : List descriptor.Resource) (cur : Vec Std.U8) (items : List Bytes),
      InSeq v1.val ⟨91, by decide⟩ items cur.val → (∀ x ∈ items, JsonVal 2 x) →
      (∀ r ∈ rs, r ∈ cat.resources.val) → cur.val.length ≤ cap cat tag - (slack - 20) →
      ∃ out more, server.manifest.Manifest.resources_loop ⟨rs⟩ cur m.reached m.types = .ok (out, m.reached, m.types) ∧
        InSeq v1.val ⟨91, by decide⟩ (items ++ more) out.val ∧ (∀ x ∈ more, JsonVal 2 x) ∧
        out.val.length ≤ cap cat tag - (slack - 20) := by
    intro rs
    induction rs with
    | nil =>
      intro cur items hseq _ _ hle
      exact ⟨cur, [], by unfold server.manifest.Manifest.resources_loop; change iterate _ 1 _ = _; rfl, by simpa using hseq, by simp, hle⟩
    | cons r rs ih =>
      intro cur items hseq hall hsub hle
      by_cases hfull : cur.val.length > 67108864
      · have hbody : server.manifest.Manifest.resources_loop.body ⟨r :: rs⟩ cur m.reached m.types =
            .ok (.done (cur, m.reached, m.types)) := by
          simp only [server.manifest.Manifest.resources_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
            is_full_eq, decide_eq_true hfull, ↓reduceIte]
        refine ⟨cur, [], ?_, by simpa using hseq, by simp, hle⟩
        unfold server.manifest.Manifest.resources_loop; change iterate _ (rs.length + 1 + 1) _ = _; rw [iterate]
        dsimp only; rw [hbody]
      · have hcur : cur.val.length ≤ 67108864 := by omega
        have hr_mem : r ∈ cat.resources.val := hsub r (by simp)
        have hr_le : StorageCost.resource r ≤ StorageCost.live cat := by
          have h1 : StorageCost.resource r ≤ (cat.resources.val.map StorageCost.resource).sum :=
            mem_le_sum (List.mem_map_of_mem hr_mem)
          unfold StorageCost.live StorageCost.items; omega
        have hrc : StorageCost.resource r = StorageCost.text r.resource_type + StorageCost.text r.plural +
            StorageCost.text r.message + StorageCost.text r.service + StorageCost.text r.noun +
            StorageCost.text r.name_field + StorageCost.domainCost r.patterns := rfl
        have hdp : StorageCost.domainCost r.patterns.deref = StorageCost.domainCost r.patterns := rfl
        have hrt_le : r.resource_type.bytes.val.length ≤ StorageCost.resource r := by unfold StorageCost.text at hrc; omega
        have hpl_le : r.plural.bytes.val.length ≤ StorageCost.resource r := by unfold StorageCost.text at hrc; omega
        have hpat_le : StorageCost.domainCost r.patterns.deref ≤ StorageCost.resource r := by rw [hdp]; omega
        obtain ⟨hrt, hpl, hpat⟩ := hutf.resources r hr_mem
        obtain ⟨va, hop, hseqa, hla⟩ := open_inSeq { m with bytes := cur } hseq ⟨123, by decide⟩ (.inl rfl) (by dsimp only; unfold cap at hlt; omega)
        dsimp only at hla
        have hseqa' : InSeq _ ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) va.val := hseqa
        obtain ⟨vb, hb, hsb, hob, hlb⟩ := member_lit { m with bytes := va } hseqa' (bytes% "type") (by decide) 4 rfl r.resource_type hrt
          (by dsimp only; unfold cap at hlt; omega)
        dsimp only at hlb
        obtain ⟨vc, hc, hsc, hoc, hlc⟩ := member_lit { m with bytes := vb } hsb (bytes% "plural") (by decide) 6 rfl r.plural hpl
          (by dsimp only; unfold cap at hlt; omega)
        dsimp only at hlc
        obtain ⟨vd, pval, hd, hsd, hod, hld⟩ := patterns_step { m with bytes := vc } hsc r.patterns.deref hpat
          (by dsimp only; unfold cap at hlt; omega)
        dsimp only at hld
        obtain ⟨ve, obj, hcl, hve, hsp, hec, hle_e⟩ := close_object hsd (h := 1)
          (by intro e he
              simp only [List.append_eq, List.mem_append, List.mem_cons, List.not_mem_nil, false_or, or_false] at he
              rcases he with rfl | (rfl | rfl)
              · exact hob.deep (by omega)
              · exact hoc.deep (by omega)
              · exact hod)
          (by simp) (by unfold cap at hlt; omega)
        have hve_cap : ve.val.length ≤ cap cat tag - (slack - 20) := by unfold cap; omega
        have hjv : JsonVal 2 obj := ⟨hsp.imp (fun _ _ _ => trivial), hec⟩
        obtain ⟨out, more, hrun, hsout, hmore, hlout⟩ := ih ve (items ++ [obj]) (inSeq_append hseq.1 hseq.2.1 hec (by simpa [List.append_assoc] using hve))
          (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hall x h1; cases List.mem_singleton.mp h2; exact hjv)
          (fun x hx => hsub x (by simp [hx])) hve_cap
        have hbody : server.manifest.Manifest.resources_loop.body ⟨r :: rs⟩ cur m.reached m.types =
            .ok (.cont (⟨rs⟩, ve, m.reached, m.types)) := by
          simp only [server.manifest.Manifest.resources_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
            is_full_eq, decide_eq_false hfull, Bool.false_eq_true, ↓reduceIte, hop, lift]
          rw [show Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize) [⟨116, by decide⟩, ⟨121, by decide⟩, ⟨112, by decide⟩, ⟨101, by decide⟩]) = (bytes% "type") from Slice.val_inj rfl, hb, bind_ok]
          rw [show Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [⟨112, by decide⟩, ⟨108, by decide⟩, ⟨117, by decide⟩, ⟨114, by decide⟩, ⟨97, by decide⟩, ⟨108, by decide⟩]) = (bytes% "plural") from Slice.val_inj rfl, hc, bind_ok, hd, bind_ok, hcl]
          rfl
        refine ⟨out, obj :: more, ?_, by simpa [List.append_assoc] using hsout,
          fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hjv; exact hmore x h2, hlout⟩
        unfold server.manifest.Manifest.resources_loop; change iterate _ (rs.length + 1 + 1) _ = _; rw [iterate]
        dsimp only; rw [hbody]; exact hrun
  obtain ⟨v3, items, hrun, hseq3, hall3, hl3⟩ :=
    hloop cat.resources.val v2 [] ⟨.inr rfl, by simp, by simp [hv2, commas]⟩ (by simp) (fun _ h => h)
      (by rw [hv2]; simp; omega)
  rw [List.nil_append] at hseq3
  obtain ⟨v4, arr, hcl, hv4, hjv, hl4⟩ := close_array hseq3 hall3 (by omega)
  refine ⟨v4, arr, ?_, entry_finish hs (by rw [hv4, hv1]) hjv.2, mkEntryOk (by decide) (hjv.1.deep (by omega)) hjv.2, by omega⟩
  have hd : cat.resources.deref.val = cat.resources.val := rfl
  unfold server.manifest.Manifest.resources
  simp only [lift, bind_ok]
  rw [show Array.to_slice (Array.make (⟨9, by decide⟩ : Std.Usize) [⟨114, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨111, by decide⟩,
    ⟨117, by decide⟩, ⟨114, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩]) = (bytes% "resources") from Slice.val_inj rfl,
    hname, bind_ok, hp0, bind_ok, core.slice.iter.iter_eq_ok, bind_ok, hd, hrun, bind_ok, hcl]; rfl

private theorem keys_section {cat : descriptor.Catalog} {tag : Str} (m : server.manifest.Manifest)
    {pre : Bytes} {es : List Entry} {slack : Nat}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (hlive : StorageCost.live cat ≤ Storage.userEnd)
    (hsel : cat.selected.bytes.val.length ≤ Storage.userEnd)
    (htag : tag.bytes.val.length ≤ 1024) (hutf : CatalogUtf8 cat)
    (hcap : m.bytes.val.length ≤ cap cat tag - slack) (hsl : 100 ≤ slack ∧ slack ≤ 1000) :
    ∃ v val, server.manifest.Manifest.keys m cat.keys.deref = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "keys").val val AnyVal]).map Entry.spell) v.val ∧
      EntryOk 6 ⟨(bytes% "keys").val, val, AnyVal⟩ ∧
      v.val.length ≤ cap cat tag - (slack - 40) := by
  have hlt := cap_lt_usize hlive hsel htag
  have hcap_ge : 10000 ≤ cap cat tag := by unfold cap; omega
  have hkkl : (bytes% "keys").val.length = 4 := rfl
  obtain ⟨v1, hname, hv1, hl1⟩ := name_inSeq m hs (bytes% "keys") (by decide) (by omega)
  obtain ⟨v2, hp0, hv2⟩ : ∃ v2 : Vec Std.U8, alloc.vec.Vec.push v1 ⟨91, by decide⟩ = .ok v2 ∧ v2.val = v1.val ++ [⟨91, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v1 ⟨91, by decide⟩ (by omega), rfl⟩
  have hloop : ∀ (ks : List descriptor.Key) (cur : Vec Std.U8) (items : List Bytes),
      InSeq v1.val ⟨91, by decide⟩ items cur.val → (∀ x ∈ items, JsonVal 2 x) →
      (∀ key ∈ ks, key ∈ cat.keys.val) → cur.val.length ≤ cap cat tag - (slack - 20) →
      ∃ out more, server.manifest.Manifest.keys_loop ⟨ks⟩ cur m.reached m.types = .ok (out, m.reached, m.types) ∧
        InSeq v1.val ⟨91, by decide⟩ (items ++ more) out.val ∧ (∀ x ∈ more, JsonVal 2 x) ∧
        out.val.length ≤ cap cat tag - (slack - 20) := by
    intro ks
    induction ks with
    | nil =>
      intro cur items hseq _ _ hle
      exact ⟨cur, [], by unfold server.manifest.Manifest.keys_loop; change iterate _ 1 _ = _; rfl, by simpa using hseq, by simp, hle⟩
    | cons key ks ih =>
      intro cur items hseq hall hsub hle
      by_cases hfull : cur.val.length > 67108864
      · have hbody : server.manifest.Manifest.keys_loop.body ⟨key :: ks⟩ cur m.reached m.types =
            .ok (.done (cur, m.reached, m.types)) := by
          simp only [server.manifest.Manifest.keys_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
            is_full_eq, decide_eq_true hfull, ↓reduceIte]
        refine ⟨cur, [], ?_, by simpa using hseq, by simp, hle⟩
        unfold server.manifest.Manifest.keys_loop; change iterate _ (ks.length + 1 + 1) _ = _; rw [iterate]
        dsimp only; rw [hbody]
      · have hcur : cur.val.length ≤ 67108864 := by omega
        have hk_mem : key ∈ cat.keys.val := hsub key (by simp)
        have hk_le : StorageCost.key key ≤ StorageCost.live cat := by
          have h1 : StorageCost.key key ≤ (cat.keys.val.map StorageCost.key).sum :=
            mem_le_sum (List.mem_map_of_mem hk_mem)
          unfold StorageCost.live StorageCost.items; omega
        have hkc : StorageCost.key key = StorageCost.perm key.permission + StorageCost.domainCost key.patterns := rfl
        have hdp : StorageCost.domainCost key.patterns.deref = StorageCost.domainCost key.patterns := rfl
        obtain ⟨hpk, hprt, hpop, hpat⟩ := hutf.keys key hk_mem
        obtain ⟨va, hop, hseqa, hla⟩ := open_inSeq { m with bytes := cur } hseq ⟨123, by decide⟩ (.inl rfl) (by dsimp only; unfold cap at hlt; omega)
        dsimp only at hla
        have hseqa' : InSeq _ ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) va.val := hseqa
        obtain ⟨vb, pEs, hb, hsb, hob, hplen, hlb⟩ := permission_step { m with bytes := va } hseqa' key.permission ⟨hpk, hprt, hpop⟩
          (by dsimp only; unfold cap at hlt; omega)
        dsimp only at hlb
        obtain ⟨vc, pval, hc, hsc, hoc, hlc⟩ := patterns_step { m with bytes := vb } hsb key.patterns.deref hpat
          (by rw [hdp]; dsimp only; unfold cap at hlt; omega)
        rw [hdp] at hlc; dsimp only at hlc
        cases pEs with
        | nil => simp at hplen
        | cons e0 pEs' =>
          obtain ⟨vd, obj, hcl, hvd, hsp, hec, hld⟩ := close_object hsc (h := 1)
            (by intro e he
                simp only [List.append_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | (h1 | rfl)
                · exact (hob _ (by simp)).deep (by omega)
                · exact (hob e (by simp [h1])).deep (by omega)
                · exact hoc)
            (by simp at hplen ⊢; omega) (by unfold cap at hlt; omega)
          have hvd_cap : vd.val.length ≤ cap cat tag - (slack - 20) := by unfold cap; omega
          have hjv : JsonVal 2 obj := ⟨hsp.imp (fun _ _ _ => trivial), hec⟩
          obtain ⟨out, more, hrun, hsout, hmore, hlout⟩ := ih vd (items ++ [obj]) (inSeq_append hseq.1 hseq.2.1 hec (by simpa [List.append_assoc] using hvd))
            (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hall x h1; cases List.mem_singleton.mp h2; exact hjv)
            (fun x hx => hsub x (by simp [hx])) hvd_cap
          have hbody : server.manifest.Manifest.keys_loop.body ⟨key :: ks⟩ cur m.reached m.types =
              .ok (.cont (⟨ks⟩, vd, m.reached, m.types)) := by
            simp only [server.manifest.Manifest.keys_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
              is_full_eq, decide_eq_false hfull, Bool.false_eq_true, ↓reduceIte, hop, hb, hc, hcl]
          refine ⟨out, obj :: more, ?_, by simpa [List.append_assoc] using hsout,
            fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hjv; exact hmore x h2, hlout⟩
          unfold server.manifest.Manifest.keys_loop; change iterate _ (ks.length + 1 + 1) _ = _; rw [iterate]
          dsimp only; rw [hbody]; exact hrun
  obtain ⟨v3, items, hrun, hseq3, hall3, hl3⟩ :=
    hloop cat.keys.val v2 [] ⟨.inr rfl, by simp, by simp [hv2, commas]⟩ (by simp) (fun _ h => h)
      (by rw [hv2]; simp; omega)
  rw [List.nil_append] at hseq3
  obtain ⟨v4, arr, hcl, hv4, hjv, hl4⟩ := close_array hseq3 hall3 (by omega)
  refine ⟨v4, arr, ?_, entry_finish hs (by rw [hv4, hv1]) hjv.2, mkEntryOk (by decide) (hjv.1.deep (by omega)) hjv.2, by omega⟩
  have hd : cat.keys.deref.val = cat.keys.val := rfl
  unfold server.manifest.Manifest.keys
  simp only [lift, bind_ok]
  rw [show Array.to_slice (Array.make (⟨4, by decide⟩ : Std.Usize) [⟨107, by decide⟩, ⟨101, by decide⟩, ⟨121, by decide⟩, ⟨115, by decide⟩]) = (bytes% "keys") from Slice.val_inj rfl,
    hname, bind_ok, hp0, bind_ok, core.slice.iter.iter_eq_ok, bind_ok, hd, hrun, bind_ok, hcl]; rfl

private theorem methods_section {cat : descriptor.Catalog} {tag : Str} (m : server.manifest.Manifest)
    {pre : Bytes} {es : List Entry} {slack : Nat}
    (hst : StateOk cat m) (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (hlive : StorageCost.live cat ≤ Storage.userEnd)
    (hsel : cat.selected.bytes.val.length ≤ Storage.userEnd)
    (htag : tag.bytes.val.length ≤ 1024) (hutf : CatalogUtf8 cat)
    (hcap : m.bytes.val.length ≤ cap cat tag - slack) (hsl : 100 ≤ slack ∧ slack ≤ 1000) :
    ∃ m' val, server.manifest.Manifest.methods m cat.methods.deref cat.resources.deref = .ok m' ∧
      StateOk cat m' ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "methods").val val AnyVal]).map Entry.spell) m'.bytes.val ∧
      EntryOk 6 ⟨(bytes% "methods").val, val, AnyVal⟩ ∧
      m'.bytes.val.length ≤ cap cat tag - (slack - 40) := by
  have hlt := cap_lt_usize hlive hsel htag
  have hcap_ge : 10000 ≤ cap cat tag := by unfold cap; omega
  have hkml : (bytes% "methods").val.length = 7 := rfl
  obtain ⟨v1, hname, hv1, hl1⟩ := name_inSeq m hs (bytes% "methods") (by decide) (by omega)
  obtain ⟨v2, hp0, hv2⟩ : ∃ v2 : Vec Std.U8, alloc.vec.Vec.push v1 ⟨91, by decide⟩ = .ok v2 ∧ v2.val = v1.val ++ [⟨91, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v1 ⟨91, by decide⟩ (by omega), rfl⟩
  have hloop : ∀ (ms : List descriptor.Method) (cur : server.manifest.Manifest) (items : List Bytes),
      StateOk cat cur → InSeq v1.val ⟨91, by decide⟩ items cur.bytes.val → (∀ x ∈ items, JsonVal 5 x) →
      (∀ meth ∈ ms, meth ∈ cat.methods.val) → cur.bytes.val.length ≤ cap cat tag - (slack - 20) →
      ∃ out more, server.manifest.Manifest.methods_loop ⟨ms⟩ cur cat.resources.deref = .ok out ∧
        StateOk cat out ∧ InSeq v1.val ⟨91, by decide⟩ (items ++ more) out.bytes.val ∧ (∀ x ∈ more, JsonVal 5 x) ∧
        out.bytes.val.length ≤ cap cat tag - (slack - 20) := by
    intro ms
    induction ms with
    | nil =>
      intro cur items hstc hseq _ _ hle
      exact ⟨cur, [], by unfold server.manifest.Manifest.methods_loop; change iterate _ 1 _ = _; rfl, hstc, by simpa using hseq, by simp, hle⟩
    | cons meth ms ih =>
      intro cur items hstc hseq hall hsub hle
      by_cases hfull : cur.bytes.val.length > 67108864
      · have hbody : server.manifest.Manifest.methods_loop.body cat.resources.deref ⟨meth :: ms⟩ cur =
            .ok (.done cur) := by
          simp only [server.manifest.Manifest.methods_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
            is_full_eq, decide_eq_true hfull, ↓reduceIte]
        refine ⟨cur, [], ?_, hstc, by simpa using hseq, by simp, hle⟩
        unfold server.manifest.Manifest.methods_loop; change iterate _ (ms.length + 1 + 1) _ = _; rw [iterate]
        dsimp only; rw [hbody]
      · have hcur : cur.bytes.val.length ≤ 67108864 := by omega
        have hm_mem : meth ∈ cat.methods.val := hsub meth (by simp)
        have hm_le : StorageCost.method meth ≤ StorageCost.live cat := by
          have h1 : StorageCost.method meth ≤ (cat.methods.val.map StorageCost.method).sum :=
            mem_le_sum (List.mem_map_of_mem hm_mem)
          unfold StorageCost.live StorageCost.items; omega
        have hr_le : StorageCost.items StorageCost.resource cat.resources.val ≤ StorageCost.live cat := by
          unfold StorageCost.live; omega
        obtain ⟨cur1, obj, hmeth, hst1, hseq1, hjv, hl1⟩ :=
          method_step cur hstc hseq meth hm_mem hlive hutf (by unfold cap at hlt; omega)
        have hcur1_cap : cur1.bytes.val.length ≤ cap cat tag - (slack - 20) := by unfold cap; omega
        obtain ⟨out, more, hrun, hsto, hsout, hmore, hlout⟩ := ih cur1 (items ++ [obj]) hst1 hseq1
          (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hall x h1; cases List.mem_singleton.mp h2; exact hjv)
          (fun x hx => hsub x (by simp [hx])) hcur1_cap
        have hbody : server.manifest.Manifest.methods_loop.body cat.resources.deref ⟨meth :: ms⟩ cur =
            .ok (.cont (⟨ms⟩, cur1)) := by
          simp only [server.manifest.Manifest.methods_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
            is_full_eq, decide_eq_false hfull, Bool.false_eq_true, ↓reduceIte, hmeth]
        refine ⟨out, obj :: more, ?_, hsto, by simpa [List.append_assoc] using hsout,
          fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hjv; exact hmore x h2, hlout⟩
        unfold server.manifest.Manifest.methods_loop; change iterate _ (ms.length + 1 + 1) _ = _; rw [iterate]
        dsimp only; rw [hbody]; exact hrun
  obtain ⟨m3, items, hrun, hst3, hseq3, hall3, hl3⟩ :=
    hloop cat.methods.val { m with bytes := v2 } [] ⟨hst.numbers, hst.subset⟩ ⟨.inr rfl, by simp, by simp [hv2, commas]⟩ (by simp)
      (fun _ h => h) (by dsimp only; rw [hv2]; simp; omega)
  rw [List.nil_append] at hseq3
  obtain ⟨v4, arr, hcl, hv4, hjv, hl4⟩ := close_array hseq3 hall3 (by omega)
  refine ⟨{ m3 with bytes := v4 }, arr, ?_, ⟨hst3.numbers, hst3.subset⟩,
    entry_finish hs (by rw [hv4, hv1]) hjv.2, mkEntryOk (by decide) hjv.1 hjv.2, by dsimp only; omega⟩
  have hd : cat.methods.deref.val = cat.methods.val := rfl
  unfold server.manifest.Manifest.methods
  simp only [lift, bind_ok]
  rw [show Array.to_slice (Array.make (⟨7, by decide⟩ : Std.Usize) [⟨109, by decide⟩, ⟨101, by decide⟩, ⟨116, by decide⟩, ⟨104, by decide⟩,
    ⟨111, by decide⟩, ⟨100, by decide⟩, ⟨115, by decide⟩]) = (bytes% "methods") from Slice.val_inj rfl,
    hname, bind_ok, hp0, bind_ok, core.slice.iter.iter_eq_ok, bind_ok, hd, hrun, bind_ok, hcl]; rfl

private theorem messages_section {cat : descriptor.Catalog} {tag : Str} (m : server.manifest.Manifest)
    {pre : Bytes} {es : List Entry} {slack : Nat}
    (hst : StateOk cat m) (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (hidx : NameTables.Indexed cat.schema)
    (hlive : StorageCost.live cat ≤ Storage.userEnd)
    (hsel : cat.selected.bytes.val.length ≤ Storage.userEnd)
    (htag : tag.bytes.val.length ≤ 1024) (hutf : CatalogUtf8 cat)
    (hcap : m.bytes.val.length ≤ cap cat tag - slack) (hsl : 100 ≤ slack ∧ slack ≤ 1000) :
    ∃ m' val, server.manifest.Manifest.messages m cat.schema = .ok m' ∧
      StateOk cat m' ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "messages").val val AnyVal]).map Entry.spell) m'.bytes.val ∧
      EntryOk 6 ⟨(bytes% "messages").val, val, AnyVal⟩ ∧
      m'.bytes.val.length ≤ cap cat tag - (slack - 40) := by
  have hlt := cap_lt_usize hlive hsel htag
  have hcap_ge : 10000 ≤ cap cat tag := by unfold cap; omega
  have hpool := pool_length_le cat
  have hkml : (bytes% "messages").val.length = 8 := rfl
  obtain ⟨v1, hname, hv1, hl1⟩ := name_inSeq m hs (bytes% "messages") (by decide) (by omega)
  obtain ⟨v2, hp0, hv2⟩ : ∃ v2 : Vec Std.U8, alloc.vec.Vec.push v1 ⟨91, by decide⟩ = .ok v2 ∧ v2.val = v1.val ++ [⟨91, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v1 ⟨91, by decide⟩ (by omega), rfl⟩
  let body := fun (s : server.manifest.Manifest × Std.Usize) =>
    server.manifest.Manifest.messages_loop.body cat.schema s.1 s.2
  have hiter : ∀ (rem : Nat) (fuel : Nat) (cur : server.manifest.Manifest) (i : Std.Usize) (items : List Bytes),
      (Pool cat).length - i.val ≤ rem → rem < fuel →
      StateOk cat cur → InSeq v1.val ⟨91, by decide⟩ items cur.bytes.val → (∀ x ∈ items, JsonVal 3 x) →
      cur.bytes.val.length ≤ cap cat tag - (slack - 20) →
      ∃ out more, iterate body fuel (cur, i) = .ok (out.bytes, out.reached, out.types) ∧
        StateOk cat out ∧ InSeq v1.val ⟨91, by decide⟩ (items ++ more) out.bytes.val ∧ (∀ x ∈ more, JsonVal 3 x) ∧
        out.bytes.val.length ≤ cap cat tag - (slack - 20) := by
    intro rem
    induction rem with
    | zero =>
      intro fuel cur i items hrem hfuel hstc hseq hall hle
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      have hlen := hstc.types_le
      have hnotlt : ¬ i < alloc.vec.Vec.len cur.types := by
        change ¬ i.val < (alloc.vec.Vec.len cur.types).val; rw [alloc.vec.Vec.len_val]; omega
      have hbody : body (cur, i) = .ok (.done (cur.bytes, cur.reached, cur.types)) := by
        simp only [body, server.manifest.Manifest.messages_loop.body, hnotlt, ↓reduceIte]
      refine ⟨cur, [], ?_, hstc, by simpa using hseq, by simp, hle⟩
      rw [iterate, hbody]
    | succ rem ih =>
      intro fuel cur i items hrem hfuel hstc hseq hall hle
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      by_cases hilt : i < alloc.vec.Vec.len cur.types
      · have hilt' : i.val < cur.types.val.length := by
          have h1 : i.val < (alloc.vec.Vec.len cur.types).val := hilt
          rwa [alloc.vec.Vec.len_val] at h1
        by_cases hfull : cur.bytes.val.length > 67108864
        · have hbody : body (cur, i) = .ok (.done (cur.bytes, cur.reached, cur.types)) := by
            simp only [body, server.manifest.Manifest.messages_loop.body, hilt, ↓reduceIte,
              is_full_eq, decide_eq_true hfull, bind_ok]
          refine ⟨cur, [], ?_, hstc, by simpa using hseq, by simp, hle⟩
          rw [iterate, hbody]
        · have hcur : cur.bytes.val.length ≤ 67108864 := by omega
          have hlen := hstc.types_le
          have hidx_ok := SchemaRules.index_known (v := cur.types) (i := i) (x := cur.types.val[i.val]) (List.getElem?_eq_getElem hilt')
          obtain ⟨opt, hmsg_find, hlook⟩ := NameTables.message hidx cur.types.val[i.val]
          have hbig : Storage.userEnd + 2 < UScalarTy.Usize.size := by decide
          have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ :=
            UScalar.add_eq_ok_iff.mpr rfl
          cases opt with
          | none =>
            obtain ⟨out, more, hrun, hsto, hsout, hmore, hlout⟩ :=
              ih f' cur ⟨i.val + 1, by omega⟩ items (by dsimp only; omega) (by omega) hstc hseq hall hle
            have hbody : body (cur, i) = .ok (.cont (cur, ⟨i.val + 1, by omega⟩)) := by
              simp only [body, server.manifest.Manifest.messages_loop.body, hilt, ↓reduceIte,
                is_full_eq, decide_eq_false hfull, Bool.false_eq_true, bind_ok, hidx_ok,
                alloc.string.String.clone, alloc.string.String.deref, alloc.string.String.as_str, hmsg_find, hnext]
            refine ⟨out, more, ?_, hsto, hsout, hmore, hlout⟩
            rw [iterate, hbody]; exact hrun
          | some msg =>
            have hmsg_mem : msg ∈ cat.schema.messages.val := Scan.First.mem (by unfold Scan.Lookup at hlook; exact hlook)
            have hmsg_le : StorageCost.message msg ≤ StorageCost.live cat := by
              have h1 : StorageCost.message msg ≤ (cat.schema.messages.val.map StorageCost.message).sum :=
                mem_le_sum (List.mem_map_of_mem hmsg_mem)
              unfold StorageCost.live StorageCost.types StorageCost.items; omega
            obtain ⟨cur1, obj, hmsg_run, hst1, hseq1, hjv, hl1⟩ :=
              message_step cur hstc hseq msg hmsg_mem hlive hutf (by unfold cap at hlt; omega)
            have hcur1_cap : cur1.bytes.val.length ≤ cap cat tag - (slack - 20) := by unfold cap; omega
            obtain ⟨out, more, hrun, hsto, hsout, hmore, hlout⟩ :=
              ih f' cur1 ⟨i.val + 1, by omega⟩ (items ++ [obj]) (by dsimp only; omega) (by omega) hst1 hseq1
                (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hall x h1; cases List.mem_singleton.mp h2; exact hjv)
                hcur1_cap
            have hbody : body (cur, i) = .ok (.cont (cur1, ⟨i.val + 1, by omega⟩)) := by
              simp only [body, server.manifest.Manifest.messages_loop.body, hilt, ↓reduceIte,
                is_full_eq, decide_eq_false hfull, Bool.false_eq_true, bind_ok, hidx_ok,
                alloc.string.String.clone, alloc.string.String.deref, alloc.string.String.as_str, hmsg_find, hmsg_run, hnext]
            refine ⟨out, obj :: more, ?_, hsto, by simpa [List.append_assoc] using hsout,
              fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hjv; exact hmore x h2, hlout⟩
            rw [iterate, hbody]; exact hrun
      · have hbody : body (cur, i) = .ok (.done (cur.bytes, cur.reached, cur.types)) := by
          simp only [body, server.manifest.Manifest.messages_loop.body, hilt, ↓reduceIte]
        refine ⟨cur, [], ?_, hstc, by simpa using hseq, by simp, hle⟩
        rw [iterate, hbody]
  have hsteps : (Pool cat).length < LoopBound.steps ({ m with bytes := v2 }, (⟨0, by decide⟩ : Std.Usize)) := by
    have hbig : Storage.userEnd + 2 < UScalarTy.Usize.size := by decide
    change (Pool cat).length < UScalarTy.Usize.size - 0; omega
  obtain ⟨m3, items, hrun, hst3, hseq3, hall3, hl3⟩ :=
    hiter (Pool cat).length _ { m with bytes := v2 } ⟨0, by decide⟩ [] (by simp) hsteps ⟨hst.numbers, hst.subset⟩
      ⟨.inr rfl, by simp, by simp [hv2, commas]⟩ (by simp) (by dsimp only; rw [hv2]; simp; omega)
  rw [List.nil_append] at hseq3
  obtain ⟨v4, arr, hcl, hv4, hjv, hl4⟩ := close_array hseq3 hall3 (by omega)
  refine ⟨{ m3 with bytes := v4 }, arr, ?_, ⟨hst3.numbers, hst3.subset⟩,
    entry_finish hs (by rw [hv4, hv1]) hjv.2, mkEntryOk (by decide) (hjv.1.deep (by omega)) hjv.2, by dsimp only; omega⟩
  have hmloop : server.manifest.Manifest.messages_loop { m with bytes := v2 } cat.schema ⟨0, by decide⟩ =
      .ok (m3.bytes, m3.reached, m3.types) := hrun
  unfold server.manifest.Manifest.messages
  simp only [lift, bind_ok]
  rw [show Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize) [⟨109, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨115, by decide⟩,
    ⟨97, by decide⟩, ⟨103, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩]) = (bytes% "messages") from Slice.val_inj rfl,
    hname, bind_ok, hp0, bind_ok, hmloop, bind_ok, hcl]; rfl

private theorem enums_section {cat : descriptor.Catalog} {tag : Str} (m : server.manifest.Manifest)
    {pre : Bytes} {es : List Entry} {slack : Nat}
    (hst : StateOk cat m) (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (hidx : NameTables.Indexed cat.schema)
    (hlive : StorageCost.live cat ≤ Storage.userEnd)
    (hsel : cat.selected.bytes.val.length ≤ Storage.userEnd)
    (htag : tag.bytes.val.length ≤ 1024) (hutf : CatalogUtf8 cat)
    (hcap : m.bytes.val.length ≤ cap cat tag - slack) (hsl : 100 ≤ slack ∧ slack ≤ 1000) :
    ∃ v val, server.manifest.Manifest.enums m cat.schema = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "enums").val val AnyVal]).map Entry.spell) v.val ∧
      EntryOk 6 ⟨(bytes% "enums").val, val, AnyVal⟩ ∧
      v.val.length ≤ cap cat tag - (slack - 40) := by
  have hlt := cap_lt_usize hlive hsel htag
  have hcap_ge : 10000 ≤ cap cat tag := by unfold cap; omega
  have hpool := pool_length_le cat
  have hlen_t := hst.types_le
  have hkel : (bytes% "enums").val.length = 5 := rfl
  obtain ⟨v1, hname, hv1, hl1⟩ := name_inSeq m hs (bytes% "enums") (by decide) (by omega)
  obtain ⟨v2, hp0, hv2⟩ : ∃ v2 : Vec Std.U8, alloc.vec.Vec.push v1 ⟨91, by decide⟩ = .ok v2 ∧ v2.val = v1.val ++ [⟨91, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v1 ⟨91, by decide⟩ (by omega), rfl⟩
  let body := fun (s : server.manifest.Manifest × Std.Usize) =>
    server.manifest.Manifest.enums_loop.body cat.schema s.1 s.2
  have hiter : ∀ (rem : Nat) (fuel : Nat) (cur : Vec Std.U8) (i : Std.Usize) (items : List Bytes),
      m.types.val.length - i.val ≤ rem → rem < fuel →
      InSeq v1.val ⟨91, by decide⟩ items cur.val → (∀ x ∈ items, JsonVal 3 x) →
      cur.val.length ≤ cap cat tag - (slack - 20) →
      ∃ out more, iterate body fuel ({ m with bytes := cur }, i) = .ok (out, m.reached, m.types) ∧
        InSeq v1.val ⟨91, by decide⟩ (items ++ more) out.val ∧ (∀ x ∈ more, JsonVal 3 x) ∧
        out.val.length ≤ cap cat tag - (slack - 20) := by
    intro rem
    induction rem with
    | zero =>
      intro fuel cur i items hrem hfuel hseq hall hle
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      have hnotlt : ¬ i < alloc.vec.Vec.len m.types := by
        change ¬ i.val < (alloc.vec.Vec.len m.types).val; rw [alloc.vec.Vec.len_val]; omega
      have hbody : body ({ m with bytes := cur }, i) = .ok (.done (cur, m.reached, m.types)) := by
        simp only [body, server.manifest.Manifest.enums_loop.body, hnotlt, ↓reduceIte]
      refine ⟨cur, [], ?_, by simpa using hseq, by simp, hle⟩
      rw [iterate, hbody]
    | succ rem ih =>
      intro fuel cur i items hrem hfuel hseq hall hle
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      by_cases hilt : i < alloc.vec.Vec.len m.types
      · have hilt' : i.val < m.types.val.length := by
          have h1 : i.val < (alloc.vec.Vec.len m.types).val := hilt
          rwa [alloc.vec.Vec.len_val] at h1
        by_cases hfull : cur.val.length > 67108864
        · have hbody : body ({ m with bytes := cur }, i) = .ok (.done (cur, m.reached, m.types)) := by
            simp only [body, server.manifest.Manifest.enums_loop.body, hilt, ↓reduceIte,
              is_full_eq, decide_eq_true hfull, bind_ok]
          refine ⟨cur, [], ?_, by simpa using hseq, by simp, hle⟩
          rw [iterate, hbody]
        · have hcur : cur.val.length ≤ 67108864 := by omega
          have hidx_ok := SchemaRules.index_known (v := m.types) (i := i) (x := m.types.val[i.val]) (List.getElem?_eq_getElem hilt')
          obtain ⟨opt, hen_find, hlook⟩ := NameTables.enumeration hidx m.types.val[i.val]
          have hbig : Storage.userEnd + 2 < UScalarTy.Usize.size := by decide
          have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ :=
            UScalar.add_eq_ok_iff.mpr rfl
          cases opt with
          | none =>
            obtain ⟨out, more, hrun, hsout, hmore, hlout⟩ :=
              ih f' cur ⟨i.val + 1, by omega⟩ items (by dsimp only; omega) (by omega) hseq hall hle
            have hbody : body ({ m with bytes := cur }, i) = .ok (.cont ({ m with bytes := cur }, ⟨i.val + 1, by omega⟩)) := by
              simp only [body, server.manifest.Manifest.enums_loop.body, hilt, ↓reduceIte,
                is_full_eq, decide_eq_false hfull, Bool.false_eq_true, bind_ok, hidx_ok,
                alloc.string.String.clone, alloc.string.String.deref, alloc.string.String.as_str, hen_find, hnext]
            refine ⟨out, more, ?_, hsout, hmore, hlout⟩
            rw [iterate, hbody]; exact hrun
          | some en =>
            have hen_mem : en ∈ cat.schema.enums.val := Scan.First.mem (by unfold Scan.Lookup at hlook; exact hlook)
            have hen_le : StorageCost.enumeration en ≤ StorageCost.live cat := by
              have h1 : StorageCost.enumeration en ≤ (cat.schema.enums.val.map StorageCost.enumeration).sum :=
                mem_le_sum (List.mem_map_of_mem hen_mem)
              unfold StorageCost.live StorageCost.types StorageCost.items; omega
            obtain ⟨vcur1, obj, hen_run, hseq1, hjv, hl1⟩ :=
              enumeration_step { m with bytes := cur } hseq en (hutf.enums en hen_mem) (by dsimp only; unfold cap at hlt; omega)
            have hvcur1_cap : vcur1.val.length ≤ cap cat tag - (slack - 20) := by dsimp only at hl1; unfold cap; omega
            obtain ⟨out, more, hrun, hsout, hmore, hlout⟩ :=
              ih f' vcur1 ⟨i.val + 1, by omega⟩ (items ++ [obj]) (by dsimp only; omega) (by omega) hseq1
                (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hall x h1; cases List.mem_singleton.mp h2; exact hjv)
                hvcur1_cap
            have hbody : body ({ m with bytes := cur }, i) = .ok (.cont ({ m with bytes := vcur1 }, ⟨i.val + 1, by omega⟩)) := by
              simp only [body, server.manifest.Manifest.enums_loop.body, hilt, ↓reduceIte,
                is_full_eq, decide_eq_false hfull, Bool.false_eq_true, bind_ok, hidx_ok,
                alloc.string.String.clone, alloc.string.String.deref, alloc.string.String.as_str, hen_find, hen_run, hnext]
            refine ⟨out, obj :: more, ?_, by simpa [List.append_assoc] using hsout,
              fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hjv; exact hmore x h2, hlout⟩
            rw [iterate, hbody]; exact hrun
      · have hbody : body ({ m with bytes := cur }, i) = .ok (.done (cur, m.reached, m.types)) := by
          simp only [body, server.manifest.Manifest.enums_loop.body, hilt, ↓reduceIte]
        refine ⟨cur, [], ?_, by simpa using hseq, by simp, hle⟩
        rw [iterate, hbody]
  have hsteps : m.types.val.length < LoopBound.steps ({ m with bytes := v2 }, (⟨0, by decide⟩ : Std.Usize)) := by
    have hbig : Storage.userEnd + 2 < UScalarTy.Usize.size := by decide
    change m.types.val.length < UScalarTy.Usize.size - 0; omega
  obtain ⟨v3, items, hrun, hseq3, hall3, hl3⟩ :=
    hiter m.types.val.length _ v2 ⟨0, by decide⟩ [] (by simp) hsteps
      ⟨.inr rfl, by simp, by simp [hv2, commas]⟩ (by simp) (by rw [hv2]; simp; omega)
  rw [List.nil_append] at hseq3
  obtain ⟨v4, arr, hcl, hv4, hjv, hl4⟩ := close_array hseq3 hall3 (by omega)
  refine ⟨v4, arr, ?_, entry_finish hs (by rw [hv4, hv1]) hjv.2, mkEntryOk (by decide) (hjv.1.deep (by omega)) hjv.2, by omega⟩
  have heloop : server.manifest.Manifest.enums_loop { m with bytes := v2 } cat.schema ⟨0, by decide⟩ =
      .ok (v3, m.reached, m.types) := hrun
  unfold server.manifest.Manifest.enums
  simp only [lift, bind_ok]
  rw [show Array.to_slice (Array.make (⟨5, by decide⟩ : Std.Usize) [⟨101, by decide⟩, ⟨110, by decide⟩, ⟨117, by decide⟩, ⟨109, by decide⟩, ⟨115, by decide⟩]) = (bytes% "enums") from Slice.val_inj rfl,
    hname, bind_ok, hp0, bind_ok, heloop, bind_ok, hcl]; rfl

private theorem any_types_section {cat : descriptor.Catalog} {tag : Str} (m : server.manifest.Manifest)
    {pre : Bytes} {es : List Entry} {slack : Nat}
    (hs : InSeq pre ⟨123, by decide⟩ (es.map Entry.spell) m.bytes.val)
    (hidx : NameTables.Indexed cat.schema)
    (hlive : StorageCost.live cat ≤ Storage.userEnd)
    (hsel : cat.selected.bytes.val.length ≤ Storage.userEnd)
    (htag : tag.bytes.val.length ≤ 1024) (hutf : CatalogUtf8 cat)
    (hcap : m.bytes.val.length ≤ cap cat tag - slack) (hsl : 100 ≤ slack ∧ slack ≤ 1000) :
    ∃ v val, server.manifest.Manifest.any_types m cat.schema = .ok { m with bytes := v } ∧
      InSeq pre ⟨123, by decide⟩ ((es ++ [Entry.mk (bytes% "anyTypes").val val AnyVal]).map Entry.spell) v.val ∧
      EntryOk 6 ⟨(bytes% "anyTypes").val, val, AnyVal⟩ ∧
      v.val.length ≤ cap cat tag - (slack - 40) := by
  have hlt := cap_lt_usize hlive hsel htag
  have hcap_ge : 10000 ≤ cap cat tag := by unfold cap; omega
  obtain ⟨order, hord, hinside, _⟩ := Canonical.message_order hidx
  have hkal : (bytes% "anyTypes").val.length = 8 := rfl
  obtain ⟨v1, hname, hv1, hl1⟩ := name_inSeq m hs (bytes% "anyTypes") (by decide) (by omega)
  obtain ⟨v2, hp0, hv2⟩ : ∃ v2 : Vec Std.U8, alloc.vec.Vec.push v1 ⟨91, by decide⟩ = .ok v2 ∧ v2.val = v1.val ++ [⟨91, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v1 ⟨91, by decide⟩ (by omega), rfl⟩
  have hloop : ∀ (is : List Std.Usize) (cur : Vec Std.U8) (items : List Bytes),
      InSeq v1.val ⟨91, by decide⟩ items cur.val → (∀ x ∈ items, JsonVal 0 x) →
      (∀ idx ∈ is, idx.val < cat.schema.messages.val.length) → cur.val.length ≤ cap cat tag - (slack - 20) →
      ∃ out more, server.manifest.Manifest.any_types_loop ⟨is⟩ { m with bytes := cur } cat.schema = .ok { m with bytes := out } ∧
        InSeq v1.val ⟨91, by decide⟩ (items ++ more) out.val ∧ (∀ x ∈ more, JsonVal 0 x) ∧
        out.val.length ≤ cap cat tag - (slack - 20) := by
    intro is
    induction is with
    | nil =>
      intro cur items hseq _ _ hle
      exact ⟨cur, [], by unfold server.manifest.Manifest.any_types_loop; change iterate _ 1 _ = _; rfl, by simpa using hseq, by simp, hle⟩
    | cons idx is ih =>
      intro cur items hseq hall hsub hle
      by_cases hfull : cur.val.length > 67108864
      · have hbody : server.manifest.Manifest.any_types_loop.body cat.schema ⟨idx :: is⟩ { m with bytes := cur } =
            .ok (.done { m with bytes := cur }) := by
          simp only [server.manifest.Manifest.any_types_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
            is_full_eq, decide_eq_true hfull, ↓reduceIte]
        refine ⟨cur, [], ?_, by simpa using hseq, by simp, hle⟩
        unfold server.manifest.Manifest.any_types_loop; change iterate _ (is.length + 1 + 1) _ = _; rw [iterate]
        dsimp only; rw [hbody]
      · have hcur : cur.val.length ≤ 67108864 := by omega
        have hlt_m : idx.val < cat.schema.messages.val.length := hsub idx (by simp)
        let msg := cat.schema.messages.val[idx.val]
        have hmsg_mem : msg ∈ cat.schema.messages.val := List.getElem_mem hlt_m
        have hmsg_le : msg.name.bytes.val.length ≤ StorageCost.live cat := by
          have h1 : StorageCost.message msg ≤ (cat.schema.messages.val.map StorageCost.message).sum :=
            mem_le_sum (List.mem_map_of_mem hmsg_mem)
          have h2 : msg.name.bytes.val.length ≤ StorageCost.message msg := by unfold StorageCost.message StorageCost.text; omega
          have h3 : (cat.schema.messages.val.map StorageCost.message).sum ≤ StorageCost.live cat := by
            unfold StorageCost.live StorageCost.types StorageCost.items; omega
          omega
        have hidx_ok := SchemaRules.index_known (v := cat.schema.messages) (i := idx) (x := msg) (List.getElem?_eq_getElem hlt_m)
        obtain ⟨v', ht, hseq', hlen'⟩ := text_inSeq { m with bytes := cur } hseq msg.name.bytes (by dsimp only; unfold cap at hlt; omega)
        have hv'_cap : v'.val.length ≤ cap cat tag - (slack - 20) := by
          dsimp only [msg] at hlen' hmsg_le; unfold cap; omega
        have hjv : JsonVal 0 (quoted msg.name.bytes.val) :=
          ⟨(quoted_spelled (t := msg.name) (hutf.messages msg hmsg_mem).1).imp (fun _ _ _ => trivial), quoted_endsClosed _⟩
        obtain ⟨out, more, hrun, hsout, hmore, hlout⟩ := ih v' (items ++ [quoted msg.name.bytes.val]) hseq'
          (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hall x h1; cases List.mem_singleton.mp h2; exact hjv)
          (fun j hj => hsub j (by simp [hj])) hv'_cap
        have hbody : server.manifest.Manifest.any_types_loop.body cat.schema ⟨idx :: is⟩ { m with bytes := cur } =
            .ok (.cont (⟨is⟩, { m with bytes := v' })) := by
          simp only [server.manifest.Manifest.any_types_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
            is_full_eq, decide_eq_false hfull, Bool.false_eq_true, ↓reduceIte, hidx_ok, slice_as_bytes_ok, ht]
        refine ⟨out, quoted msg.name.bytes.val :: more, ?_, by simpa [List.append_assoc] using hsout,
          fun x hx => by rcases List.mem_cons.mp hx with rfl | h2; exact hjv; exact hmore x h2, hlout⟩
        unfold server.manifest.Manifest.any_types_loop; change iterate _ (is.length + 1 + 1) _ = _; rw [iterate]
        dsimp only; rw [hbody]; exact hrun
  obtain ⟨v3, items, hrun, hseq3, hall3, hl3⟩ :=
    hloop order.val v2 [] ⟨.inr rfl, by simp, by simp [hv2, commas]⟩ (by simp) hinside (by rw [hv2]; simp; omega)
  rw [List.nil_append] at hseq3
  obtain ⟨v4, arr, hcl, hv4, hjv, hl4⟩ := close_array hseq3 hall3 (by omega)
  refine ⟨v4, arr, ?_, entry_finish hs (by rw [hv4, hv1]) hjv.2, mkEntryOk (by decide) (hjv.1.deep (by omega)) hjv.2, by omega⟩
  have hd : order.deref.val = order.val := rfl
  unfold server.manifest.Manifest.any_types
  simp only [lift, bind_ok]
  rw [show Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize) [⟨97, by decide⟩, ⟨110, by decide⟩, ⟨121, by decide⟩, ⟨84, by decide⟩,
    ⟨121, by decide⟩, ⟨112, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩]) = (bytes% "anyTypes") from Slice.val_inj rfl,
    hname, bind_ok, hp0, bind_ok, hord, bind_ok, core.slice.iter.iter_eq_ok, bind_ok, hd, hrun, bind_ok, hcl]; rfl

/-! ## Top-level manifest theorems -/

private theorem held_mem {doc : json.Document} {ps : List (Str × Std.Usize)} {es : List Entry}
    (hf : List.Forall₂ (Held doc) ps es) {e : Entry} (he : e ∈ es) :
    ∃ p ∈ ps, p.1.bytes.val = e.key ∧ e.means doc p.2 := by
  induction hf with
  | nil => cases he
  | cons h _ ih =>
    rcases List.mem_cons.mp he with rfl | hrest
    · exact ⟨_, List.mem_cons_self, h.1, h.2.2⟩
    · obtain ⟨p, hp, hk, hm⟩ := ih hrest
      exact ⟨p, List.mem_cons_of_mem _ hp, hk, hm⟩

private theorem str_eq_of_bytes {a b : Str} (h : a.bytes.val = b.bytes.val) : a = b := by
  cases a; cases b; congr 1; exact Slice.val_inj h

/-- `server.manifest.write` always terminates and produces a valid UTF-8 JSON manifest, returning
    `none` iff the serialized buffer exceeds 64 MiB. -/
theorem manifest_write_exact {cat : descriptor.Catalog} {tag : Str}
    (hcat : Manifestable cat) (htag_utf : Utf8Valid tag.bytes.val) (htag_len : tag.bytes.val.length ≤ 1024) :
    ∃ m, server.manifest.write cat tag = .ok m ∧
      ∃ raw : List Std.U8, Chain.ValidManifest cat tag raw ∧
        if raw.length ≤ 67108864 then m.map (·.val) = some raw else m = none := by
  have hlive := hcat.spell.live
  have hidx := hcat.spell.indexed
  have hsel := hcat.selected_len
  have hutf := hcat.utf8
  have hlt := cap_lt_usize hlive hsel htag_len
  obtain ⟨t0, ht0, hnum0⟩ := NameTables.nothing
  have hst0 : StateOk cat { bytes := Vec.new Std.U8, reached := t0, types := Vec.new Str } :=
    ⟨by simpa using hnum0, by simp⟩
  let m0 : server.manifest.Manifest := { bytes := ⟨[⟨123, by decide⟩], by decide⟩, reached := t0, types := Vec.new Str }
  have hopen0 : server.manifest.Manifest.open { bytes := Vec.new Std.U8, reached := t0, types := Vec.new Str } ⟨123, by decide⟩ = .ok m0 := by
    unfold server.manifest.Manifest.open
    rw [next_fresh _ (.inl rfl), bind_ok]
    have hp := alloc.vec.Vec.push_of_lt (Vec.new Std.U8) ⟨123, by decide⟩ (by decide)
    rw [hp]; rfl
  have hseq0 : InSeq [] ⟨123, by decide⟩ (([] : List Entry).map Entry.spell) m0.bytes.val :=
    ⟨.inl rfl, by simp, by simp [m0, commas]⟩
  -- 1. schemaVersion: 1
  have hsvl : (bytes% "schemaVersion").val.length = 13 := rfl
  obtain ⟨v1, hn1, hv1, hl1⟩ := name_inSeq m0 hseq0 (bytes% "schemaVersion") (by decide) (by simp [m0]; omega)
  have hm0l : m0.bytes.val.length = 1 := rfl
  rw [hm0l] at hl1
  obtain ⟨v1', hp1, hv1'⟩ : ∃ v1' : Vec Std.U8, alloc.vec.Vec.push v1 ⟨49, by decide⟩ = .ok v1' ∧ v1'.val = v1.val ++ [⟨49, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v1 ⟨49, by decide⟩ (by omega), rfl⟩
  let eSchema : Entry := ⟨(bytes% "schemaVersion").val, [⟨49, by decide⟩], fun doc i => At doc i (.Number (pb%"1").bytes)⟩
  have hseq1 : InSeq [] ⟨123, by decide⟩ ([eSchema].map Entry.spell) v1'.val :=
    entry_finish hseq0 (by rw [hv1', hv1]) ⟨[], ⟨49, by decide⟩, rfl, by decide, by decide⟩
  have hoSchema : EntryOk 0 eSchema := mkEntryOk (by decide) one_spelled ⟨[], ⟨49, by decide⟩, rfl, by decide, by decide⟩
  -- 2. descriptorEtag
  obtain ⟨v2, h2, hseq2, hoEtag, hl2⟩ := member_lit { m0 with bytes := v1' } hseq1 (bytes% "descriptorEtag") (by decide) 14 rfl tag htag_utf
    (by dsimp only; rw [hv1']; simp; unfold cap at hlt; omega)
  dsimp only at hl2
  -- 3. service
  obtain ⟨v3, h3, hseq3, hoSvc, hl3⟩ := member_lit { m0 with bytes := v2 } hseq2 (bytes% "service") (by decide) 7 rfl cat.selected hutf.selected
    (by dsimp only; rw [hv1'] at hl2; simp at hl2; unfold cap at hlt; omega)
  dsimp only at hl3
  -- 4. optional apiService
  have hsv : StorageCost.optional StorageCost.text cat.service ≤ StorageCost.live cat := by unfold StorageCost.live; omega
  obtain ⟨v4, apiEs, h4, hseq4, hoApi, hapilen, hl4⟩ := optional_lit { m0 with bytes := v3 } hseq3 (bytes% "apiService") (by decide) 10 rfl cat.service hutf.service
    (by dsimp only; rw [hv1'] at hl2; simp at hl2; unfold cap at hlt; omega)
  dsimp only at hl4
  -- 5. enabledExtensions
  have heel : (bytes% "enabledExtensions").val.length = 17 := rfl
  obtain ⟨v5, hn5, hv5, hl5⟩ := name_inSeq { m0 with bytes := v4 } hseq4 (bytes% "enabledExtensions") (by decide)
    (by dsimp only; rw [hv1'] at hl2; simp at hl2; unfold cap at hlt; omega)
  dsimp only at hl5
  obtain ⟨v5', hp5, hv5'⟩ : ∃ v5' : Vec Std.U8, alloc.vec.Vec.push v5 ⟨91, by decide⟩ = .ok v5' ∧ v5'.val = v5.val ++ [⟨91, by decide⟩] :=
    ⟨_, alloc.vec.Vec.push_of_lt v5 ⟨91, by decide⟩ (by rw [hv1'] at hl2; simp at hl2; unfold cap at hlt; omega), rfl⟩
  obtain ⟨hg, hhas_guard⟩ := has_guard_total cat.methods.deref
    (by have hdm : cat.methods.deref.val = cat.methods.val := rfl
        have hml : StorageCost.items StorageCost.method cat.methods.val ≤ StorageCost.live cat := by unfold StorageCost.live; omega
        rw [hdm]; unfold cap at hlt; omega)
  obtain ⟨v6, extItems, h6, hseq6, hall6, hl6⟩ : ∃ (v6 : Vec Std.U8) (extItems : List Bytes),
      (if hg then server.manifest.Manifest.text { m0 with bytes := v5' } (bytes% "FIELD_GUARDS")
        else Result.ok { m0 with bytes := v5' }) = Result.ok { m0 with bytes := v6 } ∧
      InSeq v5.val ⟨91, by decide⟩ extItems v6.val ∧ (∀ x ∈ extItems, JsonVal 0 x) ∧
      v6.val.length ≤ v5'.val.length + 80 := by
    cases hg with
    | false => exact ⟨v5', [], rfl, ⟨.inr rfl, by simp, by simp [hv5', commas]⟩, by simp, by omega⟩
    | true =>
      have hfgl : (bytes% "FIELD_GUARDS").val.length = 12 := rfl
      obtain ⟨v6, ht, hseq, hl⟩ := text_inSeq { m0 with bytes := v5' } (pre := v5.val) (brk := ⟨91, by decide⟩) (items := [])
        ⟨.inr rfl, by simp, by simp [hv5', commas]⟩ (bytes% "FIELD_GUARDS")
        (by dsimp only; rw [hv5', List.length_append, List.length_singleton]; rw [hv1', List.length_append, List.length_singleton] at hl2; unfold cap at hlt; omega)
      refine ⟨v6, [quoted (bytes% "FIELD_GUARDS").val], ht, hseq, ?_, by dsimp only at hl; omega⟩
      simp only [List.mem_singleton, forall_eq]
      exact ⟨(quoted_spelled (t := pb%"FIELD_GUARDS") (.of_ascii (by decide))).imp (fun _ _ _ => trivial), quoted_endsClosed _⟩
  obtain ⟨v6', extArr, hcl6, hv6', hjv6, hl6'⟩ := close_array hseq6 hall6
    (by rw [hv5', List.length_append, List.length_singleton] at hl6; rw [hv1', List.length_append, List.length_singleton] at hl2; unfold cap at hlt; omega)
  let eEtag : Entry := ⟨(bytes% "descriptorEtag").val, quoted tag.bytes.val, fun doc i => At doc i (.String tag)⟩
  let eSvc : Entry := ⟨(bytes% "service").val, quoted cat.selected.bytes.val, fun doc i => At doc i (.String cat.selected)⟩
  let eExt : Entry := ⟨(bytes% "enabledExtensions").val, extArr, AnyVal⟩
  have hseq6' : InSeq [] ⟨123, by decide⟩ ((([eSchema, eEtag, eSvc] ++ apiEs) ++ [eExt]).map Entry.spell) v6'.val := by
    have := entry_finish (P := AnyVal) hseq4 (hv6'.trans (by rw [hv5])) hjv6.2
    simpa [eEtag, eSvc, eExt, List.append_assoc] using this
  have hcap6 : v6'.val.length ≤ cap cat tag - 900 := by
    rw [hv5', List.length_append, List.length_singleton] at hl6; rw [hv1', List.length_append, List.length_singleton] at hl2
    unfold cap; omega
  -- 6..10: resources, keys, methods, messages, enums
  obtain ⟨v7, resArr, h7, hseq7, hoRes, hcap7⟩ :=
    resources_section { m0 with bytes := v6' } hseq6' hlive hsel htag_len hutf hcap6 ⟨by decide, by decide⟩
  obtain ⟨v8, keyArr, h8, hseq8, hoKeys, hcap8⟩ :=
    keys_section { m0 with bytes := v7 } hseq7 hlive hsel htag_len hutf hcap7 ⟨by decide, by decide⟩
  obtain ⟨m9, metArr, h9, hst9, hseq9, hoMeth, hcap9⟩ :=
    methods_section { m0 with bytes := v8 } ⟨hst0.numbers, hst0.subset⟩ hseq8 hlive hsel htag_len hutf hcap8 ⟨by decide, by decide⟩
  obtain ⟨m10, msgArr, h10, hst10, hseq10, hoMsg, hcap10⟩ :=
    messages_section m9 hst9 hseq9 hidx hlive hsel htag_len hutf hcap9 ⟨by decide, by decide⟩
  obtain ⟨v11, enmArr, h11, hseq11, hoEnm, hcap11⟩ :=
    enums_section m10 hst10 hseq10 hidx hlive hsel htag_len hutf hcap10 ⟨by decide, by decide⟩
  -- 11. optional anyTypes
  obtain ⟨oAny, hfindAny, _, _⟩ := Table.find_total hst10.numbers.1 (bytes% "google.protobuf.Any")
  let eRes : Entry := ⟨(bytes% "resources").val, resArr, AnyVal⟩
  let eKey : Entry := ⟨(bytes% "keys").val, keyArr, AnyVal⟩
  let eMet : Entry := ⟨(bytes% "methods").val, metArr, AnyVal⟩
  let eMsg : Entry := ⟨(bytes% "messages").val, msgArr, AnyVal⟩
  let eEnm : Entry := ⟨(bytes% "enums").val, enmArr, AnyVal⟩
  obtain ⟨v12, anyEs, h12, hseq12, hoAny, hanylen, hcap12⟩ : ∃ (v12 : Vec Std.U8) (anyEs : List Entry),
      (if core.option.Option.is_some oAny then server.manifest.Manifest.any_types { m10 with bytes := v11 } cat.schema
        else Result.ok { m10 with bytes := v11 }) = Result.ok { m10 with bytes := v12 } ∧
      InSeq [] ⟨123, by decide⟩ ((eSchema :: eEtag :: eSvc :: (apiEs ++ [eExt, eRes, eKey, eMet, eMsg, eEnm] ++ anyEs)).map Entry.spell) v12.val ∧
      (∀ e ∈ anyEs, EntryOk 6 e) ∧ anyEs.length ≤ 1 ∧ v12.val.length ≤ cap cat tag - 660 := by
    cases hsome : core.option.Option.is_some oAny with
    | false =>
      have hre : ∀ {α : Type} (a b c : α) (xs : List α) (d e f g h i : α),
          (((((([a, b, c] ++ xs) ++ [d]) ++ [e]) ++ [f]) ++ [g]) ++ [h]) ++ [i] =
          a :: b :: c :: (xs ++ [d, e, f, g, h, i] ++ []) := fun _ _ _ _ _ _ _ _ _ _ => by simp [List.append_assoc]
      exact ⟨v11, [], rfl, hre eSchema eEtag eSvc apiEs eExt eRes eKey eMet eMsg eEnm ▸ hseq11, by simp, by simp,
        Nat.le_trans hcap11 (Nat.sub_le_sub_left (by decide) _)⟩
    | true =>
      obtain ⟨v12, aval, hany, hseq, hok, hcap⟩ :=
        any_types_section { m10 with bytes := v11 } hseq11 hidx hlive hsel htag_len hutf hcap11 ⟨by decide, by decide⟩
      let eAny : Entry := Entry.mk (bytes% "anyTypes").val aval AnyVal
      have hre : ∀ {α : Type} (a b c : α) (xs : List α) (d e f g h i j : α),
          ((((((([a, b, c] ++ xs) ++ [d]) ++ [e]) ++ [f]) ++ [g]) ++ [h]) ++ [i]) ++ [j] =
          a :: b :: c :: (xs ++ [d, e, f, g, h, i] ++ [j]) := fun _ _ _ _ _ _ _ _ _ _ _ => by simp [List.append_assoc]
      exact ⟨v12, [eAny], hany, hre eSchema eEtag eSvc apiEs eExt eRes eKey eMet eMsg eEnm eAny ▸ hseq, by simpa using hok, by simp,
        Nat.le_trans hcap (Nat.sub_le_sub_left (by decide) _)⟩
  -- 12. Close top-level object
  obtain ⟨vf, obj, hclf, hvf, hsp, hec, hlf⟩ := close_object hseq12 (h := 6)
    (by intro e he
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | hrest
        · exact hoSchema.deep (by omega)
        · exact hoEtag.deep (by omega)
        · exact hoSvc.deep (by omega)
        · rcases hrest with hmid | h2
          · rcases hmid with h1 | hrest2
            · exact (hoApi e h1).deep (by omega)
            · rcases hrest2 with rfl | rfl | rfl | rfl | rfl | rfl
              · exact mkEntryOk (by decide) (hjv6.1.deep (by omega)) hjv6.2
              · exact hoRes
              · exact hoKeys
              · exact hoMeth
              · exact hoMsg
              · exact hoEnm
          · exact hoAny e h2)
    (by simp -implicitDefEqProofs only [List.length_cons, List.length_append, List.length_nil]; omega) (by omega)
  rw [List.nil_append] at hvf
  have hwrite : server.manifest.write cat tag = .ok (if vf.val.length > 67108864 then none else some vf) := by
    unfold server.manifest.write
    simp only [ht0, bind_ok, hopen0, lift]
    rw [show Array.to_slice (Array.make (⟨13, by decide⟩ : Std.Usize) [⟨115, by decide⟩, ⟨99, by decide⟩, ⟨104, by decide⟩, ⟨101, by decide⟩,
      ⟨109, by decide⟩, ⟨97, by decide⟩, ⟨86, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨115, by decide⟩, ⟨105, by decide⟩,
      ⟨111, by decide⟩, ⟨110, by decide⟩]) = (bytes% "schemaVersion") from Slice.val_inj rfl, hn1, bind_ok, hp1, bind_ok]
    rw [show Array.to_slice (Array.make (⟨14, by decide⟩ : Std.Usize) [⟨100, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨99, by decide⟩,
      ⟨114, by decide⟩, ⟨105, by decide⟩, ⟨112, by decide⟩, ⟨116, by decide⟩, ⟨111, by decide⟩, ⟨114, by decide⟩, ⟨69, by decide⟩,
      ⟨116, by decide⟩, ⟨97, by decide⟩, ⟨103, by decide⟩]) = (bytes% "descriptorEtag") from Slice.val_inj rfl, h2, bind_ok]
    rw [show Array.to_slice (Array.make (⟨7, by decide⟩ : Std.Usize) [⟨115, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨118, by decide⟩,
      ⟨105, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩]) = (bytes% "service") from Slice.val_inj rfl, h3, bind_ok]
    rw [show Array.to_slice (Array.make (⟨10, by decide⟩ : Std.Usize) [⟨97, by decide⟩, ⟨112, by decide⟩, ⟨105, by decide⟩, ⟨83, by decide⟩,
      ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨118, by decide⟩, ⟨105, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩]) = (bytes% "apiService") from Slice.val_inj rfl, h4, bind_ok]
    rw [show Array.to_slice (Array.make (⟨17, by decide⟩ : Std.Usize) [⟨101, by decide⟩, ⟨110, by decide⟩, ⟨97, by decide⟩, ⟨98, by decide⟩,
      ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨100, by decide⟩, ⟨69, by decide⟩, ⟨120, by decide⟩, ⟨116, by decide⟩, ⟨101, by decide⟩,
      ⟨110, by decide⟩, ⟨115, by decide⟩, ⟨105, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩, ⟨115, by decide⟩]) = (bytes% "enabledExtensions") from Slice.val_inj rfl,
      hn5, bind_ok, hp5, bind_ok, hhas_guard, bind_ok]
    have htail6 : ∀ (s : server.manifest.Manifest), s = { m0 with bytes := v6 } →
        (do
          let v2 ← alloc.vec.Vec.push s.bytes ⟨93, by decide⟩
          let s7 ← server.manifest.Manifest.resources { s with bytes := v2 } cat.resources.deref
          let s8 ← server.manifest.Manifest.keys s7 cat.keys.deref
          let s9 ← server.manifest.Manifest.methods s8 cat.methods.deref cat.resources.deref
          let s10 ← server.manifest.Manifest.messages s9 cat.schema
          let s11 ← server.manifest.Manifest.enums s10 cat.schema
          let s12 ← lift (Array.to_slice (Array.make (α := Std.U8) (⟨19, by decide⟩ : Std.Usize) [⟨103, by decide⟩, ⟨111, by decide⟩, ⟨111, by decide⟩, ⟨103, by decide⟩,
            ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨46, by decide⟩, ⟨112, by decide⟩, ⟨114, by decide⟩, ⟨111, by decide⟩, ⟨116, by decide⟩,
            ⟨111, by decide⟩, ⟨98, by decide⟩, ⟨117, by decide⟩, ⟨102, by decide⟩, ⟨46, by decide⟩, ⟨65, by decide⟩, ⟨110, by decide⟩, ⟨121, by decide⟩]))
          let o ← descriptor.schema.table.Table.find s11.reached s12
          let s13 ← if core.option.Option.is_some o then server.manifest.Manifest.any_types s11 cat.schema else Result.ok s11
          let v3 ← alloc.vec.Vec.push s13.bytes ⟨125, by decide⟩
          let b1 ← server.manifest.Manifest.is_full { s13 with bytes := v3 }
          if b1 then Result.ok none else Result.ok (some v3)) =
        Result.ok (if vf.val.length > 67108864 then none else some vf) := by
      rintro _ rfl
      rw [hcl6, bind_ok, h7, bind_ok, h8, bind_ok, h9, bind_ok, h10, bind_ok, h11, bind_ok]
      have hlit_any : lift (Array.to_slice (Array.make (α := Std.U8) (⟨19, by decide⟩ : Std.Usize) [⟨103, by decide⟩, ⟨111, by decide⟩, ⟨111, by decide⟩, ⟨103, by decide⟩,
        ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨46, by decide⟩, ⟨112, by decide⟩, ⟨114, by decide⟩, ⟨111, by decide⟩, ⟨116, by decide⟩,
        ⟨111, by decide⟩, ⟨98, by decide⟩, ⟨117, by decide⟩, ⟨102, by decide⟩, ⟨46, by decide⟩, ⟨65, by decide⟩, ⟨110, by decide⟩, ⟨121, by decide⟩])) =
        .ok (bytes% "google.protobuf.Any") := congrArg Result.ok (Slice.val_inj rfl)
      rw [hlit_any, bind_ok, hfindAny, bind_ok]
      extract_lets -underBinder +onlyGivenNames jp13
      suffices hjp13 : jp13 { m10 with bytes := v12 } = Result.ok (if vf.val.length > 67108864 then none else some vf) by
        cases hsome : core.option.Option.is_some oAny <;> rw [hsome] at h12 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h12 ⊢
        · injection h12 with h12'; rw [bind_ok, h12']; exact hjp13
        · rw [h12, bind_ok]; exact hjp13
      dsimp only [jp13]
      rw [hclf, bind_ok, is_full_eq, bind_ok]
      by_cases hgt : vf.val.length > 67108864 <;> simp [hgt]
    cases hg <;> simp only [Bool.false_eq_true, ↓reduceIte] at h6 ⊢
    · injection h6 with hs6; exact htail6 _ hs6
    · rw [show Array.to_slice (Array.make (α := Std.U8) (⟨12, by decide⟩ : Std.Usize)
        [⟨70, by decide⟩, ⟨73, by decide⟩, ⟨69, by decide⟩, ⟨76, by decide⟩,
          ⟨68, by decide⟩, ⟨95, by decide⟩, ⟨71, by decide⟩, ⟨85, by decide⟩, ⟨65, by decide⟩, ⟨82, by decide⟩, ⟨68, by decide⟩, ⟨83, by decide⟩]) = (bytes% "FIELD_GUARDS") from Slice.val_inj rfl,
        h6, bind_ok]
      exact htail6 _ rfl
  refine ⟨if vf.val.length > 67108864 then none else some vf, hwrite, vf.val, ?_, ?_⟩
  · refine ⟨vf, rfl, ?_, ?_, ?_⟩
    · rcases core.str.converts.from_utf8_spec vf with ⟨hok, _⟩ | ⟨_, bad, _⟩
      · exact ⟨⟨vf⟩, hok⟩
      · have good := Utf8.scan_complete (fuel := (Slice.len vf).val) (offset := 0) (by simp) (hvf ▸ hsp.text)
        unfold core.str.converts.from_utf8 at bad
        rw [good] at bad
        cases bad
    · have hvf_eq : vf.val = (⟨123, by decide⟩ : Std.U8) :: (commas ((eSchema :: eEtag :: eSvc :: (apiEs ++ [eExt, eRes, eKey, eMet, eMsg, eEnm] ++ anyEs)).map Entry.spell) ++ [⟨125, by decide⟩]) := by
        rw [alloc.vec.Vec.push_eq_ok_iff.mp hclf, hseq12.2.2]; simp
      have hpre : (⟨123, by decide⟩ : Std.U8) :: (commas ((eSchema :: eEtag :: eSvc :: (apiEs ++ [eExt, eRes, eKey, eMet, eMsg, eEnm] ++ anyEs)).map Entry.spell) ++ [⟨125, by decide⟩]) =
          (pb%"{\"schemaVersion\":1,\"descriptorEtag\":").bytes.val ++ (quoted tag.bytes.val ++ behind ((eSvc :: (apiEs ++ [eExt, eRes, eKey, eMet, eMsg, eEnm] ++ anyEs)).map Entry.spell) ++ [⟨125, by decide⟩]) := by
        simp [commas, behind, Entry.spell, eSchema, eEtag, comma]; rfl
      rw [hvf_eq, hpre]
      exact List.prefix_append _ _
    · intro hsmall
      obtain ⟨doc, hreads, pairs, hat, hforall⟩ := hsp.document (by decide) (hvf ▸ hsmall)
      have hparse : json.parse vf true = .ok (.Ok doc) :=
        (JsonRules.parse_ok_iff vf true doc).mpr (by simpa [hvf] using hreads)
      refine ⟨doc, hparse, pairs, hat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨⟨k, idx⟩, hp, hk, hm⟩ := held_mem hforall (e := eSchema) (by simp)
        exact ⟨idx, by rwa [show k = pb%"schemaVersion" from str_eq_of_bytes hk] at hp, hm⟩
      · obtain ⟨⟨k, idx⟩, hp, hk, hm⟩ := held_mem hforall (e := eEtag) (by simp)
        exact ⟨idx, by rwa [show k = pb%"descriptorEtag" from str_eq_of_bytes hk] at hp, hm⟩
      · obtain ⟨⟨k, idx⟩, hp, hk, hm⟩ := held_mem hforall (e := eSvc) (by simp)
        exact ⟨idx, by rwa [show k = pb%"service" from str_eq_of_bytes hk] at hp, hm⟩
      · obtain ⟨⟨k, idx⟩, hp, hk, _⟩ := held_mem hforall (e := eExt) (by simp)
        exact ⟨idx, by rwa [show k = pb%"enabledExtensions" from str_eq_of_bytes hk] at hp⟩
      · obtain ⟨⟨k, idx⟩, hp, hk, _⟩ := held_mem hforall (e := eRes) (by simp)
        exact ⟨idx, by rwa [show k = pb%"resources" from str_eq_of_bytes hk] at hp⟩
      · obtain ⟨⟨k, idx⟩, hp, hk, _⟩ := held_mem hforall (e := eKey) (by simp)
        exact ⟨idx, by rwa [show k = pb%"keys" from str_eq_of_bytes hk] at hp⟩
      · obtain ⟨⟨k, idx⟩, hp, hk, _⟩ := held_mem hforall (e := eMet) (by simp)
        exact ⟨idx, by rwa [show k = pb%"methods" from str_eq_of_bytes hk] at hp⟩
      · obtain ⟨⟨k, idx⟩, hp, hk, _⟩ := held_mem hforall (e := eMsg) (by simp)
        exact ⟨idx, by rwa [show k = pb%"messages" from str_eq_of_bytes hk] at hp⟩
      · obtain ⟨⟨k, idx⟩, hp, hk, _⟩ := held_mem hforall (e := eEnm) (by simp)
        exact ⟨idx, by rwa [show k = pb%"enums" from str_eq_of_bytes hk] at hp⟩
  · by_cases hle : vf.val.length ≤ 67108864
    · have hngt : ¬ vf.val.length > 67108864 := by omega
      simp [hle, hngt]
    · have hgt : vf.val.length > 67108864 := by omega
      simp [hle, hgt]

/-- `Catalog::manifest` computes `descriptor_etag` and serializes the valid UTF-8 JSON manifest. -/
theorem catalog_manifest_exact {cat : descriptor.Catalog} (hcat : Manifestable cat) :
    ∃ out tag, Canonical.Canonical cat out ∧ server.etag.descriptor_etag cat = .ok tag ∧
      Sha256.nats tag.bytes.val = Sha256.quoted (Sha256.nats out) ∧
      ∃ m, server.manifest.Catalog.manifest cat = .ok m ∧
        ∃ raw : List Std.U8, Chain.ValidManifest cat tag raw ∧
          if raw.length ≤ 67108864 then m.map (·.val) = some raw else m = none := by
  obtain ⟨out, tag, hcan, hetag, hsha⟩ := Canonical.etag_exact hcat.spell
  have hutf := sha256_quoted_utf8 hsha
  have hlen : tag.bytes.val.length ≤ 1024 := by
    have hl := congrArg List.length hsha
    simp only [Sha256.nats, List.length_map, Sha256.quoted, Sha256.Hash.words, Sha256.hex,
      Sha256.digits, List.length_cons, List.length_nil, List.length_append, List.length_flatMap, List.length_range,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hl
    omega
  obtain ⟨m, hwrite, raw, hvalid, hsz⟩ := manifest_write_exact hcat hutf hlen
  refine ⟨out, tag, hcan, hetag, hsha, m, ?_, raw, hvalid, hsz⟩
  simp only [server.manifest.Catalog.manifest, hetag, bind_ok, hwrite]

/-- `Server::manifest` agrees identically with `Catalog::manifest` on the server's catalog. -/
theorem server_manifest_eq (s : server.Server)
    (htag : server.etag.descriptor_etag s.store.catalog = .ok s.descriptor_etag) :
    server.Server.manifest s = server.manifest.Catalog.manifest s.store.catalog := by
  simp only [server.Server.manifest, server.manifest.Catalog.manifest, htag, bind_ok]
  rfl

#print axioms catalog_manifest_exact
#print axioms server_manifest_eq

end AuthzProof.ManifestLaws
