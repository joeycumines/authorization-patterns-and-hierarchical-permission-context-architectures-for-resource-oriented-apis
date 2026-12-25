module
public import AuthzProof.ProtoJsonColumns
public import AuthzProof.ProtoJsonWalk
public import AuthzProof.JsonClock
public import AuthzProof.JsonText

/-! The type that an `Any` names: one `@type` member, holding a URL whose last part is the full name. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple JsonDigits JsonDecimal JsonClock

abbrev Member := Str × Std.Usize

def TypeKey : Str := Str.ofBytes [64, 116, 121, 112, 101]

def typeKeys (entries : List Member) : List Member := entries.filter fun e => decide (e.1 = TypeKey)

def IsText (doc : json.Document) (i : Nat) : Prop := ∃ s, doc.nodes.val[i]? = some (.String s)

/-- Exactly one member is `@type`, and its value is a string. -/
def TypeMember (doc : json.Document) (entries : List Member) (i : Std.Usize) : Prop :=
  ∃ e, typeKeys entries = [e] ∧ e.2 = i ∧ IsText doc i.val

theorem TypeMember.unique {doc entries i j} (h : TypeMember doc entries i) (h' : TypeMember doc entries j) :
    i = j := by
  obtain ⟨e, a, rfl, _⟩ := h
  obtain ⟨e', a', rfl, _⟩ := h'
  cases a.symm.trans a'
  rfl

theorem TypeMember.filled {doc entries i} (h : TypeMember doc entries i) : entries ≠ [] := by
  rintro rfl
  obtain ⟨_, one, _⟩ := h
  cases one

private theorem is_text (doc : json.Document) (i : Std.Usize) (inside : i.val < doc.nodes.val.length) :
    ⦃⌜True⌝⦄ request.json.is_json_string doc i ⦃⇓ b => ⌜b = true ↔ IsText doc i.val⌝⦄ := by
  unfold request.json.is_json_string
  refine cut _ (total_iff.mpr fun _ => total (vec_index_spec doc.nodes i) inside) fun v hv => ?_
  cases v <;> exact total_iff.mpr fun _ => ⟨_, rfl, by simp [IsText, hv]⟩

abbrev Found (doc : json.Document) (seen : List Member) (url : Option Std.Usize) : Prop :=
  match url with
  | none => seen = []
  | some i => ∃ e, seen = [e] ∧ e.2 = i ∧ IsText doc i.val

theorem find_any_exact (doc : json.Document) (entries : Slice Member)
    (inside : ∀ e ∈ entries.val, e.2.val < doc.nodes.val.length) :
    ⦃⌜True⌝⦄ request.json.find_any_type doc entries
    ⦃⇓ r => ⌜Parsed (TypeMember doc entries.val) r⌝⦄ := by
  have size := entries.bound
  have len : entries.len.val = entries.val.length := by simp
  unfold request.json.find_any_type
  exact loop_total
    (body := fun s : Option Std.Usize × Std.Usize => request.json.find_any_type_loop.body doc entries s.1 s.2)
    (fun s => s.2.val ≤ entries.val.length ∧ Found doc (typeKeys (entries.val.take s.2.val)) s.1)
    (fun s => entries.val.length - s.2.val) (Parsed (TypeMember doc entries.val))
    (by
      rintro ⟨url, i⟩ ⟨le, found⟩
      dsimp only at le found ⊢
      unfold request.json.find_any_type_loop.body
      refine arms (fun more => ?_) fun last => ?_
      · have more : i.val < entries.val.length := len ▸ more
        have fits : i.val + 1 < UScalarTy.Usize.size := by omega
        refine cut _ (total_iff.mpr fun _ => total (slice_index_spec entries i) more) fun e he => ?_
        obtain ⟨name, at'⟩ := e
        have here : (name, at') ∈ entries.val := List.mem_of_getElem? he
        have grown : typeKeys (entries.val.take (i.val + 1)) =
            typeKeys (entries.val.take i.val) ++ if name = TypeKey then [(name, at')] else [] := by
          rw [List.take_add_one, he, Option.toList_some, typeKeys, List.filter_append]
          congr 1
          by_cases h : name = TypeKey <;> simp [h]
        have whole : typeKeys entries.val = typeKeys (entries.val.take (i.val + 1)) ++
            typeKeys (entries.val.drop (i.val + 1)) := by
          rw [typeKeys, typeKeys, typeKeys, ← List.filter_append, List.take_append_drop]
        refine cut (fun s => s = name) (total_iff.mpr fun _ => ⟨_, rfl, rfl⟩) fun s hs => ?_
        subst hs
        refine cut (fun b => b = true ↔ s = TypeKey) (by mvcgen; simp_all [TypeKey]) fun b hb => ?_
        dsimp only
        have onward (url' : Option Std.Usize)
            (still : Found doc (typeKeys (entries.val.take (i.val + 1))) url') :
            ∃ j, (i + (⟨1, by decide⟩ : Std.Usize) : Aeneas.Bounded.Result Std.Usize) = .ok j ∧
              (j.val ≤ entries.val.length ∧ Found doc (typeKeys (entries.val.take j.val)) url') ∧
                entries.val.length - j.val < entries.val.length - i.val := by
          obtain ⟨j, run, hj⟩ := total (add_spec i ⟨1, by decide⟩) (by dsimp only; omega)
          have hj : j.val = i.val + 1 := hj
          exact ⟨j, run, ⟨by omega, by rw [hj]; exact still⟩, by omega⟩
        refine arms (fun h => ?_) fun h => ?_
        · have named := hb.mp h
          rw [ite_eq_left named] at grown
          rw [bind_ok]
          refine arms (fun _ => ?_) fun h => absurd rfl h
          cases url with
          | some k =>
            obtain ⟨e, seen, _⟩ := found
            refine total_iff.mpr fun _ => ⟨_, rfl, .malformed fun ⟨_, e', one, _⟩ => ?_⟩
            rw [whole, grown, seen] at one
            cases one
          | none =>
            rw [show typeKeys (entries.val.take i.val) = [] from found, List.nil_append] at grown
            refine arms (fun h => nomatch h) fun _ => ?_
            refine cut _ (is_text doc at' (inside _ here)) fun b3 h3 => ?_
            refine arms (fun h => ?_) fun h => ?_
            · obtain ⟨j, run, moved⟩ := onward (some at') ⟨_, grown, rfl, h3.mp h⟩
              exact total_iff.mpr fun _ => ⟨_, by rw [run, bind_ok], moved⟩
            · refine total_iff.mpr fun _ => ⟨_, rfl, .malformed fun ⟨_, e', one, same, text⟩ => ?_⟩
              rw [whole, grown] at one
              have := (List.cons.inj one).1
              rw [← this] at same
              cases same
              exact h (h3.mpr text)
        · rw [ite_eq_right fun e => h (hb.mpr e), List.append_nil] at grown
          rw [bind_ok]
          refine arms (fun h => nomatch h) fun _ => ?_
          obtain ⟨j, run, moved⟩ := onward url (grown ▸ found)
          exact total_iff.mpr fun _ => ⟨_, by rw [run, bind_ok], moved⟩
      · have last : ¬ i.val < entries.val.length := len ▸ last
        rw [List.take_of_length_le (by omega)] at found
        cases url with
        | none =>
          exact total_iff.mpr fun _ => ⟨_, rfl, .malformed fun ⟨_, e, one, _⟩ => by
            rw [show typeKeys entries.val = [] from found] at one; cases one⟩
        | some i => exact total_iff.mpr fun _ => ⟨_, rfl, .value found⟩)
    (none, ⟨0, by decide⟩) ⟨Nat.zero_le _, rfl⟩ (by simp only [LoopBound.steps]; grind)

/-! ## The name in the URL -/

/-- The bytes after the last slash, when there are some. -/
def AfterSlash (l : Bytes) (i : Nat) : Prop :=
  ∃ pre slash name, l = pre ++ slash :: name ∧ slash.val = 47 ∧ (∀ x ∈ name, x.val ≠ 47) ∧ name ≠ [] ∧
    i = pre.length + 1

theorem AfterSlash.unique {l i j} (h : AfterSlash l i) (h' : AfterSlash l j) : i = j := by
  obtain ⟨p, s, n, e, hs, clean, _, rfl⟩ := h
  obtain ⟨p', s', n', e', hs', clean', _, rfl⟩ := h'
  have at' {p n : Bytes} {s : Std.U8} (e : l = p ++ s :: n) : l[p.length]? = some s := by simp [e]
  have after {p n : Bytes} {s : Std.U8} (e : l = p ++ s :: n) (clean : ∀ x ∈ n, x.val ≠ 47) (k : Nat) (x)
      (lt : p.length < k) (read : l[k]? = some x) : x.val ≠ 47 := by
    rw [e, List.getElem?_append_right (Nat.le_of_lt lt), show k - p.length = (k - p.length - 1) + 1 from by omega,
      List.getElem?_cons_succ] at read
    exact clean x (List.mem_of_getElem? read)
  rcases Nat.lt_trichotomy p.length p'.length with lt | eq | gt
  · exact (after e clean _ _ lt (at' e') hs').elim
  · rw [eq]
  · exact (after e' clean' _ _ gt (at' e) hs).elim

theorem slash_exact (l : Slice Std.U8) (short : l.val.length < 2 ^ 40) :
    ⦃⌜True⌝⦄ request.json.rsplit_slash l
    ⦃⇓ r => ⌜(∀ i, r = some i → AfterSlash l.val i.val) ∧ (r = none → ¬ ∃ i, AfterSlash l.val i)⌝⦄ := by
  have len : l.len.val = l.val.length := by simp
  have usize := usize_size
  unfold request.json.rsplit_slash
  exact loop_total (body := fun i => request.json.rsplit_slash_loop.body l i)
    (fun i => i.val ≤ l.val.length ∧ ∀ x ∈ l.val.drop i.val, x.val ≠ 47) (fun i => i.val) _
    (by
      rintro i ⟨le, clean⟩
      unfold request.json.rsplit_slash_loop.body
      refine arms (fun more => ?_) fun last => ?_
      · have more : 0 < i.val := more
        refine cut _ (total_iff.mpr fun _ => total (sub_spec i ⟨1, by decide⟩) (by dsimp only; omega)) fun k hk => ?_
        have hk : k.val = i.val - 1 := hk
        refine cut _ (total_iff.mpr fun _ => total (slice_index_spec l k) (by omega)) fun x hx => ?_
        have split := drop_at hx
        rw [show k.val + 1 = i.val from by omega] at split
        have join : l.val = l.val.take k.val ++ x :: l.val.drop i.val := by rw [← split, List.take_append_drop]
        have front : (l.val.take k.val).length = k.val := by simp; omega
        refine arms (fun slash => ?_) fun other => ?_
        · have slash : x.val = 47 := congrArg UScalar.val slash
          refine cut _ (total_iff.mpr fun _ => total (add_spec k ⟨1, by decide⟩) (by dsimp only; omega)) fun j hj => ?_
          have hj : j.val = k.val + 1 := hj
          refine arms (fun ends => ?_) fun more' => ?_
          · have ends : l.len.val ≤ j.val := ends
            refine total_iff.mpr fun _ => ⟨_, rfl, (fun _ e => nomatch e), fun _ ⟨m, p, s, n, e, hs, clean', some', _⟩ => ?_⟩
            have last : p.length < k.val := by
              have := congrArg List.length e
              simp at this
              have := List.length_pos_iff.mpr some'
              omega
            rw [e, List.getElem?_append_right (Nat.le_of_lt last),
              show k.val - p.length = (k.val - p.length - 1) + 1 from by omega, List.getElem?_cons_succ] at hx
            exact clean' x (List.mem_of_getElem? hx) slash
          · have more' : ¬ l.len.val ≤ j.val := more'
            refine total_iff.mpr fun _ => ⟨_, rfl, fun j' e => ?_, fun e => nomatch e⟩
            cases e
            exact ⟨_, _, _, join, slash, clean, fun e => by
              have := congrArg List.length e; simp at this; omega, by omega⟩
        · refine total_iff.mpr fun _ => ⟨_, rfl, ⟨by omega, fun y hy => ?_⟩, by omega⟩
          rw [split] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact fun e => other (UScalar.val_inj e)
          · exact clean y hy
      · have last : ¬ 0 < i.val := last
        refine total_iff.mpr fun _ => ⟨_, rfl, (fun _ e => nomatch e), fun _ ⟨_, p, s, n, e, hs, _⟩ => ?_⟩
        refine clean s ?_ hs
        rw [show i.val = 0 from by omega, List.drop_zero, e]
        simp)
    l.len ⟨by omega, by rw [len]; simp⟩ (by simp only [LoopBound.steps]; omega)

/-- The full name of the type a URL refers to. -/
def TypeName (url : Str) (name : Str) : Prop :=
  ∃ i, AfterSlash url.bytes.val i ∧ name.bytes.val = url.bytes.val.drop i

theorem TypeName.unique {url a b} (h : TypeName url a) (h' : TypeName url b) : a = b := by
  obtain ⟨_, i, e⟩ := h
  obtain ⟨_, i', e'⟩ := h'
  cases i.unique i'
  have bytes : a.bytes = b.bytes := Slice.val_inj (e.trans e'.symm)
  cases a; cases b
  cases bytes
  rfl

end AuthzProof.ProtoJson
