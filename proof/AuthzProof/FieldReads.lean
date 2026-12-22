module
public import AuthzProof.SchemaReads

/-! Reading a message's fields gives exactly the fields it declares. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeExact (Qualified InheritMeaning)
open AuthzProof.SchemaDecodeFieldsExact (integerVal numberVal CheckSymbolMeaning SyntheticMeaning)

namespace AuthzProof.SchemaRules
open Gives DescriptorSize
variable {γ : Type}

theorem string_gives (r n) : Gives Eq (descriptor.record.Record.string r n) (Record.StringMeaning r n) :=
  of_iff ((Record.string_total r n).imp fun _ h => h.1) (Record.string_exact r n)

theorem has_known (r n) : ∃ b, descriptor.record.Record.has_bytes r n = .ok b ∧ (b = true ↔ Has r n) := Record.has_total r n

theorem label_known (r : Record) : ∃ l : Std.U64, l.val = label r ∧
    (match integerVal r (tag 4) with | none => .ok (⟨1, by decide⟩ : Std.U64) | some n => .ok n) = Result.ok l := by
  unfold label; cases integerVal r (tag 4) with
  | none => exact ⟨_, rfl, rfl⟩
  | some n => exact ⟨n, rfl, rfl⟩

theorem is (a : Std.U64) (n : Nat) (h : n < UScalarTy.U64.size) : a = ⟨n, h⟩ ↔ a.val = n :=
  ⟨fun e => by rw [e], fun e => UScalar.val_inj e⟩

theorem then_ok' (a : α) (R : α → Ans β → Prop) : Then (Ok a) R = R a := then_ok a R
theorem then_refuse (e) (R : α → Ans β → Prop) : Then (Refuse e) R = Refuse e := then_err e R

/-- A value known outright. -/
theorem is_ok {x : Result (Ans α)} {a : α} (h : x = .ok (.Ok a)) : Gives Eq x (Ok a) := ⟨_, _, h, rfl, fun _ => Iff.rfl⟩
theorem refuses (e) : Gives Eq (.ok (.Err e)) (Refuse (α := α) e) := ret rfl

/-- Name what follows a choice, so that the choice can be settled once. -/
macro "open_join" k:ident : tactic => `(tactic| extract_lets -underBinder +onlyGivenNames $k:ident)

theorem becomes {V : γ → β → Prop} {x y : Result γ} {Q} (e : x = y) (h : Gives V y Q) : Gives V x Q := e ▸ h

theorem reserved (n : Std.U64) (k : Bool → Result γ) :
    (if (⟨19000, by decide⟩ : Std.U64) ≤ n then if n ≤ (⟨19999, by decide⟩ : Std.U64) then (do let b ← Result.ok true; k b) else (do let b ← Result.ok false; k b)
      else (do let b ← Result.ok false; k b)) = k (decide (19000 ≤ n.val ∧ n.val ≤ 19999)) := by
  have h1 : (⟨19000, by decide⟩ : Std.U64) ≤ n ↔ 19000 ≤ n.val := Iff.rfl
  have h2 : n ≤ (⟨19999, by decide⟩ : Std.U64) ↔ n.val ≤ 19999 := Iff.rfl
  by_cases a : 19000 ≤ n.val <;> by_cases b : n.val ≤ 19999 <;> simp [h1, h2, a, b]

theorem neither {l : Std.U64} {a b : Nat} {ha hb} (na : l = ⟨a, ha⟩ → False) (nb : l = ⟨b, hb⟩ → False) : ¬ (l.val = a ∨ l.val = b) :=
  fun | .inl h => na ((is ..).mpr h) | .inr h => nb ((is ..).mpr h)

theorem then_exists {M : α → Prop} {a : α} {R : α → Ans β → Prop} (h : M a) (u : ∀ b, M b → b = a) :
    Then (fun o => ∃ j, M j ∧ Ok j o) R = R a := by
  funext o; apply propext; constructor
  · rintro (⟨b, ⟨j, m, e⟩, r⟩ | ⟨e, ⟨j, m, h⟩, _⟩)
    · cases e; cases u _ m; exact r
    · cases h
  · exact fun r => .inl ⟨a, ⟨a, h, rfl⟩, r⟩

theorem group_past (groups : Slice Str) (n : Std.U64) : n ≥ UScalar.cast .U64 (Slice.len groups) ↔ groups.val.length ≤ n.val := by
  have e : (UScalar.cast .U64 (Slice.len groups)).val = groups.val.length := by
    rw [UScalar.cast_val_of_lt _ (by rw [Slice.len_val]; exact Nat.lt_of_lt_of_le groups.bound (by decide)),Slice.len_val]
  rw [← e]; exact Iff.rfl

theorem group_known {r : Record} {groups : Slice Str} {n} (hi : integerVal r (tag 9) = some n) (inside : ¬ groups.val.length ≤ n.val)
    (k : Option Str → Result γ) :
    (if (numberVal r (tag 17) != (⟨0, by decide⟩ : Std.U64)) = true then (do let o ← Result.ok none; k o)
      else (do
        let i ← lift (UScalar.cast .Usize n)
        let t ← Slice.index_usize groups i
        let t ← alloc.string.String.clone t
        let o ← Result.ok (some t)
        k o)) = k (group r groups.val) := by
  by_cases made : numberVal r (tag 17) = (⟨0, by decide⟩ : Std.U64)
  · have zero : num r (tag 17) = 0 := (is ..).mp made
    have lt : n.val < groups.val.length := Nat.lt_of_not_le inside
    have e : (UScalar.cast .Usize n).val = n.val := UScalar.cast_val_of_lt _ (Nat.lt_trans lt groups.bound)
    have at' := Slice.index_usize_of_lt groups (UScalar.cast .Usize n) (by rw [e]; exact lt)
    simp [made, lift, at', textClone, group, zero, hi, e, List.getElem?_eq_getElem lt]
  · have zero : num r (tag 17) ≠ 0 := fun h => made ((is ..).mpr h)
    simp [made, group, zero]

set_option hygiene false in
/-- The last step: every choice about the finished field is known. -/
macro "field_done" : tactic => `(tactic| (
  refine is_ok ?_
  by_cases one : label r = 1 <;> by_cases msg : num r (tag 5) = 11 <;>
    simp [lift, is, hl, one, msg, show (numberVal r (tag 5)).val = num r (tag 5) from rfl, hi, group]
  ))

set_option hygiene false in
/-- The JSON name, and then the finished field. -/
macro "field_json" : tactic => `(tactic| (
  conv => arg 3; unfold JsonName; simp only [then_pick]
  refine known e10 (pick_iff h10 (fun _ => ?_) fun _ => ?_)
  · refine tries (string_gives r _) (fun json _ => ?_) (by passes)
    field_done
  · obtain ⟨json, ej, mj⟩ := SchemaDecodeExact.json_name_total name nameValid
    refine known (show alloc.string.String.deref name = .ok name from rfl) ?_
    refine (known ej ?_).same fun b => by rw [then_exists mj fun b m => NameParse.str_ext (m.unique mj)]
    field_done))

set_option hygiene false in
/-- A field that gives the number of its group. -/
macro "field_group" : tactic => `(tactic| (
  conv => arg 3; simp only [pick_or]
  refine pick_iff (group_past groups n) (fun _ => refuses _) fun inside => ?_
  refine pick_iff (by simp [is, hl]) (fun _ => refuses _) fun _ => ?_
  refine pick_iff Iff.rfl (fun _ => refuses _) fun _ => ?_
  open_join k5
  refine becomes (y := k5 (group r groups.val)) ?_ ?_
  · clear_value k5; exact group_known hi inside k5
  field_json))

set_option hygiene false in
macro "field_tail" : tactic => `(tactic| (
  refine tries (merged_gives _ fit) (fun options ho => ?_) (by passes)
  refine tries (inherit_gives base _ (merged_fit fit ho)) (fun features _ => ?_) (by passes)
  refine known (number_known r _) (known (integer_known r _) ?_)
  obtain ⟨b10, e10, h10⟩ := has_known r (tag 10)
  cases hi : integerVal r (tag 9) with
  | none =>
    conv => arg 3; unfold BadGroup; rw [hi]
    by_cases made : Synthetic r
    · refine becomes (ite_eq_left (by simpa [Synthetic, num, is] using made)) ?_
      rw [pick_true ⟨made, .inr rfl⟩]
      cases proto3 <;> exact refuses _
    · refine becomes (ite_eq_right (by simpa [Synthetic, num, is] using made)) ?_
      rw [pick_false fun h => made h.1, pick_false id]
      field_json
  | some n =>
    conv => arg 3; unfold BadGroup; rw [hi]
    by_cases made : Synthetic r
    · refine becomes (ite_eq_left (by simpa [Synthetic, num, is] using made)) ?_
      cases proto3 with
      | false => rw [pick_true ⟨made, .inl rfl⟩]; exact refuses _
      | true =>
        rw [pick_false (by simp)]
        refine becomes (ite_eq_left rfl) ?_
        refine becomes (ite_eq_right Bool.false_ne_true) ?_
        field_group
    · refine becomes (ite_eq_right (by simpa [Synthetic, num, is] using made)) ?_
      rw [pick_false fun h => made h.1]
      field_group))

theorem field_gives (base) (groups : Slice Str) (proto3 extension) {r : Record} (fit : Fit r) :
    Gives Eq (descriptor.schema.fields.Column.read r base groups proto3 extension) (FieldDecl base groups.val proto3 extension r) := by
  obtain ⟨l, hl, -⟩ := label_known r
  obtain ⟨b7, e7, h7⟩ := has_known r (tag 7)
  obtain ⟨b2, e2, h2⟩ := has_known r (tag 2)
  refine tries (local_gives r) (fun name localName => ?_) (by passes)
  have nameValid : Utf8Valid name.bytes.val := by
    cases localName with
    | checked read same check =>
      cases check with
      | valid _ => rw [← same]; exact Record.StringMeaning.valid read
  refine known (number_known r _) (known (integer_known r _) ?_)
  open_join k1
  refine becomes (y := k1 l) ?_ ?_
  · clear_value k1; unfold label at hl
    cases e : integerVal r (tag 4) <;> rw [e] at hl
    · cases (is l 1 (by decide)).mpr hl; rfl
    · cases UScalar.val_inj hl; rfl
  refine known (number_known r _) ?_
  conv => arg 3; unfold Proto2Only Malformed; simp only [pick_or]
  refine pick_iff (is ..) (fun _ => refuses _) fun _ => ?_
  refine pick_iff (by rw [is, hl]) (fun _ => refuses _) fun _ => known e7 ?_
  refine pick_iff h7 (fun _ => refuses _) fun _ => ?_
  refine pick_iff (is ..) (fun _ => refuses _) fun _ => ?_
  refine pick_iff Iff.rfl (fun _ => refuses _) fun _ => ?_
  open_join k2
  refine becomes (reserved _ k2) ?_
  refine pick_iff decide_eq_true_iff (fun _ => refuses _) fun _ => ?_
  open_join k3
  refine becomes (y := k3 (decide (label r = 1 ∨ label r = 3))) ?_ ?_
  · clear_value k3; rw [← hl]
    split
    · rfl
    · rfl
    · rename_i n1 n3
      rw [decide_eq_false (neither (ha := by decide) (hb := by decide) (fun e => n1 _ e) fun e => n3 _ e)]; rfl
  clear k1 k2
  refine pick_not (by rw [decide_eq_true_iff, Classical.not_not]) (fun _ => refuses _) fun _ => ?_
  refine pick_iff (is ..) (fun _ => refuses _) fun _ => ?_
  refine pick_iff Iff.rfl (fun _ => refuses _) fun _ => known e2 ?_
  refine pick_iff (by cases extension <;> cases b2 <;> simp_all) (fun _ => refuses _) fun _ => ?_
  open_join k4
  refine becomes (y := k4 (decide (num r (tag 5) = 11 ∨ num r (tag 5) = 14))) ?_ ?_
  · clear_value k4; unfold num; generalize numberVal r (tag 5) = kind
    split
    · rfl
    · rfl
    · rename_i n1 n3
      rw [decide_eq_false (neither (ha := by decide) (hb := by decide) (fun e => n1 _ e) fun e => n3 _ e)]; rfl
  clear k3
  conv => arg 3; unfold FieldType; simp only [then_pick, then_then, then_ok', then_refuse]
  refine pick_iff decide_eq_true_iff (fun _ => ?_) fun _ => ?_
  · refine tries (type_gives r _) (fun type _ => ?_) (by passes)
    clear k4
    field_tail
  · refine tries (string_gives r _) (fun type _ => known (textIsEmpty _) (pick_iff (by simp) (fun _ => ?_) fun _ => refuses _)) (by passes)
    clear k4
    field_tail
end AuthzProof.SchemaRules
