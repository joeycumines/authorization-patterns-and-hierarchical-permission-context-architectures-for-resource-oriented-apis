module
public import AuthzProof.AvailableReads
public import AuthzProof.SameList

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives descriptor.register
open SchemaDecodeFieldsExact (numberVal)
open scoped Classical

private theorem zip_eq {α : Type} [DecidableEq α] (l r : Slice α)
    (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (stop : ∀ i : Std.Usize, l.val.length ≤ i.val → body i = .ok (.done true))
    (step : ∀ (i j : Std.Usize) (x y : α), i.val < l.val.length →
      l.val[i.val]? = some x → r.val[i.val]? = some y → j.val = i.val + 1 →
      body i = .ok (if x = y then .cont j else .done false))
    (same : l.val.length = r.val.length) :
    iterate body UScalarTy.Usize.size ⟨0, by decide⟩ = .ok (decide (l = r)) := by
  suffices aux : ∀ (n : Nat) (i : Std.Usize), i.val + n = UScalarTy.Usize.size →
      iterate body n i = .ok (decide (l.val.drop i.val = r.val.drop i.val)) by
    have eq : l.val = r.val ↔ l = r := ⟨Slice.val_inj, by rintro rfl; rfl⟩
    simpa [eq] using aux _ ⟨0, by decide⟩ (by simp)
  intro n
  induction n with
  | zero => intro i; have := i.bound; omega
  | succ n ih =>
    intro i budget
    rw [iterate]
    by_cases lt : i.val < l.val.length
    · let j : Std.Usize := ⟨i.val + 1, by have := l.bound; omega⟩
      have rt : i.val < r.val.length := by omega
      rw [step i j _ _ lt (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem rt) rfl,
        List.drop_eq_getElem_cons lt, List.drop_eq_getElem_cons rt]
      by_cases eq : l.val[i.val] = r.val[i.val]
      · simp only [eq, ↓reduceIte, List.cons.injEq, true_and]
        exact ih j (by dsimp [j]; omega)
      · simp only [List.cons.injEq, eq, false_and, ite_false, decide_false]
    · rw [stop i (by omega), List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      simp

private theorem bytes_eq (l r : Slice Std.U8) :
    name.equal l r = .ok (decide (l = r)) := by
  have val : l.val = r.val ↔ l = r := ⟨Slice.val_inj,congrArg Slice.val⟩
  by_cases h : l = r <;> simp [equalBytes,val,h]

private theorem wire_value_eq (a b : wire.Value) :
    same_wire_value a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [same_wire_value, bytes_eq]

private theorem wire_field_eq (a b : wire.Field) :
    same_wire_field a b = .ok (decide (a = b)) := by
  obtain ⟨n,x⟩ := a
  obtain ⟨m,y⟩ := b
  by_cases same : n = m <;> simp [same_wire_field, wire_value_eq, same]

private theorem record_eq (a b : descriptor.record.Record) :
    same_record_fields a b = .ok (decide (a = b)) := by
  obtain ⟨l⟩ := a
  obtain ⟨r⟩ := b
  simp only [same_record_fields, descriptor.record.Record.mk.injEq]
  by_cases len : alloc.vec.Vec.len l = alloc.vec.Vec.len r
  · simp only [len, bne_self_eq_false, Bool.false_eq_true, ite_false]
    refine zip_eq l r (same_record_fields_loop.body l r) ?_ ?_ (by simpa using congrArg UScalar.val len)
    · intro i over
      unfold same_record_fields_loop.body
      simp only [ite_eq_right (show ¬ i < alloc.vec.Vec.len l from mt ShapeBound.below.mp (Nat.not_lt.mpr over))]
    · intro i j x y lt hx hy next
      unfold same_record_fields_loop.body
      by_cases eq : x = y <;>
        simp [show i < alloc.vec.Vec.len l from ShapeBound.below.mpr lt, index_known hx, index_known hy,
          advance_known i j next, wire_field_eq, eq]
  · simp [len, show l ≠ r from fun h => len (h ▸ rfl)]

/-! ## Whether two entries declare the same

The encoding does not count: a field can be written twice, out of order, or with its default value. So the fields are compared
once they are decoded. A field that this version does not know has no meaning to compare, and such a declaration is the same
as another only if every byte is. -/

/-- A difference settles the answer. Otherwise the comparison goes on. -/
def SameIf (p : Prop) (K : Ans Bool → Prop) : Ans Bool → Prop := Pick p K (Ok false)

def SameText (a b : Record) (n : Std.U32) (K : Ans Bool → Prop) : Ans Bool → Prop :=
  Then (Record.StringMeaning a n) fun x => Then (Record.StringMeaning b n) fun y => SameIf (x = y) K

/-- A flag is set by any value but zero. -/
def SameFlag (a b : Record) (n : Std.U32) : Prop := numberVal a n ≠ ⟨0, by decide⟩ ↔ numberVal b n ≠ ⟨0, by decide⟩

def SameRequirement (a b : Record) : Ans Bool → Prop :=
  SameIf (ClosedFields .Requirement a (.Ok ())) <| SameIf (ClosedFields .Requirement b (.Ok ())) <|
  SameIf (Has a (tag 3) ↔ Has b (tag 3)) <| SameIf (Has a (tag 4) ↔ Has b (tag 4)) <|
  Then (Merged a (tag 4)) fun x => Then (Merged b (tag 4)) fun y => SameIf (x.fields.val = []) <| SameIf (y.fields.val = []) <|
  SameIf (numberVal a (tag 1) = numberVal b (tag 1)) <|
  SameText a b (tag 2) <| SameText a b (tag 3) <| SameText a b (tag 5) <| SameText a b (tag 6) <|
  SameIf (SameFlag a b (tag 7)) <|
  Then (Record.StringsMeaning a (tag 8)) fun x => Then (Record.StringsMeaning b (tag 8)) fun y => SameIf (x = y) <|
  SameIf (SameFlag a b (tag 9)) (Ok true)

/-- The requirements are the same one by one, in the order in which they are declared. -/
def SameInOrder : List Record → List Record → Ans Bool → Prop
  | x :: xs, y :: ys => Then (SameRequirement x y) fun same => SameIf (same = true) (SameInOrder xs ys)
  | _, _ => Ok true

/-- An imported RPC cannot have the standard form, which is field 1. -/
def SameDeclaration (a b : Record) : Ans Bool → Prop :=
  Pick (a = b) (Ok true) <|
  SameIf (ClosedFields .Method a (.Ok ())) <| SameIf (ClosedFields .Method b (.Ok ())) <|
  SameIf (¬ Has a (tag 1)) <| SameIf (¬ Has b (tag 1)) <| SameIf (Has a (tag 2) ↔ Has b (tag 2)) <|
  SameText a b (tag 2) <| SameText a b (tag 4) <| SameIf (numberVal a (tag 5) = numberVal b (tag 5)) <|
  Then (Kids a (tag 3)) fun xs => Then (Kids b (tag 3)) fun ys =>
  SameIf (xs.val.length = ys.val.length) (SameInOrder xs.val ys.val)

def SameEntry (a b : ImportedEntry) : Ans Bool → Prop :=
  SameIf (a.method = b.method) <| SameIf (a.no_side_effects = b.no_side_effects) <| SameIf (a.unimplemented = b.unimplemented) <|
  match a.authz, b.authz with
    | none, none => Ok true
    | some x, some y => SameDeclaration x y
    | _, _ => Ok false

/-- Its declaration, if it has one, is no larger than what a descriptor set can hold. -/
def FitEntry (e : ImportedEntry) : Prop := ∀ r, e.authz = some r → Fit r

private theorem agree {c p : Prop} [Decidable c] {x : Result (Ans Bool)} {K} (i : c ↔ p) (h : p → Gives Eq x K) :
    Gives Eq (if c then x else .ok (.Ok false)) (SameIf p K) := pick_iff i h fun _ => ret rfl

private theorem differ {c p : Prop} [Decidable c] {x : Result (Ans Bool)} {K} (i : c ↔ ¬ p) (h : p → Gives Eq x K) :
    Gives Eq (if c then .ok (.Ok false) else x) (SameIf p K) := pick_not i h fun _ => ret rfl

private theorem checked (kind) (r : Record) : ∃ a, descriptor.record.Annotation.check kind r = .ok a ∧
    ((a = .Ok () ∧ ClosedFields kind r (.Ok ())) ∨ ((∃ e, a = .Err e) ∧ ¬ ClosedFields kind r (.Ok ()))) := by
  obtain ⟨a, _, run, rfl, only⟩ := fields_give kind r
  refine ⟨a, run, ?_⟩
  cases a with
  | Ok u => exact .inl ⟨rfl, (only _).mpr rfl⟩
  | Err e => exact .inr ⟨⟨e, rfl⟩, fun h => by cases (only _).mp h⟩

private theorem same_if {p : Prop} {K} (h : p) : SameIf p K = K := pick_true h
private theorem not_same {p : Prop} {K} (h : ¬ p) : SameIf p K = Ok false := pick_false h

private theorem both_checked {kind} {a b : Record} {x : Result (Ans Bool)} {K}
    (h : Gives Eq x K) : Gives Eq (do
      let r ← descriptor.record.Annotation.check kind a
      let r1 ← descriptor.record.Annotation.check kind b
      match r with
      | .Ok _ => match r1 with
        | .Ok _ => x
        | .Err _ => .ok (.Ok false)
      | .Err _ => .ok (.Ok false)) (SameIf (ClosedFields kind a (.Ok ())) (SameIf (ClosedFields kind b (.Ok ())) K)) := by
  obtain ⟨r, run, left⟩ := checked kind a
  obtain ⟨r1, run1, right⟩ := checked kind b
  rw [run, run1]
  simp only [bind_ok]
  rcases left with ⟨rfl, ok⟩ | ⟨⟨_, rfl⟩, bad⟩
  · rcases right with ⟨rfl, ok'⟩ | ⟨⟨_, rfl⟩, bad⟩
    · rw [same_if ok, same_if ok']; exact h
    · rw [same_if ok, not_same bad]; exact ret rfl
  · rw [not_same bad]; exact ret rfl

private theorem both_has {a b : Record} {n : Std.U32} {x : Result (Ans Bool)} {K} (h : Gives Eq x K) : Gives Eq (do
      let p ← descriptor.record.Record.has_bytes a n
      let q ← descriptor.record.Record.has_bytes b n
      if (p != q) = true then .ok (.Ok false) else x) (SameIf (Has a n ↔ Has b n) K) := by
  obtain ⟨p, run, left⟩ := has_known a n
  obtain ⟨q, run', right⟩ := has_known b n
  rw [run, run']
  refine differ ?_ fun _ => h
  rw [← left, ← right]; cases p <;> cases q <;> simp

/-- One text of each side is read and compared. -/
macro "texts" : tactic => `(tactic| (
  refine tries (string_gives _ _) (fun _ _ => ?_) (by passes)
  refine tries (string_gives _ _) (fun _ _ => ?_) (by passes)
  first
    | refine known (textEquality _ _) (agree decide_eq_true_iff fun _ => ?_)
    | refine known (Comparison.text_ne _ _) (differ decide_eq_true_iff fun _ => ?_)))

private theorem flags (a b : Std.U64) : ((a != ⟨0, by decide⟩) = (b != ⟨0, by decide⟩)) ↔ (a ≠ ⟨0, by decide⟩ ↔ b ≠ ⟨0, by decide⟩) := by
  rw [Bool.eq_iff_iff]; simp

private theorem is_empty (v : Vec wire.Field) : alloc.vec.Vec.is_empty v = .ok (decide (v.val = [])) := by
  cases h : v.val <;> simp [alloc.vec.Vec.is_empty, h]

theorem same_requirement_gives {a b : Record} (fa : Fit a) (fb : Fit b) :
    Gives Eq (same_requirement a b) (SameRequirement a b) := by
  refine both_checked (both_has (both_has ?_))
  refine tries (merged_gives _ fa) (fun _ _ => ?_) (by passes)
  refine tries (merged_gives _ fb) (fun _ _ => ?_) (by passes)
  refine known (is_empty _) (agree decide_eq_true_iff fun _ => ?_)
  refine known (is_empty _) (agree decide_eq_true_iff fun _ => ?_)
  refine known (number_known _ _) (known (number_known _ _) (agree Iff.rfl fun _ => ?_))
  texts; texts; texts; texts
  refine known (number_known _ _) (known (number_known _ _) (agree (flags _ _) fun _ => ?_))
  refine tries (texts_gives _ _) (fun _ _ => ?_) (by passes)
  refine tries (texts_gives _ _) (fun _ _ => ?_) (by passes)
  obtain ⟨t, run, same⟩ := Comparison.texts _ _
  refine known run (agree same fun _ => ?_)
  refine known (number_known _ _) (known (number_known _ _) ?_)
  by_cases both : SameFlag a b (tag 9)
  · rw [same_if both]
    exact becomes (congrArg (fun x => Result.ok (core.result.Result.Ok x)) (decide_eq_true ((flags _ _).mpr both))) (ret rfl)
  · rw [not_same both]
    exact becomes (congrArg (fun x => Result.ok (core.result.Result.Ok x)) (decide_eq_false (mt (flags _ _).mp both))) (ret rfl)

private theorem same_in_order (xs ys : Vec Record) (fx : ∀ x ∈ xs.val, Fit x) (fy : ∀ y ∈ ys.val, Fit y) (len : xs.val.length = ys.val.length) :
    Gives Eq (same_requirements_loop xs ys ⟨0, by decide⟩) (SameInOrder xs.val ys.val) := by
  suffices aux : ∀ (n : Nat) (i : Std.Usize), i.val + n = xs.val.length → ∀ fuel, n < fuel →
      Gives Eq (iterate (same_requirements_loop.body xs ys) fuel i) (SameInOrder (xs.val.drop i.val) (ys.val.drop i.val)) from
    aux _ ⟨0, by decide⟩ (Nat.zero_add _) _ xs.bound
  intro n
  induction n with
  | zero =>
    intro i at_ fuel lt
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have stop : ¬ i < Slice.len xs := mt ShapeBound.below.mp (by omega)
    rw [iterate_done (by simp only [same_requirements_loop.body, stop, ite_false]; rfl), List.drop_of_length_le (by omega)]
    exact ret rfl
  | succ n ih =>
    intro i at_ fuel lt
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hx : i.val < xs.val.length := by omega
    have hy : i.val < ys.val.length := by omega
    have more : i < Slice.len xs := ShapeBound.below.mpr hx
    let j : Std.Usize := ⟨i.val + 1, Nat.lt_of_le_of_lt hx xs.bound⟩
    rw [List.drop_eq_getElem_cons hx, List.drop_eq_getElem_cons hy, SameInOrder]
    obtain ⟨r, _, run, rfl, only⟩ := same_requirement_gives (fx _ (List.getElem_mem hx)) (fy _ (List.getElem_mem hy))
    have step : same_requirements_loop.body xs ys i = match r with
        | .Ok true => .ok (.cont j)
        | .Ok false => .ok (.done (.Ok false))
        | .Err e => .ok (.done (.Err e)) := by
      simp only [same_requirements_loop.body, more, ite_true, Slice.index_usize_of_lt _ _ hx, Slice.index_usize_of_lt _ _ hy, bind_ok, run,
        advance_known i j rfl]
      rcases r with (_ | _) | _ <;> rfl
    rcases r with same | e
    · rw [then_of_unique only]
      cases same with
      | true => rw [iterate_step step, same_if rfl]; exact ih j (by dsimp only [j]; omega) k (by omega)
      | false => rw [iterate_done step, not_same Bool.false_ne_true]; exact ret rfl
    · rw [iterate_done step]
      exact (ret rfl).same fun o => by simp [Then, only]

theorem same_declaration_gives {a b : Record} (fa : Fit a) (fb : Fit b) :
    Gives Eq (same_declaration a b) (SameDeclaration a b) := by
  refine known (record_eq a b) (pick_iff decide_eq_true_iff (fun _ => ret rfl) fun _ => both_checked ?_)
  obtain ⟨p, run, left⟩ := has_known a (tag 1)
  refine known run (differ (left.trans (by simp)) fun _ => ?_)
  obtain ⟨q, run, right⟩ := has_known b (tag 1)
  refine known run (differ (right.trans (by simp)) fun _ => both_has ?_)
  texts; texts
  refine known (number_known _ _) (known (number_known _ _) (differ (by simp) fun _ => ?_))
  refine tries (kids_gives _ _) (fun xs hx => ?_) (by passes)
  refine tries (kids_gives _ _) (fun ys hy => ?_) (by passes)
  exact differ (by rw [show (alloc.vec.Vec.deref xs).len = Slice.len xs from rfl, Comparison.lengths]; exact decide_eq_true_iff)
    fun len => same_in_order xs ys (kids_fit fa hx) (kids_fit fb hy) len

theorem same_entry_gives {a b : ImportedEntry} (fa : FitEntry a) (fb : FitEntry b) :
    Gives Eq (same_imported_entry a b) (SameEntry a b) := by
  refine known (Comparison.text_ne _ _) (differ decide_eq_true_iff fun _ => differ (by simp) fun _ => differ (by simp) fun _ => ?_)
  obtain ⟨_, x, _, _⟩ := a
  obtain ⟨_, y, _, _⟩ := b
  cases x with
  | none => cases y <;> exact ret rfl
  | some x =>
    cases y with
    | none => exact ret rfl
    | some y => exact same_declaration_gives (fa x rfl) (fb y rfl)

private theorem lookup_scan (es : Slice ImportedEntry) (entry : ImportedEntry)
    (fuel : Nat) (i : Std.Usize) (budget : i.val + fuel = UScalarTy.Usize.size) :
    ∃ z, iterate (find_entry_loop.body es entry) fuel i = .ok z ∧
      match z with
      | none => (es.val.drop i.val).find? (fun e => decide (e.method = entry.method)) = none
      | some j => ∃ e, es.val[j.val]? = some e ∧
        (es.val.drop i.val).find? (fun e => decide (e.method = entry.method)) = some e := by
  induction fuel generalizing i with
  | zero => have := i.bound; omega
  | succ n ih =>
    rw [iterate]
    unfold find_entry_loop.body
    by_cases lt : i.val < es.val.length
    · rw [ite_eq_left (show i < es.len from ShapeBound.below.mpr lt), Slice.index_usize_of_lt es i lt]
      simp only [bind_ok]
      rw [textEquality]
      by_cases hit : es.val[i.val].method = entry.method
      · refine ⟨some i, by simp [hit], es.val[i.val], List.getElem?_eq_getElem lt, ?_⟩
        rw [List.drop_eq_getElem_cons lt, List.find?_cons]
        simp [hit]
      · let j : Std.Usize := ⟨i.val+1, by have := es.bound; omega⟩
        obtain ⟨z, run, found⟩ := ih j (by dsimp [j]; omega)
        refine ⟨z, ?_, ?_⟩
        · simp only [hit, decide_false, bind_ok, Bool.false_eq_true, ite_false, advance_known i j rfl]
          exact run
        · cases z <;> simp only [List.drop_eq_getElem_cons lt, List.find?_cons, hit, decide_false] <;> exact found
    · rw [ite_eq_right (show ¬ i < es.len from mt ShapeBound.below.mp lt)]
      exact ⟨none, rfl, by simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt lt)]⟩

/-- A repeat keeps the first entry. One that declares something else conflicts with it. -/
def MergeImport (es : Vec ImportedEntry) (entry : ImportedEntry) : Ans (Vec ImportedEntry) → Prop :=
  match es.val.find? (fun e => decide (e.method = entry.method)) with
  | none => Adds es entry Ok
  | some e => Then (SameEntry e entry) fun same => Pick (same = true) (Ok es) (Refuse .DuplicateOption)

theorem merge_import_length {es entry w} (h : MergeImport es entry (.Ok w)) :
    w.val.length ≤ es.val.length + 1 := by
  unfold MergeImport at h
  cases hfind : es.val.find? (fun e => decide (e.method = entry.method)) <;> rw [hfind] at h
  · obtain ⟨v, eq, same⟩ := h
    cases same
    simp [eq]
  · obtain ⟨_, _, ⟨_, same⟩ | ⟨_, bad⟩⟩ := Then.ok h
    · cases same; omega
    cases bad

theorem merge_import_fit {es entry w} (all : ∀ e ∈ es.val, FitEntry e) (one : FitEntry entry) (h : MergeImport es entry (.Ok w)) :
    ∀ e ∈ w.val, FitEntry e := by
  unfold MergeImport at h
  cases hfind : es.val.find? (fun e => decide (e.method = entry.method)) <;> rw [hfind] at h
  · obtain ⟨v, eq, same⟩ := h
    cases same
    intro e mem
    rw [eq] at mem
    rcases List.mem_append.mp mem with old | last
    · exact all e old
    · cases List.mem_singleton.mp last; exact one
  · obtain ⟨_, _, ⟨_, same⟩ | ⟨_, bad⟩⟩ := Then.ok h
    · cases same; exact all
    cases bad

theorem merge_service_import_gives (es : Vec ImportedEntry) (entry : ImportedEntry) (all : ∀ e ∈ es.val, FitEntry e) (one : FitEntry entry)
    (room : es.val.length + 1 < UScalarTy.Usize.size) :
    Gives Settled (merge_service_import es entry) (MergeImport es entry) := by
  obtain ⟨z, run, found⟩ := lookup_scan es entry UScalarTy.Usize.size ⟨0, by decide⟩ (by simp)
  have lookup : find_entry (alloc.vec.Vec.deref es) entry = .ok z := run
  unfold merge_service_import MergeImport
  dsimp only
  rw [lookup]
  cases z with
  | none =>
    simp only [List.drop_zero] at found
    rw [found]
    simp only [bind_ok]
    exact known (CatalogReady.entry_same entry) (push_gives room fun _ _ => ret .ok)
  | some j =>
    obtain ⟨x, idx, hx⟩ := found
    simp only [List.drop_zero] at hx
    rw [hx]
    simp only [bind_ok, index_known idx]
    exact tries (same_entry_gives (all x (List.mem_of_getElem? idx)) one) (fun same _ => pick (fun _ => ret .ok) (fun _ => ret .err)) (by passes)

theorem Goes.through {α σ β : Type} {step : σ → α → Ans σ → Prop} {stop : σ → Ans β → Prop}
    {s xs b} (h : Goes step stop s xs (.Ok b)) (P : σ → Prop) (start : P s)
    (turn : ∀ a ∈ xs, ∀ v w, P v → step v a (.Ok w) → P w) :
    ∃ v, P v ∧ stop v (.Ok b) := by
  induction xs generalizing s with
  | nil => cases h with | nil done => exact ⟨_,start,done⟩
  | cons a xs ih =>
    cases h with
    | on st rest =>
      exact ih rest (turn a List.mem_cons_self _ _ start st)
        (fun x hx => turn x (List.mem_cons_of_mem _ hx))

def SoundEntry (e : ImportedEntry) : Prop :=
  Utf8Valid e.method.bytes.val ∧ (∃ service rpc, CatalogInterpret.SplitWitness e.method service rpc) ∧
  ∀ option, e.authz = some option → Fit option

theorem entry_sound {s svc opts} (decl : ServiceDeclares s svc (.Ok opts)) :
    ∀ e ∈ opts.imported.val, SoundEntry e := by
  obtain ⟨_,_,_,_,h⟩ := decl
  obtain ⟨option,_,h⟩ := Then.ok h
  cases option with
  | none => cases h; simp
  | some option =>
    obtain ⟨_,_,h⟩ := Then.ok h
    obtain ⟨_,_,run⟩ := Then.ok h
    have inv := Goes.through run (fun v => ∀ e ∈ v.val, SoundEntry e) (by simp)
      (fun x _ v w prior st => ?_)
    · obtain ⟨es,ok,stop⟩ := inv
      obtain ⟨_,_,same⟩ := Then.ok stop
      cases same
      exact ok
    obtain ⟨_,_,st⟩ := Then.ok st
    obtain ⟨path,read,st⟩ := Then.ok st
    obtain ⟨payload,ann,st⟩ := Then.ok st
    rcases st with ⟨_,bad⟩ | ⟨_,⟨_,bad⟩ | ⟨_,st⟩⟩
    · cases bad
    · cases bad
    obtain ⟨⟨svc,rpc⟩,split,⟨_,bad⟩ | ⟨_,_,eq,same⟩⟩ := Then.ok st
    · cases bad
    cases same
    rw [eq]
    intro e mem
    rcases List.mem_append.mp mem with old | last
    · exact prior e old
    cases List.mem_singleton.mp last
    refine ⟨Record.StringMeaning.valid read,⟨svc,rpc,split⟩,?_⟩
    intro r eq
    change payload = some r at eq
    exact option_fit (eq ▸ ann)

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.merge_service_import_gives
#print axioms AuthzProof.SchemaRules.merge_import_length
