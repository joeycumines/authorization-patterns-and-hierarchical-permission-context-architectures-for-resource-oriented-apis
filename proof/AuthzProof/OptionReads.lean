module
public import AuthzProof.Visibility

/-! Looking up an option gives exactly the option a declaration carries. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter (Iter)

namespace AuthzProof.SchemaRules
open Gives

theorem eq_str (a b : Str) : alloc.string.String.eq_str a b = .ok (decide (a = b)) := textEquality a b
theorem eq_slice (a b : Str) : alloc.string.String.eq_slice a b = .ok (decide (a = b)) := textEquality a b

/-! ## One extension -/

/-- An extension with this identity and a payload of this type. -/
def Describes (e : descriptor.schema.Extension) (number : Std.U32) (target payload : Str) (many : Bool) : Prop :=
  e.field.type_name = some payload ∧ e.field.number = number ∧ e.target = target ∧ e.field.kind = ⟨11, by decide⟩ ∧ e.field.repeated = many

theorem describes_known (e : descriptor.schema.Extension) (number target payload many) :
    ∃ b, descriptor.schema.Extension.describes e number target payload many = .ok b ∧ (b = true ↔ Describes e number target payload many) := by
  unfold descriptor.schema.Extension.describes Describes
  cases e.field.type_name with
  | none => exact ⟨false, rfl, by simp⟩
  | some t =>
    by_cases num : e.field.number = number <;> by_cases ext : e.target = target <;>
      by_cases kind : e.field.kind = ⟨11, by decide⟩ <;> by_cases rep : e.field.repeated = many <;>
      simp [eq_str, eq_slice, num, ext, kind, rep]

/-- Every file knows whether it sees one of these. -/
def Marks (s : Schema) (v : List Bool) (P : descriptor.schema.File → Prop) : Prop :=
  v.length = s.files.val.length ∧ ∀ (i : Nat) f, s.files.val[i]? = some f → (Flagged v i ↔ P f)

/-- A file sees a declaration of this option. -/
def Described (s : Schema) (number : Std.U32) (target payload : Str) (many : Bool) (f : descriptor.schema.File) : Prop :=
  ∃ e ∈ s.extensions.val, Describes e number target payload many ∧ ∃ g, s.files.val[e.file.val]? = some g ∧ Visible s.files.val f true g.name

theorem describers_known {s : Schema} (linked : Linked s) (target : Str) (number : Std.U32) (message : Str) (many : Bool) :
    ∃ v, descriptor.schema.imports.Schema.describers s target number message many = .ok v ∧ Marks s v.val (Described s number target message many) := by
  obtain ⟨none, run0, len0, no⟩ := only_known s none (by simp)
  obtain ⟨v, run1, len1, _, marks⟩ := ImportOrder.over
    (body := fun x => descriptor.schema.imports.Schema.describers_loop.body target number message many x.1 x.2)
    (fun xs v => v.val.length = s.files.val.length ∧ (∀ x ∈ xs, x.file.val < s.files.val.length) ∧
      ∀ j, (Flagged v.val j ∨ ∃ x ∈ xs, Describes x number target message many ∧ x.file.val = j) ↔
        ∃ x ∈ s.extensions.val, Describes x number target message many ∧ x.file.val = j)
    (fun _ _ => rfl) (fun x xs v ⟨len, placed, same⟩ => by
      have lt : x.file.val < v.val.length := len ▸ placed x (by simp)
      obtain ⟨b, run, is⟩ := describes_known x number target message many
      refine ⟨if b then Slice.set v x.file true else v, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨b, run, ?_⟩⟩, by cases b <;> simpa using len,
        fun y m => placed y (by simp [m]), fun j => ?_⟩
      · cases b with
        | false => rfl
        | true =>
          refine (ite_eq_left rfl).trans ?_
          rw [alloc.vec.Vec.index_mut_usize_eq, Slice.index_mut_usize_of_lt _ _ (by simpa using lt), bind_ok]; rfl
      · rw [← same j]
        cases b with
        | false =>
          have not : ¬ Describes x number target message many := fun h => Bool.false_ne_true (is.mpr h)
          simp [not]
        | true =>
          rw [show (if true = true then Slice.set v x.file true else v : Vec Bool) = Slice.set v x.file true from rfl, mark_set v x.file lt]
          simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, is.mp rfl, true_and, eq_comm (a := j)]
          constructor
          · rintro ((h | h) | h)
            · exact .inr (.inl h)
            · exact .inl h
            · exact .inr (.inr h)
          · rintro (h | h | h)
            · exact .inl (.inr h)
            · exact .inl (.inl h)
            · exact .inr h)
    s.extensions.val none ⟨len0, linked.placed.extensions, fun j => by simp [no j]⟩
  obtain ⟨w, run2, len2, seen⟩ := users_known linked v len1 true
  refine ⟨w, on_ok.mpr ⟨_, run0, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨v, run1, run2⟩⟩⟩, len2, fun i f here => (seen i f here).trans ?_⟩
  have marks : ∀ j, Flagged v.val j ↔ ∃ x ∈ s.extensions.val, Describes x number target message many ∧ x.file.val = j := fun j => by
    rw [← marks j]; simp
  constructor
  · rintro ⟨n, ⟨j, g, eg, rfl, m⟩, vis⟩
    obtain ⟨x, mem, d, rfl⟩ := (marks j).mp m
    exact ⟨x, mem, d, g, eg, vis⟩
  · rintro ⟨x, mem, d, g, eg, vis⟩
    exact ⟨g.name, ⟨_, g, eg, rfl, (marks _).mpr ⟨x, mem, d, rfl⟩⟩, vis⟩

/-! ## The files that can set an option -/

/-- One extension in the list alone has this number of this message, and it defines the option. -/
def Once (s : Schema) (f : descriptor.schema.File) (target : List Std.U8) (number : Std.U32) (message : List Std.U8)
    (xs : List descriptor.schema.Extension) : Prop :=
  ∃ before e after, xs = before ++ e :: after ∧ Extends target number e ∧ Defines s f message e ∧ ∀ x ∈ before ++ after, ¬ Extends target number x

theorem once_here {s f target number message x xs} (h : Extends target number x) :
    Once s f target number message (x :: xs) ↔ Defines s f message x ∧ ∀ y ∈ xs, ¬ Extends target number y := by
  constructor
  · rintro ⟨before, e, after, eq, he, hd, none⟩
    cases before with
    | nil => cases eq; exact ⟨hd, by simpa using none⟩
    | cons b bs => cases eq; exact (none x (by simp) h).elim
  · rintro ⟨d, none⟩; exact ⟨[], x, xs, rfl, h, d, by simpa using none⟩

theorem once_later {s f target number message x xs} (h : ¬ Extends target number x) :
    Once s f target number message (x :: xs) ↔ Once s f target number message xs := by
  constructor
  · rintro ⟨before, e, after, eq, he, hd, none⟩
    cases before with
    | nil => cases eq; exact (h he).elim
    | cons b bs => cases eq; exact ⟨bs, e, after, rfl, he, hd, fun y m => none y (by simp at m ⊢; exact .inr m)⟩
  · rintro ⟨before, e, after, rfl, he, hd, none⟩
    exact ⟨x :: before, e, after, rfl, he, hd, fun y m => by
      rcases List.mem_cons.mp (show y ∈ x :: (before ++ after) from m) with rfl | m
      · exact h
      · exact none y m⟩

theorem defines_iff {s f x} {target message : Str} {number} (h : Extends target.bytes.val number x) :
    Defines s f message.bytes.val x ↔ Describes x number target message false ∧ (∃ m ∈ s.messages.val, m.name = message) ∧
      ∃ g, s.files.val[x.file.val]? = some g ∧ Visible s.files.val f true g.name := by
  obtain ⟨num, tar⟩ := h
  constructor
  · rintro ⟨t, ty, e, mem, rep, kind, seen⟩
    cases NameTables.spelled_alike e
    exact ⟨⟨ty, num, NameTables.spelled_alike tar, UScalar.val_inj kind, rep⟩, mem, seen⟩
  · rintro ⟨⟨ty, _, _, kind, rep⟩, mem, seen⟩
    exact ⟨message, ty, rfl, mem, rep, by rw [kind], seen⟩

/-- With one declaration already found, or none, the rest leave exactly these files able to set the option. -/
def Remaining (s : Schema) (target : Str) (number : Std.U32) (message : Str) (xs : List descriptor.schema.Extension) (f : descriptor.schema.File) :
    Option Std.Usize → Prop
  | none => Once s f target.bytes.val number message.bytes.val xs
  | some i => (∀ x ∈ xs, ¬ Extends target.bytes.val number x) ∧ (∃ m ∈ s.messages.val, m.name = message) ∧
      ∃ g, s.files.val[i.val]? = some g ∧ Visible s.files.val f true g.name

theorem unmarked {s : Schema} {P : descriptor.schema.File → Prop} (no : ∀ f, ¬ P f) :
    ∃ v, descriptor.schema.imports.Schema.only s none = .ok v ∧ Marks s v.val P := by
  obtain ⟨v, run, len, none⟩ := only_known s none (by simp)
  exact ⟨v, run, len, fun i f _ => by simp [none i, no f]⟩

theorem annotators_known {s : Schema} (linked : Linked s) (target : Str) (number : Std.U32) (message : Str) :
    ∃ v, descriptor.schema.imports.Schema.annotators s target number message = .ok v ∧
      Marks s v.val fun f => Defined s f target.bytes.val number message.bytes.val := by
  have all : ∀ (xs : List descriptor.schema.Extension) (d : Option Std.Usize), (∀ x ∈ xs, x.file.val < s.files.val.length) →
      (∀ i, d = some i → i.val < s.files.val.length) →
      ∃ v, iterate (fun x => descriptor.schema.imports.Schema.annotators_loop.body s.extension_package s.tags s.core_client s.files s.messages s.enums
        s.services s.extensions s.file_names s.symbols s.links s.annotators target number message x.1 x.2) (xs.length + 1) (⟨xs⟩, d) = .ok v ∧
        Marks s v.val fun f => Remaining s target number message xs f d := by
    intro xs
    induction xs with
    | nil =>
      intro d _ inside
      obtain ⟨m, found, look⟩ := Lookup.message s message
      suffices h : ∃ v, descriptor.schema.imports.Schema.annotators_loop.body s.extension_package s.tags s.core_client s.files s.messages s.enums
          s.services s.extensions s.file_names s.symbols s.links s.annotators target number message ⟨[]⟩ d = .ok (.done v) ∧
          Marks s v.val fun f => Remaining s target number message [] f d by
        obtain ⟨v, run, h⟩ := h; exact ⟨v, by simp [iterate, run], h⟩
      cases m with
      | none =>
        have gone : ¬ ∃ m ∈ s.messages.val, m.name = message := fun ⟨m, mem, e⟩ => look m mem e
        obtain ⟨v, run, marks⟩ := unmarked (s := s) (P := fun f => Remaining s target number message [] f d) fun f h => by
          cases d with
          | none => obtain ⟨b, e, a, eq, _⟩ := h; simp at eq
          | some i => exact gone h.2.1
        exact ⟨v, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, found, (ite_eq_left rfl).trans (on_ok.mpr ⟨v, run, rfl⟩)⟩⟩, marks⟩
      | some m =>
        have there : ∃ m ∈ s.messages.val, m.name = message := by rw [Scan.Lookup] at look; exact ⟨m, look.mem, look.1⟩
        obtain ⟨w, run, len, only⟩ := only_known s d inside
        obtain ⟨v, run', len', seen⟩ := users_known linked w len true
        refine ⟨v, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, found, (ite_eq_right Bool.false_ne_true).trans (on_ok.mpr ⟨w, run, on_ok.mpr ⟨v, run', rfl⟩⟩)⟩⟩, len',
          fun i f here => (seen i f here).trans ?_⟩
        cases d with
        | none =>
          refine ⟨fun ⟨n, ⟨j, g, _, _, m⟩, _⟩ => ?_, fun ⟨b, e, a, eq, _⟩ => by simp at eq⟩
          obtain ⟨_, e, _⟩ := (only j).mp m; cases e
        | some k =>
          constructor
          · rintro ⟨n, ⟨j, g, eg, rfl, m⟩, vis⟩
            obtain ⟨_, e, rfl⟩ := (only j).mp m; cases e
            exact ⟨by simp, there, g, eg, vis⟩
          · rintro ⟨_, _, g, eg, vis⟩
            exact ⟨g.name, ⟨k.val, g, eg, rfl, (only _).mpr ⟨k, rfl, rfl⟩⟩, vis⟩
    | cons x xs ih =>
      intro d placed inside
      have rest : ∀ y ∈ xs, y.file.val < s.files.val.length := fun y m => placed y (by simp [m])
      by_cases h : Extends target.bytes.val number x
      · have num : x.field.number = number := h.1
        have tar : x.target = target := NameTables.spelled_alike h.2
        obtain ⟨b, run, is⟩ := describes_known x number target message false
        by_cases good : d = none ∧ b = true
        · obtain ⟨rfl, rfl⟩ := good
          obtain ⟨v, go, marks⟩ := ih (some x.file) rest fun i e => by cases e; exact placed x (by simp)
          refine ⟨v, ?_, marks.1, fun i f here => (marks.2 i f here).trans ?_⟩
          · rw [List.length_cons, iterate, show descriptor.schema.imports.Schema.annotators_loop.body s.extension_package s.tags s.core_client s.files
              s.messages s.enums s.services s.extensions s.file_names s.symbols s.links s.annotators target number message ⟨x :: xs⟩ none
                = .ok (.cont (⟨xs⟩, some x.file)) from on_ok.mpr ⟨_, rfl, (ite_eq_left num).trans (on_ok.mpr ⟨_, eq_str _ _, (ite_eq_left (by simp [tar])).trans
                  ((ite_eq_right Bool.false_ne_true).trans (on_ok.mpr ⟨_, run, rfl⟩))⟩)⟩]
            exact go
          · refine Iff.trans ?_ (once_here h).symm
            rw [defines_iff h]
            exact ⟨fun ⟨a, b, c⟩ => ⟨⟨is.mp rfl, b, c⟩, a⟩, fun ⟨⟨_, b, c⟩, a⟩ => ⟨a, b, c⟩⟩
        · obtain ⟨v, none_, marks⟩ := unmarked (s := s) (P := fun f => Remaining s target number message (x :: xs) f d) fun f r => by
            cases d with
            | none => exact good ⟨rfl, is.mpr ((defines_iff h).mp ((once_here h).mp r).1).1⟩
            | some i => exact r.1 x (by simp) h
          refine ⟨v, ?_, marks⟩
          rw [List.length_cons, iterate, show descriptor.schema.imports.Schema.annotators_loop.body s.extension_package s.tags s.core_client s.files
              s.messages s.enums s.services s.extensions s.file_names s.symbols s.links s.annotators target number message ⟨x :: xs⟩ d = .ok (.done v) from ?_]
          refine on_ok.mpr ⟨_, rfl, (ite_eq_left num).trans (on_ok.mpr ⟨_, eq_str _ _, (ite_eq_left (by simp [tar])).trans ?_⟩)⟩
          cases d with
          | some i => exact (ite_eq_left rfl).trans (on_ok.mpr ⟨v, none_, rfl⟩)
          | none =>
            cases b with
            | true => exact (good ⟨rfl, rfl⟩).elim
            | false => exact (ite_eq_right Bool.false_ne_true).trans (on_ok.mpr ⟨_, run, on_ok.mpr ⟨v, none_, rfl⟩⟩)
      · obtain ⟨v, go, marks⟩ := ih d rest inside
        refine ⟨v, ?_, marks.1, fun i f here => (marks.2 i f here).trans ?_⟩
        · rw [List.length_cons, iterate, show descriptor.schema.imports.Schema.annotators_loop.body s.extension_package s.tags s.core_client s.files
              s.messages s.enums s.services s.extensions s.file_names s.symbols s.links s.annotators target number message ⟨x :: xs⟩ d
                = .ok (.cont (⟨xs⟩, d)) from ?_]
          · exact go
          refine on_ok.mpr ⟨_, rfl, ?_⟩
          by_cases n : x.field.number = number
          · refine (ite_eq_left n).trans (on_ok.mpr ⟨_, eq_str _ _, ite_eq_right ?_⟩)
            simp; exact fun t => h ⟨n, by rw [t]⟩
          · exact ite_eq_right n
        · cases d with
          | none => exact (once_later h).symm
          | some i => simp [Remaining, h]
  obtain ⟨v, run, marks⟩ := all s.extensions.val none linked.placed.extensions (by simp)
  exact ⟨v, on_ok.mpr ⟨_, rfl, run⟩, marks⟩

/-! ## The option itself -/

theorem option_gives (r n) : Gives Eq (descriptor.record.Record.option r n) (DescriptorFrames.RecordOption.Meaning r n) :=
  of_iff ((DescriptorFrames.RecordOption.total r n).imp fun _ h => h.1) (DescriptorFrames.RecordOption.exact r n)

theorem annotation_gives {s : Schema} {file : Std.Usize} {f} (here : s.files.val[file.val]? = some f) (options number) {target message : List Std.U8}
    {marks : Slice Bool} (able : Marks s marks.val fun f => Defined s f target number message) :
    Gives Eq (descriptor.schema.imports.annotation file options number marks) (Annotation s f options target number message) := by
  refine tries (option_gives _ _) (fun v _ => ?_) (by passes)
  cases v with
  | none => exact is_ok rfl
  | some v =>
    have lt : file.val < marks.val.length := able.1 ▸ (List.getElem?_eq_some_iff.mp here).1
    refine known (Slice.index_usize_of_lt _ _ lt) (pick_iff ?_ (fun _ => is_ok rfl) fun _ => refuses _)
    refine Iff.trans ?_ (able.2 _ f here); simp [Flagged, List.getElem?_eq_getElem lt]

#print axioms describers_known
#print axioms annotators_known
#print axioms annotation_gives
end AuthzProof.SchemaRules
