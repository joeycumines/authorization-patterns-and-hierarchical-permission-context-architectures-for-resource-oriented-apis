module
public import AuthzProof.AnnotationPackage
public import AuthzProof.IndexedReads

/-! §4.2 and annotations.proto. Exact checks on the payload records and
the discriminants that carry each declaration's meaning. A second entry
with the expected name *or* number is ambiguous, even if an earlier
entry matched both. -/
@[expose] public section
open Aeneas.Bounded authz descriptor
namespace AuthzProof.SchemaRules
open Gives

def Required (p : Prop) : Ans Unit → Prop := Pick p (Ok ()) (Refuse .InvalidExtension)

theorem require_known {p : Prop} {b : Bool} (h : b = true ↔ p) :
    Gives Eq (extensions.require b) (Required p) :=
  pick_iff h (fun _ => ret rfl) (fun _ => ret rfl)

theorem eq_str (a b : Str) :
    alloc.string.String.eq_str a b = .ok (decide (a = b)) := textEquality a b

theorem eq_slice (a b : Str) :
    alloc.string.String.eq_slice a b = .ok (decide (a = b)) := textEquality a b

theorem ne_str (a b : Str) :
    alloc.string.String.ne_str a b = .ok (!decide (a = b)) := stringNe a b

theorem imported_known (files : Slice Str) (file : Str) :
    ∃ b, extensions.imported files file = .ok b ∧ (b = true ↔ file ∈ files.val) := by
  obtain ⟨b,e,h⟩ := Scan.any (extensions.imported_loop.body file) (· = file) rfl
    (by intro x tail; by_cases hx : x = file <;> simp [extensions.imported_loop.body,eq_slice,hx])
    files.val
  exact ⟨b,e,by simpa using h⟩

def Layout (s : Schema) (short : Str) (size : Std.Usize) : Ans schema.Message → Prop :=
  Named s.extension_package short fun name result =>
    ∃ msg, Scan.Lookup (fun m => m.name = name) s.messages.val msg ∧
      match msg with
      | none => Refuse .InvalidExtension result
      | some m => Pick (m.map_entry = false ∧ m.fields.val.length = size.val)
          (Ok m) (Refuse .InvalidExtension) result

def FitsPackage (s : Schema) : Prop := s.extension_package.bytes.val.length ≤ 16777216

theorem qualified_room {s : Schema} (fits : FitsPackage s) {short : Str} (small : DescriptorSize.Short short) :
    s.extension_package.bytes.val.length + 1 + short.bytes.val.length < UScalarTy.Usize.size :=
  named_room (Nat.le_trans fits (by decide)) small

theorem layout_gives {s : Schema} (fits : FitsPackage s) (short : Str)
    (small : DescriptorSize.Short short) (size) :
    Gives Eq (extensions.Schema.payload s short size) (Layout s short size) := by
  refine known rfl (named_gives (qualified_room fits small) fun name _ => ?_)
  obtain ⟨m,eq,look⟩ := Lookup.message s name
  have uniq : ∀ x, Scan.Lookup (fun m => m.name = name) s.messages.val x ↔ x = m :=
    fun _ => ⟨fun h => h.unique look, fun e => e.symm ▸ look⟩
  conv => arg 3; simp only [uniq,exists_eq_left]
  refine known eq ?_
  cases m with
  | none => exact refuses _
  | some m =>
    have len : m.fields.len = size ↔ m.fields.val.length = size.val :=
      ⟨fun e => by simpa using congrArg UScalar.val e, fun e => UScalar.val_inj (by simpa using e)⟩
    cases map : m.map_entry <;> by_cases h : m.fields.len = size <;>
      simp [map,← len,h,Pick] <;> first | exact is_ok rfl | exact refuses _

theorem layout_mem {s short size m} (h : Layout s short size (.Ok m)) : m ∈ s.messages.val := by
  obtain ⟨_,_,o,look,h⟩ := h
  cases o with
  | none => cases h
  | some other =>
    rcases h with ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq
    rw [Scan.Lookup] at look
    exact look.mem

abbrev EnumEntry := Str × Std.I32

/-- Ignore unrelated entries. Exactly the singleton expected spelling must
    remain when considering the two identity keys together. -/
def DenotesVariant (entries : List EnumEntry) (number : Std.I32) (name : Str) : Prop :=
  (entries.filter fun e => decide (e.2 = number ∨ e.1 = name)) = [(name,number)]

private def variantStep (number : Std.I32) (name : Str) (seen : Bool) (e : EnumEntry) :
    Ans Bool → Prop :=
  Pick (e.2 = number ∨ e.1 = name)
    (Pick (seen = false ∧ e = (name,number)) (Ok true) (Refuse .InvalidExtension))
    (Ok seen)

private theorem variant_gives (entries : Slice EnumEntry) (number : Std.I32) (name : Str) :
    Gives Eq (extensions.check_variant entries number name)
      (Goes (variantStep number name) (fun seen => Required (seen = true)) false entries.val) := by
  refine indexed (body := fun (seen,i) => extensions.check_variant_loop.body entries number name seen i)
    entries Prod.mk (fun _ _ => True) ?_ ?_ false trivial
  · intro i stop seen _
    have done : ¬ i < entries.len := by change ¬ i.val < entries.len.val; simp [stop]
    cases seen
    · rw [Required,pick_false Bool.false_ne_true]
      simp only [extensions.check_variant_loop.body,ite_eq_right done]
      exact ret (.done rfl)
    · rw [Required,pick_true rfl]
      simp only [extensions.check_variant_loop.body,ite_eq_right done]
      exact ret (.done rfl)
  · rintro i j ⟨word,num⟩ xs seen lt here next _
    refine ⟨?_,fun _ _ => trivial⟩
    have inside : i < entries.len := by change i.val < entries.len.val; simpa using lt
    have entry : entries.index_usize i = .ok (word,num) := by
      rw [Slice.index_usize_of_lt _ _ lt, Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans here)]
    have add : i + (⟨1,by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_eq_ok_iff.mpr next
    cases seen <;> by_cases hn : num = number <;> by_cases hw : word = name <;>
      simp [extensions.check_variant_loop.body,inside,entry,eq_str,ne_str,add,
        variantStep,pick_true True.intro,pick_false id,hn,hw] <;>
      first | exact ret .on | exact ret (.err rfl)

private theorem variant_meaning {xs : List EnumEntry} {num : Std.I32} {word : Str} {seen : Bool} {r}
    (h : Goes (variantStep num word) (fun b => Required (b = true)) seen xs r) :
    Required ((xs.filter fun e => decide (e.2 = num ∨ e.1 = word)) =
      (if seen then [] else [(word,num)])) r := by
  induction h with
  | nil h => simpa [Required,Pick] using h
  | @err seen e xs err bad =>
    rcases bad with ⟨hit,⟨_,no⟩ | ⟨wrong,eq⟩⟩ | ⟨_,no⟩
    · cases no
    · cases eq
      cases seen <;> simp [Required, Pick, hit, Refuse, Ok] at wrong ⊢ <;>
        intro h <;> exact (wrong h).elim
    · cases no
  | @on seen next e xs r step _ ih =>
    rcases step with ⟨hit,⟨⟨rfl,rfl⟩,eq⟩ | ⟨_,eq⟩⟩ | ⟨other,eq⟩ <;> cases eq
    · simpa using ih
    · simpa [other] using ih

theorem check_variant_exact (entries : Slice EnumEntry) (num : Std.I32) (word : Str) :
    Gives Eq (extensions.check_variant entries num word) (Required (DenotesVariant entries.val num word)) := by
  apply (variant_gives entries num word).all
  · exact fun _ h => variant_meaning h
  · intro a b ha hb
    by_cases yes : DenotesVariant entries.val num word
    · rw [Required,pick_true yes] at ha hb
      exact ha.trans hb.symm
    · rw [Required,pick_false yes] at ha hb
      exact ha.trans hb.symm

def Variant (s : Schema) (ty : Str) (n : Std.I32) (word : Str) : Ans Unit → Prop :=
  Named s.extension_package ty fun symbol answer =>
    ∃ e, Scan.Lookup (fun e => e.name = symbol) s.enums.val e ∧
      match e with
      | none => Refuse .InvalidExtension answer
      | some kind => Required (DenotesVariant kind.values.val n word) answer

theorem variant_exact {s : Schema} (fits : FitsPackage s) (ty : Str) (small : DescriptorSize.Short ty) (n word) :
    Gives Eq (extensions.Schema.variant s ty n word) (Variant s ty n word) := by
  refine known rfl (named_gives (qualified_room fits small) fun symbol _ => ?_)
  obtain ⟨e,eq,look⟩ := Lookup.enumeration s symbol
  have uniq : ∀ x, Scan.Lookup (fun e => e.name = symbol) s.enums.val x ↔ x = e :=
    fun _ => ⟨fun h => h.unique look,fun h => h.symm ▸ look⟩
  conv => arg 3; simp only [uniq,exists_eq_left]
  refine known eq ?_
  cases e with
  | none => exact refuses _
  | some kind => exact check_variant_exact kind.values n word

#print axioms variant_exact
#print axioms layout_gives
end AuthzProof.SchemaRules
