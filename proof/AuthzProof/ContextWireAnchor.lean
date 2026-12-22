module
public import AuthzProof.PatternReads
public import AuthzProof.ContextWireFields
public import AuthzProof.ContextCodecAnchors

/-! The protobuf anchor has exactly one arm. A nonempty ServiceRoot
    payload is malformed wire; an invalid resource name is a local error. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

abbrev tag (n : Nat) (fits : n < UScalarTy.U32.size := by decide) : Std.U32 := ⟨n, fits⟩

/-- A field may refuse; the next stage reads only a successful field. -/
inductive Then (read : Answer α → Prop) (next : α → Answer β → Prop) : Answer β → Prop
  | ok (found : read (.Ok a)) (further : next a r) : Then read next r
  | err (failed : read (.Err err)) : Then read next (.Err err)

theorem Then.unique {read : Answer α → Prop} {next : α → Answer β → Prop}
    (rUnique : ∀ {a b}, read a → read b → a = b)
    (nUnique : ∀ x {a b}, next x a → next x b → a = b) {a b}
    (left : Then read next a) (right : Then read next b) : a = b := by
  cases left with
  | ok found further =>
    cases right with
    | ok found' further' => cases rUnique found found'; exact nUnique _ further further'
    | err failed => cases rUnique found failed
  | err failed =>
    cases right with
    | ok found _ => cases rUnique failed found
    | err failed' => exact congrArg core.result.Result.Err (core.result.Result.Err.inj (rUnique failed failed'))

theorem ByteFields.count {values : List wire.Value} {out : List (Vec Std.U8)}
    (h : ByteFields values (.Ok out)) : out.length = values.length := by
  induction values generalizing out with
  | nil => cases h; rfl
  | cons v vs ih => cases h with | append tail => simp [ih tail]

theorem ByteSelection.count {number fields out} (h : ByteSelection number fields (.Ok out)) :
    out.val.length ≤ fields.length := by
  calc
    _ = (occurrences number fields).length := ByteFields.count h
    _ ≤ fields.length := by simp [occurrences, List.length_filter_le]

def rootName : name.Name := ⟨Str.ofBytes [], Vec.new Str⟩

theorem root_name : name.Name.root = .ok rootName := rfl

def NamedResource (raw : Bytes) : Answer name.Name → Prop
  | .Ok name => Spells raw name
  | .Err .InvalidUtf8 => ¬ Utf8Valid raw
  | .Err .InvalidContext => Utf8Valid raw ∧ ¬ ∃ n, Spells raw n
  | .Err _ => False

theorem named_resource_unique {raw a b} (ha : NamedResource raw a) (hb : NamedResource raw b) : a = b := by
  cases a <;> cases b
  · rename_i n m
    exact congrArg core.result.Result.Ok (core.result.Result.Ok.inj
      (NameParse.Meaning.unique (bytes := raw) (a := .Ok n) (b := .Ok m) ha hb))
  · rename_i n e
    have spelled : Spells raw n := ha
    cases e <;> simp [NamedResource, spelled.2.1] at hb
    exact (hb n spelled).elim
  · rename_i e n
    have spelled : Spells raw n := hb
    cases e <;> simp [NamedResource, spelled.2.1] at ha
    exact (ha n spelled).elim
  · rename_i e f
    cases e <;> cases f <;> simp_all [NamedResource]

/-- Empty ServiceRoot or one valid resource name, including the error
    distinction needed to decide whether to discard a context. -/
def AnchorArms (roots resources : ByteVectors) (answer : Answer name.Name) : Prop :=
  if roots.val.length + resources.val.length = 1 then
    if roots.val.length = 1 then
      ∃ root ∈ roots.val, answer =
        (if root.val = [] then .Ok rootName else .Err .MalformedWire)
    else ∃ raw ∈ resources.val, NamedResource raw.val answer
  else answer = .Err .InvalidContext

theorem AnchorArms.unique {roots resources a b}
    (h : AnchorArms roots resources a) (g : AnchorArms roots resources b) : a = b := by
  unfold AnchorArms at h g
  split at h
  · rename_i sum
    rw [ite_eq_left sum] at g
    split at h
    · rename_i one
      rw [ite_eq_left one] at g
      obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨y, hy, rfl⟩ := g
      obtain ⟨z, only⟩ := List.length_eq_one_iff.mp one
      simp [only] at hx hy
      rw [hx, hy]
    · rename_i notRoot
      rw [ite_eq_right notRoot] at g
      obtain ⟨x, hx, ha⟩ := h
      obtain ⟨y, hy, hb⟩ := g
      obtain ⟨z, only⟩ := List.length_eq_one_iff.mp (show resources.val.length = 1 by omega)
      simp [only] at hx hy
      exact named_resource_unique (hx ▸ ha) (hy ▸ hb)
  · rename_i wrong
    rw [ite_eq_right wrong] at g
    exact h.trans g.symm

def AnchorFields (fields : Vec wire.Field) :=
  Then (ByteSelection (tag 1) fields.val) fun roots =>
    Then (ByteSelection (tag 2) fields.val) (AnchorArms roots)

def AnchorReads (bytes : Bytes) (out : Answer name.Name) : Prop :=
  (∃ fs, Framed bytes fs ∧ AnchorFields fs out) ∨
  ((¬ ∃ fs, Framed bytes fs) ∧ out = .Err .MalformedWire)

theorem AnchorReads.unique {bytes a b} (h : AnchorReads bytes a) (g : AnchorReads bytes b) : a = b := by
  rcases h with ⟨fields, parsed, reading⟩ | ⟨bad, rfl⟩
  · rcases g with ⟨other, parsed', reading'⟩ | ⟨bad, _⟩
    · have same := core.result.Result.Ok.inj (Frame.Meaning.unique parsed parsed')
      cases same
      unfold AnchorFields at reading reading'
      refine Then.unique (fun h g => ByteSelection.unique h g) ?_ reading reading'
      intro roots a b h g
      refine Then.unique (fun x y => ByteSelection.unique x y) ?_ h g
      intro names left right x y
      exact AnchorArms.unique x y
    · exact (bad ⟨fields, parsed⟩).elim
  · rcases g with ⟨other, parsed, _⟩ | ⟨_, rfl⟩
    · exact (bad ⟨other, parsed⟩).elim
    · rfl

private theorem parse_name_spec (s : Str) :
    ⦃⌜Utf8Valid s.bytes.val⌝⦄ name.Name.parse s
    ⦃⇓ r => ⌜NameParse.Meaning s.bytes.val r⌝⦄ :=
  total_iff.mpr (NameParse.parse_total s)

private theorem bytes_spec (fs : Slice wire.Field) (n : Std.U32) :
    ⦃⌜True⌝⦄ context.codec.decode_bytes fs n
    ⦃⇓ r => ⌜ByteSelection n fs.val r ∧ ∀ out, r = .Ok out → out.val.length ≤ fs.val.length⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨r, eq, read⟩ := bytes_total fs n
  exact ⟨r, eq, read, fun _ same => by cases same; exact read.count⟩

theorem wire_frame_spec (input : Slice Std.U8) :
    ⦃⌜True⌝⦄ wire.decode input .Message
    ⦃⇓ r => ⌜Frame.Meaning .Message input.val r ∧
      ∀ fields, r = .Ok fields → fields.val.length ≤ 4194304⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨r, eq, meaning⟩ := Frame.total input .Message
  refine ⟨r, eq, meaning, fun fs same => ?_⟩
  cases same
  exact Nat.le_trans meaning.success_bounds.1 meaning.success_bounds.2

@[spec] theorem string_from_utf8 (data : Vec Std.U8) :
    ⦃⌜True⌝⦄ alloc.string.String.from_utf8 data
    ⦃⇓ r => ⌜match r with | .Ok s => s.bytes = data ∧ Utf8Valid data.val
                          | .Err _ => ¬ Utf8Valid data.val⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  rcases StringBytes.parse_total data with ⟨valid, eq⟩ | ⟨invalid, e, eq⟩
  · exact ⟨_, eq, rfl, valid⟩
  · exact ⟨_, eq, invalid⟩

theorem anchor_spec (input : Slice Std.U8) :
    ⦃⌜True⌝⦄ context.codec.decode_anchor_bytes input ⦃⇓ r => ⌜AnchorReads input.val r⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨frame, decode, meaning⟩ := Frame.total input .Message
  unfold context.codec.decode_anchor_bytes
  rw [decode, bind_ok]
  cases frame with
  | Err e => exact ⟨_, rfl, .inr ⟨(framing_refusal input).mp ⟨e,decode⟩, rfl⟩⟩
  | Ok fs =>
    obtain ⟨roots, first, rootFields⟩ := bytes_total fs.deref (tag 1)
    obtain ⟨names, second, nameFields⟩ := bytes_total fs.deref (tag 2)
    simp only [tag] at first second
    simp only [first, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases roots with
    | Err e => exact ⟨_,rfl,.inl ⟨fs,meaning,.err rootFields⟩⟩
    | Ok roots =>
      simp only [second, bind_ok]
      cases names with
      | Err e => exact ⟨_,rfl,.inl ⟨fs,meaning,.ok rootFields (.err nameFields)⟩⟩
      | Ok names =>
        have bound : fs.val.length ≤ 4194304 := Nat.le_trans meaning.success_bounds.1 meaning.success_bounds.2
        have r := rootFields.count
        have n := nameFields.count
        change roots.val.length ≤ fs.val.length at r
        change names.val.length ≤ fs.val.length at n
        let sum := roots.val.length + names.val.length
        have fits : sum < UScalarTy.Usize.size := by
          have : 8388608 < UScalarTy.Usize.size := by decide
          unfold sum; omega
        have add : roots.len + names.len = Result.ok (⟨sum,fits⟩ : Std.Usize) :=
          UScalar.add_eq_ok_iff.mpr (by simp [sum])
        have finish : ∀ out, AnchorArms roots names out → AnchorReads input.val out :=
          fun _ arms => .inl ⟨fs,meaning,.ok rootFields (.ok nameFields arms)⟩
        simp only [add, bind_ok]
        by_cases one : sum = 1
        · have eq : (⟨sum,fits⟩ : Std.Usize) = ⟨1,by decide⟩ := UScalar.val_inj one
          simp only [eq, bne_self_eq_false, Bool.false_eq_true, ite_false]
          unfold sum at one
          by_cases root : roots.val.length = 1
          · have len : roots.len = (⟨1,by decide⟩ : Std.Usize) := UScalar.val_inj (by simpa)
            obtain ⟨v, list⟩ := List.length_eq_one_iff.mp root
            have index := SchemaRules.index_known (v := roots) (i := (⟨0,by decide⟩ : Std.Usize))
              (show roots.val[0]? = some v by rw [list]; rfl)
            simp only [len,ite_true,index,bind_ok]
            by_cases empty : v.val = []
            · exact ⟨.Ok rootName,by simp [Vec.is_empty,empty,root_name],
                finish _ (by rw [AnchorArms,ite_eq_left one,ite_eq_left root]; simp [list,empty])⟩
            · exact ⟨.Err .MalformedWire,by simp [Vec.is_empty,empty],
                finish _ (by rw [AnchorArms,ite_eq_left one,ite_eq_left root]; simp [list,empty])⟩
          · have len : roots.len ≠ (⟨1,by decide⟩ : Std.Usize) :=
              fun h => root (by simpa using congrArg UScalar.val h)
            obtain ⟨v,list⟩ := List.length_eq_one_iff.mp (show names.val.length = 1 by omega)
            have index := SchemaRules.index_known (v := names) (i := (⟨0,by decide⟩ : Std.Usize))
              (show names.val[0]? = some v by rw [list]; rfl)
            have found : ∀ out, NamedResource v.val out → AnchorReads input.val out := by
              intro out law
              apply finish
              rw [AnchorArms,ite_eq_left one,ite_eq_right root]
              exact ⟨v,by simp [list],law⟩
            simp only [len,ite_false,index,bind_ok,StringBytes.copy,Vec.deref_eq]
            rcases StringBytes.parse_total v with ⟨valid,read⟩ | ⟨bad,e,read⟩
            · obtain ⟨parsed,call,law⟩ := NameParse.parse_total ⟨v⟩ valid
              simp only [read,bind_ok,alloc.string.String.deref,alloc.string.String.as_str,call]
              cases parsed with
              | Ok x => exact ⟨_,rfl,found (.Ok x) law⟩
              | Err e =>
                refine ⟨_,rfl,found (.Err .InvalidContext) ⟨valid,?_⟩⟩
                rintro ⟨x,h⟩
                cases NameParse.Meaning.unique (bytes := v.val) (a := .Err e) (b := .Ok x) law h
            · exact ⟨_,by rw [read,bind_ok],found (.Err .InvalidUtf8) bad⟩
        · have ne : (⟨sum,fits⟩ : Std.Usize) ≠ ⟨1,by decide⟩ :=
            fun h => one (congrArg UScalar.val h)
          exact ⟨.Err .InvalidContext,by simp [ne],finish _ (by rw [AnchorArms,ite_eq_right one])⟩

theorem anchor_exact (input : Slice Std.U8) (out : Answer name.Name) :
    context.codec.decode_anchor_bytes input = .ok out ↔ AnchorReads input.val out := by
  obtain ⟨found, eq, read⟩ := total (anchor_spec input) trivial
  rw [eq, Result.ok.injEq]
  exact ⟨fun h => h ▸ read, read.unique⟩

end AuthzProof.ContextWire
