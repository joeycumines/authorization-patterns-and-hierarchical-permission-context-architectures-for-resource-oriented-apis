module
public import AuthzProof.OptionSchema

/-! §4.2. Option payload members. References inside a message need ordinary
imports; option-only visibility of the enclosing extension is insufficient. -/
@[expose] public section
open Aeneas.Bounded authz descriptor
namespace AuthzProof.SchemaRules
open Gives

def Refers (s : Schema) (source : Std.Usize) (name : Str) : Prop :=
  ∃ m, Scan.First (fun m => m.name = name) s.messages.val m ∧
    ∃ f g, s.files.val[source.val]? = some f ∧ s.files.val[m.file.val]? = some g ∧
      Visible s.files.val f false g.name

def PayloadType (s : Schema) (source : Std.Usize) (kind : Std.U8) (ty : Str) :
    Option Str → Prop
  | none => ty.bytes.val = []
  | some actual => SchemaDecodeExact.Qualified s.extension_package ty actual ∧
      (kind = ⟨11,by decide⟩ → Refers s source actual)

def InArm (arm : Str) : Option Str → Prop
  | none => arm.bytes.val = []
  | some declared => declared = arm

def PayloadMember (s : Schema) (msg : schema.Message) (number : Std.U32) (name : Str) (kind : Std.U8)
    (many : Bool) (ty arm : Str) : Prop :=
  ∃ f, Scan.First (fun c => c.number = number) msg.fields.val f ∧
    f.name = name ∧ f.kind = kind ∧ f.repeated = many ∧ f.delimited = false ∧
    InArm arm f.real_oneof ∧ PayloadType s msg.file kind ty f.type_name

theorem first_iff {α} {p : α → Prop} {xs : List α} {o} (lookup : Scan.Lookup p xs o) (x) :
    Scan.First p xs x ↔ o = some x :=
  ⟨fun h => lookup.unique (y := some x) h,fun h => by subst o; exact lookup⟩

theorem refers_some {s : Schema} {i n m f g}
    (lookup : Scan.Lookup (fun m => m.name = n) s.messages.val (some m))
    (owner : s.files.val[i.val]? = some f) (dep : s.files.val[m.file.val]? = some g) :
    Refers s i n ↔ Visible s.files.val f false g.name := by
  simp only [Refers,first_iff lookup,Option.some.injEq,exists_eq_left',owner,dep]
  exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h, fun h => ⟨_,_,rfl,rfl,h⟩⟩

private theorem required_yes {P : Prop} (h : P) :
    Gives Eq (Result.ok (.Ok ())) (Required P) := by rw [Required,pick_true h]; exact is_ok rfl

private theorem required_no {P : Prop} (h : ¬ P) :
    Gives Eq (Result.ok (.Err .InvalidExtension)) (Required P) := by
  rw [Required,pick_false h]; exact refuses _

theorem refers_known {s : Schema} (linked : Linked s) {source : Std.Usize}
    (owner : source.val < s.files.val.length) (n : Str) {m}
    (look : Scan.Lookup (fun m => m.name = n) s.messages.val (some m)) :
    ∃ b, extensions.Schema.sees s source (some m.file) = .ok b ∧ (b = true ↔ Refers s source n) := by
  have placed := linked.message_file m ((first_iff look m).mpr rfl).mem
  obtain ⟨b,run,seen⟩ := sees_known linked owner (some m.file) (by rintro _ ⟨⟩; exact placed)
  have here := List.getElem?_eq_getElem placed
  refine ⟨b,run,seen.trans ?_⟩
  rw [refers_some look (List.getElem?_eq_getElem owner) here]
  exact ⟨fun ⟨_,_,e,eg,v⟩ => by cases e; cases here.symm.trans eg; exact v, fun v => ⟨_,_,rfl,here,v⟩⟩

private theorem required_and {p q : Prop} {b : Bool}
    {k : core.ops.control_flow.ControlFlow (Ans Never) Unit → Result (Ans Unit)}
    (h : b = true ↔ p)
    (yes : p → Gives Eq (k (.Continue ())) (Required q))
    (no : k (.Break (.Err .InvalidExtension)) = .ok (.Err .InvalidExtension)) :
    Gives Eq (extensions.require b >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= k)
      (Required (p ∧ q)) := by
  cases b with
  | false =>
    have neg : ¬ p := fun hp => Bool.false_ne_true (h.mpr hp)
    exact becomes (y := _) (by exact no) (required_no (fun x => neg x.1))
  | true =>
    have pos := h.mp rfl
    rw [show (p ∧ q) = q from propext (and_iff_right pos)]
    exact yes pos

private theorem qualified_eq {s : Schema} (fits : FitsPackage s) (ty actual : Str)
    (size : DescriptorSize.Short ty) : ∃ name, descriptor.qualified s.extension_package ty = .ok name ∧
      (actual = name ↔ SchemaDecodeExact.Qualified s.extension_package ty actual) := by
  obtain ⟨full,eq,h⟩ := SchemaDecodeExact.qualified_total _ _ (qualified_room fits size)
  exact ⟨full,eq,⟨fun e => e.symm ▸ h, fun other => other.unique h⟩⟩

set_option hygiene false in
macro "check_reference" : tactic => `(tactic| (
  cases tyOut : field.type_name with
  | none =>
    refine known (show core.str.Str.is_empty ty = _ from textIsEmpty ty) ?_
    exact require_known (by simp [PayloadType])
  | some actual =>
    obtain ⟨full,eq,spells⟩ := qualified_eq fits ty actual small
    refine known rfl (known eq (known (textEquality actual full) ?_))
    refine required_and (p := SchemaDecodeExact.Qualified s.extension_package ty actual)
      (q := kind = ⟨11,by decide⟩ → Refers s msg.file actual)
      (decide_eq_true_iff.trans spells) (fun _ => ?_) rfl
    by_cases isMessage : kind = (⟨11,by decide⟩ : Std.U8)
    · rw [ite_eq_left isMessage]
      obtain ⟨m,found,look⟩ := Lookup.message s actual
      refine known rfl (known found ?_)
      cases m with
      | none =>
        refine required_no ?_
        intro h
        obtain ⟨other,first,_⟩ := h isMessage
        cases (first_iff look other).mp first
      | some other =>
        obtain ⟨b,run,ref⟩ := refers_known linked owner actual look
        refine known run ?_
        cases b
        · exact required_no (fun h => Bool.false_ne_true (ref.mpr (h isMessage)))
        · exact required_yes (fun _ => ref.mp rfl)
    · rw [ite_eq_right isMessage]
      exact required_yes fun h => (isMessage h).elim))

set_option maxHeartbeats 1200000 in
theorem member_gives {s : Schema} (linked : Linked s) (fits : FitsPackage s) (msg : schema.Message)
    (mem : msg ∈ s.messages.val) (number name kind many ty arm) (small : DescriptorSize.Short ty) :
    Gives Eq (extensions.Schema.member s msg number name kind many ty arm)
      (Required (PayloadMember s msg number name kind many ty arm)) := by
  have owner := linked.message_file _ mem
  obtain ⟨field,eq,look⟩ := Lookup.field msg number
  refine known eq ?_
  cases field with
  | none =>
    exact required_no (by simp [PayloadMember,first_iff look])
  | some field =>
    conv => arg 3; simp only [PayloadMember,first_iff look,Option.some.injEq,exists_eq_left']
    refine known (ne_str field.name name) ?_
    by_cases spelled : field.name = name
    case neg =>
      simp only [decide_eq_false spelled,Bool.not_false,ite_true]
      exact required_no (fun h => spelled h.1)
    simp only [spelled,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,true_and]
    by_cases good : field.kind = kind
    case neg =>
      rw [ite_eq_left (bne_iff_ne.mpr good)]
      exact required_no (fun h => good h.1)
    simp only [good,bne_self_eq_false,Bool.false_eq_true,ite_false,true_and]
    by_cases rep : field.repeated = many
    case neg =>
      rw [ite_eq_left (bne_iff_ne.mpr rep)]
      exact required_no (fun h => rep h.1)
    simp only [rep,bne_self_eq_false,Bool.false_eq_true,ite_false,true_and]
    cases delim : field.delimited
    · simp only [Bool.false_eq_true,ite_false,true_and]
      cases armOut : field.real_oneof with
      | none =>
        refine known (show core.str.Str.is_empty arm = _ from textIsEmpty arm) ?_
        refine required_and (by simp [InArm]) (fun _ => ?_) rfl
        check_reference
      | some declared =>
        refine known (eq_slice declared arm) ?_
        refine required_and (by simp [InArm]) (fun _ => ?_) rfl
        check_reference
    · exact required_no (fun h => Bool.noConfusion h.1)

#print axioms member_gives
end AuthzProof.SchemaRules
