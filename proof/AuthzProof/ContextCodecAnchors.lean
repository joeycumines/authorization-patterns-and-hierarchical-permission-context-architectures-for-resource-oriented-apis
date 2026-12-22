module
public import AuthzProof.ContextWireFraming

/-! Shared query validation and duplicate detection for both encodings. A
    resource's stored name decides equality, including the empty root name. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open alloc.vec (Vec)
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

abbrev Names := Vec name.Name

def Seen (known : List name.Name) (candidate : name.Name) : Prop :=
  candidate.path ∈ known.map (·.path)

theorem seen_iff {known : List name.Name} {candidate} :
    Seen known candidate ↔ ∃ n ∈ known, n.path = candidate.path := by
  simp [Seen, List.mem_map]

@[spec] theorem contains_name_spec (v : Slice name.Name) (n : name.Name) :
    ⦃⌜True⌝⦄ core.slice.Slice.contains name.Name.Insts.CoreCmpPartialEqName v n
    ⦃⇓ b => ⌜b = true ↔ Seen v.val n⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨b, observed, spec⟩ := AuthzProof.containsName v n
  exact ⟨b, observed, spec.trans seen_iff.symm⟩

@[spec] theorem copy_name (n : name.Name) :
    ⦃⌜True⌝⦄ name.Name.Insts.CoreCloneClone.clone n ⦃⇓ t => ⌜t = n⌝⦄ := by
  have elems : alloc.vec.CloneVec.clone alloc.string.CloneString n.segments = .ok n.segments := by
    apply alloc.vec.CloneVec.clone_eq_self_iff.mpr
    intro t mem
    rfl
  refine total_iff.mpr fun _ => ⟨n, ?_, rfl⟩
  cases n
  simp [name.Name.Insts.CoreCloneClone.clone, elems, alloc.string.String.clone]

def Floor : Option Str → Option Str
  | none => none
  | some text => if text.bytes.val = [] then none else some text

def QueryAnswer (service : Str) (anchors : Names) (maximum : context.Profile) (floor : Option Str) :
    Answer context.Query → Prop
  | .Ok result => service.bytes.val ≠ [] ∧ anchors.val ≠ [] ∧
      (anchors.val.map name.Name.path).Nodup ∧ result = ⟨service, anchors, maximum, Floor floor⟩
  | .Err err => err = .InvalidQuery ∧
      (service.bytes.val = [] ∨ anchors.val = [] ∨ ¬(anchors.val.map name.Name.path).Nodup)

theorem QueryAnswer.unique {service anchors maximum floor a b}
    (h : QueryAnswer service anchors maximum floor a) (g : QueryAnswer service anchors maximum floor b) : a = b := by
  cases a <;> cases b <;> simp_all [QueryAnswer] <;> grind

@[spec] theorem query_finish_spec (service : Str) (anchors : Names) (maximum : context.Profile) (floor : Option Str) :
    ⦃⌜True⌝⦄ context.codec.decoded_query service anchors maximum floor
    ⦃⇓ r => ⌜QueryAnswer service anchors maximum floor r⌝⦄ := by
  have walk (nonempty : service.bytes.val ≠ []) (someAnchors : anchors.val ≠ []) :
      ⦃⌜True⌝⦄ context.codec.decoded_query_loop ⟨anchors.val⟩ service anchors maximum floor (Vec.new _)
      ⦃⇓ r => ⌜QueryAnswer service anchors maximum floor r⌝⦄ := by
    refine loop_total
      (body := fun (s : Iter name.Name × Names) => context.codec.decoded_query_loop.body service anchors maximum floor s.1 s.2)
      (fun s => anchors.val = s.2.val ++ s.1.remaining ∧ (s.2.val.map name.Name.path).Nodup)
      (fun s => s.1.remaining.length) _ ?_ (⟨anchors.val⟩, Vec.new _)
      (by simp) (by simp [LoopBound.steps])
    rintro ⟨⟨remaining⟩, seen⟩ ⟨split, distinct⟩
    have bound := anchors.bound
    unfold context.codec.decoded_query_loop.body
    cases remaining with
    | nil =>
      have all : (anchors.val.map name.Name.path).Nodup := by simpa [split] using distinct
      cases floor <;> mvcgen <;> simp_all [QueryAnswer, Floor]
    | cons n ns =>
      mvcgen
      all_goals try simp only [QueryAnswer]
      all_goals try solve | grind
      · simp only [split, List.map_append, List.map_cons, List.nodup_append]
        have dup : Seen seen.val n := by grind
        exact ⟨trivial, .inr (.inr (fun d => d.2.2 n.path dup n.path (by simp) rfl))⟩
      · have absent : ¬ Seen seen.val n := by grind
        simp_all only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons,
          List.not_mem_nil, List.nodup_nil, List.mem_singleton, List.append_assoc, List.singleton_append,
          Seen, List.length_cons, List.length_append, and_true]
        grind
  unfold context.codec.decoded_query
  mvcgen [walk]
  all_goals try solve | simp_all [QueryAnswer]
  rename_i hService hAnchors
  exact walk (by simpa using hService) (by simpa using hAnchors) trivial

theorem query_finish_exact (service : Str) (anchors : Names) (maximum : context.Profile) (floor : Option Str)
    (result : Answer context.Query) :
    context.codec.decoded_query service anchors maximum floor = .ok result ↔
      QueryAnswer service anchors maximum floor result := by
  obtain ⟨found, eq, read⟩ := total (query_finish_spec service anchors maximum floor) trivial
  rw [eq, Result.ok.injEq]
  exact ⟨fun h => h ▸ read, read.unique⟩

def Recorded (seen : List name.Name) (anchor : name.Name) (out : Answer Unit × Names) : Prop :=
  match out.1 with
  | .Ok () => ¬ Seen seen anchor ∧ out.2.val = seen ++ [anchor]
  | .Err e => e = .MalformedWire ∧ Seen seen anchor ∧ out.2.val = seen

@[spec] theorem record_anchor_spec (anchor : name.Name) (seen : Names) :
    ⦃⌜seen.val.length + 1 < UScalarTy.Usize.size⌝⦄ context.codec.record_anchor anchor seen
    ⦃⇓ out => ⌜Recorded seen.val anchor out⌝⦄ := by
  unfold context.codec.record_anchor
  mvcgen <;> grind [Recorded]

end AuthzProof.ContextWire
