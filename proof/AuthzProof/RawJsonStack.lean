module
public import AuthzProof.JsonParse
public import AuthzProof.JsonGrammar

/-! What remains to be read after producing a value inside open containers. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.JsonRules
open Triple

/-- The suffix must finish every open container, with the innermost one
    first. The most recently produced node is its next child. -/
inductive Returns (limit : Nat) : List json.Container → Bytes → Nodes → json.Document → Prop
  | root {l ns doc} : trim l = [] → doc.nodes.val = ns → doc.root.val + 1 = ns.length →
      Returns limit [] l ns doc
  | array {frames l ns m after doc} {xs ys : alloc.vec.Vec Std.Usize} {child : Std.Usize} :
      child.val + 1 = ns.length → ys.val = xs.val ++ [child] →
      Parse limit (.items ys) frames.length l ns m after → Returns limit frames m after doc →
      Returns limit (.Array xs :: frames) l ns doc
  | object {frames l ns m after doc key} {xs ys : alloc.vec.Vec (Str × Std.Usize)} {child : Std.Usize} :
      child.val + 1 = ns.length → ys.val = xs.val ++ [(key, child)] →
      Parse limit (.members ys) frames.length l ns m after → Returns limit frames m after doc →
      Returns limit (.Object xs (some key) :: frames) l ns doc

/-- A value, an unfinished container after a child, or the end of the root. -/
def Unwinds (limit : Nat) (frames : List json.Container) (l : Bytes) (nodes : Nodes)
    (expect : Bool) (root : Option Std.Usize) (doc : json.Document) : Prop :=
  if expect then
    ∃ m ns, Parse limit .value frames.length l nodes m ns ∧ Returns limit frames m ns doc
  else match frames with
    | [] => trim l = [] ∧ doc.nodes.val = nodes ∧ root = some doc.root
    | .Array xs :: frames => ∃ m ns, Parse limit (.items xs) frames.length l nodes m ns ∧ Returns limit frames m ns doc
    | .Object xs _ :: frames => ∃ m ns, Parse limit (.members xs) frames.length l nodes m ns ∧ Returns limit frames m ns doc

theorem Returns.root_iff {limit l ns doc} :
    Returns limit [] l ns doc ↔ trim l = [] ∧ doc.nodes.val = ns ∧ doc.root.val + 1 = ns.length :=
  ⟨fun h => by cases h with | root a b c => exact ⟨a, b, c⟩, fun ⟨a, b, c⟩ => .root a b c⟩

theorem initial_unwinds {limit bytes doc} (fits : bytes.length ≤ 4194304) (valid : Utf8Valid bytes) :
    Unwinds limit [] (trim bytes) [] true none doc ↔ Reads limit bytes doc := by
  simp only [Unwinds, ite_true, List.length_nil, Returns.root_iff, Reads]
  constructor
  · rintro ⟨m, ns, parse, empty, rfl, root⟩
    exact ⟨fits, valid, m, parse, empty, root⟩
  · rintro ⟨_, _, m, p, empty, root⟩
    exact ⟨m, _, p, empty, rfl, root⟩

theorem returned_array {limit frames l ns doc} {child : Std.Usize} {xs ys : alloc.vec.Vec Std.Usize}
    (last : child.val + 1 = ns.length) (push : ys.val = xs.val ++ [child]) :
    Returns limit (.Array xs :: frames) l ns doc ↔ Unwinds limit (.Array ys :: frames) l ns false none doc := by
  simp only [Unwinds, Bool.false_eq_true, ite_false]
  constructor
  · intro h
    cases h with
    | @array _ _ _ _ _ _ _ readItems readChild last' push' run rest =>
      have same : readChild = child := UScalar.val_inj (by omega)
      subst readChild
      have eq : readItems = ys := Slice.val_inj (push'.trans push.symm)
      subst readItems
      exact ⟨_, _, run, rest⟩
  · rintro ⟨_, _, run, rest⟩
    exact .array last push run rest

theorem returned_object {limit frames l ns doc key} {child : Std.Usize} {xs ys : alloc.vec.Vec (Str × Std.Usize)}
    (last : child.val + 1 = ns.length) (push : ys.val = xs.val ++ [(key, child)]) :
    Returns limit (.Object xs (some key) :: frames) l ns doc ↔
      Unwinds limit (.Object ys none :: frames) l ns false none doc := by
  simp only [Unwinds, Bool.false_eq_true, ite_false]
  constructor
  · intro h
    cases h with
    | @object _ _ _ _ _ _ _ _ readMembers readChild last' push' run rest =>
      have same : readChild = child := UScalar.val_inj (by omega)
      subst readChild
      have eq : readMembers = ys := Slice.val_inj (push'.trans push.symm)
      subst readMembers
      exact ⟨_, _, run, rest⟩
  · rintro ⟨_, _, run, rest⟩
    exact .object last push run rest

theorem returned_root {limit l ns doc} {child : Std.Usize} (last : child.val + 1 = ns.length) :
    Returns limit [] l ns doc ↔ Unwinds limit [] l ns false (some child) doc := by
  simp only [Unwinds, Bool.false_eq_true, ite_false, Returns.root_iff, Option.some.injEq]
  constructor
  · rintro ⟨empty, nodes, atRoot⟩
    exact ⟨empty, nodes, UScalar.val_inj (by omega)⟩
  · rintro ⟨empty, nodes, rfl⟩
    exact ⟨empty, nodes, last⟩

def AttachMeaning (stack : List json.Container) (idx : Std.Usize)
    (r : core.result.Result (Option Std.Usize) json.Error × alloc.vec.Vec json.Container) : Prop :=
  ∀ limit l ns doc, idx.val + 1 = ns.length →
    (Returns limit stack.reverse l ns doc ↔
      match r.1 with
      | .Ok root => Unwinds limit r.2.val.reverse l ns false root doc
      | .Err _ => False)

theorem attach_exact (stack : alloc.vec.Vec json.Container) (child : Std.Usize) :
    ⦃⌜JsonParse.Roomy stack.val⌝⦄ json.attach stack child
    ⦃⇓ r => ⌜AttachMeaning stack.val child r⌝⦄ := by
  have shape : ∀ c, stack.val.getLast? = some c → c ∈ stack.val ∧ stack.val ≠ [] := fun c h =>
    ⟨List.mem_of_getLast? h, by rintro e; simp [e] at h⟩
  unfold json.attach
  mvcgen
  all_goals try solve | grind [JsonParse.Roomy, JsonParse.held, JsonParse.size_big]
  case vc1.success.h_1 none found =>
    rw [none] at found
    have empty : stack.val = [] := List.getLast?_eq_none_iff.mp found.1.symm
    intro limit l ns doc last
    simpa [empty, found.2] using returned_root (limit := limit) (l := l) (doc := doc) last
  case vc4 | vc8 =>
    all_goals
      subst_vars
      rename_i r _ popped _ pushed _ restacked top
      obtain ⟨outer, eq⟩ := List.getLast?_eq_some_iff.mp (popped.1.symm.trans top)
      intro limit l ns doc last
      simp only [restacked, popped.2, eq, List.dropLast_concat, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
      first
      | exact returned_array last pushed
      | exact returned_object last pushed
  all_goals
    subst_vars
    rename_i r _ popped top
    obtain ⟨outer, eq⟩ := List.getLast?_eq_some_iff.mp (popped.1.symm.trans top)
    intro limit l ns doc last
    simp only [eq, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact ⟨(fun h => by cases h), False.elim⟩

end AuthzProof.JsonRules
