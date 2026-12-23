module
public import AuthzProof.JsonText

/-! Parsing JSON returns on every input, and the document is no bigger than the text.

    The parser only appends nodes, so the weight of a node never changes once it is
    made. The weight still held on the stack stays within twice the bytes read. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonParse
open Triple JsonText

theorem snoc_induction {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ xs x, P xs → P (xs ++ [x])) (l : List α) : P l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons x xs ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-! ## Weight -/

/-- The nodes a value contains. -/
def kids : json.Value → List Nat
  | .Array items => items.val.map (·.val)
  | .Object members => members.val.map (·.2.val)
  | _ => []

/-- What a value weighs without the nodes it contains. -/
def own : json.Value → Nat
  | .Number raw => 1 + raw.val.length
  | .String text => 1 + text.bytes.val.length
  | .Object members => 1 + (members.val.map fun m => 1 + m.1.bytes.val.length).sum
  | _ => 1

def weights (nodes : List json.Value) : List Nat :=
  nodes.foldl (fun acc v => acc ++ [own v + ((kids v).map fun c => acc.getD c 0).sum]) []

/-- The weight of a node: its own and that of everything below it. -/
def weight (nodes : List json.Value) (i : Nat) : Nat := (weights nodes).getD i 0

theorem weights_push (nodes v) : weights (nodes ++ [v]) =
    weights nodes ++ [own v + ((kids v).map (weight nodes)).sum] := by
  simp [weights, List.foldl_append]; rfl

theorem weights_length (nodes) : (weights nodes).length = nodes.length := by
  induction nodes using snoc_induction with
  | nil => rfl
  | snoc xs x ih => rw [weights_push]; simp [ih]

theorem weight_old {nodes : List json.Value} {i : Nat} (h : i < nodes.length) (v) :
    weight (nodes ++ [v]) i = weight nodes i := by
  simp [weight, weights_push, List.getD_eq_getElem?_getD, List.getElem?_append, weights_length, h]

theorem weight_new (nodes : List json.Value) (v) :
    weight (nodes ++ [v]) nodes.length = own v + ((kids v).map (weight nodes)).sum := by
  simp [weight, weights_push, List.getD_eq_getElem?_getD, weights_length]

/-- Every node contains only earlier nodes. -/
def Grounded (nodes : List json.Value) : Prop :=
  ∀ i v, nodes[i]? = some v → ∀ c ∈ kids v, c < i

theorem Grounded.push {nodes : List json.Value} (g : Grounded nodes) {v}
    (inside : ∀ c ∈ kids v, c < nodes.length) : Grounded (nodes ++ [v]) := by
  intro i w h c hc
  rw [List.getElem?_append] at h
  split at h
  · exact g i w h c hc
  · have : i = nodes.length := by
      rcases Nat.lt_or_ge (i - nodes.length) 1 with h' | h'
      · omega
      · simp [List.getElem?_eq_none_iff.mpr (show [v].length ≤ i - nodes.length by simpa using h')] at h
    subst this; simp at h; exact inside c (h ▸ hc)

/-- A node weighs its own weight and that of the nodes it contains. -/
theorem weight_eq {nodes : List json.Value} (g : Grounded nodes) {i v} (h : nodes[i]? = some v) :
    weight nodes i = own v + ((kids v).map (weight nodes)).sum := by
  induction nodes using snoc_induction with
  | nil => simp at h
  | snoc xs x ih =>
    have g' : Grounded xs := fun j w hj c hc =>
      g j w (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj) c hc
    have old : ∀ c ∈ kids v, weight (xs ++ [x]) c = weight xs c := fun c hc =>
      weight_old (by
        have := g i v h c hc
        have := (List.getElem?_eq_some_iff.mp h).1; simp at this; omega) x
    rw [List.map_congr_left old]
    rw [List.getElem?_append] at h
    split at h
    · rename_i lt; rw [weight_old lt, ih g' h]
    · have : i = xs.length := by
        rcases Nat.lt_or_ge (i - xs.length) 1 with h' | h'
        · omega
        · simp [List.getElem?_eq_none_iff.mpr (show [x].length ≤ i - xs.length by simpa using h')] at h
      subst this; simp at h; subst h; exact weight_new xs x

/-! ## The stack -/

def held : json.Container → List Nat
  | .Array items => items.val.map (·.val)
  | .Object members _ => members.val.map (·.2.val)

def base : json.Container → Nat
  | .Array _ => 1
  | .Object members key => 1 + (members.val.map fun m => 1 + m.1.bytes.val.length).sum +
      (key.elim 0 fun k => 1 + k.bytes.val.length)

def load (nodes : List json.Value) (c : json.Container) : Nat :=
  base c + ((held c).map (weight nodes)).sum

/-- The nodes and the stack are well formed and weigh at most `budget`. -/
structure Held (nodes : List json.Value) (stack : List json.Container) (budget : Nat) : Prop where
  grounded : Grounded nodes
  inside : ∀ c ∈ stack, ∀ i ∈ held c, i < nodes.length
  light : (stack.map (load nodes)).sum ≤ budget

theorem load_old {nodes : List json.Value} {c} (h : ∀ i ∈ held c, i < nodes.length) (v) :
    load (nodes ++ [v]) c = load nodes c := by
  simp only [load]; rw [List.map_congr_left fun i hi => weight_old (h i hi) v]

theorem Held.grow {nodes stack b} (h : Held nodes stack b) {v}
    (inside : ∀ c ∈ kids v, c < nodes.length) : Held (nodes ++ [v]) stack b where
  grounded := h.grounded.push inside
  inside c hc i hi := by have := h.inside c hc i hi; simp; omega
  light := by rw [List.map_congr_left fun c hc => load_old (h.inside c hc) v]; exact h.light

theorem Held.mono {nodes stack a b} (h : Held nodes stack a) (le : a ≤ b) : Held nodes stack b :=
  ⟨h.grounded, h.inside, Nat.le_trans h.light le⟩

theorem Held.push {nodes stack a} (h : Held nodes stack a) {c}
    (inside : ∀ i ∈ held c, i < nodes.length) {b} (le : a + load nodes c ≤ b) :
    Held nodes (stack ++ [c]) b where
  grounded := h.grounded
  inside d hd := by
    rcases List.mem_append.mp hd with hd | hd
    · exact h.inside d hd
    · exact (List.mem_singleton.mp hd) ▸ inside
  light := by simp; have := h.light; omega

/-- Taking the top leaves room for it. -/
theorem Held.pop {nodes stack b c} (h : Held nodes stack b) (top : stack.getLast? = some c) :
    (∀ i ∈ held c, i < nodes.length) ∧ load nodes c ≤ b ∧
      Held nodes stack.dropLast (b - load nodes c) := by
  obtain ⟨xs, rfl⟩ := List.getLast?_eq_some_iff.mp top
  have l := h.light
  simp at l
  refine ⟨h.inside c (by simp), by omega, ⟨h.grounded, fun d hd => h.inside d (by simp at hd ⊢; exact .inl hd), ?_⟩⟩
  simp; omega

theorem own_pos (v) : 0 < own v := by cases v <;> simp [own] <;> omega

/-- A container is never longer than it is heavy. -/
theorem held_le_load (nodes c) (pos : ∀ i ∈ held c, 0 < weight nodes i) :
    (held c).length + 1 ≤ load nodes c := by
  have : ∀ l : List Nat, (∀ i ∈ l, 0 < weight nodes i) → l.length ≤ (l.map (weight nodes)).sum := by
    intro l h
    induction l with
    | nil => simp
    | cons x xs ih =>
      have := h x (by simp); have := ih fun i hi => h i (by simp [hi]); simp; omega
  have := this _ pos
  have : 1 ≤ base c := by cases c <;> simp [base] <;> omega
  simp only [load]; omega

theorem weight_pos {nodes : List json.Value} (g : Grounded nodes) {i} (h : i < nodes.length) :
    0 < weight nodes i := by
  rw [weight_eq g (List.getElem?_eq_getElem h)]; have := own_pos nodes[i]; omega

/-! ## Attaching a node -/

theorem size_big : UScalarTy.Usize.size = 2 ^ 64 := by decide

/-- A stack with room for one more entry in each container. -/
def Roomy (stack : List json.Container) : Prop :=
  stack.length ≤ 64 ∧ ∀ c ∈ stack, (held c).length + 1 < UScalarTy.Usize.size

theorem Held.roomy {nodes stack b} (h : Held nodes stack b) (small : b < 2 ^ 40)
    (deep : stack.length ≤ 64) : Roomy stack := by
  refine ⟨deep, fun c hc => ?_⟩
  have one := held_le_load nodes c fun i hi => weight_pos h.grounded (h.inside c hc i hi)
  have two : load nodes c ≤ (stack.map (load nodes)).sum := by
    obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hc
    simp; omega
  have := h.light; rw [size_big]; omega

/-- The top container now holds one more node. -/
theorem Held.attached {nodes stack a b} (h : Held nodes stack a) {c d : json.Container} {n : Nat}
    (top : stack.getLast? = some c) (inside : n < nodes.length)
    (more : load nodes d = load nodes c + weight nodes n) (has : held d = held c ++ [n])
    (le : a + weight nodes n ≤ b) : Held nodes (stack.dropLast ++ [d]) b := by
  have ⟨i, l, r⟩ := h.pop top
  refine r.push (fun j hj => ?_) (by omega)
  rw [has] at hj
  rcases List.mem_append.mp hj with hj | hj
  · exact i j hj
  · exact (List.mem_singleton.mp hj) ▸ inside

@[spec] theorem attach_spec (stack : alloc.vec.Vec json.Container) (node : Std.Usize) :
    ⦃⌜Roomy stack.val⌝⦄ json.attach stack node
    ⦃⇓ r => ⌜r.2.val.length ≤ stack.val.length ∧ ∀ nodes a b, Held nodes stack.val a →
      node.val < nodes.length → a + weight nodes node.val ≤ b →
      ∀ o, r.1 = .Ok o → Held nodes r.2.val b ∧
        ∀ x, o = some x → x.val < nodes.length ∧ weight nodes x.val ≤ b⌝⦄ := by
  refine total_iff.mpr fun ⟨deep, room⟩ => total (P := True) ?_ trivial
  have shape : ∀ c, stack.val.getLast? = some c → c ∈ stack.val ∧ stack.val ≠ [] := fun c h =>
    ⟨List.mem_of_getLast? h, by rintro e; simp [e] at h⟩
  unfold json.attach
  mvcgen
  case vc1.success.h_1 none found =>
    rw [none] at found
    have empty : stack.val = [] := List.getLast?_eq_none_iff.mp found.1.symm
    refine ⟨by rw [found.2, empty]; simp, fun nodes a b h inside le o e => ?_⟩
    cases e
    rw [found.2, empty, List.dropLast_nil]
    exact ⟨⟨h.grounded, by simp, by simp⟩, fun x e => by cases e; exact ⟨inside, by omega⟩⟩
  case vc4 | vc8 =>
    all_goals
      subst_vars
      rename_i r _ popped _ pushed _ restacked top
      refine ⟨by rw [restacked, popped.2]; have := (shape _ (popped.1.symm.trans top)).2
                 have := List.length_pos_iff.mpr this; simp; omega, fun nodes a b h inside le o e => ?_⟩
      cases e
      refine ⟨?_, by simp⟩
      rw [restacked, popped.2]
      refine h.attached (popped.1.symm.trans top) inside ?_ ?_ le
      · simp [load, base, held, pushed]; omega
      · simp [held, pushed]
  all_goals grind [held, size_big]

/-! ## The document -/

/-- What holds between steps of the parser. -/
structure Reading (bytes : Slice Std.U8) (nodes : alloc.vec.Vec json.Value)
    (stack : alloc.vec.Vec json.Container) (i : Std.Usize) (root : Option Std.Usize) : Prop where
  inside : i.val ≤ bytes.val.length
  few : nodes.val.length ≤ i.val
  deep : stack.val.length ≤ 64
  held : Held nodes.val stack.val (2 * i.val)
  root : ∀ r, root = some r → r.val < nodes.val.length ∧ weight nodes.val r.val ≤ 2 * i.val
  each : ∀ v ∈ nodes.val, own v ≤ 2 * i.val

/-- A document whose nodes form a forest no heavier than the text it was read from. -/
structure Bounded (doc : json.Document) (budget : Nat) : Prop where
  grounded : Grounded doc.nodes.val
  root : doc.root.val < doc.nodes.val.length
  light : weight doc.nodes.val doc.root.val ≤ budget
  each : ∀ v ∈ doc.nodes.val, own v ≤ budget

/-- Making a node and attaching it keeps the parser's state in order. -/
theorem Reading.made {bytes : Slice Std.U8} {nodes nodes' : alloc.vec.Vec json.Value}
    {stack : alloc.vec.Vec json.Container} {i j : Std.Usize} {a : Nat} {v : json.Value}
    {r : core.result.Result (Option Std.Usize) json.Error × alloc.vec.Vec json.Container} {o}
    (few : nodes.val.length ≤ i.val) (deep : stack.val.length ≤ 64) (h : Held nodes.val stack.val a)
    (each : ∀ v ∈ nodes.val, own v ≤ 2 * i.val) (inside : ∀ c ∈ kids v, c < nodes.val.length) (push : nodes'.val = nodes.val ++ [v])
    (attached : r.2.val.length ≤ stack.val.length ∧ ∀ all a b, Held all stack.val a →
      nodes.len.val < all.length → a + weight all nodes.len.val ≤ b →
      ∀ o, r.1 = .Ok o → Held all r.2.val b ∧
        ∀ x, o = some x → x.val < all.length ∧ weight all x.val ≤ b)
    (ok : r.1 = .Ok o) (cost : a + (own v + ((kids v).map (weight nodes.val)).sum) ≤ 2 * j.val)
    (next : i.val < j.val) (stop : j.val ≤ bytes.val.length) :
    Reading bytes nodes' r.2 j o := by
  have len : nodes.len.val = nodes.val.length := by simp
  have ⟨held, root⟩ := attached.2 nodes'.val a (2 * j.val) (push ▸ h.grow inside)
    (by rw [push, len]; simp) (by rw [push, len, weight_new]; exact cost) o ok
  refine ⟨stop, by rw [push]; simp; omega, Nat.le_trans attached.1 deep, held, root, fun w hw => ?_⟩
  rw [push] at hw
  rcases List.mem_append.mp hw with old | new
  · have := each w old; omega
  · rw [List.mem_singleton.mp new]; omega

/-- Pushing a container keeps the parser's state in order. -/
theorem Reading.opened {bytes : Slice Std.U8} {nodes : alloc.vec.Vec json.Value}
    {stack stack' : alloc.vec.Vec json.Container} {i j : Std.Usize} {root : Option Std.Usize}
    {a : Nat} {c : json.Container}
    (few : nodes.val.length ≤ i.val) (deep : stack.val.length < 64) (h : Held nodes.val stack.val a)
    (old : ∀ r, root = some r → r.val < nodes.val.length ∧ weight nodes.val r.val ≤ 2 * i.val)
    (each : ∀ v ∈ nodes.val, own v ≤ 2 * i.val)
    (push : stack'.val = stack.val ++ [c]) (inside : ∀ k ∈ JsonParse.held c, k < nodes.val.length)
    (cost : a + load nodes.val c ≤ 2 * j.val) (next : i.val < j.val)
    (stop : j.val ≤ bytes.val.length) : Reading bytes nodes stack' j root :=
  ⟨stop, by omega, by rw [push]; simp; omega, push ▸ h.push inside cost,
    fun r e => ⟨(old r e).1, by have := (old r e).2; omega⟩, fun v hv => by have := each v hv; omega⟩

@[spec] theorem scan_number_total (bytes : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜start.val ≤ bytes.val.length⌝⦄ json.scan_number bytes start
    ⦃⇓ r => ⌜∀ p, r = .Ok p → start.val < p.val ∧ p.val ≤ bytes.val.length⌝⦄ :=
  total_iff.mpr fun h => JsonScanNumber.scan_number_spec bytes start h

/-- The top container, once taken, leaves its load to spend. -/
theorem taken {nodes : List json.Value} {stack rest : alloc.vec.Vec json.Container} {b : Nat}
    (h : Held nodes stack.val b) (deep : stack.val.length ≤ 64) {o : Option json.Container} {c}
    (popped : o = stack.val.getLast? ∧ rest.val = stack.val.dropLast) (top : o = some c) :
    (∀ i ∈ held c, i < nodes.length) ∧ load nodes c ≤ b ∧ Held nodes rest.val (b - load nodes c) ∧
      rest.val.length < 64 := by
  have found := popped.1.symm.trans top
  have ⟨i, l, r⟩ := h.pop found
  refine ⟨i, l, popped.2 ▸ r, ?_⟩
  have : stack.val ≠ [] := by rintro e; simp [e] at found
  have := List.length_pos_iff.mpr this
  rw [popped.2]; simp; omega

theorem literal_bytes {α : Type} (n : Std.Usize) (l : List α) (h) :
    (Array.make n l h).to_slice.val = l := rfl

set_option maxHeartbeats 0 in
theorem parse_step (bytes : Slice Std.U8) (short : bytes.val.length < 2 ^ 36) (limit : Std.Usize)
    (nodes stack i expect root) (inv : Reading bytes nodes stack i root) :
    ⦃⌜True⌝⦄ json.parse_loop.body bytes limit nodes stack i expect root
    ⦃⇓ flow => ⌜match flow with
      | .cont t => Reading bytes t.1 t.2.1 t.2.2.1 t.2.2.2.2 ∧ i.val < t.2.2.1.val
      | .done r => ∀ doc, r = .Ok doc → Bounded doc (2 * bytes.val.length)⌝⦄ := by
  have small : 2 * i.val < 2 ^ 40 := by have := inv.inside; omega
  have enough : Short bytes := by unfold Short; rw [size_big]; omega
  have roomy := inv.held.roomy small inv.deep
  obtain ⟨inside, few, deep, held, root, each⟩ := inv
  unfold json.parse_loop.body json.max_depth json.max_members
  mvcgen
  all_goals try grind [size_big]
  all_goals first
    | (intro doc e; cases e; subst_vars
       exact ⟨held.grounded, (root _ rfl).1, Nat.le_trans (root _ rfl).2 (by omega),
         fun v hv => Nat.le_trans (each v hv) (by omega)⟩)
    | (refine (fun p => ?_ : _ ∧ _ → _) (taken held deep (by assumption) (by assumption))
       exact p.2.2.1.roomy (by omega) (Nat.le_of_lt p.2.2.2))
    | (refine ⟨?_, by grind⟩
       apply Reading.made few deep held each
       case push => assumption
       case attached => assumption
       case ok => grind
       case inside => simp [kids]
       case cost => simp [kids, own]; grind [List.length_take]
       case next => grind
       case stop => grind [literal_bytes])
    | (refine ⟨?_, by grind⟩
       apply Reading.opened few (by grind) held root each
       case push => assumption
       case inside => simp [AuthzProof.JsonParse.held]
       case cost => simp [load, base, AuthzProof.JsonParse.held]; grind
       case next => grind
       case stop => grind [literal_bytes])
    | (refine ⟨?_, by grind⟩
       subst_vars
       have p := taken held deep (by assumption) (by assumption)
       apply Reading.made few (Nat.le_of_lt p.2.2.2) p.2.2.1 each
       case push => assumption
       case attached => assumption
       case ok => grind
       case inside => exact p.1
       case cost =>
         have := p.2.1
         simp only [load, base, AuthzProof.JsonParse.held, kids, own] at *; grind
       case next => grind
       case stop => grind [literal_bytes])
    | (refine ⟨?_, by grind⟩
       subst_vars
       have p := taken held deep (by assumption) (by assumption)
       apply Reading.opened few p.2.2.2 p.2.2.1 root each
       case push => assumption
       case inside => exact p.1
       case cost =>
         have := p.2.1
         simp only [load, base, AuthzProof.JsonParse.held, Option.elim] at *; grind
       case next => grind
       case stop => grind [literal_bytes])

theorem parse_loop_spec (bytes : Slice Std.U8) (short : bytes.val.length < 2 ^ 36)
    (limit : Std.Usize) (nodes stack i expect root) (inv : Reading bytes nodes stack i root) :
    ⦃⌜True⌝⦄ json.parse_loop bytes limit nodes stack i expect root
    ⦃⇓ r => ⌜∀ doc, r = .Ok doc → Bounded doc (2 * bytes.val.length)⌝⦄ :=
  loop_total
    (body := fun (s : alloc.vec.Vec json.Value × alloc.vec.Vec json.Container × Std.Usize × Bool ×
        Option Std.Usize) =>
      json.parse_loop.body bytes limit s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun s => Reading bytes s.1 s.2.1 s.2.2.1 s.2.2.2.2)
    (fun s => bytes.val.length - s.2.2.1.val)
    (fun r => ∀ doc, r = .Ok doc → Bounded doc (2 * bytes.val.length))
    (by
      rintro ⟨nodes, stack, i, expect, root⟩ inv
      refine total_iff.mpr fun h => ?_
      have ⟨flow, e, q⟩ := total_iff.mp (parse_step bytes short limit nodes stack i expect root inv) h
      refine ⟨flow, e, ?_⟩
      cases flow with
      | cont t => have := q.1.inside; exact ⟨q.1, by dsimp only; omega⟩
      | done r => exact q)
    (nodes, stack, i, expect, root) inv
    (by have := inv.inside; simp only [LoopBound.steps]; rw [size_big]; omega)

/-- Parsing any bytes returns. A document it accepts is a forest no heavier than its text. -/
@[spec] theorem parse_spec (bytes : Slice Std.U8) (response : Bool) :
    ⦃⌜True⌝⦄ json.parse bytes response
    ⦃⇓ r => ⌜∀ doc, r = .Ok doc →
      bytes.val.length ≤ 4194304 ∧ Bounded doc (2 * bytes.val.length)⌝⦄ := by
  unfold json.parse json.max_bytes json.max_array_items
  have zero : (0 : Nat) ≤ bytes.val.length := Nat.zero_le _
  by_cases large : 4194304 < bytes.val.length
  · mvcgen <;> grind
  · have first : ∀ i : Std.Usize, i.val ≤ bytes.val.length → Reading bytes (alloc.vec.Vec.new _)
        (alloc.vec.Vec.new _) i none := fun i h =>
      ⟨h, by simp, by simp, ⟨fun _ _ h => by simp at h, by simp, by simp⟩, by simp, by simp⟩
    mvcgen [parse_loop_spec] <;> grind [size_big]

end AuthzProof.JsonParse
