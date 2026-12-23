module
public import AuthzProof.ProjectionGroups
public import AuthzProof.ContextProjectionAnchors

/-! §4.1. Admitted anchors are pooled by the name each resolves to. A context
    is returned once per canonical anchor, in name order, and lists every
    requested spelling that landed there. Anchors that resolve to nothing the
    caller may see are left out without a word. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionAnchors
open Triple ContextProjectionAnchors NameOrder Hierarchy PlanNames ContextWire

abbrev Pool := name.Name × alloc.vec.Vec name.Name

/-- What the requested anchor resolves to: a context, nothing, or a broken alias table. -/
def Lands (catalog : descriptor.Catalog) (aliases : Slice alias.Alias) (n : name.Name)
    (out : Checked (Option name.Name)) : Prop :=
  ∃ r, Resolved (.Verified aliases) n.segments.val r ∧ AnchorOutcome catalog n r out

theorem Lands.unique {catalog aliases n x y} (h : Lands catalog aliases n x) (g : Lands catalog aliases n y) : x = y := by
  obtain ⟨r, hr, hx⟩ := h
  obtain ⟨_, gr, hy⟩ := g
  obtain rfl := hr.unique gr
  unfold AnchorOutcome at hx hy
  split at hx
  · rename_i c; rw [ite_eq_left c] at hy; exact hx.trans hy.symm
  · rename_i c
    rw [ite_eq_right c] at hy
    split at hx
    · rename_i d; rw [ite_eq_left d] at hy; exact hx.trans hy.symm
    · rename_i d
      rw [ite_eq_right d] at hy
      rcases x with (_ | a) | e <;> rcases y with (_ | b) | e' <;> try contradiction
      · obtain rfl := core.result.Result.Ok.inj (NameParse.Meaning.unique hx.1 hy.1); rfl
      · exact absurd ⟨a, hx⟩ hy.2
      · exact absurd ⟨b, hy⟩ hx.2
      · rw [hx.1, hy.1]

/-! ## Pooling -/

/-- The pools of the anchors read so far. `told n c` says anchor `n` lands on `c`. -/
structure Pooled (told : name.Name → name.Name → Prop) (k : Nat) (out : List Pool) : Prop where
  size : out.length ≤ k
  canon : ∀ g ∈ out, Canonical g.1
  names : ∀ n c, told n c → Canonical n
  once : (out.map (·.1)).Nodup
  each : ∀ g ∈ out, g.2.val.Pairwise (Lt path) ∧ g.2.val ≠ [] ∧ g.2.val.length ≤ k ∧ ∀ n, n ∈ g.2.val ↔ told n g.1
  all : ∀ n c, told n c → ∃ g ∈ out, g.1 = c

theorem Pooled.congr {told told' k out} (p : Pooled told k out) (h : ∀ n c, told n c ↔ told' n c) : Pooled told' k out :=
  ⟨p.size, p.canon, fun n c t => p.names n c ((h n c).mpr t), p.once,
    fun g m => by obtain ⟨a, b, c, d⟩ := p.each g m; exact ⟨a, b, c, fun n => (d n).trans (h n _)⟩,
    fun n c t => p.all n c ((h n c).mpr t)⟩

theorem Pooled.weaken {told k k' out} (p : Pooled told k out) (h : k ≤ k') : Pooled told k' out :=
  ⟨Nat.le_trans p.size h, p.canon, p.names, p.once,
    fun g m => by obtain ⟨a, b, c, d⟩ := p.each g m; exact ⟨a, b, Nat.le_trans c h, d⟩, p.all⟩

private theorem Pooled.join {told k out} (p : Pooled told k out) {i : Nat} {c : name.Name} {es es' : alloc.vec.Vec name.Name}
    {n : name.Name} (cn : Canonical n) (hi : out[i]? = some (c, es)) (put : Added path es.val n es'.val) :
    Pooled (fun m d => told m d ∨ m = n ∧ d = c) (k + 1) (out.set i (c, es')) := by
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp hi
  have firsts : (out.set i (c, es')).map (·.1) = out.map (·.1) := by
    rw [List.map_set]
    conv_rhs => rw [← List.set_getElem_self (as := out.map (·.1)) (i := i) (by simpa using li)]
    simp [ei]
  have other : ∀ g ∈ out.set i (c, es'), g = (c, es') ∨ g ∈ out ∧ g.1 ≠ c := by
    intro g m
    obtain ⟨j, hj⟩ := List.getElem?_of_mem m
    by_cases e : j = i
    · subst e; rw [List.getElem?_set_self li] at hj; exact .inl (Option.some.inj hj).symm
    · rw [List.getElem?_set_ne (Ne.symm e)] at hj
      refine .inr ⟨List.mem_of_getElem? hj, fun same => e ?_⟩
      obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
      have := (List.Nodup.getElem_inj_iff p.once (i := j) (j := i) (hi := by simpa using lj) (hj := by simpa using li)).mp
        (by simp [ej, ei, same])
      exact this
  obtain ⟨sorted, _, few, law⟩ := p.each _ (List.mem_of_getElem? hi)
  have few : es.val.length ≤ k := few
  refine ⟨by simp; have := p.size; omega, fun g m => ?_, fun m d t => ?_, firsts ▸ p.once, fun g m => ?_, fun m d t => ?_⟩
  · rcases other g m with rfl | ⟨m, _⟩
    · exact show Canonical (c, es).1 from p.canon _ (List.mem_of_getElem? hi)
    · exact p.canon g m
  · rcases t with t | ⟨rfl, _⟩
    · exact p.names m d t
    · exact cn
  · rcases other g m with rfl | ⟨m, ne⟩
    · refine ⟨put.1, List.ne_nil_of_mem ((put.2.1 n).mpr (.inr rfl)), by have := put.2.2; show es'.val.length ≤ _; omega, fun m => ?_⟩
      show m ∈ es'.val ↔ _
      rw [put.2.1, law]; simp
    · obtain ⟨a, b, l, d⟩ := p.each g m
      exact ⟨a, b, by omega, fun m => (d m).trans ⟨.inl, fun h => h.elim id fun h => absurd h.2 ne⟩⟩
  · have have_ : ∀ d, d ∈ out.map (·.1) → ∃ g ∈ out.set i (c, es'), g.1 = d := fun d m => by
      rw [← firsts] at m; exact List.mem_map.mp m
    rcases t with t | ⟨_, rfl⟩
    · obtain ⟨g, m, e⟩ := p.all m d t
      exact have_ d (List.mem_map.mpr ⟨g, m, e⟩)
    · exact have_ d (List.mem_map.mpr ⟨_, List.mem_of_getElem? hi, rfl⟩)

private theorem Pooled.open_ {told k out} (p : Pooled told k out) {n c : name.Name} (cn : Canonical n) (cc : Canonical c)
    (fresh : ∀ g ∈ out, g.1 ≠ c) {es : alloc.vec.Vec name.Name} (only : es.val = [n]) :
    Pooled (fun m d => told m d ∨ m = n ∧ d = c) (k + 1) (out ++ [(c, es)]) := by
  refine ⟨by simp [p.size], fun g m => ?_, fun m d t => ?_, ?_, fun g m => ?_, fun m d t => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact p.canon g m
    · rw [List.mem_singleton.mp m]; exact cc
  · rcases t with t | ⟨rfl, _⟩
    · exact p.names m d t
    · exact cn
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨p.once, by simp, fun a ha b hb e => ?_⟩
    obtain ⟨g, m, rfl⟩ := List.mem_map.mp ha
    exact fresh g m (e.trans (by simpa using hb))
  · rcases List.mem_append.mp m with m | m
    · obtain ⟨a, b, l, d⟩ := p.each g m
      exact ⟨a, b, by omega, fun m' => (d m').trans ⟨.inl, fun h => h.elim id fun h => absurd h.2 (fresh g m)⟩⟩
    · rw [List.mem_singleton.mp m]
      refine ⟨by rw [only]; exact List.pairwise_singleton .., by rw [only]; simp, by rw [only]; simp, fun m' => ?_⟩
      show m' ∈ es.val ↔ _
      rw [only, List.mem_singleton]
      refine ⟨fun e => .inr ⟨e, rfl⟩, fun h => h.elim (fun t => ?_) (·.1)⟩
      obtain ⟨g, mg, e⟩ := p.all m' c t
      exact absurd e (fresh g mg)
  · rcases t with t | ⟨_, rfl⟩
    · obtain ⟨g, m, e⟩ := p.all m d t
      exact ⟨g, List.mem_append_left _ m, e⟩
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩

private theorem found (out : alloc.vec.Vec Pool) (c : name.Name) (canon : ∀ g ∈ out.val, Canonical g.1) (cc : Canonical c) :
    ∃ r, context.resolve_anchors_loop0_loop0 out c ⟨0, by decide⟩ = .ok r ∧
      match r with
      | none => ∀ g ∈ out.val, g.1 ≠ c
      | some i => ∃ es, out.val[i.val]? = some (c, es) := by
  have walk : ⦃⌜True⌝⦄ context.resolve_anchors_loop0_loop0 out c ⟨0, by decide⟩
      ⦃⇓ r => ⌜match r with
        | none => ∀ g ∈ out.val, g.1 ≠ c
        | some i => ∃ es, out.val[i.val]? = some (c, es)⌝⦄ := by
    refine loop_total (σ := Std.Usize) (fun i => i.val ≤ out.val.length ∧ ∀ g ∈ out.val.take i.val, g.1 ≠ c)
      (fun i => out.val.length - i.val) (fun r : Option Std.Usize => match r with
        | none => ∀ g ∈ out.val, g.1 ≠ c
        | some i => ∃ es, out.val[i.val]? = some (c, es)) ?_ _ ⟨Nat.zero_le _, by simp⟩
      (by have := out.bound; simp [LoopBound.steps]; omega)
    rintro i ⟨le, fresh⟩
    refine total_iff.mpr fun _ => ?_
    unfold context.resolve_anchors_loop0_loop0.body
    by_cases lt : i < out.len
    case neg =>
      simp only [lt, ite_false]
      refine ⟨_, rfl, ?_⟩
      have := outside lt
      rwa [List.take_of_length_le this] at fresh
    have li := (inside out i).mp lt
    have hg := List.getElem?_eq_getElem li
    generalize out.val[i.val] = g at hg
    obtain ⟨n, es⟩ := g
    have eq := nameEqualityTrue (canon _ (List.mem_of_getElem? hg)) cc
    simp only [lt, ite_true, ProjectionMerge.known hg, bind_ok, nameEquality] at eq ⊢
    by_cases same : n.path = c.path
    · obtain rfl : n = c := eq.mp (by simp [same])
      simp only [decide_true, ite_true]
      exact ⟨_, rfl, es, hg⟩
    · obtain ⟨j, rj, ej⟩ := total (add_spec i ⟨1, by decide⟩) (by have := out.bound; show i.val + 1 < _; omega)
      have ej : j.val = i.val + 1 := ej
      simp only [same, decide_false, Bool.false_eq_true, ite_false, rj, bind_ok]
      refine ⟨_, rfl, ⟨show j.val ≤ _ by omega, fun g m => ?_⟩, show _ - j.val < _ by omega⟩
      rw [ej, List.take_add_one, hg] at m
      rcases List.mem_append.mp m with m | m
      · exact fresh g m
      · rw [show g = (n, es) by simpa using m]; rintro rfl; exact same rfl
  exact total walk trivial

/-! ## Sorting the pools -/

abbrev lead (g : Pool) : Bytes := path g.1

private theorem namesClone (v : alloc.vec.Vec name.Name) :
    alloc.vec.CloneVec.clone name.Name.Insts.CoreCloneClone v = .ok v :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr fun n _ => nameClone n

private theorem insert_pool (xs : alloc.vec.Vec Pool) (x : Pool) (sorted : xs.val.Pairwise (Lt lead))
    (fresh : ∀ g ∈ xs.val, lead g ≠ lead x) (room : xs.val.length + 2 < UScalarTy.Usize.size) :
    ∃ ys, context.insert_resolved_anchor xs x = .ok ys ∧ Added lead xs.val x ys.val := by
  have walk : ⦃⌜True⌝⦄ context.insert_resolved_anchor_loop xs x (alloc.vec.Vec.new Pool) false ⟨0, by decide⟩
      ⦃⇓ r => ⌜r.1 = x ∧ Placing lead xs.val x xs.val.length r.2.2 r.2.1.val⌝⦄ := by
    refine loop_total (σ := Pool × alloc.vec.Vec Pool × Bool × Std.Usize)
      (fun s => s.1 = x ∧ Placing lead xs.val x s.2.2.2.val s.2.2.1 s.2.1.val) (fun s => xs.val.length - s.2.2.2.val)
      (fun r : Pool × alloc.vec.Vec Pool × Bool => r.1 = x ∧ Placing lead xs.val x xs.val.length r.2.2 r.2.1.val) ?_ _
      ⟨rfl, .nil⟩ (by simp [LoopBound.steps]; omega)
    rintro ⟨x', out, placed, i⟩ ⟨rfl, inv⟩
    dsimp only at inv sorted fresh ⊢
    have le := inv.le
    have size := inv.size
    refine total_iff.mpr fun _ => ?_
    unfold context.insert_resolved_anchor_loop.body
    by_cases lt : i < xs.len
    case neg =>
      simp only [lt, ite_false]
      exact ⟨_, rfl, rfl, Nat.le_antisymm le (outside lt) ▸ inv⟩
    have li := (inside xs i).mp lt
    have hb := List.getElem?_eq_getElem li
    generalize xs.val[i.val] = b at hb
    obtain ⟨n, v⟩ := b
    obtain ⟨m, w⟩ := x'
    obtain ⟨j, rj, ej⟩ := total (add_spec i ⟨1, by decide⟩) (by show i.val + 1 < _; omega)
    have ej : j.val = i.val + 1 := ej
    obtain ⟨o, ro, cmp⟩ := total (name_order_spec n m) trivial
    simp only [lt, ite_true, ProjectionMerge.known hb, nameClone, namesClone, ro, bind_ok]
    cases placed with
    | true =>
      obtain ⟨ys, ry, ey⟩ := total (push_spec out (n, v)) (by omega)
      simp only [ite_true, bind_ok, ry, rj]
      obtain ⟨a, b⟩ := inv.pass sorted hb rfl ej ey
      exact ⟨_, rfl, ⟨rfl, a⟩, b⟩
    | false =>
      have start := inv.start rfl
      cases o with
      | lt =>
        obtain ⟨ys, ry, ey⟩ := total (push_spec out (n, v)) (by omega)
        simp only [Bool.false_eq_true, ite_false, bind_ok, ry, rj]
        obtain ⟨a, b⟩ := inv.step sorted hb cmp (fun _ => rfl) ej ey
        exact ⟨_, rfl, ⟨rfl, a⟩, b⟩
      | eq => exact absurd (compare_eq cmp rfl) (fresh _ (List.mem_of_getElem? hb))
      | gt =>
        obtain ⟨ys, ry, ey⟩ := total (push_spec out (m, w)) (by omega)
        obtain ⟨zs, rz, ez⟩ := total (push_spec ys (n, v)) (by rw [ey]; simp; omega)
        simp only [Bool.false_eq_true, ite_false, bind_ok, ry, rz, rj]
        obtain ⟨a, b⟩ := inv.both sorted hb cmp ej ey ez
        exact ⟨_, rfl, ⟨rfl, a⟩, b⟩
  obtain ⟨⟨x', out, placed⟩, run, e, law⟩ := total walk trivial
  dsimp only at e law
  subst e
  unfold context.insert_resolved_anchor
  simp only [run, bind_ok]
  cases placed with
  | true => exact ⟨_, rfl, law.done (Nat.le_refl _)⟩
  | false =>
    have start := law.start rfl
    exact ⟨_, alloc.vec.Vec.push_of_lt out x' (by omega), law.close (Nat.le_refl _) rfl⟩

private theorem sort_pools (xs : alloc.vec.Vec Pool) (apart : xs.val.Pairwise fun a b => lead a ≠ lead b)
    (room : xs.val.length + 2 < UScalarTy.Usize.size) :
    ∃ ys, context.sort_resolved_anchors xs = .ok ys ∧ ys.val.Pairwise (Lt lead) ∧ ∀ g, g ∈ ys.val ↔ g ∈ xs.val := by
  have walk : ⦃⌜True⌝⦄ context.sort_resolved_anchors_loop xs (alloc.vec.Vec.new Pool) ⟨0, by decide⟩
      ⦃⇓ ys => ⌜ys.val.Pairwise (Lt lead) ∧ ∀ g, g ∈ ys.val ↔ g ∈ xs.val⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec Pool × Std.Usize)
      (fun s => s.2.val ≤ xs.val.length ∧ s.1.val.length ≤ s.2.val ∧ s.1.val.Pairwise (Lt lead) ∧
        ∀ g, g ∈ s.1.val ↔ g ∈ xs.val.take s.2.val)
      (fun s => xs.val.length - s.2.val)
      (fun ys : alloc.vec.Vec Pool => ys.val.Pairwise (Lt lead) ∧ ∀ g, g ∈ ys.val ↔ g ∈ xs.val) ?_
      (alloc.vec.Vec.new Pool, ⟨0, by decide⟩) ⟨Nat.zero_le _, by simp, by simp, by simp⟩ (by simp [LoopBound.steps]; omega)
    rintro ⟨out, i⟩ ⟨le, size, sorted, mem⟩
    dsimp only at le size sorted mem ⊢
    refine total_iff.mpr fun _ => ?_
    unfold context.sort_resolved_anchors_loop.body
    by_cases lt : i < xs.len
    case neg =>
      simp only [lt, ite_false]
      refine ⟨_, rfl, sorted, fun g => ?_⟩
      rw [mem, List.take_of_length_le (outside lt)]
    have li := (inside xs i).mp lt
    have hx := List.getElem?_eq_getElem li
    have cut : xs.val = xs.val.take i.val ++ xs.val[i.val] :: xs.val.drop (i.val + 1) := by simp
    generalize xs.val[i.val] = x at hx cut
    have fresh : ∀ g ∈ out.val, lead g ≠ lead x := fun g m => by
      rw [cut] at apart
      exact (List.pairwise_append.mp apart).2.2 g ((mem g).mp m) x List.mem_cons_self
    obtain ⟨n, v⟩ := x
    obtain ⟨ys, run, sorted', mem', size'⟩ := insert_pool out (n, v) sorted fresh (by omega)
    obtain ⟨j, rj, ej⟩ := total (add_spec i ⟨1, by decide⟩) (by show i.val + 1 < _; omega)
    have ej : j.val = i.val + 1 := ej
    simp only [lt, ite_true, ProjectionMerge.known hx, nameClone, namesClone, run, rj, bind_ok]
    refine ⟨_, rfl, ⟨show j.val ≤ _ by omega, show ys.val.length ≤ j.val by omega, sorted', fun g => ?_⟩,
      show _ - j.val < _ by omega⟩
    show _ ↔ g ∈ xs.val.take j.val
    rw [mem', mem, ej, List.take_add_one, hx]; simp
  exact total walk trivial

/-! ## Every requested anchor -/

/-- The pools §4.1 asks for. -/
def Resolves (catalog : descriptor.Catalog) (aliases : Slice alias.Alias) (anchors : List name.Name) :
    Checked (alloc.vec.Vec Pool) → Prop
  | .Ok pools => (∀ n ∈ anchors, ¬ Lands catalog aliases n (.Err .Fault)) ∧ pools.val.Pairwise (Lt lead) ∧
      pools.val.length ≤ anchors.length ∧
      (∀ g ∈ pools.val, Canonical g.1 ∧ g.2.val.Pairwise (Lt path) ∧ g.2.val ≠ [] ∧
        ∀ n, n ∈ g.2.val ↔ n ∈ anchors ∧ Lands catalog aliases n (.Ok (some g.1))) ∧
      ∀ n ∈ anchors, ∀ c, Lands catalog aliases n (.Ok (some c)) → ∃ g ∈ pools.val, g.1 = c
  | .Err e => e = .Fault ∧ ∃ n ∈ anchors, Lands catalog aliases n (.Err .Fault)

theorem resolve_anchors_exact (catalog : descriptor.Catalog) (anchors : Slice name.Name) (aliases : Slice alias.Alias)
    (names : ∀ n ∈ anchors.val, Canonical n) (targets : Targets (.Verified aliases))
    (room : anchors.val.length + 2 < UScalarTy.Usize.size) :
    ∃ r, context.resolve_anchors catalog anchors aliases = .ok r ∧ Resolves catalog aliases anchors.val r := by
  let Told (pre : List name.Name) (n c : name.Name) : Prop := n ∈ pre ∧ Lands catalog aliases n (.Ok (some c))
  have walk : ⦃⌜True⌝⦄ context.resolve_anchors_loop0 ⟨anchors.val⟩ catalog aliases (alloc.vec.Vec.new Pool)
      ⦃⇓ r => ⌜Resolves catalog aliases anchors.val r⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter name.Name × alloc.vec.Vec Pool)
      (fun s => ∃ pre, anchors.val = pre ++ s.1.remaining ∧ (∀ n ∈ pre, ¬ Lands catalog aliases n (.Err .Fault)) ∧
        Pooled (Told pre) pre.length s.2.val)
      (fun s => s.1.remaining.length) (fun r : Checked (alloc.vec.Vec Pool) => Resolves catalog aliases anchors.val r) ?_ _
      ⟨[], rfl, by simp, by simp, by simp, by simp [Told], by simp, by simp, by simp [Told]⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, out⟩ ⟨pre, split, clear, inv⟩
    dsimp only at split inv
    refine total_iff.mpr fun _ => ?_
    unfold context.resolve_anchors_loop0.body
    cases rest with
    | nil =>
      rw [List.append_nil] at split
      have apart : out.val.Pairwise fun a b => lead a ≠ lead b := by
        have h := List.pairwise_map.mp inv.once
        exact h.imp_of_mem fun ha hb ne e => ne (name_inj (inv.canon _ ha) (inv.canon _ hb) e)
      obtain ⟨ys, run, sorted, mem⟩ := sort_pools out apart (by have := inv.size; rw [split] at room; omega)
      simp only [core.slice.iter.IteratorSliceIter.next_nil, run, bind_ok]
      refine ⟨_, rfl, ?_⟩
      rw [split]
      refine ⟨clear, sorted, ?_, fun g m => ?_, fun n m c l => ?_⟩
      · refine Nat.le_trans ?_ inv.size
        exact ((List.perm_ext_iff_of_nodup (Sorted.nodup sorted) (List.Nodup.of_map _ inv.once)).mpr mem).length_eq.le
      · have m := (mem g).mp m
        obtain ⟨a, b, _, d⟩ := inv.each g m
        exact ⟨inv.canon g m, a, b, d⟩
      · obtain ⟨g, mg, e⟩ := inv.all n c ⟨m, l⟩
        exact ⟨g, (mem g).mpr mg, e⟩
    | cons n rest =>
      have mn : n ∈ anchors.val := by rw [split]; simp
      have cn := names n mn
      have len := congrArg List.length split
      simp only [List.length_append, List.length_cons] at len
      obtain ⟨r, o, run, resolved, law, canonO⟩ := resolve_anchor_exact catalog aliases n cn targets
      have lands : Lands catalog aliases n o := ⟨r, resolved, law⟩
      have grow (m c) : Told (pre ++ [n]) m c ↔ Told pre m c ∨ m = n ∧ Lands catalog aliases n (.Ok (some c)) := by
        simp only [Told, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨h | rfl, l⟩
          · exact .inl ⟨h, l⟩
          · exact .inr ⟨rfl, l⟩
        · rintro (⟨h, l⟩ | ⟨rfl, l⟩)
          · exact ⟨.inl h, l⟩
          · exact ⟨.inr rfl, l⟩
      have clear' (ok : o ≠ .Err .Fault) : ∀ m ∈ pre ++ [n], ¬ Lands catalog aliases m (.Err .Fault) := fun m h => by
        rcases List.mem_append.mp h with h | h
        · exact clear m h
        · rw [List.mem_singleton.mp h]; exact fun l => ok (lands.unique l)
      simp only [core.slice.iter.IteratorSliceIter.next_cons, run, bind_ok]
      rcases o with (_ | c) | e
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        refine ⟨_, rfl, ⟨pre ++ [n], by simp [split], clear' nofun, ?_⟩, by simp⟩
        refine (inv.weaken (by simp)).congr fun m c => ?_
        rw [grow]
        exact ⟨.inl, fun h => h.elim id fun ⟨_, l⟩ => nomatch lands.unique l⟩
      · have cc := canonO c rfl
        have onto (m d) : (Told pre m d ∨ m = n ∧ d = c) ↔ Told (pre ++ [n]) m d := by
          rw [grow]
          refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun e => e ▸ lands, fun l => ?_⟩)
          exact Option.some.inj (core.result.Result.Ok.inj (l.unique lands))
        obtain ⟨f, rf, hit⟩ := found out c inv.canon cc
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, rf]
        cases f with
        | none =>
          obtain ⟨es, re, ee⟩ := total (push_spec (alloc.vec.Vec.new name.Name) n) (by show 0 + 1 < _; omega)
          obtain ⟨out', ro, eo⟩ := total (push_spec out (c, es)) (by have := inv.size; omega)
          simp only [nameClone, re, ro, bind_ok]
          refine ⟨_, rfl, ⟨pre ++ [n], by simp [split], clear' nofun, ?_⟩, by simp⟩
          rw [List.length_append, List.length_singleton]
          show Pooled _ _ out'.val
          rw [eo]
          exact (inv.open_ cn cc hit (by simpa using ee)).congr onto
        | some i =>
          obtain ⟨es, hi⟩ := hit
          have li := (List.getElem?_eq_some_iff.mp hi).1
          obtain ⟨sorted, _, few, own⟩ := inv.each _ (List.mem_of_getElem? hi)
          have canonE : ∀ m ∈ es.val, Canonical m := fun m h => inv.names m c ((own m).mp h)
          obtain ⟨b, rb, lb⟩ := containsName es n
          simp only [ProjectionMerge.known hi, alloc.vec.Vec.deref_eq, rb, bind_ok]
          cases b with
          | true =>
            obtain ⟨m, mm, same⟩ := lb.mp rfl
            obtain rfl : m = n := name_inj (canonE m mm) cn (by rw [path, same])
            simp only [ite_true]
            refine ⟨_, rfl, ⟨pre ++ [m], by simp [split], clear' nofun, ?_⟩, by simp⟩
            refine (inv.weaken (by simp)).congr fun k d => ?_
            rw [← onto]
            exact ⟨.inl, fun h => h.elim id fun ⟨a, b⟩ => a ▸ b ▸ (own m).mp mm⟩
          | false =>
            obtain ⟨es', rs, added⟩ := insert_name es n canonE cn sorted (by have : es.val.length ≤ _ := few; omega)
            obtain ⟨⟨w, back⟩, rw_, ew, eb⟩ := total (vec_index_mut_spec out i) li
            have : w = (c, es) := by have h : out.val[i.val]? = some w := ew; rw [hi] at h; exact (Option.some.inj h).symm
            subst this
            simp only [Bool.false_eq_true, ite_false, namesClone, rs, rw_, bind_ok]
            refine ⟨_, rfl, ⟨pre ++ [n], by simp [split], clear' nofun, ?_⟩, by simp⟩
            rw [List.length_append, List.length_singleton]
            show Pooled _ _ (back (c, es')).val
            rw [eb]
            exact (inv.join cn hi added).congr onto
      · have fault : e = .Fault := by
          obtain ⟨_, _, h⟩ := lands
          unfold AnchorOutcome at h
          split at h
          · cases h
          · split at h
            · cases h
            · exact h.1
        subst fault
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
        exact ⟨_, rfl, rfl, n, mn, lands⟩
  exact total walk trivial

#print axioms resolve_anchors_exact
end AuthzProof.ProjectionAnchors
