module
public import AuthzProof.BinderVerified
public import AuthzProof.BinderItems

/-! Each supplied spelling contributes one check to the same original item
    slot. Hoisted and local spellings retain their supplied order. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Binder
open Gives

inductive BoundNames (relation : Str → request.Check → Prop) : List Str → List request.Check → Prop
  | none : BoundNames relation [] []
  | next : relation text c → BoundNames relation texts cs → BoundNames relation (text :: texts) (c :: cs)

theorem BoundNames.unique {q : Str → request.Check → Prop}
    {texts xs ys} (h : BoundNames q texts xs) (g : BoundNames q texts ys)
    (one : ∀ t ∈ texts, ∀ a b, q t a → q t b → a = b) : xs = ys := by
  induction h generalizing ys with
  | none => cases g; rfl
  | next seen _ ih =>
    cases g with
    | next other tail =>
      rw [one _ List.mem_cons_self _ _ seen other,
        ih tail (fun t ht => one t (List.mem_cons_of_mem _ ht))]

def SlotChecks (relation : Str → request.Check → Prop) (texts : List Str)
    (i : Std.Usize) (before after : List request.Item) : Prop :=
  ∃ it, before[i.val]? = some it ∧ ∃ added checks,
    BoundNames relation texts added ∧ checks.val = it.checks.val ++ added ∧
      after = before.set i.val { it with checks }

theorem bind_item_names (m : request.Message) (b : descriptor.Binding) (p : descriptor.Permission)
    (aliases : alias.Aliases) (i : Std.Usize) (before : alloc.vec.Vec request.Item)
    (texts : List Str) {it : request.Item} (atSlot : before.val[i.val]? = some it)
    (room : it.checks.val.length + texts.length < UScalarTy.Usize.size)
    (resolve : NameRead)
    (bound : ∀ text ∈ texts,
      Gives Eq (request.bind_one m b p text aliases) (BindsName resolve b p text aliases)) :
    Gives Eq (request.bind_item_checks_loop ⟨texts⟩ m p b.target b.patterns b.per_item
      b.wildcard_variables i before aliases)
      (fun out => SlotChecks (fun t => BindsName resolve b p t aliases) texts i before.val out.val) := by
  let body := fun (s : core.slice.iter.Iter Str × alloc.vec.Vec request.Item) =>
    request.bind_item_checks_loop.body m p b.target b.patterns b.per_item b.wildcard_variables i aliases s.1 s.2
  let rule := fun text => BindsName resolve b p text aliases
  have draft : ∃ n out checks added, n ≤ texts.length + 1 ∧
      Runs body (⟨texts⟩, before) n (.ok out) ∧ BoundNames rule texts added ∧
      checks.val = it.checks.val ++ added ∧ out.val = before.val.set i.val { it with checks } := by
    induction texts generalizing before it with
    | nil =>
      obtain ⟨lt, val⟩ := List.getElem?_eq_some_iff.mp atSlot
      have same : before.val = before.val.set i.val it := by rw [← val, List.set_getElem_self]
      exact ⟨1, before, it.checks, [], by decide, .done rfl, .none,
        (List.append_nil _).symm, same⟩
    | cons text texts ih =>
      obtain ⟨c, _, bind, rfl, law⟩ := bound text List.mem_cons_self
      have one : it.checks.val.length + 1 < UScalarTy.Usize.size := by simp only [List.length_cons] at room; omega
      obtain ⟨new, push, grew⟩ := Triple.total (Triple.push_spec it.checks c) one
      let changed := { it with checks := new }
      let padded : alloc.vec.Vec request.Item := ⟨before.val.set i.val changed, by simpa using before.bound⟩
      have lt := (List.getElem?_eq_some_iff.mp atSlot).1
      have next : padded.val[i.val]? = some changed := List.getElem?_set_self lt
      obtain ⟨n, out, checks, added, steps, run, lawTail, count, form⟩ := ih padded next
        (by simp only [List.length_cons] at room; simp [changed, grew]; omega)
        (fun s h => bound s (List.mem_cons_of_mem _ h))
      refine ⟨n + 1, out, checks, c :: added, Nat.succ_le_succ steps, .cont ?_ run,
        .next ((law _).mpr rfl) lawTail, by simp [count, changed, grew, List.append_assoc], ?_⟩
      · unfold body request.bind_item_checks_loop.body
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
        obtain ⟨⟨seen, put⟩, index, found, back⟩ := Triple.total (Triple.vec_index_mut_spec before i) lt
        have same : seen = it := Option.some.inj (found.symm.trans atSlot)
        subst seen
        have update : put changed = padded := Slice.val_inj (back _)
        simp only [index, bind_ok, bind, push]
        change Result.ok (ControlFlow.cont ((⟨texts⟩ : core.slice.iter.Iter Str), put changed)) = _
        rw [update]
      · simpa [padded, List.set_set] using form
  obtain ⟨_, out, checks, added, fits, run, names, shape, update⟩ := draft
  have call : request.bind_item_checks_loop ⟨texts⟩ m p b.target b.patterns b.per_item b.wildcard_variables i before aliases = .ok out :=
    run.iterate_eq fits
  refine of_total ⟨out, call, it, atSlot, added, checks, names, shape, update⟩ ?_
  rintro a z ⟨x, ax, cs, vs, hx, vx, ea⟩ ⟨y, by_, ds, ws, hy, wy, ez⟩
  cases ax.symm.trans by_
  have same : cs = ds := hx.unique hy (fun t needed _ _ h j => Gives.unique (bound t needed) h j)
  cases same
  have eq := Slice.val_inj (vx.trans wy.symm)
  exact Slice.val_inj (ea.trans (eq ▸ ez).symm)

#print axioms bind_item_names

end AuthzProof.Binder
