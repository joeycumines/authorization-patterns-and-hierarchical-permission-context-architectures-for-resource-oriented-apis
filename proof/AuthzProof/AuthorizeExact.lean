module
public import AuthzProof.AnswerCall
public import AuthzProof.AuthorizeReturns
public import AuthzProof.PlanLaw

/-! Authorization answers every call, and answers it as the contract says.

    From the bytes of a descriptor to the reply: nothing is assumed of the descriptor, the policy,
    the caller, the call, the body or the revision. Two facts are: the aliases hold names the library
    built, and the caller's grants are in memory. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false
namespace AuthzProof

/-- A name the library built. Its field is private, so these are all the names there are. -/
inductive Built : name.Name → Prop
  | root {n} : name.Name.root = .ok n → Built n
  | parsed {bytes n} : name.Name.parse bytes = .ok (.Ok n) → Built n
  | cut {m len n} : Built m → name.Name.prefix m len = .ok n → Built n
  | copied {m n} : Built m → name.Name.Insts.CoreCloneClone.clone m = .ok n → Built n

namespace Built
open Triple RequestTree RequestAddress Answer
attribute [local spec 1] RequestTree.any
attribute [local spec high] Answer.text_clone_spec

theorem spelled {bytes : List Std.U8} {n : name.Name} (h : Spells bytes n) : weight n.segments.val ≤ nameWeight := by
  obtain ⟨short, _, some, _, _, rfl⟩ := h
  have flat : ∀ xs : List name.Text, weight xs = (xs.map Slice.val).flatten.length + xs.length := fun xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [weight_cons, ih]; simp; omega
  have joined : ∀ xs : List (List Std.U8), xs ≠ [] →
      ([Slash].intercalate xs).length = xs.flatten.length + (xs.length - 1) := fun xs h => by
    induction xs with
    | nil => exact absurd rfl h
    | cons x xs ih =>
      cases xs with
      | nil => simp [List.intercalate]
      | cons y ys =>
        have := ih nofun
        simp only [List.intercalate, List.intersperse] at this ⊢
        simp at this ⊢; omega
  rw [joined _ (by simpa using some)] at short
  have := List.length_pos_iff.mpr some
  rw [flat]; unfold nameWeight; simp at short ⊢; omega

theorem prefix_spec (m : name.Name) (len : Std.Usize) : ⦃⌜True⌝⦄ name.Name.prefix m len
    ⦃⇓? n => ⌜∃ rest, m.segments.val = n.segments.val ++ rest⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : Iter name.Text × alloc.vec.Vec name.Text) => name.Name.prefix_loop.body len x.1 x.2)
    (fun x => m.segments.val = x.2.val ++ x.1.remaining) (fun v => ∃ rest, m.segments.val = v.val ++ rest)
    (by
      rintro ⟨it, v⟩ e
      dsimp only at e ⊢
      unfold name.Name.prefix_loop.body
      returned
      all_goals first
        | exact ⟨_, e⟩
        | (have grown := ‹(_ : List name.Text) = v.val ++ [_]›
           have copy : (_ : name.Text) = _ := ‹_›
           rw [e, Next.more ‹_› ‹_›, grown, copy]; simp))
  unfold name.Name.prefix name.Name.prefix_loop
  returned [walk]

theorem light {n : name.Name} (h : Built n) : weight n.segments.val ≤ nameWeight := by
  induction h with
  | root h => cases h; exact Nat.zero_le _
  | parsed h => exact spelled ((NameParse.success utf8Test _ _).mp h)
  | cut _ h ih =>
    obtain ⟨rest, e⟩ := of_ok (prefix_spec _ _) trivial h
    rw [e, weight_append] at ih; omega
  | copied _ h ih => cases (nameClone _).symm.trans h; exact ih
end Built

open Answer (Answered Reply)

/-- **Authorization is exact.** Interpret any descriptor, and register any policy with it. Every call by
    every caller then has an answer, and `r` is that answer exactly when the contract gives `r`. -/
theorem authorize_exact {bytes : Slice Std.U8} {service : Str} {c : descriptor.Catalog}
    (interpreted : descriptor.register.Catalog.interpret bytes service = .ok (.Ok c))
    {p m h e srv} (registered : server.Server.register c p m h e = .ok (.Ok srv))
    (caller : server.Caller) (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (names : ∀ a ∈ aliases.val, ∀ n, a.resolved = some n → Built n)
    (memory : Storage.Addressable 112 caller.grants.val.length) :
    ∃ answer : Reply, server.Server.authorize_with_aliases srv caller call revision aliases = .ok answer ∧
      ∀ r, server.Server.authorize_with_aliases srv caller call revision aliases = .ok r ↔
        Answered srv caller call revision aliases r := by
  have same : srv.catalog = c := by
    have bound := (CatalogReady.interpret_bound interpreted).1
    rw [(Triple.of_ok (Registered.register_spec bound (Registered.interpret_patterns interpreted) p m h e) trivial registered srv rfl).1]
  have regular : ∀ m ∈ srv.catalog.methods.val, ∀ r ∈ m.requirements.val, Alternation.Regular r.binding.patterns.val :=
    same ▸ fun m hm r hr => (((CatalogReady.interpret_ready interpreted).1 m hm).requirements r hr).regular
  have ready : ∀ m ∈ srv.catalog.methods.val, BindingParts.Ready m := same ▸ (CatalogReady.interpret_ready interpreted).1
  have service : Authoring.ServiceBound srv.catalog := same ▸ (CatalogReady.interpret_ready interpreted).2.1
  obtain ⟨answer, run⟩ := Registered.authorize_returns interpreted registered caller call revision aliases
    (fun a ha n hn => (names a ha n hn).light) memory
  have sound := fun {r} (run : server.Server.authorize_with_aliases srv caller call revision aliases = .ok r) =>
    Triple.of_ok (Answer.answered_spec srv caller call revision aliases regular service fun m hm _ => PlanLaw.binds (ready m hm)) trivial run
  exact ⟨answer, run, fun r => ⟨sound, fun right => Answer.Answered.unique (fun _ => PlanLaw.BodyPlan.unique) _ _ (sound run) right ▸ run⟩⟩

end AuthzProof
