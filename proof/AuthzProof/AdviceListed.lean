module
public import AuthzProof.AdviceKeys

/-! §§1.1, 4.4. **Whatever a listing shows, the server's own rules grant.** A
    method listed for a scope is one whose every unconditional check, on any
    name or wildcard beneath that scope, the server lets through; and each
    region or key that discovery shows is allowed at every name it is about. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.Advice
open Grants Hierarchy ClientExpand Gives AdviceOffer AdviceTruth AdviceEnforced ClientTruth ContextLaws ContextWire
open PlanNames (leading)

/-- Everything the address can mean is beneath the scope. -/
def Inside (scope : name.Name) : request.Address → Prop
  | .Concrete n => Covers scope n
  | .Wildcard q => scope.segments.val <+: leading q.atoms.val
  | .Missing qs => ∀ q ∈ qs.val, scope.segments.val <+: leading q.atoms.val
  | .Unknown | .Unbound => False

/-- A claim about an entire scope is about every name in it. -/
theorem entire_in {scope n : name.Name} {k : client.Claim} (en : Entire scope k) (under : Covers scope n) : Region.InRegion k.region n :=
  ⟨List.IsPrefix.trans en.1 under, fun h m over => en.2 h m (along_paths (name_path_mono.mp over) (name_path_mono.mp under))⟩

/-- These rules allow the key at every name of the scope, and have nothing private to say beneath it. -/
def Open (b : Basis) (key : Str) (scope : name.Name) : Prop :=
  (∀ n, Covers scope n → CellVerdict b.rules key n .Allow) ∧ ∃ anchor, Covers anchor scope ∧ Disclosed b.boundaries key anchor

theorem Open.wildcard {b key scope} {q : domain.Pattern} (o : Open b key scope) (under : scope.segments.val <+: leading q.atoms.val) : Throughout b key q := by
  obtain ⟨all, anchor, above, open_⟩ := o
  refine ⟨fun n stands => all n (under.trans (leading_under stands.2)), fun _ => ⟨fun n real _ => all n (under.trans (leading_under real)),
    ⟨scope, under, all scope List.prefix_rfl⟩, disclosed_below open_ (List.IsPrefix.trans above under)⟩⟩

theorem Open.granted {b scope} {c : request.Check} (o : Open b c.permission.key scope) (inside : Inside scope c.address) : Granted b c := by
  unfold Granted
  cases a : c.address with
  | Concrete n => rw [a] at inside; exact o.1 n inside
  | Wildcard q => rw [a] at inside; exact o.wildcard inside
  | Missing qs => rw [a] at inside; exact fun q mq => o.wildcard (inside q mq)
  | Unknown | Unbound => rw [a] at inside; exact inside

section
variable {world : World} {h : List client.Frame} {now : freshness.Timestamp} {maximum : context.Profile} (honest : ∀ fr ∈ h, Honest world fr)
include honest

theorem holds_open {key ps scope f t} (hold : Holds h key ps scope f now maximum t) : ProvesSlot world h now maximum t (Open · key scope) := by
  obtain ⟨_, ⟨k, told, allow, en⟩, _⟩ := hold
  refine (says_true honest told).mono fun b ⟨all, open_⟩ => ⟨fun n under => ?_, k.region.scope, en.1, open_⟩
  rw [← allow]; exact all n (entire_in en under)

/-- **A listed method's unconditional requirements are all granted throughout the scope, by one snapshot's rules.** -/
theorem listed_open {cat scope ceiling} {m : descriptor.Method} (coherent : Coherent world) (one : OneCaller h) (l : Listed cat h scope now maximum ceiling m) :
    ∃ t, Proves world h now maximum t fun b => ∀ r ∈ m.requirements.val, r.condition = none → Open b r.permission.key scope := by
  obtain ⟨_, _, ⟨r, mr, free⟩, s, all⟩ := l
  let rs := m.requirements.val.filter (·.condition.isNone)
  have mem : ∀ {x}, x ∈ rs ↔ x ∈ m.requirements.val ∧ x.condition = none := by simp [rs]
  refine ((all_slot_rules (now := now) (maximum := maximum) (s := s) coherent one (xs := rs) (Φ := fun r b => Open b r.permission.key scope) (List.ne_nil_of_mem (mem.mpr ⟨mr, free⟩)) fun x mx => ?_).mono
    fun b p x mx fx => p x (mem.mpr ⟨mx, fx⟩)).toProves
  obtain ⟨_, ps, _, _, hold⟩ := all x (mem.mp mx).1 (mem.mp mx).2
  exact holds_open honest hold

/-- **A region shown for a key is allowed at every name in it.** -/
theorem shown_region {key ps r} (p : Proved h key ps now maximum r) :
    ∃ t, Proves world h now maximum t fun b => (∀ n, Region.InRegion r n → CellVerdict b.rules key n .Allow) ∧ Disclosed b.boundaries key r.scope := by
  obtain ⟨s, k, told, ⟨allow, _⟩, rfl⟩ := p
  refine ((says_true honest told).mono fun b all => ?_).toProves
  rw [allow] at all; exact all

theorem coverage_true {cat r c} (v : Coverage cat h now maximum r c) : ∀ region ∈ c.regions.val,
    ∃ t, Proves world h now maximum t fun b => ∀ n, Region.InRegion region n → CellVerdict b.rules c.key n .Allow := by
  obtain ⟨key, ps, _, d⟩ := v
  intro region m
  obtain ⟨t, p⟩ := shown_region honest ((d.are region).mp m)
  exact ⟨t, p.mono fun b all => by rw [key]; exact all.1⟩

/-- **A key listed at a resource is allowed at it and at everything beneath it; at the service root, in some region.** -/
theorem keys_true {cat target} {out : Option (Vec Str)} (k : Keys cat h now maximum target out) : ∀ ks, out = some ks → ∀ key ∈ ks.val,
    ∃ t, Proves world h now maximum t fun b =>
      if target.segments.val = [] then ∃ r : domain.Region, (∀ n, Region.InRegion r n → CellVerdict b.rules key n .Allow) ∧ Disclosed b.boundaries key r.scope
      else Open b key target := by
  rintro ks rfl key mk
  rcases k with ⟨_, e⟩ | ⟨_, w, _, law⟩
  · cases e
  cases w with
  | none => cases law
  | some t =>
  obtain ⟨ls, list, ⟨_, e⟩ | ⟨_, e⟩⟩ := law
  · cases e
  cases e
  obtain ⟨e, _, proved, rfl⟩ := (list.2 key).mp mk
  rcases proved with ⟨root, r, p⟩ | ⟨some_, _, t, hold⟩
  · obtain ⟨t, p⟩ := shown_region honest p
    exact ⟨t, p.mono fun b all => by rw [ite_eq_left root]; exact ⟨r, all⟩⟩
  · exact (holds_open honest hold).toProves |> fun ⟨t, p⟩ => ⟨t, p.mono fun b o => by rw [ite_eq_right some_]; exact o⟩

end

/-- **Listed, then let through.** Where a listed method's snapshot is the one the server decides by, no
    direct check of an unconditional requirement on anything beneath the scope is blocked. Of a name whose target the
    caller may not learn, only what it says without that target counts. -/
theorem listed_passes {world : World} {h : List client.Frame} {now maximum cat scope ceiling} {m : descriptor.Method} {srv : server.Server} {a : server.Authority}
    (honest : ∀ fr ∈ h, Honest world fr) (coherent : Coherent world) (one : OneCaller h) (canon : ∀ r ∈ a.rules.val, Canonical r.scope)
    (l : Listed cat h scope now maximum ceiling m) :
    ∃ t, (∃ fr ∈ h, fr.stamp.token = t ∧ Live now maximum fr) ∧ ((∀ fr ∈ h, fr.stamp.token = t → world fr.stamp (Of srv a)) →
      ∀ (c : request.Check) item, (∃ r ∈ m.requirements.val, r.condition = none ∧ r.permission.key = c.permission.key) → Inside scope (Enforcement.Absent c) →
        Direct m (Unseen c) → (∀ q, Enforcement.Absent c = .Wildcard q → ∃ n, Stands q n) → (∀ qs, Enforcement.Absent c = .Missing qs → qs.val ≠ [] ∧ ∀ q ∈ qs.val, ∃ n, Stands q n) →
        Selectors.Permits a.credential c.permission → ¬ Enforcement.CheckBlocked srv m a item c) := by
  obtain ⟨t, fr, mf, tok, live, b, says_, all⟩ := listed_open honest coherent one l
  refine ⟨t, ⟨fr, mf, tok, live⟩, fun same c item ⟨r, mr, free, key⟩ inside direct wild miss within => ?_⟩
  cases coherent _ _ rfl rfl rfl _ _ says_ (same fr mf tok)
  exact cleared_open canon ⟨(key ▸ all r mr free : Open _ c.permission.key scope).granted (c := Unseen c) inside, direct, wild, miss, within⟩

#print axioms listed_passes
#print axioms coverage_true
#print axioms keys_true
end AuthzProof.Advice
