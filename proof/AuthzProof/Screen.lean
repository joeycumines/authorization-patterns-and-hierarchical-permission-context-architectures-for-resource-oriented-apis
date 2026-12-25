module
public import AuthzProof.ScreenPreview
public import AuthzProof.ScreenDisclosure

/-! §4.3. A decisive refusal is selected before any storage read. Report
the first such requirement in declaration order, even if a later
requirement fails a different test. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
set_option linter.unusedSimpArgs false
namespace AuthzProof.Enforcement
open Grants Gives

def Boundaries (s : server.Server) : Slice policy.document.Boundary :=
  match s.store.projection with
  | .Direct => ⟨[], by decide⟩
  | _ => s.store.policy.boundaries

theorem boundaries_for (s : server.Server) :
    server.Server.boundaries s = .ok (Boundaries s) := by
  unfold Boundaries server.Server.boundaries
  cases s.store.projection <;> rfl

/-- What a request says about a target the caller may not see: the same as if its name led nowhere (§4.3). -/
def Absent (c : request.Check) : request.Address := c.hidden.getD c.address

theorem absent (c : request.Check) : request.Check.absent c = .ok (Absent c) := by
  unfold request.Check.absent Absent
  cases c.hidden <;> rfl

theorem Absent.plain {c : request.Check} (seen : c.hidden = none) : Absent c = c.address := by
  simp [Absent, seen]

def AddressBlocked (s : server.Server) (m : descriptor.Method) (a : server.Authority)
    (item : Bool) (c : request.Check) : Prop :=
  let k := c.permission.key
  match Absent c with
  | .Unbound => item = false
  | .Unknown => True
  -- An absence the caller may not learn of is refused only after every denial that needs no lookup.
  | .Missing ps => Across ps.val fun p => RangeDenied a.rules.val (Boundaries s) k p s.errors
  | .Concrete n =>
      PreviewAt m c (.Concrete n) a.rules.val s.errors .Refuse ∨
        (PreviewAt m c (.Concrete n) a.rules.val s.errors .Pending ∧
          ¬ Demands.Supported a.rules.val k n s.handlers.predicates.val)
  | .Wildcard p =>
      (ResourceTarget c.target ∧ RangeDenied a.rules.val (Boundaries s) k p s.errors) ∨
        Withheld m c (.Wildcard p) (Boundaries s) ∨ PreviewAt m c (.Wildcard p) a.rules.val s.errors .Refuse

def CheckBlocked (s : server.Server) (m : descriptor.Method) (a : server.Authority)
    (item : Bool) (c : request.Check) : Prop :=
  ¬ Selectors.Permits a.credential c.permission ∨ AddressBlocked s m a item c

def Screened (s : server.Server) (m : descriptor.Method) (cs : List request.Check)
    (a : server.Authority) (domain : Str) (item : Bool) : Option server.Status → Prop
  | none => ∀ c ∈ cs, ¬ CheckBlocked s m a item c
  | some status =>
      ∃ c, Scan.First (CheckBlocked s m a item) cs c ∧ Denial.ForCheck domain c status

def Screening (s : server.Server) (m : descriptor.Method) (cs : Slice request.Check)
    (a : server.Authority) (domain : Str) (item : Bool) (result : Option server.Status) : Prop :=
  Screened s m cs.val a domain item result

private abbrev screenBody (s : server.Server) (m : descriptor.Method) (a : server.Authority)
    (domain : Str) (item : Bool) :=
  server.first_static_denial_loop.body s m a domain item

/-- One check alone, whatever its place in a batch. -/
theorem is_denied (s : server.Server) (m : descriptor.Method) (c : request.Check) (a : server.Authority) :
    Tests (server.is_denied s m c a) (CheckBlocked s m a false c) := by
  let bs := Boundaries s
  let k := c.permission.key
  unfold server.is_denied CheckBlocked
  obtain ⟨permitted, permit, permittedIff⟩ := Selectors.permits textEquality a.credential c.permission
  rw [permit, bind_ok]
  cases permitted with
  | false => exact ⟨true, rfl, by simp [← permittedIff]⟩
  | true =>
    simp only [← permittedIff, not_true_eq_false, false_or, ite_true, boundaries_for, absent, bind_ok]
    cases addr : Absent c with
    | Unbound => exact ⟨true, by simp [server.is_withheld, server.method_check_preview], by simp [AddressBlocked, addr]⟩
    | Unknown => exact ⟨true, by simp [server.is_withheld, server.method_check_preview], by simp [AddressBlocked, addr]⟩
    | Missing ps =>
      obtain ⟨d, run, iff⟩ := denied_everywhere a.rules bs k ps s.errors
      exact ⟨d, by simp [alloc.vec.Vec.deref_eq, run, bs, k], by simp [AddressBlocked, addr, iff, bs, k]⟩
    | Concrete n =>
      obtain ⟨v, _, preview, rfl, only⟩ := method_check_preview m c (.Concrete n) a.rules s.errors
      obtain ⟨b, supports, iff⟩ := Demands.supported a.rules k n s.handlers.predicates
      cases v <;> cases b <;>
        simp [Tests, AddressBlocked, addr, server.is_withheld, alloc.vec.Vec.deref_eq,
          preview, only, supports, ← iff, k]
    | Wildcard p =>
      obtain ⟨isRes, resource, target⟩ := resource_target c.target
      obtain ⟨d, denies, byDeny⟩ := range_denied a.rules bs k p s.errors
      obtain ⟨w, withhold, byWithhold⟩ := withheld m c (.Wildcard p) bs
      obtain ⟨v, _, preview, rfl, only⟩ := method_check_preview m c (.Wildcard p) a.rules s.errors
      cases isRes <;> cases d <;> cases w <;> cases v <;>
        simp [Tests, AddressBlocked, addr, alloc.vec.Vec.deref_eq, resource, denies, withhold,
          preview, only, ← target, ← byDeny, ← byWithhold, bs, k]

private theorem screen_turn (s : server.Server) (m : descriptor.Method) (a : server.Authority)
    (domain : Str) (item : Bool) (c : request.Check) (cs : List request.Check) (status : server.Status)
    (denial : server.check_denial domain c = .ok status) :
    (CheckBlocked s m a item c ∧ screenBody s m a domain item ⟨c::cs⟩ = .ok (.done (some status))) ∨
    (¬ CheckBlocked s m a item c ∧ screenBody s m a domain item ⟨c::cs⟩ = .ok (.cont ⟨cs⟩)) := by
  obtain ⟨denied, test, means⟩ := is_denied s m c a
  have plain (h : ¬ (Absent c = .Unbound ∧ item = true)) : CheckBlocked s m a item c ↔ CheckBlocked s m a false c := by
    unfold CheckBlocked AddressBlocked
    cases item
    · rfl
    · cases addr : Absent c <;> simp_all
  by_cases loose : Absent c = .Unbound ∧ item = true
  · obtain ⟨addr, rfl⟩ := loose
    obtain ⟨permitted, permit, permittedIff⟩ := Selectors.permits textEquality a.credential c.permission
    have means : CheckBlocked s m a true c ↔ ¬ permitted = true := by
      simp [CheckBlocked, AddressBlocked, addr, permittedIff]
    cases permitted <;>
      simp [means, screenBody, server.first_static_denial_loop.body, absent, addr, permit, denial]
  · rw [plain loose, ← means]
    have run : screenBody s m a domain item ⟨c::cs⟩ = (if denied then .ok (.done (some status)) else .ok (.cont ⟨cs⟩)) := by
      simp only [screenBody, server.first_static_denial_loop.body, IteratorSliceIter.next_cons, bind_ok, absent]
      cases addr : Absent c <;> cases item <;> simp_all <;> cases denied <;> simp_all
    cases denied <;> simp [run]

theorem screen (s : server.Server) (m : descriptor.Method) (cs : Slice request.Check)
    (a : server.Authority) (domain : Str) (item : Bool)
    (inputs : ∀ c ∈ cs.val, CheckInput c) :
    Gives Eq (server.first_static_denial s m cs a domain item) (Screening s m cs a domain item) := by
  let body := screenBody s m a domain item
  suffices scan : ∀ xs, (∀ c ∈ xs, CheckInput c) →
      Gives Eq (loop body ⟨xs⟩) (Screened s m xs a domain item) by
    simp only [server.first_static_denial, server.first_static_denial_loop, into_iter_eq_ok, bind_ok]
    exact scan cs.val inputs
  intro xs
  induction xs with
  | nil =>
    intro _
    refine (ret rfl).same (fun out => ?_)
    cases out <;> simp [Screened, Scan.First]
  | cons c xs ih =>
    intro checks
    obtain ⟨status, _, diagnostic, rfl, spec⟩ :=
      (checks c List.mem_cons_self).denial domain
    change Gives Eq (iterate body (xs.length + 1 + 1) ⟨c::xs⟩) _
    rcases screen_turn s m a domain item c xs status diagnostic with ⟨blocked, stop⟩ | ⟨clear, go⟩
    · rw [SchemaRules.iterate_done stop]
      refine (ret rfl).same (fun out => ?_)
      cases out <;> simp [Screened, Scan.First.cons, blocked, spec]
    rw [SchemaRules.iterate_step go]
    refine (ih (fun c h => checks c (List.mem_cons_of_mem _ h))).same (fun out => ?_)
    cases out <;> simp [Screened, Scan.First.cons, clear]

#print axioms screen
#print axioms is_denied
#print axioms method_check_preview
#print axioms may_disclose_zero
#print axioms may_report_missing
end AuthzProof.Enforcement
