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

def AddressBlocked (s : server.Server) (m : descriptor.Method) (a : server.Authority)
    (item : Bool) (c : request.Check) : Prop :=
  let k := c.permission.key
  match c.address with
  | .Unbound => item = false
  | .Unknown => True
  | .Missing ps => m.item_filter ≠ none ∨
      ¬ DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors k ps
  | .Concrete n =>
      MethodPreview m c a.rules.val s.errors .Refuse ∨
        (MethodPreview m c a.rules.val s.errors .Pending ∧
          ¬ Demands.Supported a.rules.val k n s.handlers.predicates.val)
  | .Wildcard p =>
      (ResourceTarget c.target ∧ RangeDenied a.rules.val (Boundaries s) k p s.errors) ∨
        Withheld m c (Boundaries s) ∨ MethodPreview m c a.rules.val s.errors .Refuse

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

private theorem address_update (c : request.Check) (x : request.Address) (h : c.address = x) :
    { c with address := x } = c := by
  cases c
  subst x
  rfl

private abbrev screenBody (s : server.Server) (m : descriptor.Method) (a : server.Authority)
    (domain : Str) (item : Bool) :=
  server.first_static_denial_loop.body s m a domain item (Boundaries s)

private theorem screen_turn (s : server.Server) (m : descriptor.Method) (a : server.Authority)
    (domain : Str) (item : Bool) (c : request.Check) (cs : List request.Check) (status : server.Status)
    (denial : server.check_denial domain c = .ok status) :
    (CheckBlocked s m a item c ∧ screenBody s m a domain item ⟨c::cs⟩ = .ok (.done (some status))) ∨
    (¬ CheckBlocked s m a item c ∧ screenBody s m a domain item ⟨c::cs⟩ = .ok (.cont ⟨cs⟩)) := by
  let bs := Boundaries s
  let k := c.permission.key
  obtain ⟨permitted, permit, permittedIff⟩ := Selectors.permits textEquality a.credential c.permission
  cases permitted with
  | false => simp [CheckBlocked, ← permittedIff, screenBody, server.first_static_denial_loop.body, permit, denial]
  | true =>
    simp only [CheckBlocked, ← permittedIff, not_true_eq_false, false_or]
    simp only [screenBody, server.first_static_denial_loop.body, IteratorSliceIter.next_cons,
      bind_ok, permit, ite_true]
    cases addr : c.address with
    | Unbound =>
      have reset := address_update c .Unbound addr
      cases item <;> simp [reset, AddressBlocked, addr, server.is_withheld, server.method_check_preview, denial]
    | Unknown =>
      have reset := address_update c .Unknown addr
      simp [reset, AddressBlocked, addr, server.is_withheld, server.method_check_preview, denial]
    | Missing ps =>
      obtain ⟨d, run, iff⟩ := may_disclose_zero s.store.catalog a.rules bs s.errors k ps
      have reset := address_update c (.Missing ps) addr
      cases filter : m.item_filter <;> cases d <;>
        simp [reset, AddressBlocked, addr, filter, core.option.Option.is_some,
          alloc.vec.Vec.deref_eq, run, ← iff, bs, k, denial]
    | Concrete n =>
      obtain ⟨v, _, preview, rfl, only⟩ := method_check_preview m c a.rules s.errors
      obtain ⟨b, supports, iff⟩ := Demands.supported a.rules k n s.handlers.predicates
      have reset := address_update c (.Concrete n) addr
      cases v <;> cases b <;>
        simp [reset, AddressBlocked, addr, server.is_withheld, alloc.vec.Vec.deref_eq,
          preview, only, supports, ← iff, k, denial]
    | Wildcard p =>
      obtain ⟨isRes, resource, target⟩ := resource_target c.target
      obtain ⟨d, denies, byDeny⟩ := range_denied a.rules bs k p s.errors
      obtain ⟨w, withhold, byWithhold⟩ := withheld m c bs
      obtain ⟨v, _, preview, rfl, only⟩ := method_check_preview m c a.rules s.errors
      have reset := address_update c (.Wildcard p) addr
      cases isRes <;> cases d <;> cases w <;> cases v <;>
        simp [reset, AddressBlocked, addr, alloc.vec.Vec.deref_eq, resource, denies, withhold,
          preview, only, ← target, ← byDeny, ← byWithhold, bs, k, denial]

theorem screen (s : server.Server) (m : descriptor.Method) (cs : Slice request.Check)
    (a : server.Authority) (domain : Str) (item : Bool)
    (inputs : ∀ c ∈ cs.val, CheckInput c) :
    Gives Eq (server.first_static_denial s m cs a domain item) (Screening s m cs a domain item) := by
  let body := screenBody s m a domain item
  suffices scan : ∀ xs, (∀ c ∈ xs, CheckInput c) →
      Gives Eq (loop body ⟨xs⟩) (Screened s m xs a domain item) by
    simp only [server.first_static_denial, server.first_static_denial_loop, boundaries_for, into_iter_eq_ok, bind_ok]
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
#print axioms method_check_preview
#print axioms may_disclose_zero
#print axioms may_report_missing
end AuthzProof.Enforcement
