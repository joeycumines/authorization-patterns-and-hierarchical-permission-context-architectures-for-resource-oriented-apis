module
public import AuthzProof.Action
public import AuthzProof.ScreenBatchFlags
public import AuthzProof.ScreenBatchPrivacy

/-! §4.3. Screen every bindable check in order before disclosing an
unbindable or invalid item. An atomic denial names the supplied parent
only; the item's own status may instead name its first failed check. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
set_option linter.unusedSimpArgs false
namespace AuthzProof.Enforcement
open Gives Grants

theorem batch_denial (domain : Str) (plan : request.Plan) (key : Str)
    (keySize : key.bytes.val.length ≤ Storage.userEnd)
    (parent : ∀ c, plan.parent = some c → CheckInput c) :
    Gives Eq (server.batch_denial domain plan key) (Denial.Issued domain key (Denial.BatchName plan)) := by
  refine Denial.batch domain key plan ?_ keySize
  cases eq : plan.parent with
  | none => rw [Denial.BatchName, eq]; exact .nil
  | some c => simpa only [Denial.BatchName, eq] using (parent c eq).text

def UnbindableDenial (domain key : Str) (checks : List request.Check) (status : server.Status) : Prop :=
  (∃ c, Scan.First CheckUnbound checks c ∧ Denial.ForCheck domain c status) ∨
    ((∀ c ∈ checks, ¬ CheckUnbound c) ∧ Denial.Issued domain key pb%"" status)

private theorem unbindable_denial (domain key : Str) (cs : List request.Check)
    (keySize : key.bytes.val.length ≤ Storage.userEnd) (inputs : ∀ c ∈ cs, CheckInput c) :
    Gives Eq (server.item_status_loop ⟨cs⟩ domain key) (UnbindableDenial domain key cs) := by
  let body := server.item_status_loop.body domain key
  induction cs with
  | nil =>
    obtain ⟨st, _, run, rfl, only⟩ := Denial.denied domain key pb%"" .nil keySize
    have stop : body ⟨[]⟩ = .ok (.done st) := by
      simp [body, server.item_status_loop.body, alloc.string.String.deref, alloc.string.String.as_str, run]
    change Gives Eq (iterate body 1 ⟨[]⟩) _
    rw [SchemaRules.iterate_done stop]
    exact (ret rfl).same (by intro; simp [UnbindableDenial, Scan.First, only])
  | cons c cs ih =>
    change Gives Eq (iterate body (cs.length + 1 + 1) ⟨c::cs⟩) _
    by_cases unbound : CheckUnbound c
    · obtain ⟨st, _, run, rfl, only⟩ := (inputs c List.mem_cons_self).denial domain
      have addr : c.address = .Unbound := unbound
      have same : request.Check.mk c.permission c.target c.reported c.supplied c.indirect c.missing .Unbound c.hidden = c := by
        rw [← addr]
      have stop : body ⟨c::cs⟩ = .ok (.done st) := by
        simp [body, server.item_status_loop.body, addr, same, run]
      rw [SchemaRules.iterate_done stop]
      exact (ret rfl).same (by intro; simp [UnbindableDenial, Scan.First.cons, unbound, only])
    · have go : body ⟨c::cs⟩ = .ok (.cont ⟨cs⟩) := by
        cases addr : c.address <;> simp_all [body, server.item_status_loop.body, CheckUnbound]
      rw [SchemaRules.iterate_step go]
      exact (ih (fun c hc => inputs c (List.mem_cons_of_mem _ hc))).same
        (by intro; simp [UnbindableDenial, Scan.First.cons, unbound])

/-- The item fails because a name of it leads nowhere. If its own resource can be gone already, only another name can do that. -/
def ItemMissing (m : descriptor.Method) (item : request.Item) : Prop :=
  if item.allow_missing = true then MissesAnother m item.checks.val
  else NamesNothing item.address item.checks.val

theorem item_missing (m : descriptor.Method) (item : request.Item) : Tests (server.item_missing m item) (ItemMissing m item) := by
  unfold server.item_missing ItemMissing
  cases item.allow_missing with
  | true => simpa only [ite_true, alloc.vec.Vec.deref_eq] using misses_another m item.checks
  | false => simpa only [Bool.false_eq_true, ite_false, alloc.vec.Vec.deref_eq] using names_nothing item.address item.checks

def ItemInvalidStatus (domain : Str) : server.Status :=
  ⟨.Single .InvalidArgument, domain, alloc.vec.Vec.new _⟩

def AfterItemScreen (s : server.Server) (m : descriptor.Method) (region : Option domain.Pattern) (item : request.Item)
    (a : server.Authority) (domain key : Str) : Option server.Status → Prop :=
  Pick (ItemUnbound item ∧ ¬ ReportsUnbindable region item a.rules.val (Boundaries s))
    (fun out => ∃ status, UnbindableDenial domain key item.checks.val status ∧ out = some status)
    (Pick (ItemMissing m item) (· = some (Handler.absent domain))
      (Pick (item.invalid = true ∨ ItemUnbound item) (· = some (ItemInvalidStatus domain)) (· = none)))

/-- The first decisive static denial wins. Only when every check passes
screening can an item's binding, absence, or validity be reported. A name of it
that leads nowhere comes before whatever is wrong with it. -/
def ItemStatus (s : server.Server) (m : descriptor.Method) (region : Option domain.Pattern)
    (item : request.Item) (a : server.Authority) (domain key : Str) (out : Option server.Status) : Prop :=
  (∃ status, Screening s m item.checks a domain true (some status) ∧ out = some status) ∨
    (Screening s m item.checks a domain true none ∧ AfterItemScreen s m region item a domain key out)

theorem item_status (s : server.Server) (m : descriptor.Method) (region : Option domain.Pattern)
    (item : request.Item) (a : server.Authority) (domain key : Str)
    (inputs : ∀ c ∈ item.checks.val, CheckInput c) (keySize : key.bytes.val.length ≤ Storage.userEnd) :
    Gives Eq (server.item_status s m region item a domain key) (ItemStatus s m region item a domain key) := by
  obtain ⟨denied, _, run, rfl, only⟩ := screen s m item.checks a domain true inputs
  unfold server.item_status
  simp only [alloc.vec.Vec.deref_eq, run, bind_ok]
  cases denied with
  | some status => exact (ret rfl).same (by intro; simp [ItemStatus, only])
  | none =>
    refine Gives.same (Q := AfterItemScreen s m region item a domain key) ?_ (by intro; simp [ItemStatus, only])
    obtain ⟨unbound, check, bindable⟩ := item_unbound item
    obtain ⟨missing, lookup, absent⟩ := item_missing m item
    have invalid : server.Status.invalid_argument domain = .ok (ItemInvalidStatus domain) := rfl
    have rest (told : ¬ (ItemUnbound item ∧ ¬ ReportsUnbindable region item a.rules.val (Boundaries s))) :
        Gives Eq (do
          let b ← server.item_missing m item
          if b then do
            let s1 ← alloc.string.String.deref domain
            let s2 ← server.Status.not_found s1
            Result.ok (some s2)
          else if item.invalid then do
            let s1 ← alloc.string.String.deref domain
            let s2 ← server.Status.invalid_argument s1
            Result.ok (some s2)
          else if unbound then do
            let s1 ← alloc.string.String.deref domain
            let s2 ← server.Status.invalid_argument s1
            Result.ok (some s2)
          else Result.ok none) (AfterItemScreen s m region item a domain key) := by
      unfold AfterItemScreen
      rw [pick_false told]
      cases missing <;> cases bad : item.invalid <;> cases unbound <;>
        simp only [bind_ok, Bool.false_eq_true, ite_false, ite_true, lookup,
          alloc.string.String.deref, alloc.string.String.as_str, Handler.missing, invalid] <;>
        exact (ret rfl).same (by intro; simp [Pick, ← bindable, ← absent])
    rw [check, bind_ok]
    cases unbound with
    | false => exact rest fun h => Bool.noConfusion (bindable.mpr h.1)
    | true =>
      obtain ⟨report, probe, disclosed⟩ := may_report_unbindable region item a.rules (Boundaries s)
      simp only [ite_true, boundaries_for, bind_ok, probe]
      cases report with
      | true => exact rest fun h => h.2 (disclosed.mp rfl)
      | false =>
        obtain ⟨status, _, stop, rfl, result⟩ := unbindable_denial domain key item.checks.val keySize inputs
        simp only [Bool.false_eq_true, ite_false, iter_eq_ok, bind_ok, stop]
        exact (ret rfl).same (by intro; simp [AfterItemScreen, Pick, ← bindable, ← disclosed, result])

#print axioms batch_denial
#print axioms item_status
end AuthzProof.Enforcement
