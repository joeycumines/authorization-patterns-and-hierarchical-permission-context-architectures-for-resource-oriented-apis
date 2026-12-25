module
public import AuthzProof.Identify

/-! §4.5. A handler or the deployment decides an RPC that declares no permissions, and neither learns which guards a call needs. So the
    RPC may not be a standard writer of a resource that has a guard. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

/-- Whether the RPC is by its name and response a standard method that writes the resource, and the resource has a guard. -/
def WritesGuarded (s : Schema) (package : Str) (rpc : Rpc) (r : Resource) (o : Ans Bool) : Prop :=
  (∃ op, First r rpc.name.bytes.val op ∧
    Pick (WritesFields op)
      (Then (HasGuard s r) fun b => Pick (b = true)
        (WithMessage s rpc.output fun output o => ∃ b, o = .Ok b ∧ (b = true ↔ StandardOutput op package rpc r.message output)) (Ok false))
      (Ok false) o) ∨
  ((∀ op, ¬ First r rpc.name.bytes.val op) ∧ o = .Ok false)

def Unguarded (s : Schema) (svc : Service) (rpc : Rpc) (rs : Vec Resource) : Ans Unit → Prop :=
  Within s svc.file fun f => Pick (StandardRequest f.package rpc)
    (Goes (fun _ r => Then (WritesGuarded s f.package rpc r) fun b => Pick (b = true) (Refuse .InvalidMethodShape) (Ok ())) Ok () rs.val)
    (Ok ())

private theorem writes_guarded_gives {s : Schema} [NameTables.Indexed s] {r} (size : SizedResource r) (valid : ShapeInput s r)
    (fields : SchemaTotalBound.schemaFields s ≤ 16777216) (rpc : Rpc) (package : Str)
    (room : package.bytes.val.length + rpc.name.bytes.val.length + 9 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.register.Schema.writes_guarded s rpc r package) (WritesGuarded s package rpc r) := by
  obtain ⟨o,named,performs⟩ := named_operation_exact rpc.name (sized_name size)
  unfold descriptor.register.Schema.writes_guarded
  refine known rfl (known named ?_)
  cases o with
  | none =>
    have none_ : ∀ op, ¬ First r rpc.name.bytes.val op := fun op h => performs op h.1
    exact (ret rfl).same fun o => ⟨fun h => h.elim (fun ⟨op,h,_⟩ => (none_ op h).elim) (·.2),fun h => .inr ⟨none_,h⟩⟩
  | some op =>
    have first : First r rpc.name.bytes.val op := performs
    refine Gives.same (?_ : Gives Eq _ _) fun o => ⟨fun h => h.elim (fun ⟨op',h,k⟩ => by cases first_unique h first; exact k)
      (fun h => (h.1 op first).elim),fun h => .inl ⟨op,first,h⟩⟩
    refine pick_test (writes_fields op) (fun _ => ?_) (fun _ => ret rfl)
    refine tries (guarded_gives valid fields) (fun _ _ => pick (fun _ => known rfl ?_) fun _ => ret rfl) (by passes)
    refine with_message_gives (fun output _ => ?_) rfl
    obtain ⟨b,_,run,rfl,only⟩ := standard_output_gives s op rpc r output package room
    refine known run ⟨_,_,rfl,rfl,fun o => ⟨fun ⟨b',eq,h⟩ => by rw [eq,(only b').mp h],fun eq => ⟨b,eq,(only b).mpr rfl⟩⟩⟩

theorem unguarded_gives {s : Schema} [NameTables.Indexed s] (fields : SchemaTotalBound.schemaFields s ≤ 16777216) {svc : Service} {f}
    (here : s.files.val[svc.file.val]? = some f) {rpc : Rpc}
    (room : f.package.bytes.val.length + rpc.name.bytes.val.length + 9 < UScalarTy.Usize.size) {rs : Vec Resource}
    (sizes : ∀ r ∈ rs.val, SizedResource r ∧ ShapeInput s r) :
    Gives Eq (descriptor.register.Schema.check_unguarded s svc rpc rs) (Unguarded s svc rpc rs) := by
  refine within_gives here ?_
  refine pick_test (standard_request here rpc (by omega)) (fun _ => known (index_known here) (known rfl ?_)) (fun _ => ret rfl)
  let body := descriptor.register.Schema.check_unguarded_loop.body s.extension_package s.tags s.core_client s.files s.messages
    s.enums s.services s.extensions s.file_names s.symbols s.links s.annotators rpc f.package
  suffices scan : ∀ xs : List Resource, (∀ r ∈ xs, r ∈ rs.val) → Gives Eq (iterate body (xs.length+1) ⟨xs⟩)
      (Goes (fun _ r => Then (WritesGuarded s f.package rpc r) fun b => Pick (b = true) (Refuse .InvalidMethodShape) (Ok ())) Ok () xs) from
    scan rs.val fun _ h => h
  intro xs
  induction xs with
  | nil => exact fun _ => ⟨_,.Ok (),iterate_done rfl,rfl,fun o => ⟨fun h => by cases h with | nil h => exact h,fun h => .nil h⟩⟩
  | cons r xs ih =>
    intro sub
    obtain ⟨size,valid⟩ := sizes r (sub r List.mem_cons_self)
    obtain ⟨b,_,run,rfl,only⟩ := writes_guarded_gives size valid fields rpc f.package room
    have meaning : WritesGuarded s f.package rpc r = (· = b) := funext fun o => propext (only o)
    have rest := ih fun x h => sub x (List.mem_cons_of_mem _ h)
    have go (o) : Goes (fun _ r => Then (WritesGuarded s f.package rpc r) fun b => Pick (b = true) (Refuse .InvalidMethodShape) (Ok ())) Ok () (r::xs) o ↔
        Then (Then (WritesGuarded s f.package rpc r) fun b => Pick (b = true) (Refuse .InvalidMethodShape) (Ok ()))
          (fun _ => Goes (fun _ r => Then (WritesGuarded s f.package rpc r) fun b => Pick (b = true) (Refuse .InvalidMethodShape) (Ok ())) Ok () xs) o := by
      constructor
      · intro h
        cases h with
        | err h => exact .inr ⟨_,h,rfl⟩
        | on h k => exact .inl ⟨_,h,k⟩
      · rintro (⟨_,h,k⟩ | ⟨_,h,rfl⟩)
        · exact .on h k
        · exact .err h
    refine Gives.same ?_ go
    rw [meaning]
    have turn : body ⟨r::xs⟩ = match b with
        | .Err e => .ok (.done (.Err e))
        | .Ok true => .ok (.done (.Err .InvalidMethodShape))
        | .Ok false => .ok (.cont ⟨xs⟩) := by
      simp only [body,descriptor.register.Schema.check_unguarded_loop.body,core.slice.iter.IteratorSliceIter.next_cons,bind_ok,run]
      rcases b with (_ | _) | _ <;> rfl
    rcases b with (_ | _) | e
    · rw [then_ok,pick_false (by simp)]
      change Gives Eq _ (Then (fun o => o = .Ok ()) _)
      rw [then_ok]
      have next : iterate body ((r::xs).length+1) ⟨r::xs⟩ = iterate body (xs.length+1) ⟨xs⟩ := iterate_step turn
      rw [next]
      exact rest
    · rw [then_ok,pick_true rfl]
      refine ⟨_,_,iterate_done turn,rfl,fun o => ?_⟩
      change Then (fun o => o = .Err .InvalidMethodShape) _ o ↔ _
      rw [then_err]
    · rw [then_err,then_err]
      exact ⟨_,_,iterate_done turn,rfl,fun _ => Iff.rfl⟩

/-- Once the check has passed, no resource that the RPC writes as a standard method has a guard. -/
theorem Unguarded.free {s svc rpc rs f output} (h : Unguarded s svc rpc rs (.Ok ())) (here : s.files.val[svc.file.val]? = some f)
    (standard : StandardRequest f.package rpc) (known_ : Scan.Lookup (fun m : Message => m.name = rpc.output) s.messages.val (some output))
    {r op} (mem : r ∈ rs.val) (fit : Fits f.package rpc output r op) (writes : WritesFields op) : HasGuard s r (.Ok false) := by
  obtain ⟨f',there,h⟩ := h
  cases here.symm.trans there
  rcases h with ⟨_,h⟩ | ⟨no,_⟩
  case inr => exact (no standard).elim
  suffices one : ∀ xs : List Resource, r ∈ xs →
      Goes (fun _ r => Then (WritesGuarded s f.package rpc r) fun b => Pick (b = true) (Refuse .InvalidMethodShape) (Ok ())) Ok () xs (.Ok ()) →
      WritesGuarded s f.package rpc r (.Ok false) by
    rcases one _ mem h with ⟨op',first,⟨_,h⟩ | ⟨no,_⟩⟩ | ⟨none_,_⟩
    · obtain ⟨b,shape,⟨yes,found,look,h⟩ | ⟨no,_⟩⟩ := Then.ok h
      · cases first_unique first fit.1
        cases (look.unique known_)
        obtain ⟨b',eq,law⟩ := h
        cases eq
        exact absurd (law.mpr fit.2) (by simp)
      · cases b
        · exact shape
        · exact (no rfl).elim
    · cases first_unique first fit.1; exact (no writes).elim
    · exact (none_ op fit.1).elim
  intro xs mem h
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    cases h with
    | on turn rest =>
      rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨b,h,⟨_,bad⟩ | ⟨no,_⟩⟩ := Then.ok turn
        · cases bad
        · cases b
          · exact h
          · exact (no rfl).elim
      · exact ih mem rest

#print axioms unguarded_gives
#print axioms Unguarded.free
end AuthzProof.SchemaRules
