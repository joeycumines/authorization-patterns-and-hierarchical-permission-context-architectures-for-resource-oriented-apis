module
public import AuthzProof.BinderBody
public import AuthzProof.BinderText

/-! From a wire body to the plan consumed by the interceptor. The body law
    leaves only the decoded-message plan judgment and ProtoJSON law as inputs. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.PlanLaw
open Binder

abbrev BodyPlan (json : BodyMeaning) (plans : MessagePlan) :=
  Binder.BodyPlan json RootText plans

theorem body_readable {c : descriptor.Catalog} [NameTables.Indexed c.schema] {d : descriptor.Method} {call : request.Call}
    {json : BodyMeaning} {m : request.Message}
    (jsonTree : call.encoding = .ProtoJson → ∀ m, json c.schema d call.body m → Readable m)
    (reads : ReadsBody json c.schema d call m) : Readable m := by
  unfold ReadsBody at reads
  cases encoding : call.encoding
  · rw [encoding] at reads
    exact readable_binary ((BinaryRules.decode_exact c.schema d call.body m).mpr reads)
  · rw [encoding] at reads
    exact jsonTree encoding m reads

theorem bind_exact {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c) (live : Resident c)
    (d : descriptor.Method) (mem : d ∈ c.methods.val) (call : request.Call) (aliases : alias.Aliases)
    (json : BodyMeaning) (plans : MessagePlan)
    (jsonExact : call.encoding = .ProtoJson →
      Gives Enforcement.Decoded (request.json.decode c.schema d call.body) (DecodedAs (json c.schema d call.body)))
    (jsonTree : call.encoding = .ProtoJson → ∀ m, json c.schema d call.body m → Readable m)
    (messageExact : SchemaRules.SmallMethod d → ∀ m, Readable m →
      Gives Eq (request.bind_message_with_aliases d m aliases) (plans d m aliases))
    (real : ∀ m, ReadsBody json c.schema d call m → ∀ base, plans d m aliases base → RealPlan base) :
    Gives Enforcement.Decoded (request.bind_with_aliases c d call aliases)
      (BodyPlan json plans c d call aliases) := by
  have := facts.indexed
  exact bind_exact_between live d call aliases json RootText plans jsonExact
    (fun m hm => messageExact (facts.methods d mem) m (body_readable jsonTree hm)) real
    (fun _ hm _ _ _ _ res _ _ field => chosen_text live (body_readable jsonTree hm) res field)

structure PlanInput (p : request.Plan) : Prop where
  operation : ∀ c ∈ p.operation.val, Enforcement.CheckInput c
  items : ∀ i ∈ p.items.val, ∀ c ∈ i.checks.val, Enforcement.CheckInput c
  blank : ∀ i, p.blank = some i → ∀ c ∈ i.checks.val, Enforcement.CheckInput c
  parent : ∀ c, p.parent = some c → Enforcement.CheckInput c
  target : ∀ n, p.target = some (.Concrete n) → Canonical n
  itemTargets : ∀ i ∈ p.items.val, ∀ n, i.address = some (.Concrete n) → Canonical n

theorem finalized_input {c d m base p} {text : TextRead} (h : Finalized text c d m base p)
    (ready : PlanInput base) : PlanInput p := by
  cases address : d.address with
  | none =>
    simp only [Finalized, address] at h
    exact h.symm ▸ ready
  | some a =>
    simp only [Finalized, address] at h
    rcases h with ⟨_, checked⟩ | ⟨_, ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩⟩
    · -- An impossible ID marks its item and changes nothing else of it.
      have same {i} (mem : i ∈ p.items.val) : ∃ old ∈ base.items.val, i.checks = old.checks ∧ i.address = old.address := by
        obtain ⟨k, lt, rfl⟩ := List.mem_iff_getElem.mp mem
        have lt' : k < base.items.val.length := checked.size ▸ lt
        obtain ⟨y, at_, kept⟩ := checked.items k _ (List.getElem?_eq_getElem lt')
        cases Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans at_)
        refine ⟨_, List.getElem_mem lt', ?_⟩
        rcases kept with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq] <;> exact ⟨rfl, rfl⟩
      have rest := checked.rest
      refine ⟨?_, fun i mem => ?_, ?_, ?_, ?_, fun i mem => ?_⟩
      · rw [rest]; exact ready.operation
      · obtain ⟨old, at_, checks, _⟩ := same mem
        rw [checks]; exact ready.items old at_
      · rw [rest]; exact ready.blank
      · rw [rest]; exact ready.parent
      · rw [rest]; exact ready.target
      · obtain ⟨old, at_, _, address⟩ := same mem
        rw [address]; exact ready.itemTargets old at_
    · exact ⟨ready.operation, ready.items, ready.blank, ready.parent, ready.target, ready.itemTargets⟩
    · exact ⟨ready.operation, ready.items, ready.blank, ready.parent, ready.target, ready.itemTargets⟩
    · exact ready

theorem PlanInput.real {p} (h : PlanInput p) : RealPlan p := ⟨h.target, h.itemTargets⟩

theorem body_plan_input {json : BodyMeaning} {plans : MessagePlan} {c d call aliases p}
    (h : BodyPlan json plans c d call aliases (some p))
    (inputs : ∀ m, ReadsBody json c.schema d call m → ∀ base, plans d m aliases base → PlanInput base) :
    PlanInput p := by
  obtain ⟨m, reads, base, made, final⟩ := h
  exact finalized_input final (inputs m reads base made)

#print axioms bind_exact
#print axioms body_plan_input

end AuthzProof.PlanLaw
