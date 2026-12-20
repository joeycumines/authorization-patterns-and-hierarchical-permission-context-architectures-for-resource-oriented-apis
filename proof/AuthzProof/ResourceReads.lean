module
public import AuthzProof.PatternReads

/-! Reading a resource option gives exactly the resource it declares. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter (Iter)

namespace AuthzProof.SchemaRules
open Gives DescriptorSize
variable {γ : Type}

/-! ## Loops that keep no state -/

/-- One turn of a loop that only looks at each item. -/
inductive Passed (V : γ → Ans β → Prop) (xs : List α) : ControlFlow (Iter α) γ → Ans Unit → Prop
  | on : Passed V xs (.cont ⟨xs⟩) (.Ok ())
  | err {c e} : V c (.Err e) → Passed V xs (.done c) (.Err e)

theorem walk {body : Iter α → Result (ControlFlow (Iter α) γ)} {V : γ → Ans β → Prop} {step stop}
    (xs : List α) (last : Gives (Ended V) (body ⟨[]⟩) (stop ()))
    (turn : ∀ x ∈ xs, ∀ xs, Gives (Passed V xs) (body ⟨x :: xs⟩) (step x)) :
    Gives V (loop body ⟨xs⟩) (Goes (fun _ => step) stop () xs) := by
  change Gives V (iterate body (xs.length + 1) ⟨xs⟩) _
  induction xs with
  | nil =>
    obtain ⟨_, b, e, ⟨v⟩, q⟩ := last
    refine ⟨_, b, by simp [iterate, e], v, fun b' => ⟨fun h => ?_, fun h => .nil ((q b').mpr h)⟩⟩
    cases h with | nil h => exact (q b').mp h
  | cons x xs ih =>
    obtain ⟨_, r, e, v, q⟩ := turn x (by simp) xs
    cases v with
    | on =>
      obtain ⟨c, b, e', v, q'⟩ := ih fun y m => turn y (by simp [m])
      refine ⟨c, b, by rw [List.length_cons, iterate, e]; exact e', v, fun b' => ⟨fun h => ?_, fun h => .on ((q _).mpr rfl) ((q' b').mpr h)⟩⟩
      cases h with
      | err h => cases (q _).mp h
      | on h g => exact (q' b').mp g
    | @err c e' v =>
      refine ⟨c, .Err e', by simp [iterate, e], v, fun b' => ⟨fun h => ?_, fun h => h ▸ .err ((q _).mpr rfl)⟩⟩
      cases h with
      | err h => cases (q _).mp h; rfl
      | on h g => cases (q _).mp h

/-- A turn that ends by asking another function. -/
theorem passed {x : Result (Ans Unit)} {P : Ans Unit → Prop} {V : γ → Ans β → Prop} {xs : List α}
    {g : core.ops.control_flow.ControlFlow (core.result.Result Never descriptor.RegistrationError) Unit → Result (ControlFlow (Iter α) γ)}
    (hx : Gives Eq x P) (on : g (.Continue ()) = .ok (.cont ⟨xs⟩)) (off : ∀ e, ∃ c, g (.Break (.Err e)) = .ok c ∧ Passed V xs c (.Err e)) :
    Gives (Passed V xs) (x >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= g) P := by
  refine (tries (Q := fun _ => Ok ()) hx (fun _ _ => becomes on (ret .on)) off).same fun o => ⟨fun h => ?_, ?_⟩
  · cases o with
    | Ok u => exact .inl ⟨(), h, rfl⟩
    | Err e => exact .inr ⟨e, h, rfl⟩
  · rintro (⟨_, h, rfl⟩ | ⟨_, h, rfl⟩) <;> exact h

/-! ## Resources -/

theorem strings_fact {r : Record} {n ts} (e : descriptor.record.Record.strings r n = .ok (.Ok ts)) (small : Small r) : ∀ t ∈ ts.val, Short t :=
  Triple.of_ok (strings_spec r n small) trivial e _ rfl


theorem distinct_gives (r : Resource) (rs : Slice Resource) : Gives Eq (descriptor.geometry.Resource.check_distinct r rs) (DistinctFrom r rs.val) := by
  refine known (d := ⟨rs.val⟩) rfl (walk (body := fun i => descriptor.geometry.Resource.check_distinct_loop.body r i) rs.val (known rfl (ret (.done rfl))) fun x _ xs => ?_)
  refine known rfl (known (textEquality _ _) (pick_known (fun _ => ret (.err rfl)) fun _ => ?_))
  refine known (textEquality _ _) (pick_known (fun _ => ret (.err rfl)) fun _ => ?_)
  exact passed (apart_all_gives x.patterns r.patterns) rfl (by passes)

theorem texts_gives (r n) : Gives Eq (descriptor.record.Record.strings r n) (Record.StringsMeaning r n) :=
  of_iff ((Record.strings_total r n).imp fun _ h => h.1) (Record.strings_exact r n)

/-- What reading the patterns makes of them. -/
def Whole (message type api noun plural field : Text) (ps : Vec Pattern) : Resource :=
  { message, service := api, noun, name_field := if field.val = [] then nameWord else field, resource_type := type, plural, patterns := ps }

theorem patterns_give {message type api noun plural field : Text} {parts : Vec Text} (hp : parts.val = [api, noun]) (texts : List Text)
    (short : ∀ t ∈ texts, Short t) (few : texts.length ≤ 64) :
    Gives Eq (descriptor.geometry.Resource.read_optional_loop0 ⟨texts⟩ message type parts plural field (alloc.vec.Vec.new _))
      (Goes PatternNext (fun ps => Ok (Whole message type api noun plural field ps)) (alloc.vec.Vec.new _) texts) := by
  refine each (body := fun x => descriptor.geometry.Resource.read_optional_loop0.body message type parts plural field x.1 x.2)
    (fun xs s => s.val.length + xs.length ≤ 64 ∧ ∀ t ∈ xs, Short t) (fun s _ => ?_) (fun t ts s inv => ⟨?_, ?_⟩) texts _ ⟨by simpa using few, short⟩
  · refine known rfl (known (textClone _) (known (index_known (x := api) (by simp [hp])) (known (textClone _) (known (index_known (x := noun) (by simp [hp])) (known (textClone _) (known (textIsEmpty _) ?_))))))
    by_cases none : field.val = []
    · refine becomes (ite_eq_left (by simpa using none)) (known (textFrom _) ?_)
      exact becomes (y := .ok (.done (.Ok (Whole message type api noun plural field s)))) (by simp [Whole, none, nameWord]) (ret (.done rfl))
    · refine becomes (ite_eq_right (by simpa using none)) ?_
      exact becomes (y := .ok (.done (.Ok (Whole message type api noun plural field s)))) (by simp [Whole, none]) (ret (.done rfl))
  · have big : 100 < UScalarTy.Usize.size := by decide
    have := inv.1; simp at this
    refine known rfl (tries (pattern_gives (inv.2 t (by simp))) (fun p _ => ?_) (by passes))
    exact tries (apart_gives _ _) (fun _ _ => push_gives (by dsimp only; omega) fun _ _ => ret .on) (by passes)
  · intro s' h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, w, hw, e⟩ := Then.ok h
    cases e
    have := inv.1; simp at this
    exact ⟨by rw [hw]; simp; omega, fun t m => inv.2 t (by simp [m])⟩

/-- The end of the reader, which the translation repeats for each way the plural can be right. -/
macro "read_rest" small:term:max hv:term:max : tactic => `(tactic| (
  refine tries (string_gives _ _) (fun field _ => ?_) (by passes)
  obtain ⟨n, en, hn⟩ := Record.count_total ‹Record› (tag 2)
  refine known en (pick_iff ((usize_is _ _ _).trans (by rw [hn])) (fun _ => refuses _) fun _ => ?_)
  refine pick_iff (show 64 < n.val ↔ _ by rw [hn]) (fun _ => refuses _) fun few => ?_
  refine tries (texts_gives _ _) (fun texts ht => known rfl ?_) (by passes)
  have read := ((texts_gives _ _).iff _).mpr ht
  exact patterns_give $hv texts.val (strings_fact read $small)
    (by rw [Record.strings_length read]; omega)))

theorem resource_gives (message : Text) {option : Record} (fit : Fit option) (required : Bool) :
    Gives Eq (descriptor.geometry.Resource.read_optional message option required) (ResourceDecl message option required) := by
  refine tries (string_gives _ _) (fun type ht => ?_) (by passes)
  have short : Short type := string_fact (((string_gives _ _).iff _).mpr ht) fit.small
  refine parts_gives (Nat.lt_of_le_of_lt (Nat.succ_le_succ short) (by decide)) fun v _ => ?_
  rcases hv : v.val with _ | ⟨api, _ | ⟨noun, _ | ⟨z, zs⟩⟩⟩
  · exact becomes (ite_eq_left (by have : alloc.vec.Vec.len v ≠ ⟨2, by decide⟩ := fun h => by have := congrArg UScalar.val h; simp [hv] at this
                                   simpa using this)) (refuses _)
  · exact becomes (ite_eq_left (by have : alloc.vec.Vec.len v ≠ ⟨2, by decide⟩ := fun h => by have := congrArg UScalar.val h; simp [hv] at this
                                   simpa using this)) (refuses _)
  · refine becomes (ite_eq_right (by have : alloc.vec.Vec.len v = ⟨2, by decide⟩ := UScalar.val_inj (by simp [hv])
                                     simp [this])) ?_
    change Gives Eq _ (Pick (Service.Dns api ∧ Ceiling.Title noun.val) _ _)
    obtain ⟨d, ed, hd⟩ := Service.dns api
    obtain ⟨t, et, hT⟩ := Ceiling.type_noun noun
    refine known (index_known (x := api) (by simp [hv])) (known ed ?_)
    cases d with
    | false => rw [pick_false (fun h => by simpa using hd.mpr h.1)]; exact refuses _
    | true =>
    refine known (index_known (x := noun) (by simp [hv])) (known rfl (known et ?_))
    cases t with
    | false => rw [pick_false (fun h => by simpa using hT.mpr h.2)]; exact refuses _
    | true =>
    rw [pick_true ⟨hd.mp rfl, hT.mp rfl⟩]
    refine tries (string_gives _ _) (fun plural _ => ?_) (by passes)
    obtain ⟨c, ec, hc⟩ := Authoring.lower_camel_total plural
    have some : c = true → plural.val ≠ [] := fun h e => by have := hc.mp h; unfold Authoring.LowerCamel at this; rw [e] at this; exact this
    cases required with
    | true =>
      refine known ec ?_
      cases c with
      | false => rw [pick_false (by rintro (h | ⟨h, _⟩); exact absurd (hc.mpr h.1) (by simp); cases h)]; exact refuses _
      | true =>
        refine known rfl (known (textIs _ _) ?_)
        by_cases word : plural.val = serviceWord
        · rw [pick_false (by rintro (h | ⟨h, _⟩); exact h.2 word; cases h)]
          exact becomes (ite_eq_left (decide_eq_true word)) (refuses _)
        · rw [pick_true (.inl ⟨hc.mp rfl, word⟩)]
          refine becomes (ite_eq_right (mt of_decide_eq_true word)) (known (textIsEmpty _) (becomes (ite_eq_right (by simpa using some rfl)) ?_))
          refine known rfl (known (textIs _ _) (becomes (ite_eq_right (mt of_decide_eq_true word)) ?_))
          read_rest (fit.small) hv
    | false =>
      refine known (textIsEmpty _) ?_
      by_cases none : plural.val = []
      · rw [pick_true (.inr ⟨rfl, none⟩)]
        refine becomes (ite_eq_left (decide_eq_true none)) ?_
        read_rest (fit.small) hv
      · refine becomes (ite_eq_right (by simpa using none)) (known ec ?_)
        cases c with
        | false => rw [pick_false (by rintro (h | ⟨_, h⟩); exact absurd (hc.mpr h.1) (by simp); exact none h)]; exact refuses _
        | true =>
          refine known rfl (known (textIs _ _) ?_)
          by_cases word : plural.val = serviceWord
          · rw [pick_false (by rintro (h | ⟨_, h⟩); exact h.2 word; exact none h)]
            exact becomes (ite_eq_left (decide_eq_true word)) (refuses _)
          · rw [pick_true (.inl ⟨hc.mp rfl, word⟩)]
            refine becomes (ite_eq_right (mt of_decide_eq_true word)) ?_
            read_rest (fit.small) hv
  · exact becomes (ite_eq_left (by have : alloc.vec.Vec.len v ≠ ⟨2, by decide⟩ := fun h => by have := congrArg UScalar.val h; simp [hv] at this
                                   simpa using this)) (refuses _)

end AuthzProof.SchemaRules
