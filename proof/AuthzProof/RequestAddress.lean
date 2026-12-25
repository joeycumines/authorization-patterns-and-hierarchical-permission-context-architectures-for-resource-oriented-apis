module
public import AuthzProof.AddressBindingRanges
public import AuthzProof.Cover

/-! Address binding keeps the supplied spelling for diagnostics, while the
    policy check uses the resolved address or its declared parent. -/
@[expose] public section
open Aeneas.Bounded authz alloc.vec
namespace AuthzProof.RequestAddress
open PlanPlaces PlanNames PlanAddress AddressBindingRanges

def EmptyAliases : alias.Aliases → Prop
  | .Verified entries => entries.val = []
  | .Advisory hints => hints.val = []

theorem empty_aliases (input : alias.Aliases) :
    ∃ b, alias.Aliases.is_empty input = .ok b ∧ (b = true ↔ EmptyAliases input) := by
  cases input with
  | Verified entries =>
    exact ⟨_,Primitives.slice_is_empty_exact entries,by simp [EmptyAliases]⟩
  | Advisory hints =>
    exact ⟨_,Primitives.slice_is_empty_exact hints,by simp [EmptyAliases]⟩

def IsAdvisory : alias.Aliases → Bool
  | .Verified _ => false
  | .Advisory _ => true

def Routed (b : descriptor.Binding) (aliases : alias.Aliases) (r : alias.Resolution)
    (a : request.Address) : Prop :=
  if r.unknown then a = .Unknown
  else if r.missing.val = [] then Located b (spelling r.segments.val) a
  else Candidate b r.segments.val r.missing.val (IsAdvisory aliases) a

open scoped Classical in
/-- §4.3. The caller may not learn where the name leads, so the check also keeps the range that the name could stand
    for as far as the caller knows. A target that the binding cannot hold is no member of it, like a name that found
    nothing. -/
def Withheld (b : descriptor.Binding) (r : alias.Resolution) (out : request.Located) : Prop :=
  ∃ absent, Candidate b r.known.val r.open.val false absent ∧ out.indirect = true ∧
    if r.missing.val = [] then ∃ found, Located b (spelling r.segments.val) found ∧
      if found = .Unbound then out.address = absent ∧ out.hidden = none ∧ out.missing = true
      else out.address = found ∧ out.hidden = some absent ∧ out.missing = false
    else out.address = absent ∧ out.hidden = none ∧ out.missing = true

def Settles (b : descriptor.Binding) (aliases : alias.Aliases) (r : alias.Resolution) (out : request.Located) : Prop :=
  if r.open.val = [] then out.hidden = none ∧ out.indirect = r.indirect ∧ out.missing = !decide (r.missing.val = []) ∧
    Routed b aliases r out.address
  else Withheld b r out

open scoped Classical in
def ResolvedName (b : descriptor.Binding) (supplied : List Std.U8) (aliases : alias.Aliases)
    (out : request.Located) : Prop :=
  if EmptyAliases aliases ∨ 65536 < supplied.length then
    out.indirect = false ∧ out.hidden = none ∧ out.missing = false ∧ Located b supplied out.address
  else ∃ parts : List Str, parts.map NameFields.octets = supplied.splitOn Slash ∧
    if 256 < parts.length then out.indirect = false ∧ out.hidden = none ∧ out.missing = false ∧ out.address = .Unbound
    else ∃ resolution, Resolved aliases parts resolution ∧ Settles b aliases resolution out

/-- Every name in it is one that the binding could hold, and an address with no resource is marked as missing. -/
structure Honest (out : request.Located) : Prop where
  real : Real out.address
  hidden : ∀ a, out.hidden = some a → Real a
  gone : ∀ ps, out.address = .Missing ps → out.missing = true

theorem wildcard_capacity (b : descriptor.Binding)
    (size : b.wildcard_variables.val.length ≤ 16777216 * 16777216) :
    b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right size 256) (by decide)

/-- A live `Vec<String>` occupies an interval of 24-byte elements on the
    pinned target. Its byte size is bounded by `isize::MAX`. -/
theorem wildcard_capacity_of_live_vector (b : descriptor.Binding)
    (live : 24 * b.wildcard_variables.val.length ≤ 9223372036854775807) :
    b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size := by
  have word : 9223372036854776063 < UScalarTy.Usize.size := by decide
  omega

theorem is_unbound (a : request.Address) :
    ∃ b, request.Address.is_unbound a = .ok b ∧ (b = true ↔ a = .Unbound) := by
  cases a <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

private theorem withheld_exact (b : descriptor.Binding) {r : alias.Resolution} {written : List Str}
    (bounds : BoundedState written r) (few : written.length ≤ 256) (small : weight written ≤ 65537)
    (capacity : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    ∃ out, request.withheld b r = .ok out ∧ Withheld b r out ∧ Honest out := by
  have word : 131074 < UScalarTy.Usize.size := by decide
  have inside : ∀ i ∈ r.open.val, i.val < r.known.val.length := fun i hi =>
    bounds.shown.inside i.val (List.mem_map.mpr ⟨i,hi,rfl⟩)
  obtain ⟨absent,candidate,spec⟩ := candidates_exact b r.known r.open false inside bounds.shown.ordered
    bounds.shown.utf8 (by have := bounds.shown.weight_le; omega) (by have := bounds.shown.gaps_le; omega)
  have realAbsent : Real absent := Candidate.real spec
  have gone : Honest ⟨absent,none,true,true⟩ := ⟨realAbsent,nofun,fun _ _ => rfl⟩
  unfold request.withheld
  simp only [Vec.deref_eq,candidate,bind_ok,PlanNames.is_empty]
  by_cases gaps : r.missing.val = []
  · obtain ⟨joined,join,spelled,utf8⟩ := join_exact r.segments (by have := bounds.found.weight_le; omega) bounds.found.utf8
    obtain ⟨found,loc,law⟩ := locate_exact b joined utf8
    obtain ⟨u,test,means⟩ := is_unbound found
    simp only [gaps,decide_true,ite_true,join,loc,test,bind_ok]
    cases u
    · have no : ¬ found = .Unbound := fun h => Bool.false_ne_true (means.mpr h)
      exact ⟨⟨found,some absent,true,false⟩,rfl,
        ⟨absent,spec,rfl,by rw [ite_eq_left gaps];exact ⟨found,spelled ▸ law,by simp [no]⟩⟩,
        ⟨PlanAddress.Located.real law,fun a h => Option.some.inj h ▸ realAbsent,fun ps h => (PlanAddress.Located.present law ps h).elim⟩⟩
    · exact ⟨⟨absent,none,true,true⟩,rfl,
        ⟨absent,spec,rfl,by rw [ite_eq_left gaps];exact ⟨found,spelled ▸ law,by simp [means.mp rfl]⟩⟩,gone⟩
  · simp only [gaps,decide_false]
    exact ⟨⟨absent,none,true,true⟩,rfl,⟨absent,spec,rfl,by simp [gaps]⟩,gone⟩

theorem resolve_name_exact (b : descriptor.Binding) (s : Str) (aliases : alias.Aliases)
    (valid : Utf8Valid s.bytes.val) (targets : Targets aliases)
    (capacity : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    ∃ out, request.resolve_name b s aliases = .ok out ∧
      ResolvedName b s.bytes.val aliases out ∧ Honest out := by
  classical
  obtain ⟨empty,check,emptyIff⟩ := empty_aliases aliases
  have direct (why : EmptyAliases aliases ∨ 65536 < s.bytes.val.length) :
      ∃ a, request.locate b s = .ok a ∧
        ResolvedName b s.bytes.val aliases ⟨a,none,false,false⟩ ∧ Honest ⟨a,none,false,false⟩ := by
    obtain ⟨a,call,law⟩ := locate_exact b s valid
    exact ⟨a,call,by simp [ResolvedName,why,law],PlanAddress.Located.real law,nofun,fun ps h => (PlanAddress.Located.present law ps h).elim⟩
  unfold request.resolve_name
  rw [check,bind_ok]
  cases empty
  · have nonempty : ¬ EmptyAliases aliases := fun h => Bool.false_ne_true (emptyIff.mpr h)
    have long : s.bytes.len > (⟨65536,by decide⟩ : Std.Usize) ↔ 65536 < s.bytes.val.length := by
      change 65536 < s.bytes.len.val ↔ _
      rw [Slice.len_val]
    simp only [Bool.false_eq_true,ite_false,alloc.string.String.len,core.str.Str.len,bind_ok]
    by_cases large : 65536 < s.bytes.val.length
    · obtain ⟨a,call,law,real⟩ := direct (.inr large)
      exact ⟨⟨a,none,false,false⟩,by simp [long.mpr large,call],law,real⟩
    have fits : ¬ s.bytes.len > (⟨65536,by decide⟩ : Std.Usize) := mt long.mp large
    obtain ⟨parts,split,bytes,weightEq,allValid⟩ := parts_exact s valid (Nat.le_of_not_gt large)
    simp only [ite_eq_right fits,alloc.string.String.deref,alloc.string.String.as_str,bind_ok,split]
    have deep : parts.len > (⟨256,by decide⟩ : Std.Usize) ↔ 256 < parts.val.length := by
      change 256 < parts.len.val ↔ _
      rw [Vec.len_val]
    have indirectCase : ¬ (EmptyAliases aliases ∨ 65536 < s.bytes.val.length) :=
      fun h => h.elim nonempty large
    by_cases many : 256 < parts.val.length
    · exact ⟨⟨.Unbound,none,false,false⟩,by simp [deep.mpr many],
        by simp only [ResolvedName,ite_eq_right indirectCase]; exact ⟨parts.val,bytes,by simp [many]⟩,
        trivial,nofun,nofun⟩
    have short : ¬ parts.len > (⟨256,by decide⟩ : Std.Usize) := mt deep.mp many
    have weightBound : weight parts.val ≤ 65537 := by omega
    obtain ⟨r,call,trace,bounds⟩ := resolve_exact aliases targets parts weightBound (Nat.le_of_not_gt many) allValid
    simp only [ite_eq_right short,Vec.deref_eq,call,bind_ok,PlanNames.is_empty]
    have settle (out : request.Located) (settled : Settles b aliases r out) :
        ResolvedName b s.bytes.val aliases out := by
      simp only [ResolvedName,ite_eq_right indirectCase]
      exact ⟨parts.val,bytes,by rw [ite_eq_right many]; exact ⟨r,trace,settled⟩⟩
    by_cases shut : r.open.val = []
    case neg =>
      obtain ⟨out,run,law,honest⟩ := withheld_exact b bounds (Nat.le_of_not_gt many) weightBound capacity
      exact ⟨out,by simp [shut,run],settle _ (by simpa [Settles,shut] using law),honest⟩
    simp only [shut,decide_true,ite_true]
    have publish (a : request.Address) (routed : Routed b aliases r a) :
        ResolvedName b s.bytes.val aliases ⟨a,none,r.indirect,!decide (r.missing.val = [])⟩ :=
      settle _ (by simpa [Settles,shut] using routed)
    have space : weight r.segments.val < UScalarTy.Usize.size := by
      have enough : 131074 < UScalarTy.Usize.size := by decide
      have := bounds.found.weight_le
      omega
    by_cases unknown : r.unknown = true
    · exact ⟨⟨.Unknown,none,r.indirect,!decide (r.missing.val = [])⟩,by simp [unknown],publish _ (by simp [Routed,unknown]),trivial,nofun,nofun⟩
    by_cases gaps : r.missing.val = []
    · obtain ⟨joined,join,spelled,utf8⟩ := join_exact r.segments space bounds.found.utf8
      obtain ⟨a,loc,law⟩ := locate_exact b joined utf8
      exact ⟨⟨a,none,r.indirect,!decide (r.missing.val = [])⟩,by simp [unknown,gaps,join,loc],
        publish _ (by simpa [Routed,unknown,gaps,← spelled] using law),PlanAddress.Located.real law,nofun,fun ps h => (PlanAddress.Located.present law ps h).elim⟩
    · have inside : ∀ i ∈ r.missing.val, i.val < r.segments.val.length := fun i hi =>
        bounds.found.inside i.val (List.mem_map.mpr ⟨i,hi,rfl⟩)
      have room : b.wildcard_variables.val.length + r.missing.val.length < UScalarTy.Usize.size := by
        have := bounds.found.gaps_le
        omega
      obtain ⟨a,candidate,spec⟩ :=
        candidates_exact b r.segments r.missing (IsAdvisory aliases) inside bounds.found.ordered bounds.found.utf8 space room
      refine ⟨⟨a,none,r.indirect,!decide (r.missing.val = [])⟩,?_,publish _ (by simpa [Routed,unknown,gaps] using spec),Candidate.real spec,nofun,fun _ _ => by simp [gaps]⟩
      cases aliases <;> simp [unknown,gaps,IsAdvisory] at candidate ⊢ <;> simp [candidate]
  · obtain ⟨a,call,law,real⟩ := direct (.inl (emptyIff.mp rfl))
    exact ⟨⟨a,none,false,false⟩,by simp [call],law,real⟩

theorem Routed.unique {b aliases r x y} (hx : Routed b aliases r x) (hy : Routed b aliases r y) :
    x = y := by
  unfold Routed at hx hy
  by_cases unknown : r.unknown = true
  · rw [ite_eq_left unknown] at hx hy
    exact hx.trans hy.symm
  simp only [ite_eq_right unknown] at hx hy
  by_cases empty : r.missing.val = []
  · rw [ite_eq_left empty] at hx hy
    exact hx.unique hy
  · rw [ite_eq_right empty] at hx hy
    exact hx.unique hy

private theorem located_ext {x y : request.Located}
    (a : x.address = y.address) (h : x.hidden = y.hidden) (i : x.indirect = y.indirect) (m : x.missing = y.missing) : x = y := by
  cases x; cases y; cases a; cases h; cases i; cases m; rfl

theorem Withheld.unique {b r x y} (hx : Withheld b r x) (hy : Withheld b r y) : x = y := by
  obtain ⟨absent,spec,flag,shape⟩ := hx
  obtain ⟨absent',spec',flag',shape'⟩ := hy
  obtain rfl := spec.unique spec'
  have both : x.address = y.address ∧ x.hidden = y.hidden ∧ x.missing = y.missing := by
    split at shape <;> rename_i gaps
    · rw [ite_eq_left gaps] at shape'
      obtain ⟨found,law,shape⟩ := shape
      obtain ⟨found',law',shape'⟩ := shape'
      obtain rfl := law.unique law'
      split at shape <;> rename_i none_
      · rw [ite_eq_left none_] at shape'
        exact ⟨shape.1.trans shape'.1.symm,shape.2.1.trans shape'.2.1.symm,shape.2.2.trans shape'.2.2.symm⟩
      · rw [ite_eq_right none_] at shape'
        exact ⟨shape.1.trans shape'.1.symm,shape.2.1.trans shape'.2.1.symm,shape.2.2.trans shape'.2.2.symm⟩
    · rw [ite_eq_right gaps] at shape'
      exact ⟨shape.1.trans shape'.1.symm,shape.2.1.trans shape'.2.1.symm,shape.2.2.trans shape'.2.2.symm⟩
  exact located_ext both.1 both.2.1 (flag.trans flag'.symm) both.2.2

theorem Settles.unique {b aliases r x y} (hx : Settles b aliases r x) (hy : Settles b aliases r y) : x = y := by
  unfold Settles at hx hy
  split at hx <;> rename_i shut
  · rw [ite_eq_left shut] at hy
    exact located_ext (hx.2.2.2.unique hy.2.2.2) (hx.1.trans hy.1.symm) (hx.2.1.trans hy.2.1.symm) (hx.2.2.1.trans hy.2.2.1.symm)
  · rw [ite_eq_right shut] at hy
    exact Withheld.unique hx hy

theorem ResolvedName.unique {b bytes aliases x y}
    (hx : ResolvedName b bytes aliases x) (hy : ResolvedName b bytes aliases y) : x = y := by
  unfold ResolvedName at hx hy
  by_cases direct : EmptyAliases aliases ∨ 65536 < bytes.length
  · simp only [ite_eq_left direct] at hx hy
    exact located_ext (hx.2.2.2.unique hy.2.2.2) (hx.2.1.trans hy.2.1.symm) (hx.1.trans hy.1.symm) (hx.2.2.1.trans hy.2.2.1.symm)
  simp only [ite_eq_right direct] at hx hy
  obtain ⟨parts,split,xLaw⟩ := hx
  obtain ⟨parts',split',yLaw⟩ := hy
  have eq := (List.map_inj_right (fun _ _ => NameParse.str_ext)).mp (split.trans split'.symm)
  subst parts'
  by_cases deep : 256 < parts.length
  · simp only [ite_eq_left deep] at xLaw yLaw
    exact located_ext (xLaw.2.2.2.trans yLaw.2.2.2.symm) (xLaw.2.1.trans yLaw.2.1.symm) (xLaw.1.trans yLaw.1.symm)
      (xLaw.2.2.1.trans yLaw.2.2.1.symm)
  simp only [ite_eq_right deep] at xLaw yLaw
  obtain ⟨r,trace,xLaw⟩ := xLaw
  obtain ⟨r',trace',yLaw⟩ := yLaw
  obtain rfl := trace.unique trace'
  exact xLaw.unique yLaw

theorem resolve_name_iff (b : descriptor.Binding) (s : Str) (aliases : alias.Aliases)
    (valid : Utf8Valid s.bytes.val) (targets : Targets aliases)
    (capacity : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) (out : request.Located) :
    request.resolve_name b s aliases = .ok out ↔ ResolvedName b s.bytes.val aliases out := by
  obtain ⟨result,call,law,_⟩ := resolve_name_exact b s aliases valid targets capacity
  rw [call,Result.ok.injEq]
  exact ⟨fun eq => eq ▸ law,law.unique⟩

/-- Both are one resource. -/
def OneName : request.Address → request.Address → Prop
  | .Concrete n, .Concrete m => n.path = m.path
  | _, _ => False

instance (a b) : Decidable (OneName a b) := by unfold OneName; split <;> exact inferInstance

/-- What an unknown name in place of a hidden one gives, if the two differ. A name and its target can have one parent,
    which hides nothing. -/
def Differing (found absent : request.Address) : Option request.Address := if OneName found absent then none else some absent

theorem Differing.only {found absent a} (h : Differing found absent = some a) : a = absent := by
  unfold Differing at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

theorem withheld_address (found absent : request.Address) :
    request.withheld_address found absent = .ok (Differing found absent) := by
  unfold request.withheld_address Differing OneName
  cases found <;> cases absent <;> simp [nameEquality]
  split <;> simp_all

/-- What the check would be on if the name led nowhere. -/
def AbsentTarget (b : descriptor.Binding) (found : request.Address) : Option request.Address → Option request.Address → Prop
  | none, out => out = none
  | some a, out => ∃ t, Targeted b a t ∧ out = Differing found t

def Made (b : descriptor.Binding) (p : descriptor.Permission) (spelling : List Std.U8)
    (aliases : alias.Aliases) (check : request.Check) : Prop :=
  check.permission = p ∧ check.target = b.target ∧ check.reported = p.key ∧
  check.supplied.bytes.val = spelling ∧
  ∃ named, ResolvedName b spelling aliases named ∧
    check.indirect = named.indirect ∧ check.missing = named.missing ∧ Targeted b named.address check.address ∧
    AbsentTarget b check.address named.hidden check.hidden

theorem absent_target_exact (b : descriptor.Binding) (found : request.Address) {hidden : Option request.Address}
    (real : ∀ a, hidden = some a → Real a) : ∃ out, (match hidden with
      | none => Result.ok none
      | some absent => do
        let a ← request.target_address b absent
        request.withheld_address found a) = .ok out ∧ AbsentTarget b found hidden out ∧ ∀ a, out = some a → Real a := by
  cases hidden with
  | none => exact ⟨none,rfl,rfl,nofun⟩
  | some absent =>
    obtain ⟨a,run,law,good⟩ := target_address_exact b absent (real absent rfl)
    refine ⟨Differing found a,by simp [run,withheld_address],⟨a,law,rfl⟩,fun x e => ?_⟩
    unfold Differing at e
    split at e
    · cases e
    · exact Option.some.inj e ▸ good

theorem bind_one_exact (m : request.Message) (b : descriptor.Binding) (p : descriptor.Permission)
    (s : Str) (aliases : alias.Aliases) (valid : Utf8Valid s.bytes.val) (targets : Targets aliases)
    (capacity : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    ∃ check, request.bind_one m b p s aliases = .ok check ∧
      Made b p s.bytes.val aliases check ∧ Real check.address ∧ ∀ a, check.hidden = some a → Real a := by
  obtain ⟨named,resolve,nameLaw,real⟩ := resolve_name_exact b s aliases valid targets capacity
  obtain ⟨address,target,targetLaw,addressReal⟩ := target_address_exact b named.address real.1
  obtain ⟨hidden,turn,hiddenLaw,hiddenReal⟩ := absent_target_exact b address real.2
  have pclone : descriptor.Permission.Insts.CoreCloneClone.clone p = .ok p := by
    cases p with
    | mk key ty operation access grantOnly => cases access <;> rfl
  have tclone : descriptor.Target.Insts.CoreCloneClone.clone b.target = .ok b.target := by
    cases b.target <;> rfl
  exact ⟨⟨p,b.target,p.key,s,named.indirect,named.missing,address,hidden⟩,by
      simp only [request.bind_one,resolve,target,bind_ok]
      cases h : named.hidden with
      | none =>
        rw [h] at turn
        cases turn
        simp [pclone,tclone,alloc.string.String.clone]
      | some absent =>
        obtain ⟨a,run,_⟩ := target_address_exact b absent (real.2 absent h)
        rw [h] at turn
        simp only [run,bind_ok,withheld_address] at turn ⊢
        cases turn
        simp [pclone,tclone,alloc.string.String.clone],
    ⟨rfl,rfl,rfl,rfl,named,nameLaw,rfl,rfl,targetLaw,hiddenLaw⟩,addressReal,hiddenReal⟩

theorem AbsentTarget.unique {b f h x y} (hx : AbsentTarget b f h x) (hy : AbsentTarget b f h y) : x = y := by
  cases h with
  | none => exact hx.trans hy.symm
  | some a =>
    obtain ⟨_,p,rfl⟩ := hx
    obtain ⟨_,q,rfl⟩ := hy
    rw [p.unique q]

theorem Made.unique {b perm spelling aliases x y}
    (hx : Made b perm spelling aliases x) (hy : Made b perm spelling aliases y) : x = y := by
  obtain ⟨permX,targetX,keyX,bytesX,nx,nameX,flagX,missX,addressX,hiddenX⟩ := hx
  obtain ⟨permY,targetY,keyY,bytesY,ny,nameY,flagY,missY,addressY,hiddenY⟩ := hy
  obtain rfl := nameX.unique nameY
  have supplied : x.supplied = y.supplied := NameParse.str_ext (bytesX.trans bytesY.symm)
  have addr := addressX.unique addressY
  rw [addr] at hiddenX
  have hidden := hiddenX.unique hiddenY
  have permEq := permX.trans permY.symm
  have targetEq := targetX.trans targetY.symm
  have keyEq := keyX.trans keyY.symm
  have flagEq := flagX.trans flagY.symm
  have missEq := missX.trans missY.symm
  cases x; cases y; cases permEq; cases targetEq; cases keyEq; cases supplied; cases addr; cases hidden; cases flagEq; cases missEq; rfl

theorem bind_one_iff (m : request.Message) (b : descriptor.Binding) (p : descriptor.Permission)
    (s : Str) (aliases : alias.Aliases) (valid : Utf8Valid s.bytes.val) (targets : Targets aliases)
    (capacity : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) (check : request.Check) :
    request.bind_one m b p s aliases = .ok check ↔ Made b p s.bytes.val aliases check := by
  obtain ⟨out,run,law,_⟩ := bind_one_exact m b p s aliases valid targets capacity
  rw [run,Result.ok.injEq]
  exact ⟨fun eq => eq ▸ law,law.unique⟩

#print axioms resolve_name_exact
#print axioms resolve_name_iff
#print axioms bind_one_iff

section Closed

private def collection : Str := Str.ofBytes [97]
private def childCollection : Str := Str.ofBytes [98]
private def firstId : Str := Str.ofBytes [120]
private def secondId : Str := Str.ofBytes [121]
private def pathField : Str := Str.ofBytes [110,97,109,101]

private def suppliedParent : name.Name :=
  ⟨Str.ofBytes [97,47,120],⟨[collection,firstId],by decide⟩⟩

private def suppliedChild : name.Name :=
  ⟨Str.ofBytes [97,47,120,47,98,47,121],
    ⟨[collection,firstId,childCollection,secondId],by decide⟩⟩

private def childPattern : domain.Pattern :=
  ⟨⟨[.Literal collection,.Id firstId,.Literal childCollection,.Id secondId],by decide⟩⟩

private def binding : descriptor.Binding :=
  ⟨.Resource pathField,⟨[childPattern],by decide⟩,false,Vec.new _⟩

private def advice : alias.Aliases :=
  .Advisory ⟨[.InPlace suppliedParent,.InPlace suppliedChild],by decide⟩

private def verified : alias.Aliases :=
  .Verified ⟨[.Missing suppliedParent,.Missing suppliedChild],by decide⟩

private def oneOpenId : domain.Pattern :=
  ⟨⟨[.Literal collection,.Id firstId,.Literal childCollection,.Literal secondId],by decide⟩⟩

private def knownParent : domain.Pattern :=
  ⟨⟨[.Literal collection,.Literal firstId,.Literal childCollection,.Id secondId],by decide⟩⟩

private theorem two_advisory_gaps :
    request.resolve_name binding suppliedChild.path advice =
      .ok ⟨.Missing binding.patterns,none,true,true⟩ := rfl

-- Each miss leaves its own ID open, so the second one is not taken as known.
private theorem verified_misses_stay_open :
    request.resolve_name binding suppliedChild.path verified =
      .ok ⟨.Missing binding.patterns,none,true,true⟩ := rfl

-- An ID that no lookup was made for stays as written.
private theorem verified_miss_keeps_the_rest :
    request.resolve_name binding suppliedChild.path (.Verified ⟨[.Missing suppliedParent],by decide⟩) =
      .ok ⟨.Missing ⟨[oneOpenId],by decide⟩,none,true,true⟩ := rfl

-- A target that the caller may not see is kept beside the range the name could stand for.
private theorem hidden_target_keeps_both :
    request.resolve_name binding suppliedChild.path (.Verified ⟨[.Resolved suppliedChild suppliedChild .Hidden],by decide⟩) =
      .ok ⟨.Concrete suppliedChild,some (.Missing ⟨[knownParent],by decide⟩),true,false⟩ := rfl

private theorem advisory_preserves_declared_wildcard :
    request.resolve_name { binding with wildcard_variables := ⟨[secondId],by decide⟩ }
      (Str.ofBytes [97,47,120,47,98,47,45]) advice =
      .ok ⟨.Missing binding.patterns,none,true,true⟩ := rfl

private theorem malformed_address :
    request.resolve_name binding (Str.ofBytes [97,47,37,47,98,47,121]) advice =
      .ok ⟨.Unbound,none,false,false⟩ := rfl

private def misplaced : name.Name :=
  ⟨Str.ofBytes [98,47,120],⟨[childCollection,firstId],by decide⟩⟩

private theorem verified_fallback :
    request.resolve_name binding misplaced.path (.Verified ⟨[.Missing misplaced],by decide⟩) =
      .ok ⟨.Missing binding.patterns,none,true,true⟩ := rfl

private theorem advisory_outside_binding :
    request.resolve_name binding misplaced.path (.Advisory ⟨[.InPlace misplaced],by decide⟩) =
      .ok ⟨.Unknown,none,true,true⟩ := rfl

private theorem concrete_parent_projection :
    request.target_address { binding with target := .ParentOf pathField } (.Concrete suppliedChild) =
      .ok (.Concrete suppliedParent) := rfl

private def rootParent : descriptor.Binding :=
  ⟨.Parent pathField,⟨[⟨Vec.new _⟩],by decide⟩,false,Vec.new _⟩

private def oneComponent : name.Name := ⟨firstId,⟨[firstId],by decide⟩⟩

private theorem advisory_rewrite_input :
    name.Name.parse firstId = .ok (.Ok oneComponent) := rfl

private theorem advisory_root_rewrite :
    request.resolve_name rootParent firstId (.Advisory ⟨[.Resolved oneComponent RootName],by decide⟩) =
      .ok ⟨.Concrete RootName,none,true,false⟩ := rfl

private theorem root_binding_without_rewrite :
    request.resolve_name rootParent firstId (.Advisory ⟨[],by decide⟩) =
      .ok ⟨.Unbound,none,false,false⟩ := rfl

#reduce request.resolve_name binding misplaced.path (.Advisory ⟨[.InPlace misplaced],by decide⟩)

end Closed

end AuthzProof.RequestAddress
