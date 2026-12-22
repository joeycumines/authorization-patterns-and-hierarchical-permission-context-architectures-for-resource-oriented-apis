module
public import AuthzProof.AddressBindingRanges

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
def ResolvedName (b : descriptor.Binding) (supplied : List Std.U8) (aliases : alias.Aliases)
    (out : request.Located) : Prop :=
  if EmptyAliases aliases ∨ 65536 < supplied.length then
    out.indirect = false ∧ Located b supplied out.address
  else ∃ parts : List Str, parts.map NameFields.octets = supplied.splitOn Slash ∧
    if 256 < parts.length then out.indirect = false ∧ out.address = .Unbound
    else ∃ resolution, Resolved aliases parts resolution ∧
      out.indirect = resolution.indirect ∧ Routed b aliases resolution out.address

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

theorem resolve_name_exact (b : descriptor.Binding) (s : Str) (aliases : alias.Aliases)
    (valid : Utf8Valid s.bytes.val) (targets : Targets aliases)
    (capacity : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    ∃ out, request.resolve_name b s aliases = .ok out ∧
      ResolvedName b s.bytes.val aliases out ∧ Real out.address := by
  classical
  obtain ⟨empty,check,emptyIff⟩ := empty_aliases aliases
  have direct (why : EmptyAliases aliases ∨ 65536 < s.bytes.val.length) :
      ∃ a, request.locate b s = .ok a ∧
        ResolvedName b s.bytes.val aliases ⟨a,false⟩ ∧ Real a := by
    obtain ⟨a,call,law⟩ := locate_exact b s valid
    exact ⟨a,call,by simp [ResolvedName,why,law],PlanAddress.Located.real law⟩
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
      exact ⟨⟨a,false⟩,by simp [long.mpr large,call],law,real⟩
    have fits : ¬ s.bytes.len > (⟨65536,by decide⟩ : Std.Usize) := mt long.mp large
    obtain ⟨parts,split,bytes,weightEq,allValid⟩ := parts_exact s valid (Nat.le_of_not_gt large)
    simp only [ite_eq_right fits,alloc.string.String.deref,alloc.string.String.as_str,bind_ok,split]
    have deep : parts.len > (⟨256,by decide⟩ : Std.Usize) ↔ 256 < parts.val.length := by
      change 256 < parts.len.val ↔ _
      rw [Vec.len_val]
    have indirectCase : ¬ (EmptyAliases aliases ∨ 65536 < s.bytes.val.length) :=
      fun h => h.elim nonempty large
    by_cases many : 256 < parts.val.length
    · exact ⟨⟨.Unbound,false⟩,by simp [deep.mpr many],
        by simp only [ResolvedName,ite_eq_right indirectCase]; exact ⟨parts.val,bytes,by simp [many]⟩,
        trivial⟩
    have short : ¬ parts.len > (⟨256,by decide⟩ : Std.Usize) := mt deep.mp many
    have weightBound : weight parts.val ≤ 65537 := by omega
    obtain ⟨r,call,trace,bounds⟩ := resolve_exact aliases targets parts weightBound (Nat.le_of_not_gt many) allValid
    simp only [ite_eq_right short,Vec.deref_eq,call,bind_ok]
    have publish (a : request.Address) (routed : Routed b aliases r a) :
        ResolvedName b s.bytes.val aliases ⟨a,r.indirect⟩ := by
      simp only [ResolvedName,ite_eq_right indirectCase]
      exact ⟨parts.val,bytes,by rw [ite_eq_right many]; exact ⟨r,trace,rfl,routed⟩⟩
    have space : weight r.segments.val < UScalarTy.Usize.size := by
      have enough : 131074 < UScalarTy.Usize.size := by decide
      have := bounds.weight_le
      omega
    by_cases unknown : r.unknown = true
    · exact ⟨⟨.Unknown,r.indirect⟩,by simp [unknown],publish _ (by simp [Routed,unknown]),trivial⟩
    by_cases gaps : r.missing.val = []
    · obtain ⟨joined,join,spelled,utf8⟩ := join_exact r.segments space bounds.utf8
      obtain ⟨a,loc,law⟩ := locate_exact b joined utf8
      exact ⟨⟨a,r.indirect⟩,by simp [unknown,Vec.is_empty,gaps,join,loc],
        publish _ (by simpa [Routed,unknown,gaps,← spelled] using law),PlanAddress.Located.real law⟩
    · have inside : ∀ i ∈ r.missing.val, i.val < r.segments.val.length := fun i hi =>
        bounds.gaps.2 i.val (List.mem_map.mpr ⟨i,hi,rfl⟩)
      have room : b.wildcard_variables.val.length + r.missing.val.length < UScalarTy.Usize.size := by
        have := bounds.gaps_le
        omega
      obtain ⟨a,candidate,spec⟩ :=
        candidates_exact b r.segments r.missing (IsAdvisory aliases) inside bounds.gaps.1 bounds.utf8 space room
      refine ⟨⟨a,r.indirect⟩,?_,publish _ (by simpa [Routed,unknown,gaps] using spec),Candidate.real spec⟩
      cases aliases <;> simp [unknown,Vec.is_empty,gaps,IsAdvisory] at candidate ⊢ <;> simp [candidate]
  · obtain ⟨a,call,law,real⟩ := direct (.inl (emptyIff.mp rfl))
    exact ⟨⟨a,false⟩,by simp [call],law,real⟩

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
    (a : x.address = y.address) (i : x.indirect = y.indirect) : x = y := by
  cases x; cases y; cases a; cases i; rfl

theorem ResolvedName.unique {b bytes aliases x y}
    (hx : ResolvedName b bytes aliases x) (hy : ResolvedName b bytes aliases y) : x = y := by
  unfold ResolvedName at hx hy
  by_cases direct : EmptyAliases aliases ∨ 65536 < bytes.length
  · simp only [ite_eq_left direct] at hx hy
    exact located_ext (hx.2.unique hy.2) (hx.1.trans hy.1.symm)
  simp only [ite_eq_right direct] at hx hy
  obtain ⟨parts,split,xLaw⟩ := hx
  obtain ⟨parts',split',yLaw⟩ := hy
  have eq := (List.map_inj_right (fun _ _ => NameParse.str_ext)).mp (split.trans split'.symm)
  subst parts'
  by_cases deep : 256 < parts.length
  · simp only [ite_eq_left deep] at xLaw yLaw
    exact located_ext (xLaw.2.trans yLaw.2.symm) (xLaw.1.trans yLaw.1.symm)
  simp only [ite_eq_right deep] at xLaw yLaw
  obtain ⟨r,trace,xFlag,xAddr⟩ := xLaw
  obtain ⟨r',trace',yFlag,yAddr⟩ := yLaw
  obtain rfl := trace.unique trace'
  exact located_ext (xAddr.unique yAddr) (xFlag.trans yFlag.symm)

theorem resolve_name_iff (b : descriptor.Binding) (s : Str) (aliases : alias.Aliases)
    (valid : Utf8Valid s.bytes.val) (targets : Targets aliases)
    (capacity : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) (out : request.Located) :
    request.resolve_name b s aliases = .ok out ↔ ResolvedName b s.bytes.val aliases out := by
  obtain ⟨result,call,law,_⟩ := resolve_name_exact b s aliases valid targets capacity
  rw [call,Result.ok.injEq]
  exact ⟨fun eq => eq ▸ law,law.unique⟩

def Made (b : descriptor.Binding) (p : descriptor.Permission) (spelling : List Std.U8)
    (aliases : alias.Aliases) (check : request.Check) : Prop :=
  check.permission = p ∧ check.target = b.target ∧ check.reported = p.key ∧
  check.supplied.bytes.val = spelling ∧
  ∃ named, ResolvedName b spelling aliases named ∧
    check.indirect = named.indirect ∧ Targeted b named.address check.address

theorem bind_one_exact (m : request.Message) (b : descriptor.Binding) (p : descriptor.Permission)
    (s : Str) (aliases : alias.Aliases) (valid : Utf8Valid s.bytes.val) (targets : Targets aliases)
    (capacity : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    ∃ check, request.bind_one m b p s aliases = .ok check ∧
      Made b p s.bytes.val aliases check ∧ Real check.address := by
  obtain ⟨named,resolve,nameLaw,real⟩ := resolve_name_exact b s aliases valid targets capacity
  obtain ⟨address,target,targetLaw,addressReal⟩ := target_address_exact b named.address real
  have pclone : descriptor.Permission.Insts.CoreCloneClone.clone p = .ok p := by
    cases p with
    | mk key ty operation access grantOnly => cases access <;> rfl
  have tclone : descriptor.Target.Insts.CoreCloneClone.clone b.target = .ok b.target := by
    cases b.target <;> rfl
  exact ⟨⟨p,b.target,p.key,s,named.indirect,address⟩,
    by simp [request.bind_one,resolve,target,pclone,tclone,alloc.string.String.clone],
    ⟨rfl,rfl,rfl,rfl,named,nameLaw,rfl,targetLaw⟩,addressReal⟩

theorem Made.unique {b perm spelling aliases x y}
    (hx : Made b perm spelling aliases x) (hy : Made b perm spelling aliases y) : x = y := by
  obtain ⟨permX,targetX,keyX,bytesX,nx,nameX,flagX,addressX⟩ := hx
  obtain ⟨permY,targetY,keyY,bytesY,ny,nameY,flagY,addressY⟩ := hy
  obtain rfl := nameX.unique nameY
  have supplied : x.supplied = y.supplied := NameParse.str_ext (bytesX.trans bytesY.symm)
  have addr := addressX.unique addressY
  have permEq := permX.trans permY.symm
  have targetEq := targetX.trans targetY.symm
  have keyEq := keyX.trans keyY.symm
  have flagEq := flagX.trans flagY.symm
  cases x; cases y; cases permEq; cases targetEq; cases keyEq; cases supplied; cases addr; cases flagEq; rfl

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

private theorem two_advisory_gaps :
    request.resolve_name binding suppliedChild.path advice =
      .ok ⟨.Missing binding.patterns,true⟩ := rfl

private theorem verified_stops_at_first_miss :
    request.resolve_name binding suppliedChild.path verified =
      .ok ⟨.Missing ⟨[oneOpenId],by decide⟩,true⟩ := rfl

private theorem advisory_preserves_declared_wildcard :
    request.resolve_name { binding with wildcard_variables := ⟨[secondId],by decide⟩ }
      (Str.ofBytes [97,47,120,47,98,47,45]) advice =
      .ok ⟨.Missing binding.patterns,true⟩ := rfl

private theorem malformed_address :
    request.resolve_name binding (Str.ofBytes [97,47,37,47,98,47,121]) advice =
      .ok ⟨.Unbound,false⟩ := rfl

private def misplaced : name.Name :=
  ⟨Str.ofBytes [98,47,120],⟨[childCollection,firstId],by decide⟩⟩

private theorem verified_fallback :
    request.resolve_name binding misplaced.path (.Verified ⟨[.Missing misplaced],by decide⟩) =
      .ok ⟨.Missing binding.patterns,true⟩ := rfl

private theorem advisory_outside_binding :
    request.resolve_name binding misplaced.path (.Advisory ⟨[.InPlace misplaced],by decide⟩) =
      .ok ⟨.Unknown,true⟩ := rfl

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
      .ok ⟨.Concrete RootName,true⟩ := rfl

private theorem root_binding_without_rewrite :
    request.resolve_name rootParent firstId (.Advisory ⟨[],by decide⟩) =
      .ok ⟨.Unbound,false⟩ := rfl

#reduce request.resolve_name binding misplaced.path (.Advisory ⟨[.InPlace misplaced],by decide⟩)

end Closed

end AuthzProof.RequestAddress
