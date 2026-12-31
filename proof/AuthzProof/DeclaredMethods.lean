module
public import AuthzProof.CatalogCapacity
public import AuthzProof.ExplicitMethods

/-! §4.2. A method has the name of the RPC that it was read from, and one that
    declares its permissions declares at least one. Every reader of an RPC,
    local or imported, standard or explicit, keeps this. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

/-- A method served by its requirements has some. -/
def Stated (m : descriptor.Method) : Prop := m.disposition = .Requirements → m.requirements.val ≠ []

theorem requirements_some {rule} {records : Slice Record} {rs} (some_ : records.val ≠ []) (h : Requirements rule records (.Ok rs)) : rs.val ≠ [] := by
  unfold Requirements at h
  have grew {v r w} (step : AddRequirement rule v r (.Ok w)) : w.val ≠ [] := by
    obtain ⟨_,_,_,eq,same⟩ := Then.ok step
    cases same; rw [eq]; simp
  cases xs : records.val with
  | nil => exact (some_ xs).elim
  | cons x xs' =>
    rw [xs] at h
    cases h with
    | on step rest =>
      obtain ⟨_,good,same⟩ := Goes.through rest (fun v => v.val ≠ []) (grew step) fun _ _ _ _ _ step => grew step
      cases same; exact good

private theorem attached_stated {s svc rpc rs input output base m} (some_ : base.requirements.val ≠ [])
    (read : Attach s svc rpc rs input output base (.Ok m)) : m.rpc = base.rpc ∧ m.requirements.val ≠ [] := by
  rcases read.ok with rfl | ⟨_,_,_,_,_,_,_,_,_,rfl⟩ <;> exact ⟨rfl,some_⟩

private theorem after_attach_stated {s available api svc rpc own input output opts free base m} (some_ : base.requirements.val ≠ [])
    (read : AttachDeclared (Explicit s available api svc rpc own) input output opts free base (.Ok m)) : m.rpc = base.rpc ∧ Stated m := by
  obtain ⟨_,attached,_,_,read⟩ := Then.ok read
  have kept := attached_stated some_ attached
  have done {m' : descriptor.Method} {batch} (kept : m'.rpc = base.rpc ∧ m'.requirements.val ≠ []) (h : EndDeclared (Explicit s available api svc rpc own) free m' batch (.Ok m)) : m.rpc = base.rpc ∧ Stated m := by
    obtain ⟨_,_,eq⟩ := h
    cases eq; exact ⟨kept.1,fun _ => kept.2⟩
  obtain ⟨_,_,⟨_,_,_,⟨_,bad⟩ | ⟨_,h⟩⟩ | ⟨_,h⟩⟩ := Then.ok read
  · cases bad
  · exact done kept h
  · exact done kept h

theorem explicit_stated {s available api svc rpc own path opts free m}
    (read : DeclaredMethod (Explicit s available api svc rpc own) s rpc path opts free (.Ok m)) : m.rpc = path ∧ Stated m := by
  obtain ⟨_ | input,_,read⟩ := read
  · cases read
  obtain ⟨_ | output,_,read⟩ := read
  · cases read
  obtain ⟨records,kids,⟨_,bad⟩ | ⟨some_,read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨rs,reqs,⟨_,bad⟩ | ⟨_,read⟩⟩ := Then.ok read
  · cases bad
  have own := requirements_some some_ reqs
  obtain ⟨_,_,⟨_,read⟩ | ⟨_,⟨_,bad⟩ | ⟨_,_,_,read⟩⟩⟩ := Then.ok read
  · exact after_attach_stated own read
  · cases bad
  obtain ⟨_,_,read⟩ := Then.ok read
  exact after_attach_stated own read

theorem standard_stated {layout s rpc path pkg opts rs m} (read : StandardMethod layout s rpc path pkg opts rs (.Ok m)) : m.rpc = path ∧ Stated m := by
  rcases read with ⟨_,read⟩ | ⟨_,bad⟩
  case inr => cases bad
  obtain ⟨_ | input,_,read⟩ := read
  · cases read
  obtain ⟨_ | output,_,read⟩ := read
  · cases read
  obtain ⟨_,_,read⟩ := Then.ok read
  obtain ⟨⟨_,_⟩,_,⟨_,bad⟩ | ⟨_,r,here,read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨vars,_,⟨_,read⟩ | ⟨_,bad⟩⟩ := Then.ok read
  case inr => cases bad
  have done {input output r op a vars} (read : StandardRequirements layout s rpc path input output r op a vars (.Ok m)) : m.rpc = path ∧ Stated m := by
    obtain ⟨key,_,read⟩ := read
    obtain ⟨extra,up,reqs,eq,read⟩ := Then.ok read
    obtain ⟨writer,hw,read⟩ := Then.ok read
    obtain ⟨_,_,same⟩ := Then.ok read
    cases same
    refine ⟨rfl,fun _ => ?_⟩
    change reqs.val ≠ []
    rw [eq]; cases extra <;> simp [RequirementsOf]
  obtain ⟨_,_,⟨_,check⟩ | ⟨_,h⟩⟩ := Then.ok read
  · obtain ⟨_,_,h⟩ := Then.ok check
    exact done h
  exact done h

theorem local_method_stated {s available api svc required own rpc m}
    (read : RpcMeaning s (MethodReaders s available api) svc required own rpc (.Ok m)) : RpcPath svc.name rpc.name m.rpc ∧ Stated m := by
  obtain ⟨_,_,path,word,_,_,read⟩ := read
  suffices m.rpc = path ∧ Stated m from ⟨this.1.symm ▸ word,this.2⟩
  have residual {d e} (h : Residual path rpc d e (.Ok m)) (ne : d ≠ .Requirements) : m.rpc = path ∧ Stated m := by
    cases h; exact ⟨rfl,fun h => (ne h).elim⟩
  obtain ⟨opt,ann,read⟩ := Then.ok read
  cases opt with
  | none =>
    rcases read with ⟨_,bad⟩ | ⟨_,done⟩
    · cases bad
    exact residual (after_check done) nofun
  | some opts =>
    obtain ⟨_,_,read⟩ := Then.ok read
    obtain ⟨_,_,read⟩ := Then.ok read
    obtain ⟨_,_,read⟩ := Then.ok read
    rcases read with ⟨_,⟨_,bad⟩ | ⟨_,read⟩⟩ | ⟨_,read⟩
    · cases bad
    · obtain ⟨_,_,read⟩ := Then.ok read
      obtain ⟨_,_,_,_,standard⟩ := Then.ok read
      exact standard_stated standard
    rcases read with ⟨_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,⟨_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,bad⟩⟩
    · cases bad
    · exact residual (after_check done) nofun
    · cases bad
    · exact explicit_stated done
    · cases bad

theorem unknown_stated {s : Schema} {svc} (hs : svc ∈ s.services.val) {rpc} (hr : rpc ∈ svc.methods.val) {path}
    (word : RpcPath svc.name rpc.name path) : Spelled s (UnknownMethod rpc path) ∧ Stated (UnknownMethod rpc path) :=
  ⟨⟨svc,hs,rpc,hr,word⟩,nofun⟩

theorem imported_method_stated {p own available advisory e m}
    (read : ImportedMethod p.schema (ReadImportsWith MethodReaders p own available) advisory e (.Ok m)) : Spelled p.schema m ∧ Stated m := by
  obtain ⟨⟨_,_⟩,split,_ | svc,atService,read⟩ := Then.ok read
  · cases read
  obtain ⟨_ | rpc,atRpc,read⟩ := read
  · cases read
  rw [Scan.Lookup] at atService atRpc
  have hs := atService.mem
  have hr := atRpc.mem
  have word : RpcPath svc.name rpc.name e.method := by
    rw [atService.1,atRpc.1]; exact split.1
  suffices m.rpc = e.method ∧ Stated m from ⟨⟨svc,hs,rpc,hr,this.1.symm ▸ word⟩,this.2⟩
  rcases read with ⟨_,done⟩ | ⟨_,read⟩
  · cases done; exact ⟨rfl,nofun⟩
  obtain ⟨out,read,eq⟩ := read
  cases out
  case Err =>
    cases advisory <;> cases eq
    exact ⟨rfl,nofun⟩
  cases eq
  unfold ImportedDeclaration at read
  cases authz : e.authz <;> rw [authz] at read
  · cases read
  obtain ⟨_,_,⟨_,bad⟩ | ⟨_,read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨_,_,read⟩ := Then.ok read
  obtain ⟨_,_,read⟩ := Then.ok read
  rcases read with ⟨_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,⟨_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,bad⟩⟩
  · cases bad
  · cases after_check done; exact ⟨rfl,nofun⟩
  · cases bad
  · obtain ⟨_,_,done⟩ := done
    obtain ⟨_,_,done⟩ := Then.ok done
    exact explicit_stated done
  · cases bad

/-- Every method of the roster is an RPC of the schema and declares what it is served by. -/
theorem roster_stated {p ms own available advisory b locals entries methods}
    (localRead : MethodsOf p.schema ms advisory (MethodReaders p.schema available p.logical) (.Ok (b,locals,entries)))
    (resolved : Resolve p.schema (ReadImportsWith MethodReaders p own available) advisory locals entries (.Ok methods)) :
    ∀ m ∈ methods.val, Spelled p.schema m ∧ Stated m :=
  all_methods (fun _ _ hs _ hr _ word => unknown_stated hs hr word) localRead resolved
    (fun svc hs _ _ _ _ _ rpc hr _ read => have ⟨word,stated⟩ := local_method_stated read; ⟨⟨svc,hs,rpc,hr,word⟩,stated⟩)
    (fun _ _ _ => imported_method_stated)

#print axioms local_method_stated
#print axioms imported_method_stated
#print axioms roster_stated
end AuthzProof.SchemaRules
