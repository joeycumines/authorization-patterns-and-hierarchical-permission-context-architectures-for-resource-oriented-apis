module
public import AuthzProof.ExplicitMethods

/-! §4.2. A method that declares its permissions declares at least one. Every
    reader of an RPC, local or imported, standard or explicit, keeps this. -/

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
    (read : Attach s svc rpc rs input output base (.Ok m)) : m.requirements.val ≠ [] := by
  have same (h : Ok base (.Ok m)) : m.requirements.val ≠ [] := by cases h; exact some_
  obtain ⟨_,_,⟨_,shape,_,read⟩ | ⟨_,eq⟩⟩ := read
  case inr => exact same eq
  rcases shape with ⟨i,op⟩ | e
  case Err => exact same read
  obtain ⟨r,idx,⟨_,result,addr,read⟩ | ⟨_,eq⟩⟩ := read
  case inr => exact same eq
  cases result with
  | Err _ => exact same read.kept
  | Ok a =>
    obtain ⟨vars,_,read⟩ := read
    obtain ⟨writer,hw,eq⟩ := Then.ok read
    cases eq; exact some_

private theorem after_attach_stated {s available api svc rpc own input output opts free base m} (some_ : base.requirements.val ≠ [])
    (read : AttachDeclared (Explicit s available api svc rpc own) input output opts free base (.Ok m)) : Stated m := by
  obtain ⟨_,attached,_,_,read⟩ := Then.ok read
  have kept := attached_stated some_ attached
  have done {m' : descriptor.Method} {batch} (kept : m'.requirements.val ≠ []) (h : EndDeclared (Explicit s available api svc rpc own) free m' batch (.Ok m)) : Stated m := by
    obtain ⟨_,_,eq⟩ := h
    cases eq; exact fun _ => kept
  obtain ⟨_,_,⟨_,_,_,⟨_,bad⟩ | ⟨_,h⟩⟩ | ⟨_,h⟩⟩ := Then.ok read
  · cases bad
  · exact done kept h
  · exact done kept h

theorem explicit_stated {s available api svc rpc own path opts free m}
    (read : DeclaredMethod (Explicit s available api svc rpc own) s rpc path opts free (.Ok m)) : Stated m := by
  obtain ⟨_ | input,_,read⟩ := read
  · cases read
  obtain ⟨_ | output,_,read⟩ := read
  · cases read
  obtain ⟨records,kids,⟨_,bad⟩ | ⟨some_,read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨rs,reqs,⟨_,bad⟩ | ⟨_,read⟩⟩ := Then.ok read
  · cases bad
  have own := requirements_some some_ reqs
  rcases read with ⟨_,shape,_,read⟩ | ⟨_,read⟩
  · cases shape with
    | Ok _ => cases read
    | Err _ =>
      obtain ⟨_,_,read⟩ := read
      obtain ⟨_,_,read⟩ := Then.ok read
      obtain ⟨_,_,read⟩ := Then.ok read
      exact after_attach_stated own read
  exact after_attach_stated own read

theorem standard_stated {layout s rpc path pkg opts rs m} (read : StandardMethod layout s rpc path pkg opts rs (.Ok m)) : Stated m := by
  rcases read with ⟨_,read⟩ | ⟨_,bad⟩
  case inr => cases bad
  obtain ⟨_ | input,_,read⟩ := read
  · cases read
  obtain ⟨_ | output,_,read⟩ := read
  · cases read
  obtain ⟨⟨i,op⟩,_,⟨_,bad⟩ | ⟨_,r,here,read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨vars,_,⟨_,read⟩ | ⟨_,bad⟩⟩ := Then.ok read
  case inr => cases bad
  obtain ⟨a,addr,⟨_,read⟩ | ⟨_,bad⟩⟩ := Then.ok read
  case inr => cases bad
  have done {input output r op a vars} (read : StandardRequirements layout s rpc path input output r op a vars (.Ok m)) : Stated m := by
    obtain ⟨key,_,read⟩ := read
    obtain ⟨extra,up,reqs,eq,read⟩ := Then.ok read
    obtain ⟨writer,hw,read⟩ := Then.ok read
    obtain ⟨_,_,same⟩ := Then.ok read
    cases same
    intro _
    change reqs.val ≠ []
    rw [eq]; cases extra <;> simp [RequirementsOf]
  obtain ⟨_,_,⟨_,check⟩ | ⟨_,h⟩⟩ := Then.ok read
  · obtain ⟨_,_,h⟩ := Then.ok check
    exact done h
  exact done h

theorem local_method_stated {s available api svc required own rpc m}
    (read : RpcMeaning s (MethodReaders s available api) svc required own rpc (.Ok m)) : Stated m := by
  have residual {path d e} (h : Residual path rpc d e (.Ok m)) (ne : d ≠ .Requirements) : Stated m := by
    cases h; exact fun h => (ne h).elim
  obtain ⟨_,_,_,_,_,_,read⟩ := read
  obtain ⟨opt,ann,read⟩ := Then.ok read
  cases opt with
  | none =>
    rcases read with ⟨_,bad⟩ | ⟨_,done⟩
    · cases bad
    exact residual done nofun
  | some opts =>
    obtain ⟨_,_,read⟩ := Then.ok read
    obtain ⟨_,_,read⟩ := Then.ok read
    rcases read with ⟨_,⟨_,bad⟩ | ⟨_,read⟩⟩ | ⟨_,read⟩
    · cases bad
    · obtain ⟨_,_,read⟩ := Then.ok read
      obtain ⟨_,_,_,_,standard⟩ := Then.ok read
      exact standard_stated standard
    rcases read with ⟨_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,⟨_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,bad⟩⟩
    · cases bad
    · exact residual done nofun
    · cases bad
    · exact explicit_stated done
    · cases bad

theorem unknown_stated (rpc path) : Stated (UnknownMethod rpc path) := nofun

theorem imported_method_stated {p own available advisory e m}
    (read : ImportedMethod p.schema (ReadImportsWith MethodReaders p own available) advisory e (.Ok m)) : Stated m := by
  obtain ⟨⟨_,_⟩,_,_ | svc,_,read⟩ := Then.ok read
  · cases read
  obtain ⟨_ | rpc,_,read⟩ := read
  · cases read
  rcases read with ⟨_,done⟩ | ⟨_,read⟩
  · cases done; exact nofun
  obtain ⟨out,read,eq⟩ := read
  cases out
  case Err =>
    cases advisory <;> cases eq
    exact unknown_stated _ _
  cases eq
  unfold ImportedDeclaration at read
  cases authz : e.authz <;> rw [authz] at read
  · cases read
  obtain ⟨_,_,⟨_,bad⟩ | ⟨_,read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨_,_,read⟩ := Then.ok read
  rcases read with ⟨_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,⟨_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,bad⟩⟩
  · cases bad
  · cases done; exact nofun
  · cases bad
  · exact explicit_stated done
  · cases bad

#print axioms local_method_stated
#print axioms imported_method_stated
end AuthzProof.SchemaRules
