module
public import AuthzProof.StandardReads
public import AuthzProof.RpcReads
public import AuthzProof.ImplementedReads
public import AuthzProof.KeyContributions

/-! §4.2. Method assembly uses each sibling's own package for standard
    shapes, even where two services expose the same logical API. Retain
    the wider set only for explicit references. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

theorem Goes.finish {α σ β : Type} {step : σ → α → Ans σ → Prop} {stop : σ → Ans β → Prop}
    {s xs b} (h : Goes step stop s xs (.Ok b)) : ∃ v, stop v (.Ok b) := by
  induction xs generalizing s with
  | nil => cases h with | nil done => exact ⟨_,done⟩
  | cons x xs ih => cases h with | on _ rest => exact ih rest

/-- At most 64 patterns, each regular. -/
def Few (ps : List Pattern) : Prop := ps.length ≤ 64 ∧ ∀ p ∈ ps, Regular p

theorem Few.brief {ps} (h : Few ps) : ∀ p ∈ ps, p.atoms.val.length ≤ 256 := fun p m => (h.2 p m).short

def SizedResource (r : Resource) : Prop :=
  Short r.resource_type ∧ Short r.noun ∧ Short r.plural ∧ Short r.name_field ∧
    Few r.patterns.val ∧ AuthzProof.Service.Dns r.service

private theorem part_bound {t api noun : Str} (short : Short t)
    (h : [NameFields.octets api, NameFields.octets noun] = t.bytes.val.splitOn Slash) : Short noun := by
  have word : api.bytes.val ++ Slash :: noun.bytes.val = t.bytes.val := by
    have e := congrArg (List.intercalate [Slash]) h
    rw [List.intercalate_splitOn] at e
    simpa [List.intercalate_cons_cons,NameFields.octets] using e
  unfold Short at *
  rw [← word,List.length_append,List.length_cons] at short
  omega

private theorem part_regular {s part w} (h : PatternPart s part (.Ok w)) (small : Regular ⟨s.1⟩) : Regular ⟨w.1⟩ := by
  have grow {a : Atom} {m : Nat} (ne : ¬ s.1.val.length = 256) (turn : if s.1.val.length % 2 = 0 then ∃ w, a = .Literal w else ∃ v, a = .Id v)
      (new : ∀ v, a = .Id v → a ∉ s.1.val)
      (step : Adds s.1 a (fun atoms => Sized m fun n => fun o : PatternAnswer (Vec Atom × Std.Usize) => o = .Ok (atoms,n)) (.Ok w)) : Regular ⟨w.1⟩ := by
    obtain ⟨_,eq,_,_,same⟩ := step
    cases same
    have short := small.short
    have at_ {i : Nat} {b : Atom} (r : (s.1.val ++ [a])[i]? = some b) : s.1.val[i]? = some b ∨ (i = s.1.val.length ∧ b = a) := by
      rcases Nat.lt_trichotomy i s.1.val.length with lt | rfl | gt
      · rw [List.getElem?_append_left lt] at r; exact .inl r
      · simp at r; exact .inr ⟨rfl,r.symm⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at r; cases r
    refine ⟨by dsimp only at *; rw [eq,List.length_append]; simp; omega,fun i b r => ?_,fun i j v x y => ?_⟩
    · dsimp only at r; rw [eq] at r
      rcases at_ r with r | ⟨rfl,rfl⟩
      · exact small.turns i b r
      · exact turn
    · dsimp only at x y; rw [eq] at x y
      rcases at_ x with x | ⟨rfl,ex⟩
      · rcases at_ y with y | ⟨rfl,ey⟩
        · exact small.once i j v x y
        · exact (new v ey.symm (ey ▸ List.mem_of_getElem? x)).elim
      · rcases at_ y with y | ⟨rfl,_⟩
        · exact (new v ex.symm (ex ▸ List.mem_of_getElem? y)).elim
        · rfl
  rcases h with ⟨_,bad⟩ | ⟨ne,⟨even,⟨_,⟨_,bad⟩ | ⟨_,step⟩⟩ | ⟨_,bad⟩⟩ | ⟨odd,step⟩⟩
  · cases bad
  · cases bad
  · exact grow ne (by rw [ite_eq_left even]; exact ⟨_,rfl⟩) (fun _ e => by cases e) step
  · cases bad
  obtain ⟨_,_,⟨_,bad⟩ | ⟨fresh,⟨_,bad⟩ | ⟨_,step⟩⟩⟩ := Then.ok step
  · cases bad
  · cases bad
  · exact grow ne (by rw [ite_eq_right odd]; exact ⟨_,rfl⟩) (fun _ _ => fresh) step

/-- A declared pattern alternates collections and distinct IDs, for at most 256 segments (§4.2). -/
theorem declared_regular {t p} (h : PatternDecl t (.Ok p)) : Regular p := by
  obtain ⟨parts,split,walk⟩ := h
  clear split
  suffices ∀ s : Vec Atom × Std.Usize, Regular ⟨s.1⟩ →
      Goes PatternPart (fun s => (· = .Ok ⟨s.1⟩)) s parts (.Ok p) → Regular p from this _ (Regular.empty rfl) walk
  clear walk
  induction parts with
  | nil => intro s small walk; cases walk with | nil done => cases done; exact small
  | cons x xs ih =>
    intro s small walk
    cases walk with | on step rest => exact ih _ (part_regular step small) rest

private theorem pattern_count {xs : List Str} {step : Vec Pattern → Ans Resource → Prop}
    {init r} (h : Goes PatternNext step init xs (.Ok r)) :
    ∃ ps, step ps (.Ok r) ∧ ps.val.length ≤ init.val.length + xs.length ∧
      ((∀ p ∈ init.val, Regular p) → ∀ p ∈ ps.val, Regular p) := by
  induction xs generalizing init with
  | nil => cases h with | nil done => exact ⟨_,done,by simp,id⟩
  | cons x xs ih =>
    cases h with
    | on entry tail =>
      obtain ⟨ps,done,le,brief⟩ := ih tail
      obtain ⟨_,decl,entry⟩ := Then.ok entry
      obtain ⟨_,_,_,eq,same⟩ := Then.ok entry
      cases same
      refine ⟨ps,done,by rw [eq,List.length_append] at le; simp at le ⊢;omega,fun old => brief fun p m => ?_⟩
      rw [eq] at m
      rcases List.mem_append.mp m with m | m
      · exact old p m
      · cases List.mem_singleton.mp m; exact declared_regular decl

theorem resource_sized {m v required r} (fit : Fit v) (h : ResourceDecl m v required (.Ok r)) :
    SizedResource r := by
  obtain ⟨t,ht,parts,split,h⟩ := Then.ok h
  have short := string_fact (((string_gives _ _).iff _).mpr ht) fit.small
  match parts with
  | [] | [_] | _ :: _ :: _ :: _ => cases h
  | [api,noun] =>
    have bound := part_bound (api := api) (noun := noun) short split
    rcases h with ⟨dns,h⟩ | ⟨_,bad⟩
    · obtain ⟨plural,read,h⟩ := Then.ok h
      have hp := string_fact (((string_gives _ _).iff _).mpr read) fit.small
      rcases h with ⟨_,h⟩ | ⟨_,bad⟩
      · obtain ⟨field,read,h⟩ := Then.ok h
        have hf := string_fact (((string_gives _ _).iff _).mpr read) fit.small
        rcases h with ⟨_,bad⟩ | ⟨_,⟨_,bad⟩ | ⟨few,h⟩⟩
        · cases bad
        · cases bad
        obtain ⟨texts,⟨values,entries,eq⟩,h⟩ := Then.ok h
        obtain ⟨ps,done,size,brief⟩ := pattern_count h
        cases done
        refine ⟨short,bound,hp,?_,?_,dns.1⟩
        · dsimp only; split
          · unfold Short; decide
          · exact hf
        · rw [eq,entries.length_eq] at size
          simp at size
          exact ⟨Nat.le_trans size (Nat.le_of_not_gt few),brief (by simp)⟩
      · cases bad
    · cases bad

theorem local_sizes {s pkg rs} (h : LocalResources s pkg (.Ok rs)) :
    ∀ r ∈ rs.val, SizedResource r := by
  refine Goes.keeps (fun _ v => ∀ r ∈ v.val, SizedResource r)
    (fun m _ v w inv turn => ?_) (by simp) h
  obtain ⟨_,_,turn⟩ := turn
  rcases turn with ⟨_,turn⟩ | ⟨_,eq⟩
  · obtain ⟨a,ann,turn⟩ := Then.ok turn
    cases a with
    | none => cases turn; exact inv
    | some r =>
      rcases turn with ⟨_,bad⟩ | ⟨_,turn⟩
      · cases bad
      obtain ⟨_,decl,turn⟩ := Then.ok turn
      obtain ⟨_,_,turn⟩ := Then.ok turn
      obtain ⟨_,_,_,eq,same⟩ := Then.ok turn
      cases same
      rw [eq]
      intro x mem
      rcases List.mem_append.mp mem with prior | last
      · exact inv x prior
      cases List.mem_singleton.mp last
      exact resource_sized (annotation_fit ann) decl
  · cases eq; exact inv

theorem shape_room {s pkg rs} (h : LocalResources s pkg (.Ok rs)) : ShapeRoom rs := by
  intro r mem
  obtain ⟨_,n,p,_⟩ := local_sizes h r mem
  have room : limit + 11 < UScalarTy.Usize.size := by decide
  exact ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right n 11) room,
    Nat.lt_of_le_of_lt (Nat.add_le_add_right p 11) room⟩

structure Readers where
  standard : Service → Rpc → Vec Resource → StandardLayout
  explicit : Service → Rpc → Vec Resource → DeclaredRules
  unguarded : Service → Rpc → Vec Resource → Ans Unit → Prop

def RpcMeaning (s : Schema) (readers : Readers) : ServiceRule :=
  fun svc required own =>
    RpcDecl s
      (fun svc rpc path option => Within s svc.file fun f =>
        StandardMethod (readers.standard svc rpc own) s rpc path f.package option own)
      (fun svc rpc path option free =>
        DeclaredMethod (readers.explicit svc rpc own) s rpc path option free)
      (fun svc rpc => readers.unguarded svc rpc own)
      svc required

structure MethodLaws (s : Schema) (available : Slice Resource) (logical : Option Str)
    (readers : Readers) : Prop where
  standard : ∀ svc ∈ s.services.val, ∀ f, s.files.val[svc.file.val]? = some f →
    ∀ own, LocalResources s f.package (.Ok own) → ∀ rpc ∈ svc.methods.val,
    ∀ path, RpcPath svc.name rpc.name path → ∀ opt, Fit opt →
    rpc.client_streaming ≠ true → rpc.server_streaming ≠ true →
    LayoutLaws (readers.standard svc rpc own) s svc rpc path opt own
  explicit : ∀ svc ∈ s.services.val, ∀ f, s.files.val[svc.file.val]? = some f →
    ∀ own, LocalResources s f.package (.Ok own) → ∀ rpc ∈ svc.methods.val,
    ∀ path, RpcPath svc.name rpc.name path → ∀ opt, Fit opt → rpc.client_streaming ≠ true →
    ∀ free, DeclaredLaws (readers.explicit svc rpc own) s svc rpc path opt free own available logical
  unguarded : ∀ svc ∈ s.services.val, ∀ f, s.files.val[svc.file.val]? = some f →
    ∀ own, LocalResources s f.package (.Ok own) → ∀ rpc ∈ svc.methods.val,
    Gives Eq (descriptor.register.Schema.check_unguarded s svc rpc own) (readers.unguarded svc rpc own)

def MethodsOf (s : Schema) (ms : Slice Member) (advisory : Bool) (readers : Readers) :=
  LocalMethods s ms (ServiceMethods s advisory (RpcMeaning s readers)) (ServiceImports MergeImport)

theorem methods_of {bytes tags raw} (decl : Declares bytes tags (.Ok raw)) (package : Str) (lite : Bool) (a : descriptor.extensions.Annotators)
    {ms : Slice Member} (available : Slice Resource) (logical : Option Str) (advisory : Bool)
    (linked : Ready {raw with extension_package := package, core_client := lite, annotators := a}) (fits : FitsPackage {raw with extension_package := package, core_client := lite, annotators := a})
    (count : ms.val.length ≤ raw.services.val.length)
    (entries : MemberFacts {raw with extension_package := package, core_client := lite, annotators := a} ms.val)
    {readers} (laws : MethodLaws {raw with extension_package := package, core_client := lite, annotators := a} available logical readers) :
    let s := {raw with extension_package := package, core_client := lite, annotators := a}
    Gives LocalResult (descriptor.register.collect_local_methods s ms available logical
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) advisory) (MethodsOf s ms advisory readers) := by
  let s : Schema := {raw with extension_package := package, core_client := lite, annotators := a}
  obtain ⟨few,sizes⟩ := declared_service_bounds decl
  obtain ⟨names,pkgs⟩ := declared_path_bounds decl
  have paths : ∀ svc ∈ s.services.val, PathRoom svc := by
    intro svc mem rpc hr
    have sn := (names svc mem).1
    have rn := (names svc mem).2 rpc hr
    have big : 67108864 < UScalarTy.Usize.size := by decide
    omega
  refine local_methods_give linked ms available logical advisory (members_valid few count entries)
    (fun svc mem => (sizes svc mem).1) (RpcMeaning s readers) (Good := FitEntry) (merge := MergeImport) (fun m mem e he => ?_) paths ?_
    ⟨fun v e all one room => merge_service_import_gives v e all one room, fun _ _ _ h => merge_import_length h, fun _ _ _ => merge_import_fit⟩
  · obtain ⟨_,svc,_,opts⟩ := entries m mem
    exact (entry_sound opts e he).2.2
  intro svc mem req f here own localDecl rpc atRpc
  unfold RpcMeaning
  refine rpc_gives linked fits svc mem req (paths svc mem) rpc atRpc own available logical _ _ _ ?_ ?_
    (laws.unguarded svc mem f here own localDecl rpc atRpc)
  · intro path word opt fit client stream
    refine within_gives here (standard_gives here ?_ (shape_room localDecl)
      (laws.standard svc mem f here own localDecl rpc atRpc path word opt fit client stream))
    have pk := pkgs _ (List.mem_of_getElem? here)
    have rn := (names svc mem).2 rpc atRpc
    have big : 67108864 < UScalarTy.Usize.size := by decide
    omega
  · intro path word opt fit client free
    exact declared_method_gives fit (laws.explicit svc mem f here own localDecl rpc atRpc path word opt fit client free)

#print axioms resource_sized
#print axioms methods_of
end AuthzProof.SchemaRules
