module
public import AuthzProof.ImportRoster

/-! §4.2. Resolve both halves of every imported symbol in the original
    descriptor set, even for an unimplemented method. A served import
    can use an explicit or named policy, never `standard`. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

private def locatedRpc (svc : Service) (v : Option Rpc) :=
  (svc.file,svc.name,svc.methods,svc.options,v)

private theorem find_rpc (svc : Service) (name : Str) :
    ∃ v, descriptor.register.Schema.resolve_imported_method_loop name svc ⟨0,by decide⟩ =
      .ok (locatedRpc svc v) ∧ Scan.Lookup (fun rpc => rpc.name = name) svc.methods.val v := by
  let body := descriptor.register.Schema.resolve_imported_method_loop.body name svc
  suffices aux : ∀ (xs : List Rpc) (i : Std.Usize) (n : Nat),
      i.val + xs.length = svc.methods.val.length → svc.methods.val.drop i.val = xs → xs.length < n →
      ∃ v, iterate body n i = .ok (locatedRpc svc v) ∧ Scan.Lookup (fun rpc => rpc.name = name) xs v from
    aux _ ⟨0,by decide⟩ _ (Nat.zero_add _) rfl svc.methods.bound
  intro xs
  induction xs with
  | nil =>
    intro i n len _ budget
    have stop : ¬ i < alloc.vec.Vec.len svc.methods := mt ShapeBound.below.mp (by simp at len; omega)
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨none,?_,by simp [Scan.Lookup]⟩
      rw [iterate]
      simp [body,descriptor.register.Schema.resolve_imported_method_loop.body,stop,locatedRpc]
  | cons x xs ih =>
    intro i n len state budget
    rw [List.length_cons] at len budget
    have lt : i.val < svc.methods.val.length := by omega
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at state
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt svc.methods.bound⟩
    have at_x : svc.methods.val[i.val]? = some x := by rw [List.getElem?_eq_getElem lt,state.1]
    cases n with
    | zero => omega
    | succ n =>
      have more : i < alloc.vec.Vec.len svc.methods := ShapeBound.below.mpr lt
      rw [iterate]
      by_cases same : x.name = name
      · refine ⟨some x,?_,(Scan.First.cons (P := fun r : Rpc => r.name = name) (xs := xs)).mpr (.inl ⟨rfl,same⟩)⟩
        simp [body,descriptor.register.Schema.resolve_imported_method_loop.body,more,index_known at_x,
          Lookup.equal,same,locatedRpc]
      · obtain ⟨v,run,spec⟩ := ih j n (by dsimp [j];omega) state.2 (by omega)
        refine ⟨v,?_,?_⟩
        · have next : body i = .ok (.cont j) := by
            simp [body,descriptor.register.Schema.resolve_imported_method_loop.body,more,index_known at_x,
              Lookup.equal,same,advance_known i j rfl]
          rw [next]; exact run
        cases v <;> simpa [Scan.Lookup,Scan.First.cons,same] using spec

def ReadOnlyImport (rpc : Rpc) (entry : ImportedEntry) : Bool :=
  decide (num rpc.options (tag 34) = 1) || entry.no_side_effects

theorem read_only_import (rpc : Rpc) (entry : ImportedEntry) :
    descriptor.register.imported_method_side_effect_free rpc entry = .ok (ReadOnlyImport rpc entry) := by
  rw [descriptor.register.imported_method_side_effect_free,number_known,bind_ok]
  have eq : SchemaDecodeFieldsExact.numberVal rpc.options (tag 34) = ⟨1,by decide⟩ ↔
      num rpc.options (tag 34) = 1 := ⟨fun h => congrArg UScalar.val h,fun h => UScalar.val_inj h⟩
  by_cases flag : num rpc.options (tag 34) = 1
  · rw [ite_eq_left (eq.mpr flag)];simp [ReadOnlyImport,flag]
  · rw [ite_eq_right (mt eq.mp flag)];simp [ReadOnlyImport,flag]

structure ImportRules where
  explicit : ExplicitRule
  unguarded : ResidualRule

def ImportedOptions (rules : ImportRules) (svc : Service) (rpc : Rpc) (entry : ImportedEntry)
    (opts : Record) : Ans descriptor.Method → Prop :=
  Then (ClosedFields .Method opts) fun _ =>
  Pick (Has opts (tag 1)) (Refuse .InvalidMethodShape) <|
  Then (Record.StringMeaning opts (tag 2)) fun handler =>
  Then (Record.StringMeaning opts (tag 4)) fun filter =>
  let free := ReadOnlyImport rpc entry
  Pick (Has opts (tag 2))
    (Pick (handler.bytes.val = [] ∨ Has opts (tag 3) ∨ filter.bytes.val ≠ [] ∨
       SchemaDecodeFieldsExact.numberVal opts (tag 5) ≠ (⟨0,by decide⟩ : Std.U64))
      (Refuse .AmbiguousDeclaration)
      (Then (rules.unguarded svc rpc) fun _ =>
        Residual entry.method rpc (.HandlerPolicy handler) (if free then .ReadOnly else .Unknown)))
    (Pick (Has opts (tag 3))
      (Pick (rpc.client_streaming = true) (Refuse .AmbiguousDeclaration)
        (rules.explicit svc rpc entry.method opts free)) (Refuse .AmbiguousDeclaration))

def ImportedDeclaration (rules : ImportRules) (svc : Service) (rpc : Rpc)
    (entry : ImportedEntry) : Ans descriptor.Method → Prop :=
  match entry.authz with
  | none => Refuse .AmbiguousDeclaration
  | some opts => ImportedOptions rules svc rpc entry opts

/-- Advisory interpretation can preserve a resolved RPC with unknown
    permissions, but cannot invent the input type of a missing RPC. -/
def ImportedMethod (s : Schema) (rules : ImportRules) (advisory : Bool) (entry : ImportedEntry) :
    Ans descriptor.Method → Prop :=
  Then (CatalogInterpret.SplitMeaning entry.method) fun (name,rpcName) o =>
    ∃ service, Scan.Lookup (fun svc => svc.name = name) s.services.val service ∧
      match service with
      | none => Refuse .InvalidReference o
      | some svc => ∃ found, Scan.Lookup (fun rpc => rpc.name = rpcName) svc.methods.val found ∧
        (match found with
        | none => Refuse .InvalidReference
        | some rpc =>
          Pick (entry.unimplemented = true) (Residual entry.method rpc .Unimplemented .Unknown)
            (fun out : Ans descriptor.Method => ∃ result, ImportedDeclaration rules svc rpc entry result ∧
              match result with
              | .Ok m => out = core.result.Result.Ok m
              | .Err e => if advisory then out = core.result.Result.Ok (UnknownMethod rpc entry.method)
                          else out = core.result.Result.Err e)) o

structure ImportLaw (s : Schema) (own available : Slice Resource) (logical : Option Str)
    (rules : ImportRules) (entry : ImportedEntry) : Prop where
  declared : ∀ svc ∈ s.services.val, ∀ rpc ∈ svc.methods.val, RpcPath svc.name rpc.name entry.method →
    ∀ opts, entry.authz = some opts → Fit opts → rpc.client_streaming ≠ true →
      ∀ free, Gives Eq (do
          let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.schema.File) s.files svc.file
          let r ← descriptor.register.Schema.import_resources s f.package rpc own
          let c ← core.result.Result.Insts.CoreOpsTry.branch r
          match c with
          | .Continue rs => descriptor.register.Schema.read_declared s svc rpc entry.method opts free rs available logical
          | .Break e => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame _) e)
        (rules.explicit svc rpc entry.method opts free)
  unguarded : ∀ svc ∈ s.services.val, ∀ rpc ∈ svc.methods.val,
    Gives Eq (do
        let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.schema.File) s.files svc.file
        let r ← descriptor.register.Schema.import_resources s f.package rpc own
        let c ← core.result.Result.Insts.CoreOpsTry.branch r
        match c with
        | .Continue rs => descriptor.register.Schema.check_unguarded s svc rpc (alloc.vec.Vec.deref rs)
        | .Break e => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame _) e)
      (rules.unguarded svc rpc)

/-- What follows the check runs once it has passed. -/
theorem checked_import {s : Schema} {own : Slice Resource} {svc : Service} {rpc : Rpc} {P}
    {next : Result (Ans descriptor.Method)} {Q}
    (law : Gives Eq (do
        let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.schema.File) s.files svc.file
        let r ← descriptor.register.Schema.import_resources s f.package rpc own
        let c ← core.result.Result.Insts.CoreOpsTry.branch r
        match c with
        | .Continue rs => descriptor.register.Schema.check_unguarded s svc rpc (alloc.vec.Vec.deref rs)
        | .Break e => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame _) e) P)
    (rest : Gives Eq next Q) :
    Gives Eq (do
        let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.schema.File) s.files svc.file
        let r ← descriptor.register.Schema.import_resources s f.package rpc own
        let c ← core.result.Result.Insts.CoreOpsTry.branch r
        match c with
        | .Continue rs => do
          let u ← descriptor.register.Schema.check_unguarded s svc rpc (alloc.vec.Vec.deref rs)
          let c ← core.result.Result.Insts.CoreOpsTry.branch u
          match c with
          | .Continue _ => next
          | .Break e => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame _) e
        | .Break e => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame _) e)
      (Then P fun _ => Q) := by
  refine becomes ?_ (tries law (g := fun
    | .Continue _ => next
    | .Break e => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame _) e)
    (fun _ _ => rest) (by passes))
  simp only [bind_assoc]
  refine congrArg _ (funext fun f => congrArg _ (funext fun r => ?_))
  cases r <;> rfl

/-- The declared path and read-only flag are the entry's own. -/
theorem declared_import {s : Schema} {own available : Slice Resource} {logical : Option Str}
    {svc : Service} {rpc : Rpc} {path : Str} {opts : Record} {entry : ImportedEntry} {Q}
    (law : Gives Eq (do
          let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.schema.File) s.files svc.file
          let r ← descriptor.register.Schema.import_resources s f.package rpc own
          let c ← core.result.Result.Insts.CoreOpsTry.branch r
          match c with
          | .Continue rs => descriptor.register.Schema.read_declared s svc rpc path opts (ReadOnlyImport rpc entry) rs available logical
          | .Break e => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame _) e) Q) :
    Gives Eq (do
          let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.schema.File) s.files svc.file
          let r ← descriptor.register.Schema.import_resources s f.package rpc own
          let c ← core.result.Result.Insts.CoreOpsTry.branch r
          match c with
          | .Continue rs => do
            let p ← alloc.string.String.clone path
            let free ← descriptor.register.imported_method_side_effect_free rpc entry
            descriptor.register.Schema.read_declared s svc rpc p opts free (alloc.vec.Vec.deref rs) available logical
          | .Break e => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame _) e) Q := by
  refine becomes (congrArg _ (funext fun f => congrArg _ (funext fun r => congrArg _ (funext fun c => ?_)))) law
  cases c with
  | Continue rs =>
    change (do
      let p ← alloc.string.String.clone path
      let free ← descriptor.register.imported_method_side_effect_free rpc entry
      descriptor.register.Schema.read_declared s svc rpc p opts free (alloc.vec.Vec.deref rs) available logical) =
      descriptor.register.Schema.read_declared s svc rpc path opts (ReadOnlyImport rpc entry) (alloc.vec.Vec.deref rs)
        available logical
    rw [textClone,bind_ok,read_only_import,bind_ok]
  | Break e => rfl

theorem imported_method_gives (s : Schema) [NameTables.Indexed s] (own available : Slice Resource) (logical : Option Str)
    (rules : ImportRules) (advisory : Bool) (entry : ImportedEntry) (valid : SoundEntry entry)
    (law : ImportLaw s own available logical rules entry) :
    Gives Eq (descriptor.register.Schema.resolve_imported_method s entry own available logical advisory)
      (ImportedMethod s rules advisory entry) := by
  unfold descriptor.register.Schema.resolve_imported_method ImportedMethod
  refine known rfl (tries (CatalogInterpret.split_gives _ valid.1) (fun parts word => ?_) (by passes))
  obtain ⟨name,member⟩ := parts
  obtain ⟨v,run,spec⟩ := Lookup.service s name
  have unique (w) : Scan.Lookup (fun svc => svc.name = name) s.services.val w ↔ w = v :=
    ⟨fun h => h.unique spec,fun h => h.symm ▸ spec⟩
  conv => arg 3; ext; simp only [unique,exists_eq_left]
  refine known rfl (known run ?_)
  cases v with
  | none => exact ret rfl
  | some svc =>
    obtain ⟨rpc,lookup,found⟩ := find_rpc svc member
    have only (w) : Scan.Lookup (fun rpc => rpc.name = member) svc.methods.val w ↔ w = rpc :=
      ⟨fun h => h.unique found,fun h => h.symm ▸ found⟩
    conv => arg 3; ext; simp only [only,exists_eq_left]
    refine known lookup ?_
    cases rpc with
    | none => exact ret rfl
    | some rpc =>
      simp only [Scan.Lookup] at spec found
      have path : RpcPath svc.name rpc.name entry.method := by rw [spec.1,found.1]; exact word.1
      refine pick (fun _ => ret rfl) (fun _ => ?_)
      suffices declaration : Gives Eq
          (descriptor.register.Schema.imported_declaration s svc rpc entry own available logical)
          (ImportedDeclaration rules svc rpc entry) by
        obtain ⟨r,_,run,rfl,only⟩ := declaration
        refine known run ?_
        conv => arg 3; ext; simp only [only,exists_eq_left]
        cases r <;> cases advisory <;> exact ret rfl
      unfold descriptor.register.Schema.imported_declaration ImportedDeclaration
      cases option : entry.authz with
      | none => exact ret rfl
      | some opts =>
        unfold ImportedOptions
        refine tries (fields_give _ _) (fun _ _ => ?_) (by passes)
        refine pick_test (has_known _ _) (fun _ => ret rfl) (fun _ => ?_)
        obtain ⟨_,h2,handler⟩ := has_known opts (tag 2)
        obtain ⟨_,h3,req⟩ := has_known opts (tag 3)
        refine known h2 (tries (string_gives _ _) (fun text _ => ?_) (by passes))
        refine known h3 (tries (string_gives _ _) (fun filter _ => ?_) (by passes))
        have filters : (!decide (filter.bytes.val = [])) = true ↔ filter.bytes.val ≠ [] := by simp
        refine known (textIsEmpty _) (known (number_known _ _) ?_)
        conv => arg 3; simp only [pick_or]
        refine pick_iff handler ?_ ?_
        · intro _
          refine known (textIsEmpty _) (pick_iff decide_eq_true_iff (fun _ => ret rfl) (fun _ => ?_))
          refine pick_iff req (fun _ => ret rfl) (fun _ => ?_)
          refine pick_iff filters (fun _ => ret rfl) (fun _ => ?_)
          refine pick_iff bne_iff_ne (fun _ => ret rfl) (fun _ => ?_)
          refine checked_import (law.unguarded svc spec.mem rpc found.mem) (known (read_only_import _ _) ?_)
          cases ReadOnlyImport rpc entry <;> exact ret rfl
        · intro _
          refine pick_iff req ?_ (fun _ => ret rfl)
          intro _
          refine pick (fun _ => ret rfl) (fun client => ?_)
          exact declared_import (law.declared svc spec.mem rpc found.mem path opts option (valid.2.2 opts option) client _)

def Resolve (s : Schema) (rules : ImportRules) (advisory : Bool) (methods : MethodList) (entries : ImportList) :=
  Goes (fun ms entry => Then (ImportedMethod s rules advisory entry) fun m => Adds ms m Ok) Ok methods entries.val

theorem resolve_gives (s : Schema) [NameTables.Indexed s] (own available : Slice Resource) (logical : Option Str)
    (rules : ImportRules) (advisory : Bool) (methods : MethodList) (entries : ImportList)
    (room : methods.val.length + entries.val.length < UScalarTy.Usize.size)
    (sound : ∀ e ∈ entries.val, SoundEntry e)
    (law : ∀ e ∈ entries.val, ImportLaw s own available logical rules e) :
    Gives Settled (descriptor.register.resolve_imports s entries own available logical methods advisory)
      (Resolve s rules advisory methods entries) := by
  refine indexed (body := fun p : MethodList × Std.Usize =>
      descriptor.register.resolve_imports_loop.body s entries own available logical advisory p.1 p.2)
    (V := Settled) (step := fun ms e => Then (ImportedMethod s rules advisory e) fun m => Adds ms m Ok)
    (stop := Ok) entries Prod.mk (fun xs st => st.val.length + xs.length < UScalarTy.Usize.size)
    (fun i eq st _ => ?_) (fun i j x xs st lt here next small => ⟨?_,?_⟩) methods room
  · have stop : ¬ i < Slice.len entries := mt ShapeBound.below.mp (by omega)
    unfold descriptor.register.resolve_imports_loop.body
    rw [ite_eq_right stop]; exact ret (.done .ok)
  · have get : Slice.index_usize entries i = .ok x := by
      rw [Slice.index_usize_of_lt _ _ lt,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans here)]
    have mem := List.mem_of_getElem? here
    unfold descriptor.register.resolve_imports_loop.body
    rw [ite_eq_left (show i < Slice.len entries from ShapeBound.below.mpr lt)]
    refine known get (tries (imported_method_gives s own available logical rules advisory x (sound x mem) (law x mem))
      (fun _ _ => ?_) (by passes))
    simp only [List.length_cons] at small
    exact push_gives (by dsimp only; omega) fun _ _ => known (advance_known i j next) (ret .on)
  · intro w step
    obtain ⟨_,_,_,eq,same⟩ := Then.ok step
    cases same; simp [eq] at small ⊢; omega

#print axioms resolve_gives
end AuthzProof.SchemaRules
