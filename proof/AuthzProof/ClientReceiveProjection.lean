module
public import AuthzProof.ClientStateScan
public import AuthzProof.ClientLaws
public import AuthzProof.ClientExpand

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
namespace AuthzProof.Client
open Gives Grants ClientExpand

def LocalAnchor (cat : descriptor.Catalog) (n : name.Name) : Prop :=
  n.segments.val = [] ∨ Hierarchy.IsResource cat n

theorem anchor_local (cat : descriptor.Catalog) (n : name.Name) :
    Tests (client.Client.valid_anchor
      (InitialState cat (Str.ofBytes []) .Multi) n) (LocalAnchor cat n) := by
  obtain ⟨b,run,spec⟩ := Hierarchy.catalog_is_resource cat n
  by_cases root : n.segments.val = []
  · exact ⟨true,by simp [client.Client.valid_anchor,nameIsRoot,root],by simp [LocalAnchor,root]⟩
  · exact ⟨b,by simp [client.Client.valid_anchor,nameIsRoot,root,InitialState,run],
      by simp [LocalAnchor,root,spec]⟩

theorem valid_anchor (c : client.Client) (n : name.Name) :
    Tests (client.Client.valid_anchor c n) (LocalAnchor c.catalog n) :=
  anchor_local c.catalog n

def LocalContext (cat : descriptor.Catalog) (context : context.Context) : Prop :=
  LocalAnchor cat context.anchor ∧ ∀ n ∈ context.requested_anchors.val, LocalAnchor cat n

/-- Every anchor and claim holds parsed names, and no claim more holes than a message can carry. -/
def Received (contexts : List context.Context) : Prop := ∀ c ∈ contexts, Canonical c.anchor ∧ ∀ g ∈ c.claims.val, Parsed g

/-- A context whose anchors the client's descriptors do not know is dropped. -/
def ProjectsContext (cat : descriptor.Catalog) (keys : Slice context.KeySet)
    (profile : context.Profile) (raw : context.Context) (out : Option client.Projected) : Prop :=
  Pick (LocalContext cat raw) (Expands cat keys profile raw) (· = none) out

inductive ProjectedInOrder (project : context.Context → Option client.Projected → Prop) :
    List context.Context → List client.Projected → Prop
  | nil : ProjectedInOrder project [] []
  | kept : project raw (some item) → ProjectedInOrder project raws xs →
      ProjectedInOrder project (raw::raws) (item::xs)
  | dropped : project raw none → ProjectedInOrder project raws xs →
      ProjectedInOrder project (raw::raws) xs

theorem ProjectedInOrder.length_le {project raws xs} (h : ProjectedInOrder project raws xs) :
    xs.length ≤ raws.length := by
  induction h <;> simp <;> omega

theorem ProjectedInOrder.unique {project raws xs ys} (a : ProjectedInOrder project raws xs)
    (b : ProjectedInOrder project raws ys)
    (single : ∀ r x y, project r x → project r y → x = y) : xs = ys := by
  induction a generalizing ys with
  | nil => cases b; rfl
  | kept step _ ih =>
    cases b with
    | kept step' more => cases Option.some.inj (single _ _ _ step step'); rw [ih more]
    | dropped step' _ => cases single _ _ _ step step'
  | dropped step _ ih =>
    cases b with
    | kept step' _ => cases single _ _ _ step step'
    | dropped _ more => exact ih more

private theorem local_requested (cat : descriptor.Catalog) (ns : Slice name.Name) :
    Tests (client.valid_context_in_catalog_loop0 cat ns ZeroIndex)
      (∀ n ∈ ns.val, LocalAnchor cat n) := by
  let body := client.valid_context_in_catalog_loop0.body cat ns
  let Invalid (i : Nat) := ∃ n, ns.val[i]? = some n ∧ ¬ LocalAnchor cat n
  have scan (n : Nat) (i : Std.Usize) (left : ns.val.length - i.val = n) :
      ∃ steps b, steps ≤ n+1 ∧ Runs body i steps (.ok b) ∧
        (b = true ↔ ∀ j, i.val ≤ j → j < ns.val.length → ¬ Invalid j) := by
    induction n generalizing i with
    | zero =>
      have stop : ¬ i < Vec.len ns := by change ¬ i.val < (Vec.len ns).val; simp; omega
      exact ⟨1,true,by decide,.done (by simp [body,client.valid_context_in_catalog_loop0.body,stop]),
        ⟨fun _ j first last => by exfalso; omega,fun _ => rfl⟩⟩
    | succ n ih =>
      have lt : i.val < ns.val.length := by omega
      have more : i < Vec.len ns := by change i.val < (Vec.len ns).val; simpa
      have first : Invalid i.val ↔ ¬ LocalAnchor cat ns.val[i.val] := by
        simp [Invalid,List.getElem?_eq_getElem lt]
      obtain ⟨a,call,check⟩ := anchor_local cat ns.val[i.val]
      have test : client.Client.valid_anchor (InitialState cat (Str.ofBytes []) .Multi) ns.val[i.val] = .ok a := call
      cases a with
      | false =>
        have bad : Invalid i.val := first.mpr (by simp [← check])
        have stop : body i = .ok (.done false) := by
          unfold client.Client.valid_anchor at test
          obtain ⟨b,exec,valid⟩ := Hierarchy.catalog_is_resource cat ns.val[i.val]
          simp [body,client.valid_context_in_catalog_loop0.body,more,vec_read ns i lt,nameIsRoot,exec]
          cases b <;> simp_all [InitialState,LocalAnchor]
        exact ⟨1,false,by omega,.done stop,
          ⟨(fun h => by cases h),(fun h => (h i.val (Nat.le_refl _) lt bad).elim)⟩⟩
      | true =>
        let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt ns.bound⟩
        have inc : (i + (⟨1,by decide⟩ : Std.Usize)) = Result.ok j := UScalar.add_of_lt _ _ _
        have go : body i = .ok (.cont j) := by
          unfold client.Client.valid_anchor at test
          obtain ⟨b,exec,valid⟩ := Hierarchy.catalog_is_resource cat ns.val[i.val]
          simp [body,client.valid_context_in_catalog_loop0.body,more,vec_read ns i lt,nameIsRoot,exec,inc]
          cases b <;> simp_all [InitialState,LocalAnchor]
        obtain ⟨steps,b,bound,run,spec⟩ := ih j (by change ns.val.length - (i.val+1) = n; omega)
        refine ⟨steps+1,b,by omega,.cont go run,spec.trans ⟨?_,?_⟩⟩
        · intro tail index ge inside bad
          by_cases here : index = i.val
          · subst index; exact (first.mp bad) (check.mp rfl)
          · exact tail index (show i.val + 1 ≤ index by omega) inside bad
        · intro clean index ge inside
          exact clean index (Nat.le_trans (Nat.le_succ _) ge) inside
  obtain ⟨steps,b,bound,run,spec⟩ := scan ns.val.length ZeroIndex (Nat.sub_zero _)
  refine ⟨b,run.iterate_eq (Nat.le_trans bound ns.bound),spec.trans ⟨?_,?_⟩⟩
  · intro all x mem
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp read
    exact Classical.byContradiction (fun h => all i (Nat.zero_le _) lt ⟨x,read,h⟩)
  · rintro all i _ _ ⟨x,read,no⟩
    exact no (all x (List.mem_of_getElem? read))

theorem valid_context_in_catalog (cat : descriptor.Catalog) (raw : context.Context) :
    Tests (client.valid_context_in_catalog cat raw) (LocalContext cat raw) := by
  obtain ⟨b,run,exactly⟩ := local_requested cat raw.requested_anchors
  have duplicate : client.valid_context_in_catalog_loop1 cat raw.requested_anchors ZeroIndex =
      .ok b := run
  obtain ⟨a,hit,meaning⟩ := Hierarchy.catalog_is_resource cat raw.anchor
  by_cases root : raw.anchor.segments.val = []
  · exact ⟨b,by simp [client.valid_context_in_catalog,nameIsRoot,root,run],
      by simp [LocalContext,LocalAnchor,root,exactly]⟩
  · have eq : ¬ raw.anchor.segments.val = [] := root
    have localAnchor : LocalAnchor cat raw.anchor ↔ a = true := by simp [LocalAnchor,root,← meaning]
    cases a <;>
      simp [Tests,client.valid_context_in_catalog,nameIsRoot,root,hit,duplicate,
        LocalContext,localAnchor,← exactly]

private theorem project_at (cat : descriptor.Catalog) (keys : Slice context.KeySet) (profile : context.Profile)
    (data : Slice context.Context) (parsed : Received data.val) (i : Std.Usize) (lt : i.val < data.val.length) :
    Gives Eq (client.expanded_context_at cat keys profile data i)
      (ProjectsContext cat keys profile data.val[i.val]) := by
  unfold client.expanded_context_at ProjectsContext
  obtain ⟨b,compiled,check⟩ := valid_context_in_catalog cat data.val[i.val]
  exact known (Slice.index_usize_of_lt data i lt)
    (known compiled (pick_iff check (fun _ => Gives.of_total (expand_context cat keys profile _ (parsed _ (List.getElem_mem lt)).2) fun _ _ => Expands.unique) (fun _ => ret rfl)))

theorem expanded_contexts (cat : descriptor.Catalog) (keys : Slice context.KeySet) (profile : context.Profile)
    (data : Slice context.Context) (parsed : Received data.val) :
    Gives Eq (client.expanded_contexts cat keys profile data)
      (fun result => ProjectedInOrder (ProjectsContext cat keys profile) data.val result.val) := by
  let project := ProjectsContext cat keys profile
  let body := fun (x : Vec client.Projected × Std.Usize) =>
    client.expanded_contexts_loop.body cat keys profile data x.1 x.2
  have scan (xs : List context.Context) (i : Std.Usize) (prior : Vec client.Projected)
      (rest : data.val.drop i.val = xs) (len : i.val + xs.length = data.val.length)
      (count : prior.val.length ≤ i.val) :
      ∃ steps result ys, steps ≤ xs.length+1 ∧ Runs body (prior,i) steps (.ok result) ∧
        result.val = prior.val ++ ys ∧ ProjectedInOrder project xs ys := by
    induction xs generalizing i prior with
    | nil =>
      have stop : ¬ i < data.len := by change ¬ i.val < data.len.val; simp at len ⊢; omega
      exact ⟨1,prior,[],by decide,.done (by simp [body,client.expanded_contexts_loop.body,stop]),by simp,.nil⟩
    | cons raw xs ih =>
      simp only [List.length_cons] at len
      have lt : i.val < data.val.length := by omega
      have more : i < data.len := by change i.val < data.len.val; simpa only [Slice.len_val] using lt
      rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at rest
      obtain ⟨o,_,run,rfl,spec⟩ := project_at cat keys profile data parsed i lt
      have chosen : project raw o := rest.1 ▸ (spec _).mpr rfl
      let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt data.bound⟩
      have inc : (i + (⟨1,by decide⟩ : Std.Usize)) = Result.ok j := UScalar.add_of_lt _ _ _
      have remaining : j.val + xs.length = data.val.length := by change i.val+1+_ = _; omega
      cases o with
      | none =>
        obtain ⟨steps,result,ys,bound,exec,eq,projection⟩ := ih j prior rest.2 remaining (Nat.le_succ_of_le count)
        refine ⟨steps+1,result,ys,by simp;omega,.cont ?_ exec,eq,.dropped chosen projection⟩
        simp [body,client.expanded_contexts_loop.body,more,run,inc]
      | some item =>
        let out : Vec client.Projected := ⟨prior.val ++ [item],
          by simp; exact Nat.lt_of_le_of_lt (Nat.succ_le_succ count) (Nat.lt_of_le_of_lt lt data.bound)⟩
        have push : Vec.push prior item = .ok out := Vec.push_eq_ok_iff.mpr rfl
        obtain ⟨steps,result,ys,bound,exec,eq,projection⟩ :=
          ih j out rest.2 remaining (by simp [out,j,count])
        refine ⟨steps+1,result,item::ys,by simp;omega,.cont ?_ exec,by simp [eq,out],.kept chosen projection⟩
        simp [body,client.expanded_contexts_loop.body,more,run,inc,push]
  obtain ⟨steps,out,ys,bound,run,eq,spec⟩ := scan data.val ZeroIndex (Vec.new _) rfl (Nat.zero_add _) (by decide)
  have compile : client.expanded_contexts cat keys profile data = .ok out := run.iterate_eq (Nat.le_trans bound data.bound)
  refine Gives.of_total ⟨out,compile,by simpa only [eq,Vec.new_val,List.nil_append] using spec⟩ (fun a b ha hb => ?_)
  apply Slice.val_inj (ha.unique hb ?_)
  intro raw x y hx hy
  by_cases local' : LocalContext cat raw
  · exact Expands.unique (cat := cat) (sets := keys) (profile := profile) (raw := raw)
      (by simpa [project,ProjectsContext,Pick,local'] using hx)
      (by simpa [project,ProjectsContext,Pick,local'] using hy)
  · have xnil : x = none := by simpa [project,ProjectsContext,Pick,local'] using hx
    have ynil : y = none := by simpa [project,ProjectsContext,Pick,local'] using hy
    exact xnil.trans ynil.symm

#print axioms expanded_contexts
end AuthzProof.Client
