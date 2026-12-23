module
public import AuthzProof.Status

/-! §4.3. The outer operation can fail without losing any singular errors.
The compacted list keeps the index in the original request, not the index
in the result. No operator-only alert becomes a field of an item. -/
@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
namespace AuthzProof.Handler

inductive Indexed : Nat → List (Option server.Status) → List server.ItemFailure → Prop
  | nil : Indexed i [] []
  | skip : Indexed (i+1) xs ys → Indexed i (none::xs) ys
  | keep {j : Std.Usize} {s : server.Status} : j.val = i → Indexed (i+1) xs ys →
      Indexed i (some s::xs) (⟨j,s.domain,reason s.failure⟩::ys)

theorem Indexed.unique {i xs ys zs} (left : Indexed i xs ys) (right : Indexed i xs zs) : ys = zs := by
  induction left generalizing zs with
  | nil => cases right; rfl
  | skip _ ih => cases right with | skip r => exact ih r
  | keep e _ ih =>
    cases right with
    | keep e' r => rw [UScalar.val_inj (e.trans e'.symm),ih r]

theorem status_reason (s : server.Status) :
    server.Status.refusal s = .ok (reason s.failure) := by
  cases s with | mk f _ _ => cases f <;> rfl

private abbrev collectBody (v : Slice (Option server.Status)) :
    Vec server.ItemFailure × Std.Usize →
      Result (ControlFlow (Vec server.ItemFailure × Std.Usize) (Vec server.ItemFailure)) :=
  fun x => server.Status.all_failed_loop.body v x.1 x.2

private theorem collect_run (v : Slice (Option server.Status)) (xs : List (Option server.Status))
    (i : Std.Usize) (prior : Vec server.ItemFailure) (start : v.val.drop i.val = xs)
    (fit : i.val + xs.length = v.val.length) (small : prior.val.length ≤ i.val) :
    ∃ n out ys, n ≤ xs.length + 1 ∧ Runs (collectBody v) (prior,i) n (.ok out) ∧
      out.val = prior.val ++ ys ∧ Indexed i.val xs ys := by
  induction xs generalizing i prior with
  | nil =>
    have stop : ¬ i < Slice.len v := by change ¬ i.val < v.len.val; simp at fit ⊢; omega
    exact ⟨1,prior,[],by decide,.done (by simp [collectBody,server.Status.all_failed_loop.body,stop]),
      by simp,.nil⟩
  | cons x xs ih =>
    have lt : i.val < v.val.length := by rw [List.length_cons] at fit; omega
    have more : i < Slice.len v := by change i.val < v.len.val; simpa using lt
    have room : i.val+1 < UScalarTy.Usize.size := Nat.lt_of_le_of_lt lt v.bound
    have inc := UScalar.add_of_lt i (⟨1,by decide⟩ : Std.Usize) room
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at start
    have tail := ih (⟨i.val+1,room⟩ : Std.Usize)
    rw [List.length_cons] at fit
    cases x with
    | none =>
      obtain ⟨n,out,ys,b,run,eq,spec⟩ := tail prior start.2 (by change i.val+1+_ = _; omega)
        (Nat.le.step small)
      refine ⟨n+1,out,ys,by simp;omega,.cont ?_ run,eq,.skip spec⟩
      simp [collectBody,server.Status.all_failed_loop.body,more,Slice.index_usize_of_lt v i lt,start.1,inc]
    | some s =>
      let entry : server.ItemFailure := ⟨i,s.domain,reason s.failure⟩
      let next : Vec server.ItemFailure := ⟨prior.val ++ [entry],by simp;omega⟩
      have push : Vec.push prior entry = .ok next := Vec.push_eq_ok_iff.mpr rfl
      obtain ⟨n,out,ys,b,run,eq,spec⟩ := tail next start.2 (by change i.val+1+_ = _; omega)
        (by change next.val.length ≤ i.val+1; simp [next,small])
      refine ⟨n+1,out,entry::ys,by simp;omega,.cont ?_ run,by simp [eq,next],.keep rfl spec⟩
      simp only [collectBody,server.Status.all_failed_loop.body,more,ite_true,
        Slice.index_usize_of_lt v i lt,start.1,bind_ok,textClone,status_reason,refusalClone]
      rw [push,bind_ok,inc,bind_ok]

theorem all_failed (domain message : Str) (v : Slice (Option server.Status)) :
    ∃ entries, server.Status.all_failed domain message v =
      .ok ⟨.AllFailed message entries,domain,Vec.new _⟩ ∧ Indexed 0 v.val entries.val := by
  obtain ⟨_,out,ys,b,run,eq,spec⟩ := collect_run v v.val ⟨0,by decide⟩ (Vec.new _)
    rfl (Nat.zero_add _) (Nat.le_refl _)
  have call : server.Status.all_failed_loop v (Vec.new _) ⟨0,by decide⟩ = .ok out :=
    run.iterate_eq (Nat.le_trans b v.bound)
  refine ⟨out,by rw [server.Status.all_failed,call]; rfl,?_⟩
  rw [eq]; exact spec

def itemStatus (e : server.ItemFailure) : Std.Usize × server.Status :=
  (e.index,⟨.Single e.refusal,e.domain,Vec.new _⟩)

private theorem unpack (xs : List server.ItemFailure) (prior : Vec (Std.Usize × server.Status))
    (fit : prior.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ out, server.Status.failed_requests_loop ⟨xs⟩ prior = .ok out ∧
      out.val = prior.val ++ xs.map itemStatus := by
  induction xs generalizing prior with
  | nil => exact ⟨prior,rfl,by simp⟩
  | cons x xs ih =>
    rw [List.length_cons] at fit
    let next : Vec (Std.Usize × server.Status) := ⟨prior.val ++ [itemStatus x],by simp;omega⟩
    have push : Vec.push prior (itemStatus x) = .ok next := Vec.push_eq_ok_iff.mpr rfl
    obtain ⟨out,run,eq⟩ := ih next (by simp [next];omega)
    refine ⟨out,?_,by simp [eq,next]⟩
    change iterate (fun y => server.Status.failed_requests_loop.body y.1 y.2)
      (xs.length+1+1) (⟨x::xs⟩,prior) = _
    have step : server.Status.failed_requests_loop.body ⟨x::xs⟩ prior =
        .ok (.cont (⟨xs⟩,next)) := by
      simp only [server.Status.failed_requests_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
        alloc.string.String.deref,alloc.string.String.as_str,bind_ok,refusalClone,statusError]
      change (Vec.push prior (itemStatus x) >>= _) = _
      rw [push,bind_ok]
    rw [iterate,step]
    exact run

theorem failed_requests (s : server.Status) :
    ∃ out, server.Status.failed_requests s = .ok out ∧ out.val =
      match s.failure with
      | .Single _ => []
      | .AllFailed _ xs => xs.val.map itemStatus := by
  obtain ⟨f,d,a⟩ := s
  cases f with
  | Single _ => exact ⟨_,rfl,rfl⟩
  | AllFailed _ xs => exact unpack xs.val (Vec.new _) (by simpa using xs.bound)

#print axioms all_failed
#print axioms failed_requests
end AuthzProof.Handler
