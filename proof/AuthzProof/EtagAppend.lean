module
public import AuthzProof.CatalogExtraLaws

/-! §3.7. Composition rules for the byte encoder. The bound on a complete
    encoding pays for every intermediate buffer. Each element contributes
    at least one byte, so a count also fits the decimal loop's budget. -/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.CatalogExtraLaws server.etag
namespace AuthzProof.Etag

abbrev Buffer := alloc.vec.Vec Std.U8
abbrev Octets := List Std.U8
abbrev Cursor := Buffer × Std.Usize

variable {α β : Type}

def Emits (out : Buffer) (call : Result β) (bytes : Octets) (finish : Buffer → β) :=
  out.val.length + bytes.length + 21 < UScalarTy.Usize.size →
    ∃ w, call = .ok (finish w) ∧ w.val = out.val ++ bytes

abbrev Appends (out : Buffer) (call : Result Buffer) (bytes : Octets) := Emits out call bytes id

theorem more {v x xs ys} {f : Buffer → Result β} {k : Buffer → β} (head : Appends v x xs)
    (rest : ∀ w, Emits w (f w) ys k) : Emits v (x >>= f) (xs ++ ys) k := by
  intro room
  rw [List.length_append] at room
  obtain ⟨w,run,eq⟩ := head (by omega)
  obtain ⟨out,last,code⟩ := rest w (by rw [eq,List.length_append];omega)
  exact ⟨out,by rw [run];exact last,by rw [code,eq,List.append_assoc]⟩

theorem result {v x xs} {f : Buffer → Result β} {k : Buffer → β} (call : Appends v x xs)
    (done : ∀ w, f w = .ok (k w)) : Emits v (x >>= f) xs k := by
  intro room
  obtain ⟨w,run,eq⟩ := call room
  exact ⟨w,by rw [run];exact done w,eq⟩

theorem single (v : Buffer) (b : Std.U8) : Appends v (alloc.vec.Vec.push v b) [b] :=
  fun room => push_exact v b (by rw [List.length_singleton] at room;omega)

theorem string (v : Buffer) (t : Str) :
    Appends v (push_len_prefixed v t.bytes) (lenPrefixed t.bytes.val) :=
  push_len_prefixed_exact v t.bytes

theorem decimal (v : Buffer) (n : Std.Usize) (small : n.val + 21 ≤ UScalarTy.Usize.size) :
    Appends v (push_usize_dec v n) (decBytes n.val) :=
  fun room => push_usize_dec_exact v n small (by omega)

theorem count {v : Buffer} (a : Slice α) {f : Buffer → Result β} {k : Buffer → β} {tail}
    (charge : a.val.length ≤ tail.length)
    (rest : ∀ w, Emits w (f w) tail k) :
    Emits v (push_usize_dec v a.len >>= f) (decBytes a.val.length ++ tail) k := by
  intro room
  have size := room
  rw [List.length_append] at size
  have n : Appends v (push_usize_dec v a.len) (decBytes a.val.length) := by
    have step := decimal v a.len (by rw [Slice.len_val];omega)
    rw [Slice.len_val] at step
    exact step
  exact more n rest room

theorem encodes (xs : Slice α) (step : α → Octets)
    (body : Cursor → Result (ControlFlow Cursor Buffer))
    (stop : ∀ v i, ¬ i < xs.len → body (v,i) = .ok (.done v))
    (turn : ∀ (v : Buffer) (i j : Std.Usize) (x : α), i < xs.len → xs.val[i.val]? = some x →
      i + (⟨1,by decide⟩ : Std.Usize) = Result.ok j →
      Emits v (body (v,i)) (step x) (fun w => .cont (w,j)))
    (v : Buffer) : Appends v (loop body (v,⟨0,by decide⟩)) (xs.val.flatMap step) := by
  refine indexed_loop_exact_loop xs body step (fun v i endAt => ?_) (fun x rest i v lt drop room => ?_) v
  · exact stop v i (by change ¬ i.val < xs.len.val;rw [Slice.len_val,endAt];omega)
  have here : xs.val[i.val]? = some x := by simpa using congrArg List.head? drop
  have more : i < xs.len := by change i.val < xs.len.val;rw [Slice.len_val];exact lt
  let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt xs.bound⟩
  obtain ⟨w,run,code⟩ := turn v i j x more here (UScalar.add_of_lt _ _ j.bound) room
  exact ⟨w,j,rfl,run,code⟩

theorem at_index {v : Slice α} {i : Std.Usize} {x} (h : v.val[i.val]? = some x) :
    Slice.index_usize v i = .ok x := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
  rw [Slice.index_usize_of_lt _ _ lt,eq]

theorem charged {xs : List α} {step : α → Octets} {pre post : Octets}
    (positive : ∀ x, 1 ≤ (step x).length) :
    xs.length ≤ (pre ++ (xs.flatMap step ++ post)).length := by
  have := flatMap_length_ge xs step positive
  rw [List.length_append,List.length_append];omega

theorem atom_list (v : Buffer) (a : Slice domain.Atom) :
    Appends v (push_etag_pattern_loop v a ⟨0,by decide⟩) (a.val.flatMap atomSpec) := by
  refine encodes a atomSpec (fun p => push_etag_pattern_loop.body a p.1 p.2) ?_ ?_ v
  · intro w i stop;simp [push_etag_pattern_loop.body,alloc.vec.Vec.len,stop]
  intro w i j x lt here next
  simp only [push_etag_pattern_loop.body,alloc.vec.Vec.len,lt,ite_true,
    alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,at_index here,bind_ok]
  cases x <;> simp only [alloc.string.String.as_bytes,bind_ok] <;> refine more (single _ _) (fun w => ?_) <;>
    exact result (string w _) (fun out => by rw [next];rfl)

theorem pattern (v : Buffer) (p : domain.Pattern) :
    Appends v (push_etag_pattern v p) (patternSpec p) := by
  simp only [push_etag_pattern,patternSpec,List.append_assoc]
  exact count p.atoms (charged atomSpec_length_pos) fun _ =>
    more (single _ _) fun _ => more (atom_list _ _) fun _ => single _ _

theorem pattern_pos (p : domain.Pattern) : 1 ≤ (patternSpec p).length := by
  simp [patternSpec,tag];omega

theorem pattern_list (v : Buffer) (ps : Slice domain.Pattern) :
    Appends v (push_etag_patterns_loop v ps ⟨0,by decide⟩) (ps.val.flatMap patternSpec) := by
  refine encodes ps patternSpec (fun p => push_etag_patterns_loop.body ps p.1 p.2) ?_ ?_ v
  · intro w i stop;simp [push_etag_patterns_loop.body,stop]
  intro w i j x lt here next
  simp only [push_etag_patterns_loop.body,lt,ite_true,at_index here,bind_ok]
  exact result (pattern w x) (fun out => by rw [next];rfl)

theorem patterns (v : Buffer) (ps : Slice domain.Pattern) :
    Appends v (push_etag_patterns v ps) (patternsSpec ps) := by
  simp only [push_etag_patterns,patternsSpec,List.append_assoc]
  exact count ps (charged pattern_pos) fun _ =>
    more (single _ _) fun _ => more (pattern_list _ _) fun _ => single _ _

theorem cls (v : Buffer) (c : descriptor.AccessClass) :
    Appends v (push_etag_class v c) [classByte c] := by
  cases c <;> exact single _ _

theorem permission (v : Buffer) (p : descriptor.Permission) :
    Appends v (push_etag_permission v p) (permissionSpec p) := by
  simp only [push_etag_permission,permissionSpec,List.append_assoc,alloc.string.String.as_bytes,bind_ok]
  refine more (string _ _) (fun _ => more (string _ _) (fun _ => more (string _ _)
    (fun _ => more (cls _ _) (fun _ => ?_))))
  cases p.explicit_only <;> exact single _ _

#print axioms permission
#print axioms patterns
end AuthzProof.Etag
