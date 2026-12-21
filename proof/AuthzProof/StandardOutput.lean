module
public import AuthzProof.Gives
public import AuthzProof.Policy
public import AuthzProof.Prefix
public import AuthzProof.Text

/-! The response of a standard method (index.html §4.2 rule 3; AIP-131 to AIP-135 and AIP-231 to AIP-235).

`standard_output` accepts an RPC's response only in the shape its AIP gives:
- Get: the resource itself (AIP-131).
- List and BatchGet: `{Rpc}Response` with a repeated field of the resource (AIP-132, AIP-231).
- Create and Update: the resource itself, or a `google.longrunning.Operation` (AIP-133, AIP-134).
- Delete: `google.protobuf.Empty`, the resource itself for a soft delete, or an Operation (AIP-135).
- BatchCreate and BatchUpdate: an Operation, or `{Rpc}Response` with a repeated field of the
  resource (AIP-233, AIP-234).
- BatchDelete: `google.protobuf.Empty`, an Operation, or `{Rpc}Response` with a repeated field of
  the resource (AIP-235).

The contract's reference model (`standardResponseMatches`, index.html, called with the standard
verb of a batch form) admits the same shapes, so the contract, the AIPs and this Rust agree. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.SchemaRules
open Gives

/-- The bytes of an ASCII string literal. -/
def lit (s : String) : List Std.U8 := s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- The name of the response that `rpc` declares in `package`: `{Rpc}Response`, qualified by the
    package when the package is named. -/
def ResponseName (package : name.Text) (rpc : descriptor.schema.Rpc) : List Std.U8 :=
  (if package.val = [] then [] else package.val ++ lit ".") ++ rpc.name.val ++ lit "Response"

/-- Column `c` is a repeated message field of type `t`: the test in `Message::lists`. -/
def RepeatedOf (t : name.Text) (c : descriptor.schema.Column) : Prop :=
  c.repeated = true ∧ c.kind.val = 11 ∧ ∃ n, c.type_name = some n ∧ n.val = t.val

/-- Some field of `m` is a repeated message field of type `t`. -/
def Lists (m : descriptor.schema.Message) (t : name.Text) : Prop :=
  ∃ c ∈ m.fields.val, RepeatedOf t c

/-- The response message is `google.longrunning.Operation`. -/
def IsOperation (m : descriptor.schema.Message) : Prop :=
  m.name.val = lit "google.longrunning.Operation"

/-- The response message is `google.protobuf.Empty`. -/
def IsEmpty (m : descriptor.schema.Message) : Prop :=
  m.name.val = lit "google.protobuf.Empty"

/-- The responses that `op` accepts for the resource named `res` (see the module comment). -/
def StandardOutput (op : descriptor.Standard) (package : name.Text) (rpc : descriptor.schema.Rpc)
    (res : name.Text) (m : descriptor.schema.Message) : Prop :=
  match op with
  | .Get => m.name.val = res.val
  | .List => m.name.val = ResponseName package rpc ∧ Lists m res
  | .Create | .Update => m.name.val = res.val ∨ IsOperation m
  | .Delete => m.name.val = res.val ∨ IsEmpty m ∨ IsOperation m
  | .BatchGet => m.name.val = ResponseName package rpc ∧ Lists m res
  | .BatchCreate | .BatchUpdate =>
      IsOperation m ∨ (m.name.val = ResponseName package rpc ∧ Lists m res)
  | .BatchDelete =>
      IsEmpty m ∨ IsOperation m ∨ (m.name.val = ResponseName package rpc ∧ Lists m res)

/-! ## Laws for the helpers -/

/-- A Boolean result that matches `P` exactly is the `Gives` form that composes with the rest. -/
theorem gives_bool {x : Result Bool} {P : Prop} (h : ∃ b, x = .ok b ∧ (b = true ↔ P)) :
    Gives Eq x (fun b => b = true ↔ P) := by
  obtain ⟨b, eq, iff⟩ := h
  refine ⟨b, b, eq, rfl, fun b' => ?_⟩
  cases b' <;> cases b <;> simp_all

theorem text_ext {a b : name.Text} : a = b ↔ a.val = b.val :=
  ⟨fun h => by rw [h], Slice.val_inj⟩

theorem empty_bytes : (Str.ofBytes []).bytes.val = [] := rfl

theorem eq_text (a b : name.Text) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok (decide (a.val = b.val)) := by
  rw [textEquality a b]
  exact congrArg Result.ok (decide_eq_decide.mpr text_ext)

/-! ## `Message::lists` -/

private theorem hit_body {t : name.Text} {c : descriptor.schema.Column}
    {cs : List descriptor.schema.Column} (hit : RepeatedOf t c) :
    descriptor.register.Message.lists_loop.body t ⟨c :: cs⟩ = .ok (.done true) := by
  obtain ⟨rep, kind, n, tn, same⟩ := hit
  have kd : c.kind = (⟨11, by decide⟩ : Std.U8) := UScalar.val_inj kind
  unfold descriptor.register.Message.lists_loop.body
  simp [IteratorSliceIter.next_cons, rep, kd, tn, eq_text, same]

private theorem miss_body {t : name.Text} {c : descriptor.schema.Column}
    {cs : List descriptor.schema.Column} (miss : ¬ RepeatedOf t c) :
    descriptor.register.Message.lists_loop.body t ⟨c :: cs⟩ = .ok (.cont ⟨cs⟩) := by
  unfold descriptor.register.Message.lists_loop.body
  simp only [IteratorSliceIter.next_cons, bind_ok]
  by_cases rep : c.repeated = true
  · by_cases kd : c.kind.val = 11
    · have kd' : c.kind = (⟨11, by decide⟩ : Std.U8) := UScalar.val_inj kd
      cases tn : c.type_name with
      | none => simp [rep, kd']
      | some n =>
          by_cases same : n.val = t.val
          · exact absurd ⟨rep, kd, n, tn, same⟩ miss
          · simp [rep, kd', eq_text, same]
    · have ne : c.kind ≠ (⟨11, by decide⟩ : Std.U8) := fun h => kd (by rw [h])
      simp [rep, ne]
  · simp [rep]

private theorem lists_run (t : name.Text) : ∀ (xs : List descriptor.schema.Column),
    ∃ n out, n ≤ xs.length + 1 ∧
      Runs (fun it => descriptor.register.Message.lists_loop.body t it) ⟨xs⟩ n (.ok out) ∧
      (out = true ↔ ∃ c ∈ xs, RepeatedOf t c)
  | [] =>
      ⟨1, false, by simp,
        Runs.done (by simp [descriptor.register.Message.lists_loop.body,
          IteratorSliceIter.next_nil]),
        by simp⟩
  | c :: cs => by
      by_cases hit : RepeatedOf t c
      · exact ⟨1, true, by simp, Runs.done (hit_body hit),
          ⟨fun _ => ⟨c, List.mem_cons_self, hit⟩, fun _ => rfl⟩⟩
      · obtain ⟨n, out, bound, run, spec⟩ := lists_run t cs
        refine ⟨n + 1, out, by simpa using Nat.succ_le_succ bound,
          Runs.cont (miss_body hit) run, ?_⟩
        simp only [List.mem_cons, exists_eq_or_imp, hit, false_or]
        exact spec

theorem lists_gives (m : descriptor.schema.Message) (t : name.Text) :
    Gives Eq (descriptor.register.Message.lists m t) (fun b => b = true ↔ Lists m t) := by
  apply gives_bool
  obtain ⟨n, out, bound, run, spec⟩ := lists_run t m.fields.val
  refine ⟨out, ?_, spec⟩
  unfold descriptor.register.Message.lists
  have iter : core.slice.Slice.iter (alloc.vec.Vec.deref m.fields) = .ok ⟨m.fields.val⟩ := rfl
  simp only [iter, bind_ok]
  unfold descriptor.register.Message.lists_loop
  exact run.iterate_eq bound

open Classical in
theorem lists_ok (m : descriptor.schema.Message) (t : name.Text) :
    descriptor.register.Message.lists m t = .ok (decide (Lists m t)) := by
  obtain ⟨c, eq, iff⟩ : ∃ c, descriptor.register.Message.lists m t = .ok c ∧
      (c = true ↔ Lists m t) := by
    obtain ⟨c, _, eq, V, hQ⟩ := lists_gives m t
    exact ⟨c, eq, (hQ c).mpr V⟩
  rw [eq]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simpa using iff)

theorem is_lit (a : name.Text) (bytes : Slice Std.U8) (s : String) (h : bytes.val = lit s) :
    name.Text.is a bytes = .ok (decide (a.val = lit s)) := by
  rw [AuthzProof.textIs, h]

theorem response_bytes :
    (Str.ofBytes [82, 101, 115, 112, 111, 110, 115, 101]).bytes.val = lit "Response" := rfl

open Classical in
theorem standard_output_eq (s : descriptor.schema.Schema) (op : descriptor.Standard)
    (rpc : descriptor.schema.Rpc) (resource : descriptor.Resource)
    (m : descriptor.schema.Message) (package : name.Text)
    (room : package.val.length + rpc.name.val.length + 9 < UScalarTy.Usize.size) :
    descriptor.register.Schema.standard_output s op rpc resource m package =
      .ok (decide (StandardOutput op package rpc resource.message m)) := by
  obtain ⟨t1, join, t1v⟩ := AuthzProof.Text.join rpc.name (Str.ofBytes [])
    (Str.ofBytes [82, 101, 115, 112, 111, 110, 115, 101]).bytes
    (by change rpc.name.val.length + 0 + 8 < _; omega)
  have t1len : t1.val.length = rpc.name.val.length + 8 := by
    rw [t1v]; simp only [List.length_append]; rfl
  obtain ⟨full, qual, fullv⟩ := AuthzProof.Text.qualified package t1 (by omega)
  have fullVal : full.val = ResponseName package rpc := by
    have dot : lit "." = [⟨46, by decide⟩] := rfl
    rcases fullv with ⟨e, h⟩ | ⟨ne, h⟩
    · rw [h, t1v, response_bytes]; simp [ResponseName, e, empty_bytes]
    · rw [h, t1v, response_bytes]; simp [ResponseName, ne, dot, empty_bytes]
  unfold descriptor.register.Schema.standard_output
  rw [textFrom, bind_ok, join, bind_ok, qual, bind_ok]
  simp only [lift, bind_ok, Array.to_slice, Array.make]
  rw [is_lit (s := "google.longrunning.Operation")]
  rotate_left
  · rfl
  rw [is_lit (s := "google.protobuf.Empty")]
  rotate_left
  · rfl
  cases op <;> simp only [eq_text, lists_ok, bind_ok, decide_eq_true_eq, fullVal] <;>
    (repeat' split) <;> (congr 1; exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]; simp_all [StandardOutput, IsOperation, IsEmpty]))

/-- The response check of a standard method, in the `Gives` form the RPC laws compose with. -/
theorem standard_output_gives (s : descriptor.schema.Schema) (op : descriptor.Standard)
    (rpc : descriptor.schema.Rpc) (resource : descriptor.Resource)
    (m : descriptor.schema.Message) (package : name.Text)
    (room : package.val.length + rpc.name.val.length + 9 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.register.Schema.standard_output s op rpc resource m package)
      (fun b => b = true ↔ StandardOutput op package rpc resource.message m) :=
  gives_bool ⟨_, standard_output_eq s op rpc resource m package room, by simp⟩

#print axioms AuthzProof.SchemaRules.standard_output_gives
#print axioms AuthzProof.SchemaRules.lists_gives

end AuthzProof.SchemaRules
