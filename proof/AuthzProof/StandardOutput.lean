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
def ResponseName (package : Str) (rpc : descriptor.schema.Rpc) : List Std.U8 :=
  (if package.bytes.val = [] then [] else package.bytes.val ++ lit ".") ++ rpc.name.bytes.val ++ lit "Response"

/-- Column `c` is a repeated message field of type `t`: the test in `Message::lists`. -/
def RepeatedOf (t : Str) (c : descriptor.schema.Column) : Prop :=
  c.repeated = true ∧ c.kind.val = 11 ∧ ∃ n, c.type_name = some n ∧ n.bytes.val = t.bytes.val

/-- Some field of `m` is a repeated message field of type `t`. -/
def Lists (m : descriptor.schema.Message) (t : Str) : Prop :=
  ∃ c ∈ m.fields.val, RepeatedOf t c

/-- The response message is `google.longrunning.Operation`. -/
def IsOperation (m : descriptor.schema.Message) : Prop :=
  m.name.bytes.val = lit "google.longrunning.Operation"

/-- The response message is `google.protobuf.Empty`. -/
def IsEmpty (m : descriptor.schema.Message) : Prop :=
  m.name.bytes.val = lit "google.protobuf.Empty"

/-- The responses that `op` accepts for the resource named `res` (see the module comment). -/
def StandardOutput (op : descriptor.Standard) (package : Str) (rpc : descriptor.schema.Rpc)
    (res : Str) (m : descriptor.schema.Message) : Prop :=
  match op with
  | .Get => m.name.bytes.val = res.bytes.val
  | .List => m.name.bytes.val = ResponseName package rpc ∧ Lists m res
  | .Create | .Update => m.name.bytes.val = res.bytes.val ∨ IsOperation m
  | .Delete => m.name.bytes.val = res.bytes.val ∨ IsEmpty m ∨ IsOperation m
  | .BatchGet => m.name.bytes.val = ResponseName package rpc ∧ Lists m res
  | .BatchCreate | .BatchUpdate =>
      IsOperation m ∨ (m.name.bytes.val = ResponseName package rpc ∧ Lists m res)
  | .BatchDelete =>
      IsEmpty m ∨ IsOperation m ∨ (m.name.bytes.val = ResponseName package rpc ∧ Lists m res)

/-! ## Laws for the helpers -/

/-- A Boolean result that matches `P` exactly is the `Gives` form that composes with the rest. -/
theorem gives_bool {x : Result Bool} {P : Prop} (h : ∃ b, x = .ok b ∧ (b = true ↔ P)) :
    Gives Eq x (fun b => b = true ↔ P) := by
  obtain ⟨b, eq, iff⟩ := h
  refine ⟨b, b, eq, rfl, fun b' => ?_⟩
  cases b' <;> cases b <;> simp_all

theorem text_ext {a b : Str} : a = b ↔ a.bytes.val = b.bytes.val :=
  ⟨fun h => by rw [h], NameParse.str_ext⟩

theorem empty_bytes : (Str.ofBytes []).bytes.val = [] := rfl

theorem eq_text (a b : Str) :
    alloc.string.String.eq a b = .ok (decide (a.bytes.val = b.bytes.val)) := by
  rw [textEquality a b]
  exact congrArg Result.ok (decide_eq_decide.mpr text_ext)

/-! ## `Message::lists` -/

private theorem hit_body {t : Str} {c : descriptor.schema.Column}
    {cs : List descriptor.schema.Column} (hit : RepeatedOf t c) :
    descriptor.register.Message.lists_loop.body t ⟨c :: cs⟩ = .ok (.done true) := by
  obtain ⟨rep, kind, n, tn, same⟩ := hit
  have kd : c.kind = (⟨11, by decide⟩ : Std.U8) := UScalar.val_inj kind
  unfold descriptor.register.Message.lists_loop.body
  simp [IteratorSliceIter.next_cons, rep, kd, tn, eq_text, same]

private theorem miss_body {t : Str} {c : descriptor.schema.Column}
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
          by_cases same : n.bytes.val = t.bytes.val
          · exact absurd ⟨rep, kd, n, tn, same⟩ miss
          · simp [rep, kd', eq_text, same]
    · have ne : c.kind ≠ (⟨11, by decide⟩ : Std.U8) := fun h => kd (by rw [h])
      simp [rep, ne]
  · simp [rep]

private theorem lists_run (t : Str) : ∀ (xs : List descriptor.schema.Column),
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

theorem lists_gives (m : descriptor.schema.Message) (t : Str) :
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
theorem lists_ok (m : descriptor.schema.Message) (t : Str) :
    descriptor.register.Message.lists m t = .ok (decide (Lists m t)) := by
  obtain ⟨c, eq, iff⟩ : ∃ c, descriptor.register.Message.lists m t = .ok c ∧
      (c = true ↔ Lists m t) := by
    obtain ⟨c, _, eq, V, hQ⟩ := lists_gives m t
    exact ⟨c, eq, (hQ c).mpr V⟩
  rw [eq]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simpa using iff)

/-- The package separator is present exactly when the package is nonempty.
    `Request` and `Response` go after the RPC symbol, not after the package. -/
theorem rpc_message (package rpc suffix : Str)
    (room : package.bytes.val.length + 1 + rpc.bytes.val.length + suffix.bytes.val.length < UScalarTy.Usize.size) :
    ∃ full, descriptor.register.rpc_message package rpc suffix = .ok full ∧
      full.bytes.val = (if package.bytes.val = [] then [] else package.bytes.val ++ lit ".") ++
        rpc.bytes.val ++ suffix.bytes.val := by
  obtain ⟨base,run,qualified⟩ := AuthzProof.Text.qualified package rpc (by omega)
  have baseEq : base.bytes.val = (if package.bytes.val = [] then [] else package.bytes.val ++ lit ".") ++
      rpc.bytes.val := by
    rcases qualified with ⟨emp,rfl⟩ | ⟨nonempty,h⟩
    · simp [emp]
    · rw [ite_eq_right nonempty,h,List.append_assoc]; rfl
  have length : base.bytes.val.length + suffix.bytes.val.length < UScalarTy.Usize.size := by
    rw [baseEq,List.length_append]
    split
    · simp; omega
    · rw [List.length_append, show (lit ".").length = 1 by rfl]; exact room
  obtain ⟨full,append,eq⟩ := AuthzProof.Text.append base suffix length
  exact ⟨full,by rw [descriptor.register.rpc_message,run,bind_ok,append],by rw [eq,baseEq]⟩

private theorem literal_eq (a b : Str) :
    Str.eq a b = .ok (decide (a.bytes.val = b.bytes.val)) := eq_text _ _

theorem response_bytes :
    (Str.ofBytes [82, 101, 115, 112, 111, 110, 115, 101]).bytes.val = lit "Response" := rfl

open Classical in
theorem standard_output_eq (s : descriptor.schema.Schema) (op : descriptor.Standard)
    (rpc : descriptor.schema.Rpc) (resource : descriptor.Resource)
    (m : descriptor.schema.Message) (package : Str)
    (room : package.bytes.val.length + rpc.name.bytes.val.length + 9 < UScalarTy.Usize.size) :
    descriptor.register.Schema.standard_output s op rpc resource m package =
      .ok (decide (StandardOutput op package rpc resource.message m)) := by
  obtain ⟨full,run,fullVal⟩ := rpc_message package rpc.name (Str.ofBytes [82,101,115,112,111,110,115,101])
    (by change _ + 8 < _; omega)
  rw [response_bytes] at fullVal
  have operation : (Str.ofBytes [103,111,111,103,108,101,46,108,111,110,103,114,117,110,110,105,110,103,46,79,112,101,114,97,116,105,111,110]).bytes.val =
      lit "google.longrunning.Operation" := rfl
  have empty : (Str.ofBytes [103,111,111,103,108,101,46,112,114,111,116,111,98,117,102,46,69,109,112,116,121]).bytes.val =
      lit "google.protobuf.Empty" := rfl
  cases op <;> simp only [descriptor.register.Schema.standard_output,alloc.string.String.deref,
    alloc.string.String.as_str,run,eq_text,literal_eq,operation,empty,lists_ok,bind_ok,fullVal] <;>
    (repeat' split) <;> apply congrArg Result.ok <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [StandardOutput, IsOperation, IsEmpty, ResponseName, decide_eq_true_eq] <;> grind

/-- The response check of a standard method, in the `Gives` form the RPC laws compose with. -/
theorem standard_output_gives (s : descriptor.schema.Schema) (op : descriptor.Standard)
    (rpc : descriptor.schema.Rpc) (resource : descriptor.Resource)
    (m : descriptor.schema.Message) (package : Str)
    (room : package.bytes.val.length + rpc.name.bytes.val.length + 9 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.register.Schema.standard_output s op rpc resource m package)
      (fun b => b = true ↔ StandardOutput op package rpc resource.message m) :=
  gives_bool ⟨_, standard_output_eq s op rpc resource m package room, by simp⟩

#print axioms AuthzProof.SchemaRules.standard_output_gives
#print axioms AuthzProof.SchemaRules.lists_gives

end AuthzProof.SchemaRules
