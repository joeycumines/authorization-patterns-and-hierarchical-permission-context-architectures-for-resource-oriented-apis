module
public import AuthzProof.NestingReads

/-! The import check passes exactly when every file rests on files that are there. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.SchemaRules
open Gives
open AuthzProof.SchemaDecodeFilesImportsExact (FileReady)

/-! ## Lists without repeats -/

theorem nodup_le {α : Type} : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length := by
  classical
  intro l; induction l with
  | nil => intros; simp
  | cons a l ih =>
    intro m nd sub
    obtain ⟨na, nd⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    have := ih (m := m.erase a) nd fun x hx => (List.mem_erase_of_ne (by rintro rfl; exact na hx)).mpr (sub x (by simp [hx]))
    rw [List.length_erase_of_mem mem] at this
    have : 0 < m.length := List.length_pos_of_mem mem
    simp; omega

theorem nodup_full {α : Type} : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → m.length ≤ l.length → m.Nodup ∧ ∀ x ∈ m, x ∈ l := by
  classical
  intro l; induction l with
  | nil => intro m _ _ le; cases m <;> simp_all
  | cons a l ih =>
    intro m nd sub le
    obtain ⟨na, nd⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    obtain ⟨nd', sub'⟩ := ih (m := m.erase a) nd (fun x hx => (List.mem_erase_of_ne (by rintro rfl; exact na hx)).mpr (sub x (by simp [hx])))
      (by rw [List.length_erase_of_mem mem]; simp at le; omega)
    have p := List.perm_cons_erase mem
    refine ⟨p.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => na (sub' a h), nd'⟩), fun x hx => ?_⟩
    rcases List.mem_cons.mp (p.mem_iff.mp hx) with rfl | h
    · simp
    · simp [sub' x h]

theorem on_ok {α β : Type} {x : Result α} {g : α → Result β} {b : β} : (x >>= g) = .ok b ↔ ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x <;> simp

/-! ## One pass -/

/-- What is settled so far: files of the set, each once, that rest on it. -/
def Settling (files : List descriptor.schema.File) (r : Vec Str) : Prop :=
  r.val.Nodup ∧ (∀ n ∈ r.val, n ∈ files.map (·.name)) ∧ ∀ n ∈ r.val, Rests files n

theorem pass (files : Vec descriptor.schema.File) : ∀ (xs : List descriptor.schema.File) (r : Vec Str), (∀ f ∈ xs, f ∈ files.val) →
    Settling files.val r → ∃ w, iterate (fun x => descriptor.schema.files.Schema.resolve_ready_loop.body x.1 x.2) (xs.length + 1) (⟨xs⟩, r) = .ok w ∧
      Settling files.val w ∧ r.val.length ≤ w.val.length ∧
      (w.val.length = r.val.length → w = r ∧ ∀ f ∈ xs, FileReady f r → f.name ∈ r.val) := by
  intro xs
  induction xs with
  | nil => intro r _ inv; exact ⟨r, rfl, inv, Nat.le_refl _, fun _ => ⟨rfl, by simp⟩⟩
  | cons f xs ih =>
    intro r sub inv
    obtain ⟨b, eb, hb⟩ := SchemaDecodeFilesImportsExact.file_ready_exact f r
    by_cases old : f.name ∈ r.val
    · have step : descriptor.schema.files.Schema.resolve_ready_loop.body ⟨f :: xs⟩ r = .ok (.cont (⟨xs⟩, r)) := by
        refine (on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, containsString _ _, ?_⟩⟩)
        simp [old]
      obtain ⟨w, run, i, le, same⟩ := ih r (fun g m => sub g (by simp [m])) inv
      refine ⟨w, by rw [List.length_cons, iterate, step]; exact run, i, le, fun e => ⟨(same e).1, fun g m rdy => ?_⟩⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact old
      · exact (same e).2 g m rdy
    · cases b with
      | false =>
        have step : descriptor.schema.files.Schema.resolve_ready_loop.body ⟨f :: xs⟩ r = .ok (.cont (⟨xs⟩, r)) := by
          refine (on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, containsString _ _, ?_⟩⟩)
          simp only [old, show (alloc.vec.Vec.deref r).val = r.val from rfl, decide_false, Bool.false_eq_true, ite_false]
          exact on_ok.mpr ⟨_, eb, rfl⟩
        obtain ⟨w, run, i, le, same⟩ := ih r (fun g m => sub g (by simp [m])) inv
        refine ⟨w, by rw [List.length_cons, iterate, step]; exact run, i, le, fun e => ⟨(same e).1, fun g m rdy => ?_⟩⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact absurd (hb.mpr rdy) (by simp)
        · exact (same e).2 g m rdy
      | true =>
        have rdy := hb.mp rfl
        have here := sub f (by simp)
        have nd : (r.val ++ [f.name]).Nodup := by
          rw [List.nodup_append]; exact ⟨inv.1, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun e => old (e ▸ ha)⟩
        have within : ∀ n ∈ r.val ++ [f.name], n ∈ files.val.map (·.name) := by
          intro n m; rcases List.mem_append.mp m with m | m
          · exact inv.2.1 n m
          · simp at m; subst m; exact List.mem_map.mpr ⟨f, here, rfl⟩
        have few := nodup_le nd within
        simp at few
        have push := alloc.vec.Vec.push_of_lt r f.name (Nat.lt_of_le_of_lt few files.bound)
        have hw := alloc.vec.Vec.push_eq_ok_iff.mp push
        generalize hv : (⟨r.val ++ [f.name], _⟩ : Vec Str) = v at push hw
        have inv' : Settling files.val v := by
          refine ⟨hw ▸ nd, hw ▸ within, fun n m => ?_⟩
          rw [hw] at m; rcases List.mem_append.mp m with m | m
          · exact inv.2.2 n m
          · simp at m; subst m; exact .file here (fun d m => inv.2.2 d (rdy.1 d m)) fun d m => inv.2.2 d (rdy.2 d m)
        have step : descriptor.schema.files.Schema.resolve_ready_loop.body ⟨f :: xs⟩ r = .ok (.cont (⟨xs⟩, v)) := by
          refine (on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, containsString _ _, ?_⟩⟩)
          simp only [old, show (alloc.vec.Vec.deref r).val = r.val from rfl, decide_false, Bool.false_eq_true, ite_false]
          exact on_ok.mpr ⟨_, eb, on_ok.mpr ⟨_, textClone _, on_ok.mpr ⟨_, push, rfl⟩⟩⟩
        obtain ⟨w, run, i, le, _⟩ := ih v (fun g m => sub g (by simp [m])) inv'
        have : v.val.length = r.val.length + 1 := by rw [hw]; simp
        exact ⟨w, by rw [List.length_cons, iterate, step]; exact run, i, by omega, fun e => by omega⟩

/-! ## All passes -/

/-- If a pass settles nothing, then whatever rests on the set was settled already. -/
theorem stalled {files : List descriptor.schema.File} {r : Vec Str} (done : ∀ f ∈ files, FileReady f r → f.name ∈ r.val) {n} (h : Rests files n) :
    n ∈ r.val := by
  induction h with
  | file m _ _ ih1 ih2 => exact done _ m ⟨ih1, ih2⟩

theorem passes_give (s : Schema) : ∀ (j n : Nat) (r : Vec Str) (count : Std.Usize), count.val = r.val.length → r.val.length + j = s.files.val.length →
    j + 1 ≤ n → Settling s.files.val r →
    Gives Eq (iterate (fun x => descriptor.schema.files.Schema.check_imports_loop.body s x.1 x.2) n (r, count))
      (Pick (Complete s.files.val) (Ok ()) (Refuse .InvalidImport)) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro n r count hc total le inv
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    by_cases more : count.val < s.files.val.length
    · obtain ⟨w, run, i, grows, same⟩ := pass s.files s.files.val r (fun _ h => h) inv
      have run : descriptor.schema.files.Schema.resolve_ready s r = .ok w := run
      have lt : count < alloc.vec.Vec.len s.files := ShapeBound.below.mpr more
      by_cases e : w.val.length = r.val.length
      · have step : descriptor.schema.files.Schema.check_imports_loop.body s r count = .ok (.done (.Err .InvalidImport)) := by
          have eq : alloc.vec.Vec.len w = count := UScalar.val_inj (by rw [alloc.vec.Vec.len_val]; omega)
          simp [descriptor.schema.files.Schema.check_imports_loop.body, lt, run, eq]
        have bad : ¬ Complete s.files.val := fun h => by
          have sub : ∀ n ∈ s.files.val.map (·.name), n ∈ r.val := fun n m => by
            obtain ⟨f, mem, rfl⟩ := List.mem_map.mp m; exact stalled (same e).2 (h.2 f mem)
          have := nodup_le h.1 sub; simp at this; omega
        rw [pick_false bad]
        exact ⟨_, _, by simp [iterate, step], rfl, fun _ => Iff.rfl⟩
      · have step : descriptor.schema.files.Schema.check_imports_loop.body s r count = .ok (.cont (w, alloc.vec.Vec.len w)) := by
          have ne : alloc.vec.Vec.len w ≠ count := fun h => e (by rw [← hc, ← h, alloc.vec.Vec.len_val])
          simp [descriptor.schema.files.Schema.check_imports_loop.body, lt, run, ne]
        have few := nodup_le i.1 i.2.1
        simp only [List.length_map] at few
        obtain ⟨c, b, run', v, q⟩ := ih (s.files.val.length - w.val.length) (by omega) n w (alloc.vec.Vec.len w) (by simp) (by omega) (by omega) i
        exact ⟨c, b, by rw [iterate, step]; exact run', v, q⟩
    · have step : descriptor.schema.files.Schema.check_imports_loop.body s r count = .ok (.done (.Ok ())) := by
        have ge : ¬ count < alloc.vec.Vec.len s.files := mt ShapeBound.below.mp more
        simp [descriptor.schema.files.Schema.check_imports_loop.body, ge]
      have all := nodup_full inv.1 inv.2.1 (by simp; omega)
      have good : Complete s.files.val := ⟨all.1, fun f m => inv.2.2 _ (all.2 _ (List.mem_map.mpr ⟨f, m, rfl⟩))⟩
      rw [pick_true good]
      exact ⟨_, _, by simp [iterate, step], rfl, fun _ => Iff.rfl⟩

theorem imports_from (s : Schema) (count : Std.Usize) (zero : count.val = 0) :
    Gives Eq (descriptor.schema.files.Schema.check_imports_loop s (alloc.vec.Vec.new _) count)
      (Pick (Complete s.files.val) (Ok ()) (Refuse .InvalidImport)) :=
  passes_give s s.files.val.length (UScalarTy.Usize.size - count.val) _ count (by rw [zero]; rfl) (by simp)
    (by rw [zero]; exact s.files.bound) ⟨by simp, by simp, by simp⟩

theorem imports_gives (s : Schema) : Gives Eq (descriptor.schema.files.Schema.check_imports s)
    (Pick (Complete s.files.val) (Ok ()) (Refuse .InvalidImport)) := imports_from s ⟨0, by decide⟩ rfl

end AuthzProof.SchemaRules
