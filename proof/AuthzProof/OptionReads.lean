module
public import AuthzProof.OptionRules

/-! Looking up an option gives exactly the option a declaration carries. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.SchemaRules
open Gives

theorem found {α : Type} {p : α → Prop} {xs : List α} {o}
    (look : Scan.Lookup p xs o) (ex : ∃ x ∈ xs, p x) : ∃ x ∈ xs, p x ∧ o = some x := by
  cases o with
  | none => exact (Bool.false_ne_true ((first_some look).mpr ex)).elim
  | some x =>
    rw [Scan.Lookup] at look
    exact ⟨x,look.mem,look.1,rfl⟩

theorem same_name {files : List descriptor.schema.File} (nd : (files.map (·.name)).Nodup) {f g} (hf : f ∈ files) (hg : g ∈ files)
    (e : f.name = g.name) : f = g := by
  induction files with
  | nil => cases hf
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hf with a | a <;> rcases List.mem_cons.mp hg with b | b
    · exact a.trans b.symm
    · exact (nd.1 (List.mem_map.mpr ⟨g, b, by rw [← e, a]⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨f, a, by rw [e, b]⟩)).elim
    · exact ih nd.2 a b

theorem rests_there {files : List descriptor.schema.File} {n} (h : Rests files n) : ∃ f ∈ files, f.name = n ∧
    (∀ d ∈ f.dependencies.val, Rests files d) ∧ ∀ d ∈ f.option_dependencies.val, Rests files d := by
  cases h with | file m d o => exact ⟨_, m, rfl, d, o⟩

/-! ## Following public imports -/

/-- Names collected so far: what the file imports, then names found on the way, each new and each a file of the set. -/
def Collected (options : Bool) (files : List descriptor.schema.File) (f : descriptor.schema.File) (start : Nat) (v : Vec Str) : Prop :=
  (∀ n ∈ v.val, Sees files f options n) ∧ (∀ n ∈ f.dependencies.val ++ (if options then f.option_dependencies.val else []), n ∈ v.val) ∧
  ∃ found, v.val = v.val.take start ++ found ∧ found.Nodup ∧ ∀ n ∈ found, n ∈ files.map (·.name)

theorem follow {options : Bool} {files : List descriptor.schema.File} {f g : descriptor.schema.File} {start : Nat} (there : ∀ d ∈ g.dependencies.val, d ∈ files.map (·.name))
    (hg : g ∈ files) (seen : Sees files f options g.name) (few : start + files.length + 1 < UScalarTy.Usize.size) :
    ∀ (xs : List Std.Usize) (v : Vec Str), (∀ i ∈ xs, i ∈ g.public_dependencies.val ∧ i.val < g.dependencies.val.length) → Collected options files f start v →
      start ≤ v.val.length → v.val.length ≤ start + files.length →
    ∃ w, iterate (fun x => descriptor.schema.imports.Schema.public_imports_loop.body g.dependencies x.1 x.2) (xs.length + 1) (⟨xs⟩, v) = .ok w ∧
      Collected options files f start w ∧ (∃ t, w.val = v.val ++ t) ∧ w.val.length ≤ start + files.length ∧
      ∀ i ∈ xs, ∀ n, g.dependencies.val[i.val]? = some n → n ∈ w.val := by
  intro xs
  induction xs with
  | nil => intro v _ c _ le; exact ⟨v, rfl, c, ⟨[], by simp⟩, le, by simp⟩
  | cons i xs ih =>
    intro v ok c ge le
    obtain ⟨pub, lt⟩ := ok i (by simp)
    have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Str) g.dependencies i = .ok g.dependencies.val[i.val] :=
      ShapeBound.index_eq _ i lt
    have at' : g.dependencies.val[i.val]? = some g.dependencies.val[i.val] := List.getElem?_eq_getElem lt
    by_cases old : g.dependencies.val[i.val] ∈ v.val
    · have step : descriptor.schema.imports.Schema.public_imports_loop.body g.dependencies ⟨i :: xs⟩ v = .ok (.cont (⟨xs⟩, v)) := by
        refine on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, index, on_ok.mpr ⟨_, containsString _ _, ?_⟩⟩⟩
        simp [old]
      obtain ⟨w, run, c', ⟨t, grow⟩, le', all⟩ := ih v (fun j m => ok j (by simp [m])) c ge le
      refine ⟨w, by rw [List.length_cons, iterate, step]; exact run, c', ⟨t, grow⟩, le', fun j m n e => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · rw [at'] at e; cases e; rw [grow]; simp [old]
      · exact all j m n e
    · have push := alloc.vec.Vec.push_of_lt v g.dependencies.val[i.val] (by omega)
      have hw := alloc.vec.Vec.push_eq_ok_iff.mp push
      generalize (⟨v.val ++ [g.dependencies.val[i.val]], _⟩ : Vec Str) = v' at push hw
      have c' : Collected options files f start v' := by
        obtain ⟨a, b, t, e, nd, sub⟩ := c
        refine ⟨fun n m => ?_, fun n m => by rw [hw]; simp [b n m], t ++ [g.dependencies.val[i.val]], ?_, ?_, fun n m => ?_⟩
        · rw [hw] at m; rcases List.mem_append.mp m with m | m
          · exact a n m
          · simp at m; subst m; exact .onward seen hg pub at'
        · rw [hw, List.take_append_of_le_length ge, ← List.append_assoc, ← e]
        · rw [List.nodup_append]
          exact ⟨nd, by simp, fun x hx y hy => by simp at hy; subst hy; rintro rfl; exact old (by rw [e]; simp [hx])⟩
        · rcases List.mem_append.mp m with m | m
          · exact sub n m
          · simp at m; subst m; exact there _ (List.getElem_mem lt)
      have le' : v'.val.length ≤ start + files.length := by
        obtain ⟨_, _, t, e, nd, sub⟩ := c'
        have := nodup_le nd sub
        rw [e]; simp at this ⊢; omega
      have step : descriptor.schema.imports.Schema.public_imports_loop.body g.dependencies ⟨i :: xs⟩ v = .ok (.cont (⟨xs⟩, v')) := by
        refine on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, index, on_ok.mpr ⟨_, containsString _ _, ?_⟩⟩⟩
        simp only [old, show (alloc.vec.Vec.deref v).val = v.val from rfl, decide_false, Bool.false_eq_true, ite_false]
        exact on_ok.mpr ⟨_, textClone _, on_ok.mpr ⟨_, push, rfl⟩⟩
      obtain ⟨w, run, c'', ⟨t, grow⟩, le'', all⟩ := ih v' (fun j m => ok j (by simp [m])) c' (by rw [hw]; simp; omega) le'
      refine ⟨w, by rw [List.length_cons, iterate, step]; exact run, c'', ⟨[g.dependencies.val[i.val]] ++ t, by rw [grow, hw]; simp⟩, le'', fun j m n e => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · rw [at'] at e; cases e; rw [grow, hw]; simp
      · exact all j m n e

/-- Where the first `i` names' public imports have all been collected. -/
def Closed (files : List descriptor.schema.File) (v : Vec Str) (i : Nat) : Prop :=
  ∀ g ∈ files, g.name ∈ v.val.take i → ∀ j ∈ g.public_dependencies.val, ∀ n, g.dependencies.val[j.val]? = some n → n ∈ v.val

theorem sees_all {options : Bool} {files : List descriptor.schema.File} {f v start} (c : Collected options files f start v) (closed : Closed files v v.val.length) {n}
    (h : Sees files f options n) : n ∈ v.val := by
  induction h with
  | direct m => exact c.2.1 _ (by simp [m])
  | option ok m => exact c.2.1 _ (by simp [ok,m])
  | onward _ hg hi e ih => exact closed _ hg (by simpa using ih) _ hi _ e

theorem finish {pkg tags core v1 v2 v3 v4 v5} (f : descriptor.schema.File) (v : Vec Str) (i : Std.Usize) (e : i.val = v.val.length)
    (room : v.val.length + 1 < UScalarTy.Usize.size) :
    ∃ w : Vec Str, descriptor.schema.imports.Schema.visible_loop.body pkg tags core v1 v2 v3 v4 v5 f v i = .ok (.done (.Ok w)) ∧ w.val = v.val ++ [f.name] := by
  have push := alloc.vec.Vec.push_of_lt v f.name room
  refine ⟨_, ?_, alloc.vec.Vec.push_eq_ok_iff.mp push⟩
  refine (ite_eq_right (show ¬ i < alloc.vec.Vec.len v from fun h => by have : i.val < v.val.length := ShapeBound.below.mp h; omega)).trans ?_
  exact on_ok.mpr ⟨_, textClone _, on_ok.mpr ⟨_, push, rfl⟩⟩

theorem visible_from {options : Bool} {s : Schema} (linked : Linked s) {f : descriptor.schema.File} (hf : f ∈ s.files.val) {start : Nat}
    (few : start + s.files.val.length + 1 < UScalarTy.Usize.size) :
    ∀ (j n : Nat) (v : Vec Str) (i : Std.Usize), i.val + j = start + s.files.val.length → j + 1 ≤ n → i.val ≤ v.val.length → start ≤ v.val.length →
      v.val.length ≤ start + s.files.val.length → Collected options s.files.val f start v → Closed s.files.val v i.val →
    ∃ w, iterate (fun x => descriptor.schema.imports.Schema.visible_loop.body s.extension_package s.tags s.core_client
      s.files s.messages s.enums s.services s.extensions f x.1 x.2) n (v, i) = .ok (.Ok w) ∧
      ∀ n, n ∈ w.val ↔ Visible s.files.val f options n := by
  intro j
  induction j with
  | zero =>
    intro n v i total le below ge most c closed
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : i.val = v.val.length := by omega
    obtain ⟨w, run, hw⟩ := finish (pkg := s.extension_package) (tags := s.tags) (core := s.core_client) (v1 := s.files) (v2 := s.messages) (v3 := s.enums) (v4 := s.services) (v5 := s.extensions) f v i e (by omega)
    exact ⟨w, by simp [iterate, run], fun n => by
      rw [hw]; simp only [List.mem_append, List.mem_singleton, Visible]
      exact ⟨fun | .inl m => .inr (c.1 n m) | .inr m => .inl m, fun | .inl m => .inr m | .inr m => .inl (sees_all c (e ▸ closed) m)⟩⟩
  | succ j ih =>
    intro n v i total le below ge most c closed
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    by_cases lt : i.val < v.val.length
    · have hi := c.1 _ (List.getElem_mem lt)
      have there : Rests s.files.val v.val[i.val] := by
        have all : ∀ {n}, Sees s.files.val f options n → Rests s.files.val n := by
          intro n h
          obtain ⟨f', hf', same, d, o⟩ := rests_there (linked.complete.2 f hf)
          cases same_name linked.complete.1 hf' hf same
          induction h with
          | direct m => exact d _ m
          | option _ m => exact o _ m
          | onward _ hg _ e ih =>
            obtain ⟨g', hg', en, d, _⟩ := rests_there ih
            cases same_name linked.complete.1 hg' hg en
            exact d _ (List.mem_of_getElem? e)
        exact all hi
      obtain ⟨g, hg, en, deps, _⟩ := rests_there there
      have inside : ∀ d ∈ g.dependencies.val, d ∈ s.files.val.map (·.name) := fun d m => by
        obtain ⟨x, hx, e, _, _⟩ := rests_there (deps d m); exact List.mem_map.mpr ⟨x, hx, e⟩
      obtain ⟨w, run, c', ⟨t, grow⟩, le', all⟩ := follow inside hg (en ▸ hi) few g.public_dependencies.val v
        (fun k m => ⟨m, (linked.sound g hg).1 k m⟩) c ge most
      have next := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) (show i.val + 1 < _ by omega)
      obtain ⟨o, eo, first⟩ := Lookup.file s v.val[i.val]
      obtain ⟨g', hg', en', rfl⟩ := found first ⟨g, hg, en⟩
      cases same_name linked.complete.1 hg' hg (en'.trans en.symm)
      have step : descriptor.schema.imports.Schema.visible_loop.body s.extension_package s.tags s.core_client
          s.files s.messages s.enums s.services s.extensions f v i = .ok (.cont (w, ⟨i.val + 1, by omega⟩)) := by
        have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Str) v i = .ok v.val[i.val] := ShapeBound.index_eq _ i lt
        have inner : descriptor.schema.imports.Schema.public_imports s v.val[i.val] v = .ok (.Ok (), w) :=
          on_ok.mpr ⟨_, eo, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, run, rfl⟩⟩⟩
        refine (ite_eq_left (show i < alloc.vec.Vec.len v from ShapeBound.below.mpr lt)).trans ?_
        exact on_ok.mpr ⟨_, index, on_ok.mpr ⟨_, textClone _, on_ok.mpr ⟨_, inner, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, next, rfl⟩⟩⟩⟩⟩
      obtain ⟨r, run', vis⟩ := ih n w ⟨i.val + 1, by omega⟩ (by dsimp only; omega) (by omega) (by rw [grow]; simp; omega) (by rw [grow]; simp; omega) le' c' (by
        intro h hh m k hk n e
        have same : w.val.take (i.val + 1) = v.val.take i.val ++ [v.val[i.val]] := by
          rw [grow, List.take_append_of_le_length (by omega), List.take_succ_eq_append_getElem lt]
        rw [same] at m
        rcases List.mem_append.mp m with m | m
        · rw [grow]; exact List.mem_append.mpr (.inl (closed h hh m k hk n e))
        · simp at m; cases same_name linked.complete.1 hh hg (m.trans en.symm); exact all k hk n e)
      exact ⟨r, by rw [iterate, step]; exact run', vis⟩
    · have e : i.val = v.val.length := by omega
      obtain ⟨w, run, hw⟩ := finish (pkg := s.extension_package) (tags := s.tags) (core := s.core_client) (v1 := s.files) (v2 := s.messages) (v3 := s.enums) (v4 := s.services) (v5 := s.extensions) f v i e (by omega)
      exact ⟨w, by simp [iterate, run], fun n => by
        rw [hw]; simp only [List.mem_append, List.mem_singleton, Visible]
        exact ⟨fun | .inl m => .inr (c.1 n m) | .inr m => .inl m, fun | .inl m => .inr m | .inr m => .inl (sees_all c (e ▸ closed) m)⟩⟩

/-- The files an option may come from. -/
theorem visible_known (options : Bool) {s : Schema} (linked : Linked s) {file : Std.Usize} {f} (here : s.files.val[file.val]? = some f) :
    ∃ w, descriptor.schema.imports.Schema.visible s file options = .ok (.Ok w) ∧ ∀ n, n ∈ w.val ↔ Visible s.files.val f options n := by
  have hf := List.mem_of_getElem? here
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp here
  have small := (linked.sound f hf).2.1
  have files : s.files.val.length ≤ 1099511627776 := linked.wide.files
  obtain ⟨v, ev, hv⟩ := SchemaDecodeFilesImportsExact.direct_imports_total f options
    (Nat.lt_of_le_of_lt (by cases options <;> simp <;> omega) (by decide : 33554432 < UScalarTy.Usize.size))
  unfold SchemaDecodeFilesImportsExact.DirectImportsMeaning at hv
  have len : v.val.length ≤ f.dependencies.val.length + f.option_dependencies.val.length := by rw [hv]; cases options <;> simp
  have few : v.val.length + s.files.val.length + 1 < UScalarTy.Usize.size :=
    Nat.lt_of_le_of_lt (show _ ≤ 2199023255552 by omega) (by decide)
  have go : ∀ zero : Std.Usize, zero.val = 0 → ∃ w, descriptor.schema.imports.Schema.visible_loop s.extension_package s.tags s.core_client s.files s.messages s.enums s.services s.extensions f v zero = .ok (.Ok w) ∧
      ∀ n, n ∈ w.val ↔ Visible s.files.val f options n := fun zero h =>
    visible_from (options := options) linked hf few (v.val.length + s.files.val.length) (UScalarTy.Usize.size - zero.val) v zero (by omega) (by omega) (by omega)
      (Nat.le_refl _) (by omega)
      ⟨(fun n m => by
        rw [hv] at m
        rcases List.mem_append.mp m with h | h
        · exact .direct h
        · split at h
          · exact .option (by assumption) h
          · cases h), fun n m => by rw [hv]; exact m,
        [], by simp, by simp, by simp⟩ (fun g _ m => by rw [h] at m; simp at m)
  obtain ⟨w, run, vis⟩ := go ⟨0, by decide⟩ rfl
  refine ⟨w, on_ok.mpr ⟨f, ?_, on_ok.mpr ⟨v, ev, run⟩⟩, vis⟩
  exact (ShapeBound.index_eq _ file lt).trans (congrArg Result.ok e)

/-! ## The option itself -/

/-- One extension in the list alone has this number of this message, and it defines the option. -/
def Once (s : Schema) (f : descriptor.schema.File) (target : List Std.U8) (number : Std.U32) (message : List Std.U8)
    (xs : List descriptor.schema.Extension) : Prop :=
  ∃ before e after, xs = before ++ e :: after ∧ Extends target number e ∧ Defines s f message e ∧ ∀ x ∈ before ++ after, ¬ Extends target number x

theorem once_here {s f target number message x xs} (h : Extends target number x) :
    Once s f target number message (x :: xs) ↔ Defines s f message x ∧ ∀ y ∈ xs, ¬ Extends target number y := by
  constructor
  · rintro ⟨before, e, after, eq, he, hd, none⟩
    cases before with
    | nil => cases eq; exact ⟨hd, by simpa using none⟩
    | cons b bs => cases eq; exact (none x (by simp) h).elim
  · rintro ⟨d, none⟩; exact ⟨[], x, xs, rfl, h, d, by simpa using none⟩

theorem once_later {s f target number message x xs} (h : ¬ Extends target number x) :
    Once s f target number message (x :: xs) ↔ Once s f target number message xs := by
  constructor
  · rintro ⟨before, e, after, eq, he, hd, none⟩
    cases before with
    | nil => cases eq; exact (h he).elim
    | cons b bs => cases eq; exact ⟨bs, e, after, rfl, he, hd, fun y m => none y (by simp at m ⊢; exact .inr m)⟩
  · rintro ⟨before, e, after, rfl, he, hd, none⟩
    exact ⟨x :: before, e, after, rfl, he, hd, fun y m => by
      rcases List.mem_cons.mp (show y ∈ x :: (before ++ after) from m) with rfl | m
      · exact h
      · exact none y m⟩

section
variable {s : Schema} {f : descriptor.schema.File} {target message : Slice Std.U8} {number : Std.U32} {value : Record} {seen : Vec Str}

local notation "Look" => descriptor.schema.imports.Schema.annotation_loop.body s.extension_package s.tags s.core_client s.files s.messages s.enums s.services s.extensions target number message value seen

theorem look_past {x xs b} (h : ¬ Extends target.val number x) : Look ⟨x :: xs⟩ b = .ok (.cont (⟨xs⟩, b)) := by
  refine on_ok.mpr ⟨_, rfl, ?_⟩
  by_cases n : x.field.number = number
  · refine (ite_eq_left n).trans (on_ok.mpr ⟨_, textAsBytes _, on_ok.mpr ⟨_, equalBytes _ _, ?_⟩⟩)
    exact ite_eq_right (by simp; exact fun t => h ⟨n, t⟩)
  · exact ite_eq_right n

open Classical in
theorem look_at {x xs b} (vis : ∀ n, n ∈ seen.val ↔ Visible s.files.val f true n) (placed : x.file.val < s.files.val.length) (h : Extends target.val number x) :
    Look ⟨x :: xs⟩ b = .ok (if b = false ∧ Defines s f message.val x then .cont (⟨xs⟩, true) else .done (.Err .InvalidExtension)) := by
  classical
  obtain ⟨n, t⟩ := h
  refine on_ok.mpr ⟨_, rfl, (ite_eq_left n).trans (on_ok.mpr ⟨_, textAsBytes _, on_ok.mpr ⟨_, equalBytes _ _, (ite_eq_left (by simp [t])).trans ?_⟩⟩)⟩
  cases ty : x.field.type_name with
  | none => simp [Defines, ty]
  | some name =>
    cases b with
    | true => simp
    | false =>
      cases rep : x.field.repeated with
      | true => simp [Defines, rep]
      | false =>
        by_cases kind : x.field.kind = (⟨11, by decide⟩ : Std.U8)
        · by_cases msg : name.bytes.val = message.val
          · obtain ⟨o, eo, first⟩ := Lookup.message s name
            have there := first_some first
            have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.schema.File) s.files x.file = .ok s.files.val[x.file.val] :=
              ShapeBound.index_eq _ x.file placed
            have at' : s.files.val[x.file.val]? = some s.files.val[x.file.val] := List.getElem?_eq_getElem placed
            have eo : descriptor.schema.Schema.message { extension_package := s.extension_package, tags := s.tags, core_client := s.core_client, files := s.files, messages := s.messages, enums := s.enums, services := s.services, extensions := s.extensions } name = .ok o := eo
            cases o with
            | none =>
              have no : ¬ ∃ m ∈ s.messages.val, m.name = name := fun h => by simpa using there.mpr h
              simp [kind, textAsBytes, equalBytes, msg, eo, core.option.Option.is_none, Defines, ty]
              exact fun m hm e => (no ⟨m, hm, e⟩).elim
            | some m =>
              have yes : ∃ m ∈ s.messages.val, m.name = name := there.mp rfl
              have rule : Defines s f message.val x ↔ s.files.val[x.file.val].name ∈ seen.val := by
                rw [vis]
                refine ⟨fun ⟨_, _, _, _, _, _, g, eg, v⟩ => by rw [at'] at eg; cases eg; exact v, fun v => ⟨name, ty, msg, yes, rep, by rw [kind], _, at', v⟩⟩
              by_cases v : s.files.val[x.file.val].name ∈ seen.val <;>
                simp [kind, textAsBytes, equalBytes, msg, eo, core.option.Option.is_none, index, containsString, rule, v]
          · simp [kind, textAsBytes, equalBytes, msg, Defines, ty]
        · have : x.field.kind.val ≠ 11 := fun h => kind (UScalar.val_inj h)
          simp [kind, Defines, this]

theorem look_all (vis : ∀ n, n ∈ seen.val ↔ Visible s.files.val f true n) : ∀ (xs : List descriptor.schema.Extension) (b : Bool),
    (∀ x ∈ xs, x.file.val < s.files.val.length) →
    Gives Eq (iterate (fun x => Look x.1 x.2) (xs.length + 1) (⟨xs⟩, b))
      (Pick (if b = true then ∀ x ∈ xs, ¬ Extends target.val number x else Once s f target.val number message.val xs)
        (Ok (some value)) (Refuse .InvalidExtension)) := by
  classical
  intro xs
  induction xs with
  | nil =>
    intro b _
    cases b with
    | true => rw [pick_true (by simp)]; exact is_ok rfl
    | false => rw [pick_false (by simp [Once])]; exact refuses _
  | cons x xs ih =>
    intro b placed
    by_cases h : Extends target.val number x
    · have step := look_at (message := message) (xs := xs) (b := b) (value := value) vis (placed x (by simp)) h
      by_cases good : b = false ∧ Defines s f message.val x
      · rw [ite_eq_left good] at step
        obtain ⟨rfl, d⟩ := good
        refine becomes (y := _) (by rw [List.length_cons, iterate, step]) ((ih true fun y m => placed y (by simp [m])).same fun r => ?_)
        simp [once_here h, d]
      · rw [ite_eq_right good] at step
        rw [pick_false]
        · refine becomes (by simp [iterate, step]) (refuses _)
        · cases b with
          | true => simp [h]
          | false => simp at good; simp [once_here h, good]
    · refine becomes (y := _) (by rw [List.length_cons, iterate, look_past h]) ((ih b fun y m => placed y (by simp [m])).same fun r => ?_)
      cases b <;> simp [once_later h, h]
end

theorem option_gives (r n) : Gives Eq (descriptor.record.Record.option r n) (DescriptorFrames.RecordOption.Meaning r n) :=
  of_iff ((DescriptorFrames.RecordOption.total r n).imp fun _ h => h.1) (DescriptorFrames.RecordOption.exact r n)

theorem annotation_gives {s : Schema} (linked : Linked s) {file : Std.Usize} {f} (here : s.files.val[file.val]? = some f) (options target number message) :
    Gives Eq (descriptor.schema.imports.Schema.annotation s file options target number message)
      (Annotation s f options target.val number message.val) := by
  refine tries (option_gives _ _) (fun v _ => ?_) (by passes)
  cases v with
  | none => exact is_ok rfl
  | some v =>
    obtain ⟨seen, run, vis⟩ := visible_known true linked here
    refine known run (known rfl ?_)
    exact (look_all vis s.extensions.val false linked.placed.extensions).same fun b => by simp [Defined, Once]

#print axioms visible_known
#print axioms annotation_gives
end AuthzProof.SchemaRules
