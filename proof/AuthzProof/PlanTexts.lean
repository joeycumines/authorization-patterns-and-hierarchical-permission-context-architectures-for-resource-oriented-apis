module
public import AuthzProof.PlanPaths
public import AuthzProof.RequestAddress

/-! The texts a name is read from, and the tactic that reads address code by its values. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.PlanTexts
open Triple RequestTree PlanRules PlanPaths
open GuardsSplit (less_any)

/-- `reads`, leaving aside the bounds proved for names and addresses too. -/
syntax "places" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| places) => `(tactic| places [])
  | `(tactic| places [$more,*]) => `(tactic|
    mvcgen [-Triple.add_spec, -Triple.sub_spec, -Triple.push_spec, -Triple.vec_index_spec, -Triple.slice_index_spec,
      -Triple.vec_index_mut_spec, -Triple.text_parse_spec, -Triple.split_at_spec,
      -RequestAddress.parent_spec, -RequestAddress.name_parse_spec, -RequestAddress.overlaps_spec, -RequestAddress.pattern_parent_spec,
      -RequestAddress.text_join_spec, -RequestAddress.parts_spec, -RequestAddress.names_segments_spec, -RequestAddress.find_spec,
      -RequestAddress.copy_segments_spec, -RequestAddress.alias_step_spec, -RequestAddress.resolve_spec, -RequestAddress.alias_join_spec,
      -RequestAddress.allowed_spec, -RequestAddress.restrict_spec, -RequestAddress.widen_spec, -RequestAddress.root_parent_spec,
      -RequestAddress.concrete_spec, -RequestAddress.locate_spec, -RequestAddress.candidates_spec, -RequestAddress.resolve_name_spec,
      -RequestAddress.parent_patterns_spec, -RequestAddress.parent_of_address_spec,
      add_any, less_any, push_any, index_any, at_any, GuardsSplit.parse_any, DescriptorSize.split_any, $more,*])

theorem text_clone_any (t : name.Text) : ⦃⌜True⌝⦄ name.Text.Insts.CoreCloneClone.clone t ⦃⇓? r => ⌜r = t⌝⦄ :=
  partial_iff.mpr fun _ _ e => by rw [textClone] at e; cases e; rfl

theorem texts_inj {a b : List name.Text} : a.map Slice.val = b.map Slice.val ↔ a = b :=
  List.map_inj_right fun _ _ h => Slice.val_inj h

/-! ## Segments between slashes -/

/-- The pieces still to come when `cur` has been read of the first. -/
def going (cur s : Bytes) : List Bytes := (cut Slash s).modifyHead (cur ++ ·)
theorem going_start (s) : going [] s = cut Slash s := modify_none _
theorem going_end (cur) : going cur [] = [cur] := by simp [going, cut]
theorem going_slash (cur s) : going cur (Slash :: s) = cur :: going [] s := by
  have := modify_none (cut Slash s); simp only [List.nil_append] at this; simp [going, cut, this]
theorem going_byte {b : Std.U8} (ne : b ≠ Slash) (cur s) : going cur (b :: s) = going (cur ++ [b]) s := by
  simp [going, cut, ne, List.modifyHead_modifyHead, Function.comp_def]

theorem parts_any (t : name.Text) : ⦃⌜True⌝⦄ name.Text.parts t ⦃⇓? out => ⌜texts out = cut Slash t.val⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter Std.U8 × alloc.vec.Vec name.Text × alloc.vec.Vec Std.U8) => name.Text.parts_loop.body s.1 s.2.1 s.2.2)
    (fun s => cut Slash t.val = texts s.2.1 ++ going s.2.2.val s.1.remaining)
    (fun r => cut Slash t.val = texts r.1 ++ [r.2.val])
    (by
      rintro ⟨it, ps, cur⟩ inv
      dsimp only at inv ⊢
      rw [inv]
      unfold name.Text.parts_loop.body
      places
      all_goals first
        | (have e := GuardsStand.finished ‹_› ‹_›; rw [e, going_end])
        | (have e := GuardsStand.advanced ‹_› ‹_›; rw [e]
           first
           | (subst ‹_ = (⟨47, _⟩ : Std.U8)›; rw [show (⟨47, _⟩ : Std.U8) = Slash from rfl, going_slash]; simp_all [texts]; done)
           | (rw [going_byte (by assumption)]; simp_all; done)))
    (⟨t.val⟩, alloc.vec.Vec.new _, alloc.vec.Vec.new _) (by simp [texts, going_start])
  unfold name.Text.parts name.Text.parts_loop
  places [walk] <;> simp_all [texts]

/-- A text compared with a literal, or with another text, by its bytes. -/
theorem same_text (a b : name.Text) : a = b ↔ a.val = b.val := ⟨fun h => h ▸ rfl, Slice.val_inj⟩

end AuthzProof.PlanTexts
