module
public import AuthzProof.Text
public import AuthzProof.Hierarchy

/-! §3.4. The spelling used for serialization and equality and the components
used for authorization must describe the same canonical path, including
after walking to a parent. The tagged root is never a parsed path. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.NameBytes

theorem views (n : name.Name) :
    name.Name.as_str n = .ok n.path ∧ name.Name.into_string n = .ok n.path ∧
    name.Name.impl.segments n = .ok n.segments := ⟨rfl,rfl,rfl⟩

theorem roundTrip {s : Slice Std.U8} {n : name.Name}
    (p : name.Name.from_bytes s = .ok (.Ok n)) :
    n.path.bytes = s ∧ name.Name.parse n.path = .ok (.Ok n) := by
  have spelling := (NameParse.success ..).mp p
  have eq : n.path.bytes = s := Slice.val_inj spelling.2.2.2.2.2.1
  refine ⟨eq,(NameParse.parse_iff _ (by rw [eq]; exact spelling.2.1) _).mpr ?_⟩
  rw [eq]
  exact spelling

theorem root : ∃ n, name.Name.root = .ok n ∧ Canonical n ∧
    name.Name.from_bytes n.path.bytes = .ok (.Err .InvalidSegment) :=
  ⟨_, nameRoot, .inl ⟨rfl,rfl⟩, rfl⟩

theorem limits {n : name.Name} (h : Canonical n) :
    n.path.bytes.val.length ≤ 65536 ∧ Utf8Valid n.path.bytes.val ∧
    n.segments.val.length ≤ 256 ∧ ∀ part ∈ n.segments.val,
      Segment part.bytes.val ∧ Utf8Valid part.bytes.val := by
  rcases h with ⟨empty,path⟩ | ⟨xs,spells⟩
  · rw [empty,path]
    exact ⟨by decide,.nil,by decide,by simp⟩
  have eq : name.Name.from_bytes n.path.bytes = .ok (.Ok n) :=
    (NameParse.success ..).mpr (by rw [spells.2.2.2.2.2.1]; exact spells)
  obtain ⟨size,valid,_,depth,segments,stored,_⟩ := spells
  exact ⟨by rw [stored]; exact size, by rw [stored]; exact valid, depth,
    fun p hp => ⟨segments p hp, NameParse.output_utf8 _ _ eq p hp⟩⟩

private theorem validJoined {parts : List Str} (valid : ∀ s ∈ parts, Utf8Valid s.bytes.val) :
    Utf8Valid (spelling parts) := by
  induction parts with
  | nil => exact .nil
  | cons head rest ih =>
    rw [spelling_cons]
    apply Text.concatenate (valid head List.mem_cons_self)
    split
    · exact .nil
    · exact .cons (.ascii (by decide : Slash.val < 128))
        (ih fun _ mem => valid _ (List.mem_cons_of_mem _ mem))

theorem canonicalPrefix {scope path : name.Name} (h : Canonical path)
    (rep : Represented scope) (within : Covers scope path) : Canonical scope := by
  by_cases root : scope.segments.val = []
  · exact .inl ⟨root,by rw [show scope.path.bytes.val = _ from rep, root]; rfl⟩
  obtain ⟨size,_,depth,parts⟩ := limits h
  rw [show path.path.bytes.val = _ from represented h] at size
  exact .inr ⟨spelling scope.segments.val, Nat.le_trans (spelling_prefix within).length_le size,
    validJoined (fun _ mem => (parts _ (within.mem mem)).2), root,
    Nat.le_trans within.length_le depth, fun _ mem => (parts _ (within.mem mem)).1, rep, rfl⟩

theorem prefix_closed {path : name.Name} (h : Canonical path) (limit : Std.Usize) :
    ∃ out, name.Name.prefix path limit = .ok out ∧ Canonical out ∧
      out.segments.val = path.segments.val.take limit.val := by
  obtain ⟨out,eq,rep,parts⟩ := namePrefix path limit (represented h)
  exact ⟨out,eq,canonicalPrefix h rep (by unfold Covers; rw [parts]; exact List.take_prefix ..),parts⟩

theorem parent_closed {path : name.Name} (h : Canonical path) :
    ∃ out, name.Name.parent path = .ok out ∧ Canonical out ∧
      out.segments.val = Hierarchy.above path.segments.val := by
  obtain ⟨out,eq,rep,parts⟩ := nameParent path (represented h)
  exact ⟨out,eq,canonicalPrefix h rep (by unfold Covers; rw [parts]; exact List.take_prefix ..),parts⟩

theorem components_equal {a b : name.Name} (ha : Canonical a) (hb : Canonical b) :
    a.segments.val = b.segments.val ↔ a = b := by
  refine ⟨fun eq => NameParse.path_ext ?_ (by rw [eq]),fun eq => by rw [eq]⟩
  exact (show a.path.bytes.val = _ from represented ha).trans
    ((congrArg spelling eq).trans (show b.path.bytes.val = _ from represented hb).symm)

#print axioms parent_closed
#print axioms roundTrip
end AuthzProof.NameBytes
