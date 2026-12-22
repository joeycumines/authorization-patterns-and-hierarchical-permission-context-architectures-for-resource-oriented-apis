module
public import AuthzProof.EtagWriter

/-! §3.7. The public ETag is the quoted encoding of the logical service
    and its resource, key and method rosters. It is not the protobuf
    service selected to read that roster. -/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.CatalogExtraLaws server.etag
namespace AuthzProof.Etag

def FitsMethods (ms : Slice descriptor.Method) := ∀ m ∈ ms.val, FitsWriter m.writer

private theorem method_list (v : Buffer) (ms : Slice descriptor.Method) (fit : FitsMethods ms) :
    Appends v (push_etag_methods_loop v ms ⟨0,by decide⟩) (ms.val.flatMap methodSpec) := by
  refine encodes ms methodSpec (fun p => push_etag_methods_loop.body ms p.1 p.2) ?_ ?_ v
  · intro w i stop;simp [push_etag_methods_loop.body,stop]
  intro w i j m lt here next
  have valid := fit m (List.mem_of_getElem? here)
  simp only [push_etag_methods_loop.body,lt,ite_true,at_index here,bind_ok,alloc.string.String.as_bytes,
    methodSpec,List.append_assoc]
  refine more (string _ _) (fun _ => more (string _ _) (fun _ => more (disposition _ _) (fun _ => ?_)))
  cases m.effect <;> refine more (single _ _) (fun _ => ?_)
  all_goals
    cases m.server_streaming <;>
      exact more (single _ _) fun _ => more (requirements _ _) fun _ => more (item_filter _ _) fun _ =>
        more (batch _ _) fun _ => more (address _ _) fun _ =>
        result (writer _ m.writer valid) (fun _ => by rw [next];rfl)

theorem methods (v : Buffer) (ms : Slice descriptor.Method) (fit : FitsMethods ms) :
    Appends v (push_etag_methods v ms) (methodsSpec ms) := by
  have pos (m : descriptor.Method) : 1 ≤ (methodSpec m).length := by
    have := lenPrefixed_length_pos m.rpc.bytes.val
    simp only [methodSpec,List.length_append];omega
  simp only [push_etag_methods,methodsSpec,List.append_assoc]
  exact more (single _ _) fun _ => count ms (charged pos) fun _ =>
    more (single _ _) fun _ => more (method_list _ _ fit) fun _ => single _ _

private theorem complete {v : Buffer} {x : Result Buffer} {xs ys : Octets} {f : Buffer → Result Str}
    (head : Appends v x xs)
    (rest : ∀ w, (escapeBytes (w.val ++ ys)).length + 21 < UScalarTy.Usize.size →
      ∃ tag, f w = .ok tag ∧ tag.bytes.val = escapeBytes (w.val ++ ys))
    (cap : (escapeBytes (v.val ++ (xs ++ ys))).length + 21 < UScalarTy.Usize.size) :
    ∃ tag, (x >>= f) = .ok tag ∧ tag.bytes.val = escapeBytes (v.val ++ (xs ++ ys)) := by
  have le := escapeBytes_length_ge (v.val ++ (xs ++ ys))
  have enough : v.val.length + xs.length + 21 < UScalarTy.Usize.size := by
    rw [List.length_append,List.length_append] at le;omega
  obtain ⟨w,run,code⟩ := head enough
  have eq : v.val ++ (xs ++ ys) = w.val ++ ys := by rw [code,List.append_assoc]
  rw [eq,run,bind_ok]
  exact rest w (eq ▸ cap)

private theorem finish {v x xs} (last : Appends v x xs)
    (cap : (escapeBytes (v.val ++ xs)).length + 21 < UScalarTy.Usize.size) :
    ∃ tag, (x >>= quoted_etag) = .ok tag ∧ tag.bytes.val = escapeBytes (v.val ++ xs) := by
  have le := escapeBytes_length_ge (v.val ++ xs)
  obtain ⟨w,run,code⟩ := last (by rw [List.length_append] at le;omega)
  rw [run,bind_ok,← code]
  exact quoted_etag_exact w (code.symm ▸ cap)

theorem catalog_etag_exact (c : descriptor.Catalog) (valid : FitsMethods c.methods)
    (room : (etagSpec c).length + 21 < UScalarTy.Usize.size) :
    ∃ tag, descriptor_etag c = .ok tag ∧ tag.bytes.val = etagSpec c := by
  let start : Buffer := ⟨tag 118 ++ tag 49,by change 2 < UScalarTy.Usize.size;decide⟩
  have cap : (escapeBytes (start.val ++ (serviceSpec c.service ++
      (resourcesSpec c.resources ++ (keysSpec c.keys ++ methodsSpec c.methods))))).length + 21 <
        UScalarTy.Usize.size := by
    simpa only [start,etagSpec,canonicalSpec,List.append_assoc] using room
  have format : etagSpec c = escapeBytes (start.val ++ (serviceSpec c.service ++
      (resourcesSpec c.resources ++ (keysSpec c.keys ++ methodsSpec c.methods)))) := by
    simp only [start,etagSpec,canonicalSpec,List.append_assoc]
  rw [format]
  have tail (v : Buffer) (cap : (escapeBytes (v.val ++ (resourcesSpec c.resources ++
      (keysSpec c.keys ++ methodsSpec c.methods)))).length + 21 < UScalarTy.Usize.size) :=
    complete (resources v c.resources) (fun _ => complete (keys _ c.keys)
      (fun _ => finish (methods _ c.methods valid))) cap
  unfold descriptor_etag
  cases svc : c.service
  · rw [svc] at cap
    have done := complete (single start (nbyte 45)) tail cap
    exact done
  · rw [svc] at cap
    rename_i name
    have done := complete (more (single start (nbyte 83)) (fun _ => string _ name)) tail cap
    exact done

theorem quoted (c : descriptor.Catalog) (valid : FitsMethods c.methods)
    (room : (etagSpec c).length + 21 < UScalarTy.Usize.size) :
    ∃ out, descriptor_etag c = .ok out ∧ out.bytes.val = etagSpec c ∧
      out.bytes.val.head? = some (nbyte 34) ∧ out.bytes.val.getLast? = some (nbyte 34) ∧
      Utf8Valid out.bytes.val ∧ (∀ b ∈ out.bytes.val, b.val < 128) := by
  obtain ⟨out,run,eq⟩ := catalog_etag_exact c valid room
  refine ⟨out,run,eq,?_⟩
  rw [eq,etagSpec]
  have ascii := escapeBytes_ascii (canonicalSpec c)
  exact ⟨by rw [escapeBytes_eq];simp [tag],by rw [escapeBytes_eq];simp [tag,List.getLast?_cons],
    Utf8Valid.of_ascii ascii,ascii⟩

theorem eq_iff_canonical (a b : descriptor.Catalog) (fa : FitsMethods a.methods) (fb : FitsMethods b.methods)
    (ra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (rb : (etagSpec b).length + 21 < UScalarTy.Usize.size) :
    descriptor_etag a = descriptor_etag b ↔ canonicalSpec a = canonicalSpec b := by
  obtain ⟨x,left,l⟩ := catalog_etag_exact a fa ra
  obtain ⟨y,right,r⟩ := catalog_etag_exact b fb rb
  rw [left,right,Result.ok.injEq]
  constructor
  · intro h;cases h;exact escapeBytes_injective (l.symm.trans r)
  intro h;unfold etagSpec at l r;rw [h] at l
  exact NameParse.str_ext (l.trans r.symm)

#print axioms catalog_etag_exact
#print axioms eq_iff_canonical
end AuthzProof.Etag
