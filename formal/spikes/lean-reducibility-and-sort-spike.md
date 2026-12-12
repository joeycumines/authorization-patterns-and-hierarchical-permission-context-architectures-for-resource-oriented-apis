# Lean reducibility and sort spike

Status: live record. Every claim below was checked against Lean v4.36.0 in this
repository; the code that backs it is in `formal/Authz/Sort.lean` and the closure
gate in `hack/formal/verify.js`.

## Kernel-reduction probes (closed inputs, `by decide`)

| Expression | Kernel reduces? | Evidence |
| --- | --- | --- |
| `FieldGuards.splitPath "a.b"` / `"a.`b.c`.d"` | yes | `by decide` proves both equalities |
| `utf16Units` of a BMP vs supplementary-plane string | yes | `by decide` proves `utf16Units sup < utf16Units bmp` for U+E000 / U+10000 |
| `"a:b".splitOn ":"` | **no** | `decide` gets stuck at `"a:b".splitOn ":"` |
| `String.toNat? "123"` | **no** | `decide` gets stuck at `match "123".toNat? with ...` |
| `String.toByteArray` | permanent boundary | reached from every String root through `String.isEmpty -> String.utf8ByteSize -> String.toByteArray` |

Consequences: `splitPath` and `utf16Units` need no structural migration. The
kernel-reducibility work is exactly the `String.splitOn`/`splitOnAux` and
`String.toNat?` closures (plus model-owned `toByteArray.toList` conversions);
their Lean core implementations (`splitOnAux` over `Pos.Raw`,
`Slice.toNat? = isNat + Std.Iter.fold over s.chars`) ship no lemmas relating them
to a `List Char` fold, so each bridge proof must first establish its own
iteration lemmas.

## Structural sort

`formal/Authz/Sort.lean` defines `List.insertStable` (insert after the last
equal element) and `insertionSort`, and proves:

- `insertionSort_perm` : the result is a permutation of the input;
- `insertionSort_pairwise` : the result is sorted under a total, transitive
  comparator;
- `insertionSort_sorted_id` : sorting an already sorted list is the identity;
- `List.merge_perm`, `List.merge_sorted` : merge is a sorted permutation;
- `List.mergeSort_perm`, `List.mergeSort_sorted` : via `List.mergeSort.induct`
  and `splitAt = take/drop`;
- `List.eq_of_pairwise_perm` : two sorted permutations are equal under a total,
  transitive, antisymmetric comparator;
- `insertionSort_eq_mergeSort` : the capstone exact-equality lemma.

`List.mergeSort.induct` and the equation lemmas `List.mergeSort.eq_1/2/3`,
`List.merge.eq_1/2/3` are available even though `mergeSort` and `merge` are
marked irreducible; `List.mergeSort._auto_1` fills the comparator with
`fun a b => a <= b`.

## Asymmetric hot-sort split

`FieldGuards.effectiveMaskRaw` is shared. `effectiveMask` keeps the fast
compiled-oracle `mergeSort`; `effectiveMaskK` uses the structural insertion
sort, with `effectiveMaskK_eq` proved from `insertionSort_eq_mergeSort` and
`Std.le_trans`/`Std.le_total`/`Std.le_antisymm` for `String`. The guard-write
path (`FieldGuards.written`) uses the K variant, while the `effectiveMask`
oracle op keeps the fast one. Measured effect on the gated closure audit:
`List.mergeSort` no longer reaches any gated root, and the policy-store and
store-witness closures shrank (2449 -> 2426 and 2462 -> 2439 constants).
