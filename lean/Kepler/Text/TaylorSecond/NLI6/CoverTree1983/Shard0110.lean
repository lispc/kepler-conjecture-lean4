/-
Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0110 — lane
`c549-cover-tree-1983-w1` (C549 G5 pre-work, 2026-11-30).  Generated
whole-file by `gen_cover_tree.py` from the G2 v2 leaf table (1,983 leaves,
lane `c549-invguard-resplit-w1`).

Shard `0110` of the depth-4 midpoint split of the C549 x-space root box
`[4, 3969/625]^6` (the square image of the G3 pilot y-box `[2, 63/25]^6`,
`(63/25)^2 = 3969/625`): dims 0..3 split once each at the exact midpoint
`6469/1250`, dims 4,5 whole.  This shard: `[4, 6469/1250]` on dims 0,3; `[6469/1250, 3969/625]` on dims 1,2.  It holds 150 of the
1,983 leaves (G2 shard counts, `logs/10_shards.tsv`); its internal tree is the
exact midpoint bisection trie of those leaves (machine-validated in
`logs/10_validate.log`: full binary trie, zero interior overlap, exact volume
partition).

Like `NLI6.Pilot` in `Cover6.lean`, the leaf theorems are ABSTRACT hypotheses
over an arbitrary `P` — no G4 leaf module is imported, `sRoot` is untouched.
Boundary: cover-tree data + coverage only (no leaf certificates, no A4-align,
no `nliLp` wiring).  Trust: no `axiom` / `sorry` / `admit` / `native_decide` /
`set_option`; the only evaluation is the kernel reduction of `coversB` by
`rfl` (`decide` rejects goals with the free hypothesis `h`, same as G3).
-/
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Base
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond.NLI6
namespace CoverTree1983
namespace Shard0110

/-- The depth-4 shard box (dims 4,5 whole `[4, 3969/625]`). -/
def shardBox : Box6 := mkBox q4 qc qc q4 q4 q4 qc qH qH qc qH qH


/-! ### Leaf boxes as 10 chunk arrays of at most 16 entries

`leafB j` dispatches on `j.val / 16` and indexes a at-most-16-element chunk,
so every definitional reduction of a leaf box walks at most one short chunk
(plus a small if-chain), never a 150-deep `getElem` recursion.  The naive
single-array form blew the default elaboration recursion budget on the
whole-tree `rfl`; measured on this lane, see `logs/probe_*`.
-/

def chunk00 : Fin 16 → Box6 :=
  ![(mkBox q4 qc qc q4 q4 q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc), (mkBox q4 qc qc q4 ⟨11469, 2499⟩ q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc),
   (mkBox q4 qc qc ⟨11469, 2499⟩ q4 q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qc), (mkBox q4 qc qc ⟨11469, 2499⟩ ⟨11469, 2499⟩ q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qc qc),
   (mkBox q4 qc ⟨14407, 2499⟩ q4 q4 q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩), (mkBox q4 qc ⟨14407, 2499⟩ q4 q4 ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc),
   (mkBox q4 qc ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qc qc), (mkBox q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc ⟨11469, 2499⟩ qc),
   (mkBox q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qc qc), (mkBox q4 ⟨14407, 2499⟩ qc q4 q4 q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc),
   (mkBox q4 ⟨14407, 2499⟩ qc q4 ⟨11469, 2499⟩ q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc ⟨11469, 2499⟩), (mkBox q4 ⟨14407, 2499⟩ qc q4 ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc),
   (mkBox q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ q4 q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qc), (mkBox q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ ⟨11469, 2499⟩ q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc qc qc),
   (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 q4 ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩), (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc)]
def chunk01 : Fin 16 → Box6 :=
  ![(mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ q4 ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qc ⟨11469, 2499⟩), (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qc qc),
   (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 q4 ⟨11469, 2499⟩ qH qH qc ⟨11469, 2499⟩ qc), (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ q4 ⟨11469, 2499⟩ qH qH qc qc qc),
   (mkBox ⟨11469, 2499⟩ qc qc q4 q4 q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc), (mkBox ⟨11469, 2499⟩ qc qc q4 ⟨11469, 2499⟩ q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc),
   (mkBox ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ q4 q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qc), (mkBox ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ ⟨11469, 2499⟩ q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qc qc),
   (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 q4 q4 qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc), (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ q4 qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qc qc),
   (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 q4 qc ⟨14407, 2499⟩ qH qc ⟨11469, 2499⟩ qc), (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ q4 qc ⟨14407, 2499⟩ qH qc qc qc),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 q4 q4 qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 ⟨11469, 2499⟩ q4 qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ q4 q4 qc qH ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qc), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ ⟨11469, 2499⟩ q4 qc qH ⟨14407, 2499⟩ qc qc qc)]
def chunk02 : Fin 16 → Box6 :=
  ![(mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 q4 qc qH qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ q4 qc qH qH ⟨11469, 2499⟩ qc qc),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 q4 qc qH qH qc ⟨11469, 2499⟩ qc), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ q4 qc qH qH qc qc qc),
   (mkBox q4 qc qc q4 q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩), (mkBox q4 qc qc q4 q4 ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH),
   (mkBox q4 qc qc q4 ⟨11469, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qH), (mkBox q4 qc qc ⟨11469, 2499⟩ q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qH),
   (mkBox q4 qc qc ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qc qH), (mkBox q4 qc ⟨14407, 2499⟩ q4 q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩),
   (mkBox q4 qc ⟨14407, 2499⟩ q4 q4 ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH), (mkBox q4 qc ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qc ⟨14407, 2499⟩),
   (mkBox q4 qc ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qc qH), (mkBox q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc ⟨11469, 2499⟩ qH),
   (mkBox q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qc qH), (mkBox q4 ⟨14407, 2499⟩ qc q4 q4 qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩)]
def chunk03 : Fin 16 → Box6 :=
  ![(mkBox q4 ⟨14407, 2499⟩ qc q4 q4 ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH), (mkBox q4 ⟨14407, 2499⟩ qc q4 ⟨11469, 2499⟩ qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc ⟨14407, 2499⟩),
   (mkBox q4 ⟨14407, 2499⟩ qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qH), (mkBox q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ q4 qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qH),
   (mkBox q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc qc qH), (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 qc ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩),
   (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH), (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ qc ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qc ⟨14407, 2499⟩),
   (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qc qH), (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 qc ⟨11469, 2499⟩ qH qH qc ⟨11469, 2499⟩ qH),
   (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc ⟨11469, 2499⟩ qH qH qc qc qH), (mkBox ⟨11469, 2499⟩ qc qc q4 q4 qc qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH),
   (mkBox ⟨11469, 2499⟩ qc qc q4 ⟨11469, 2499⟩ qc qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qH), (mkBox ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ q4 qc qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qH),
   (mkBox ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qc qH), (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 q4 qc qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩)]
def chunk04 : Fin 16 → Box6 :=
  ![(mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 q4 ⟨14407, 2499⟩ qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH), (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ qc qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qc qH),
   (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 qc qc ⟨14407, 2499⟩ qH qc ⟨11469, 2499⟩ qH), (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc qc ⟨14407, 2499⟩ qH qc qc qH),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 q4 qc qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 ⟨11469, 2499⟩ qc qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qH),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ q4 qc qc qH ⟨14407, 2499⟩ qc qc qH), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 qc qc qH qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ qc qc qH qH ⟨11469, 2499⟩ qc qH), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 qc qc qH qH qc ⟨11469, 2499⟩ qH),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc qc qH qH qc qc qH), (mkBox q4 qc qc q4 qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩),
   (mkBox q4 qc qc q4 qc ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc), (mkBox q4 qc qc q4 ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH ⟨11469, 2499⟩),
   (mkBox q4 qc qc q4 ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qc), (mkBox q4 qc qc ⟨11469, 2499⟩ qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc ⟨14407, 2499⟩ qc)]
def chunk05 : Fin 16 → Box6 :=
  ![(mkBox q4 qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qH qc), (mkBox q4 qc ⟨14407, 2499⟩ q4 qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩),
   (mkBox q4 qc ⟨14407, 2499⟩ q4 qc ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc), (mkBox q4 qc ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qH ⟨11469, 2499⟩),
   (mkBox q4 qc ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qH qc), (mkBox q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc ⟨14407, 2499⟩ qc),
   (mkBox q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qH qc), (mkBox q4 ⟨14407, 2499⟩ qc q4 qc q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩),
   (mkBox q4 ⟨14407, 2499⟩ qc q4 qc ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc), (mkBox q4 ⟨14407, 2499⟩ qc q4 ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH ⟨11469, 2499⟩),
   (mkBox q4 ⟨14407, 2499⟩ qc q4 ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qc), (mkBox q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qc q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc ⟨14407, 2499⟩ qc),
   (mkBox q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc qH qc), (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc q4 ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩),
   (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc), (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qH ⟨11469, 2499⟩)]
def chunk06 : Fin 16 → Box6 :=
  ![(mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qH qc), (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc q4 ⟨11469, 2499⟩ qH qH qc ⟨14407, 2499⟩ qc),
   (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ qH qH qc qH qc), (mkBox ⟨11469, 2499⟩ qc qc q4 qc q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc),
   (mkBox ⟨11469, 2499⟩ qc qc q4 ⟨14407, 2499⟩ q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qc), (mkBox ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ qc q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc ⟨14407, 2499⟩ qc),
   (mkBox ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qH qc), (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 qc q4 qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc),
   (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ q4 qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qH qc), (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc q4 qc ⟨14407, 2499⟩ qH qc qH qc),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 qc q4 qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 ⟨14407, 2499⟩ q4 qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH ⟨11469, 2499⟩),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qc), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qc q4 qc qH ⟨14407, 2499⟩ qc ⟨14407, 2499⟩ qc),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ q4 qc qH ⟨14407, 2499⟩ qc qH qc), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc q4 qc qH qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc)]
def chunk07 : Fin 16 → Box6 :=
  ![(mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ q4 qc qH qH ⟨11469, 2499⟩ qH ⟨11469, 2499⟩), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qH qH ⟨11469, 2499⟩ qH qc),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc q4 qc qH qH qc ⟨14407, 2499⟩ qc), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ q4 qc qH qH qc qH qc),
   (mkBox q4 qc qc q4 qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH), (mkBox q4 qc qc q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH ⟨14407, 2499⟩),
   (mkBox q4 qc qc q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH), (mkBox q4 qc qc ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qH qH),
   (mkBox q4 qc ⟨14407, 2499⟩ q4 qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩), (mkBox q4 qc ⟨14407, 2499⟩ q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH),
   (mkBox q4 qc ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qH ⟨14407, 2499⟩), (mkBox q4 qc ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qH qH),
   (mkBox q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc ⟨14407, 2499⟩ qH), (mkBox q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qH qH),
   (mkBox q4 ⟨14407, 2499⟩ qc q4 qc qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩), (mkBox q4 ⟨14407, 2499⟩ qc q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH)]
def chunk08 : Fin 16 → Box6 :=
  ![(mkBox q4 ⟨14407, 2499⟩ qc q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH ⟨14407, 2499⟩), (mkBox q4 ⟨14407, 2499⟩ qc q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH),
   (mkBox q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc ⟨14407, 2499⟩ qH), (mkBox q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc qH qH),
   (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc qc ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩), (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH),
   (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qH ⟨14407, 2499⟩), (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qH qH),
   (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ qH qH qc ⟨14407, 2499⟩ qH), (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qH qH qc qH qH),
   (mkBox ⟨11469, 2499⟩ qc qc q4 qc qc qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH), (mkBox ⟨11469, 2499⟩ qc qc q4 ⟨14407, 2499⟩ qc qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH),
   (mkBox ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ qc qc qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qH qH), (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 qc qc qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH),
   (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ qc qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qH qH), (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc qc ⟨14407, 2499⟩ qH qc qH qH)]
def chunk09 : Fin 6 → Box6 :=
  ![(mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 qc qc qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 ⟨14407, 2499⟩ qc qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qc qc qc qH ⟨14407, 2499⟩ qc qH qH), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc qc qc qH qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH),
   (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ qc qc qH qH ⟨11469, 2499⟩ qH qH), (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc qc qH qH qc qH qH)]

/-- The 150 v2 leaf boxes of shard `0110` (G2 DFS order, lower half first),
as a chunk dispatch. -/
def leafB : Fin 150 → Box6 := fun j =>
  if h0 : j.val < 16 then chunk00 ⟨j.val - 0, by omega⟩
  else if h1 : j.val < 32 then chunk01 ⟨j.val - 16, by omega⟩
  else if h2 : j.val < 48 then chunk02 ⟨j.val - 32, by omega⟩
  else if h3 : j.val < 64 then chunk03 ⟨j.val - 48, by omega⟩
  else if h4 : j.val < 80 then chunk04 ⟨j.val - 64, by omega⟩
  else if h5 : j.val < 96 then chunk05 ⟨j.val - 80, by omega⟩
  else if h6 : j.val < 112 then chunk06 ⟨j.val - 96, by omega⟩
  else if h7 : j.val < 128 then chunk07 ⟨j.val - 112, by omega⟩
  else if h8 : j.val < 144 then chunk08 ⟨j.val - 128, by omega⟩
  else chunk09 ⟨j.val - 144, by omega⟩

/-- The shard's midpoint bisection tree over its `150` leaves.  Dimension `d`
is split at the exact midpoint of the current `d`-interval; every cut is an
exact `QR` literal. -/
def shardTree {P : (Fin 6 → ℝ) → Prop}
    (h : ∀ j : Fin 150, ∀ x, (leafB j).mem x → P x) : PosTree6 P :=
  (.node (mkBox q4 qc qc q4 q4 q4 qc qH qH qc qH qH) 4 qc
    (.node (mkBox q4 qc qc q4 q4 q4 qc qH qH qc qc qH) 5 qc
      (.node (mkBox q4 qc qc q4 q4 q4 qc qH qH qc qc qc) 0 ⟨11469, 2499⟩
        (.node (mkBox q4 qc qc q4 q4 q4 ⟨11469, 2499⟩ qH qH qc qc qc) 1 ⟨14407, 2499⟩
          (.node (mkBox q4 qc qc q4 q4 q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qc qc) 2 ⟨14407, 2499⟩
            (.node (mkBox q4 qc qc q4 q4 q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qc qc) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 qc qc q4 q4 q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 0) (h 0)) (.leaf (leafB 1) (h 1)))
              (.node (mkBox q4 qc qc ⟨11469, 2499⟩ q4 q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 2) (h 2)) (.leaf (leafB 3) (h 3))))
            (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 q4 q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qc qc) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 q4 q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qc qc) 4 ⟨11469, 2499⟩
                (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 q4 q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 4) (h 4)) (.leaf (leafB 5) (h 5)))
                (.leaf (leafB 6) (h 6)))
              (.node (mkBox q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 7) (h 7)) (.leaf (leafB 8) (h 8)))))
          (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 q4 q4 ⟨11469, 2499⟩ qH qH qc qc qc) 2 ⟨14407, 2499⟩
            (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 q4 q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc qc qc) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 q4 q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc) 4 ⟨11469, 2499⟩
                (.leaf (leafB 9) (h 9))
                (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 ⟨11469, 2499⟩ q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 10) (h 10)) (.leaf (leafB 11) (h 11))))
              (.node (mkBox q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ q4 q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 12) (h 12)) (.leaf (leafB 13) (h 13))))
            (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 q4 ⟨11469, 2499⟩ qH qH qc qc qc) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 q4 ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qc qc) 4 ⟨11469, 2499⟩
                (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 q4 ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 14) (h 14)) (.leaf (leafB 15) (h 15)))
                (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ q4 ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qc qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 16) (h 16)) (.leaf (leafB 17) (h 17))))
              (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 q4 ⟨11469, 2499⟩ qH qH qc qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 18) (h 18)) (.leaf (leafB 19) (h 19))))))
        (.node (mkBox ⟨11469, 2499⟩ qc qc q4 q4 q4 qc qH qH qc qc qc) 1 ⟨14407, 2499⟩
          (.node (mkBox ⟨11469, 2499⟩ qc qc q4 q4 q4 qc ⟨14407, 2499⟩ qH qc qc qc) 2 ⟨14407, 2499⟩
            (.node (mkBox ⟨11469, 2499⟩ qc qc q4 q4 q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qc qc) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ qc qc q4 q4 q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 20) (h 20)) (.leaf (leafB 21) (h 21)))
              (.node (mkBox ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ q4 q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 22) (h 22)) (.leaf (leafB 23) (h 23))))
            (.node (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 q4 q4 qc ⟨14407, 2499⟩ qH qc qc qc) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 q4 q4 qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 24) (h 24)) (.leaf (leafB 25) (h 25)))
              (.node (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 q4 qc ⟨14407, 2499⟩ qH qc qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 26) (h 26)) (.leaf (leafB 27) (h 27)))))
          (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 q4 q4 qc qH qH qc qc qc) 2 ⟨14407, 2499⟩
            (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 q4 q4 qc qH ⟨14407, 2499⟩ qc qc qc) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 q4 q4 qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 28) (h 28)) (.leaf (leafB 29) (h 29)))
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ q4 q4 qc qH ⟨14407, 2499⟩ qc qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 30) (h 30)) (.leaf (leafB 31) (h 31))))
            (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 q4 qc qH qH qc qc qc) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 q4 qc qH qH ⟨11469, 2499⟩ qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 32) (h 32)) (.leaf (leafB 33) (h 33)))
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 q4 qc qH qH qc qc qc) 4 ⟨11469, 2499⟩ (.leaf (leafB 34) (h 34)) (.leaf (leafB 35) (h 35)))))))
      (.node (mkBox q4 qc qc q4 q4 qc qc qH qH qc qc qH) 0 ⟨11469, 2499⟩
        (.node (mkBox q4 qc qc q4 q4 qc ⟨11469, 2499⟩ qH qH qc qc qH) 1 ⟨14407, 2499⟩
          (.node (mkBox q4 qc qc q4 q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qc qH) 2 ⟨14407, 2499⟩
            (.node (mkBox q4 qc qc q4 q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qc qH) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 qc qc q4 q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qH) 4 ⟨11469, 2499⟩
                (.node (mkBox q4 qc qc q4 q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 36) (h 36)) (.leaf (leafB 37) (h 37)))
                (.leaf (leafB 38) (h 38)))
              (.node (mkBox q4 qc qc ⟨11469, 2499⟩ q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qc qH) 4 ⟨11469, 2499⟩ (.leaf (leafB 39) (h 39)) (.leaf (leafB 40) (h 40))))
            (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qc qH) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qc qH) 4 ⟨11469, 2499⟩
                (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 41) (h 41)) (.leaf (leafB 42) (h 42)))
                (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qc qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 43) (h 43)) (.leaf (leafB 44) (h 44))))
              (.node (mkBox q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qc qH) 4 ⟨11469, 2499⟩ (.leaf (leafB 45) (h 45)) (.leaf (leafB 46) (h 46)))))
          (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 q4 qc ⟨11469, 2499⟩ qH qH qc qc qH) 2 ⟨14407, 2499⟩
            (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 q4 qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc qc qH) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 q4 qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qH) 4 ⟨11469, 2499⟩
                (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 q4 qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 47) (h 47)) (.leaf (leafB 48) (h 48)))
                (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 ⟨11469, 2499⟩ qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 49) (h 49)) (.leaf (leafB 50) (h 50))))
              (.node (mkBox q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ q4 qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc qc qH) 4 ⟨11469, 2499⟩ (.leaf (leafB 51) (h 51)) (.leaf (leafB 52) (h 52))))
            (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 qc ⟨11469, 2499⟩ qH qH qc qc qH) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 qc ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qc qH) 4 ⟨11469, 2499⟩
                (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 qc ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 53) (h 53)) (.leaf (leafB 54) (h 54)))
                (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ qc ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qc qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 55) (h 55)) (.leaf (leafB 56) (h 56))))
              (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 qc ⟨11469, 2499⟩ qH qH qc qc qH) 4 ⟨11469, 2499⟩ (.leaf (leafB 57) (h 57)) (.leaf (leafB 58) (h 58))))))
        (.node (mkBox ⟨11469, 2499⟩ qc qc q4 q4 qc qc qH qH qc qc qH) 1 ⟨14407, 2499⟩
          (.node (mkBox ⟨11469, 2499⟩ qc qc q4 q4 qc qc ⟨14407, 2499⟩ qH qc qc qH) 2 ⟨14407, 2499⟩
            (.node (mkBox ⟨11469, 2499⟩ qc qc q4 q4 qc qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qc qH) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ qc qc q4 q4 qc qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qH) 4 ⟨11469, 2499⟩ (.leaf (leafB 59) (h 59)) (.leaf (leafB 60) (h 60)))
              (.node (mkBox ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ q4 qc qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qc qH) 4 ⟨11469, 2499⟩ (.leaf (leafB 61) (h 61)) (.leaf (leafB 62) (h 62))))
            (.node (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 q4 qc qc ⟨14407, 2499⟩ qH qc qc qH) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 q4 qc qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qc qH) 4 ⟨11469, 2499⟩
                (.node (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 q4 qc qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨11469, 2499⟩ qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 63) (h 63)) (.leaf (leafB 64) (h 64)))
                (.leaf (leafB 65) (h 65)))
              (.node (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 qc qc ⟨14407, 2499⟩ qH qc qc qH) 4 ⟨11469, 2499⟩ (.leaf (leafB 66) (h 66)) (.leaf (leafB 67) (h 67)))))
          (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 q4 qc qc qH qH qc qc qH) 2 ⟨14407, 2499⟩
            (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 q4 qc qc qH ⟨14407, 2499⟩ qc qc qH) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 q4 qc qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qH) 4 ⟨11469, 2499⟩ (.leaf (leafB 68) (h 68)) (.leaf (leafB 69) (h 69)))
              (.leaf (leafB 70) (h 70)))
            (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 qc qc qH qH qc qc qH) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 q4 qc qc qH qH ⟨11469, 2499⟩ qc qH) 4 ⟨11469, 2499⟩ (.leaf (leafB 71) (h 71)) (.leaf (leafB 72) (h 72)))
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ q4 qc qc qH qH qc qc qH) 4 ⟨11469, 2499⟩ (.leaf (leafB 73) (h 73)) (.leaf (leafB 74) (h 74))))))))
    (.node (mkBox q4 qc qc q4 qc q4 qc qH qH qc qH qH) 5 qc
      (.node (mkBox q4 qc qc q4 qc q4 qc qH qH qc qH qc) 0 ⟨11469, 2499⟩
        (.node (mkBox q4 qc qc q4 qc q4 ⟨11469, 2499⟩ qH qH qc qH qc) 1 ⟨14407, 2499⟩
          (.node (mkBox q4 qc qc q4 qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qH qc) 2 ⟨14407, 2499⟩
            (.node (mkBox q4 qc qc q4 qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qH qc) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 qc qc q4 qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qc) 4 ⟨14407, 2499⟩
                (.node (mkBox q4 qc qc q4 qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 75) (h 75)) (.leaf (leafB 76) (h 76)))
                (.node (mkBox q4 qc qc q4 ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 77) (h 77)) (.leaf (leafB 78) (h 78))))
              (.node (mkBox q4 qc qc ⟨11469, 2499⟩ qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qH qc) 4 ⟨14407, 2499⟩ (.leaf (leafB 79) (h 79)) (.leaf (leafB 80) (h 80))))
            (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qH qc) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qH qc) 4 ⟨14407, 2499⟩
                (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 81) (h 81)) (.leaf (leafB 82) (h 82)))
                (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qH qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 83) (h 83)) (.leaf (leafB 84) (h 84))))
              (.node (mkBox q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc q4 ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qH qc) 4 ⟨14407, 2499⟩ (.leaf (leafB 85) (h 85)) (.leaf (leafB 86) (h 86)))))
          (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 qc q4 ⟨11469, 2499⟩ qH qH qc qH qc) 2 ⟨14407, 2499⟩
            (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 qc q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc qH qc) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 qc q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qc) 4 ⟨14407, 2499⟩
                (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 qc q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 87) (h 87)) (.leaf (leafB 88) (h 88)))
                (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 89) (h 89)) (.leaf (leafB 90) (h 90))))
              (.node (mkBox q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qc q4 ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc qH qc) 4 ⟨14407, 2499⟩ (.leaf (leafB 91) (h 91)) (.leaf (leafB 92) (h 92))))
            (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc q4 ⟨11469, 2499⟩ qH qH qc qH qc) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc q4 ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qH qc) 4 ⟨14407, 2499⟩
                (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc q4 ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 93) (h 93)) (.leaf (leafB 94) (h 94)))
                (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ q4 ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qH qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 95) (h 95)) (.leaf (leafB 96) (h 96))))
              (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc q4 ⟨11469, 2499⟩ qH qH qc qH qc) 4 ⟨14407, 2499⟩ (.leaf (leafB 97) (h 97)) (.leaf (leafB 98) (h 98))))))
        (.node (mkBox ⟨11469, 2499⟩ qc qc q4 qc q4 qc qH qH qc qH qc) 1 ⟨14407, 2499⟩
          (.node (mkBox ⟨11469, 2499⟩ qc qc q4 qc q4 qc ⟨14407, 2499⟩ qH qc qH qc) 2 ⟨14407, 2499⟩
            (.node (mkBox ⟨11469, 2499⟩ qc qc q4 qc q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qH qc) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ qc qc q4 qc q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qc) 4 ⟨14407, 2499⟩ (.leaf (leafB 99) (h 99)) (.leaf (leafB 100) (h 100)))
              (.node (mkBox ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ qc q4 qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qH qc) 4 ⟨14407, 2499⟩ (.leaf (leafB 101) (h 101)) (.leaf (leafB 102) (h 102))))
            (.node (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 qc q4 qc ⟨14407, 2499⟩ qH qc qH qc) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 qc q4 qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qH qc) 4 ⟨14407, 2499⟩ (.leaf (leafB 103) (h 103)) (.leaf (leafB 104) (h 104)))
              (.leaf (leafB 105) (h 105))))
          (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 qc q4 qc qH qH qc qH qc) 2 ⟨14407, 2499⟩
            (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 qc q4 qc qH ⟨14407, 2499⟩ qc qH qc) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 qc q4 qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qc) 4 ⟨14407, 2499⟩
                (.leaf (leafB 106) (h 106))
                (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 ⟨14407, 2499⟩ q4 qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 107) (h 107)) (.leaf (leafB 108) (h 108))))
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qc q4 qc qH ⟨14407, 2499⟩ qc qH qc) 4 ⟨14407, 2499⟩ (.leaf (leafB 109) (h 109)) (.leaf (leafB 110) (h 110))))
            (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc q4 qc qH qH qc qH qc) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc q4 qc qH qH ⟨11469, 2499⟩ qH qc) 4 ⟨14407, 2499⟩
                (.leaf (leafB 111) (h 111))
                (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ q4 qc qH qH ⟨11469, 2499⟩ qH qc) 5 ⟨11469, 2499⟩ (.leaf (leafB 112) (h 112)) (.leaf (leafB 113) (h 113))))
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc q4 qc qH qH qc qH qc) 4 ⟨14407, 2499⟩ (.leaf (leafB 114) (h 114)) (.leaf (leafB 115) (h 115)))))))
      (.node (mkBox q4 qc qc q4 qc qc qc qH qH qc qH qH) 0 ⟨11469, 2499⟩
        (.node (mkBox q4 qc qc q4 qc qc ⟨11469, 2499⟩ qH qH qc qH qH) 1 ⟨14407, 2499⟩
          (.node (mkBox q4 qc qc q4 qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qH qH) 2 ⟨14407, 2499⟩
            (.node (mkBox q4 qc qc q4 qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qH qH) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 qc qc q4 qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH) 4 ⟨14407, 2499⟩
                (.leaf (leafB 116) (h 116))
                (.node (mkBox q4 qc qc q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 117) (h 117)) (.leaf (leafB 118) (h 118))))
              (.leaf (leafB 119) (h 119)))
            (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qH qH) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qH qH) 4 ⟨14407, 2499⟩
                (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 120) (h 120)) (.leaf (leafB 121) (h 121)))
                (.node (mkBox q4 qc ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qH qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 122) (h 122)) (.leaf (leafB 123) (h 123))))
              (.node (mkBox q4 qc ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH qc qH qH) 4 ⟨14407, 2499⟩ (.leaf (leafB 124) (h 124)) (.leaf (leafB 125) (h 125)))))
          (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 qc qc ⟨11469, 2499⟩ qH qH qc qH qH) 2 ⟨14407, 2499⟩
            (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 qc qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc qH qH) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 qc qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH) 4 ⟨14407, 2499⟩
                (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 qc qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 126) (h 126)) (.leaf (leafB 127) (h 127)))
                (.node (mkBox q4 ⟨14407, 2499⟩ qc q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 128) (h 128)) (.leaf (leafB 129) (h 129))))
              (.node (mkBox q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ qH ⟨14407, 2499⟩ qc qH qH) 4 ⟨14407, 2499⟩ (.leaf (leafB 130) (h 130)) (.leaf (leafB 131) (h 131))))
            (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc qc ⟨11469, 2499⟩ qH qH qc qH qH) 3 ⟨11469, 2499⟩
              (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc qc ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qH qH) 4 ⟨14407, 2499⟩
                (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc qc ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ ⟨14407, 2499⟩ qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 132) (h 132)) (.leaf (leafB 133) (h 133)))
                (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 ⟨14407, 2499⟩ qc ⟨11469, 2499⟩ qH qH ⟨11469, 2499⟩ qH qH) 5 ⟨14407, 2499⟩ (.leaf (leafB 134) (h 134)) (.leaf (leafB 135) (h 135))))
              (.node (mkBox q4 ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qc qc ⟨11469, 2499⟩ qH qH qc qH qH) 4 ⟨14407, 2499⟩ (.leaf (leafB 136) (h 136)) (.leaf (leafB 137) (h 137))))))
        (.node (mkBox ⟨11469, 2499⟩ qc qc q4 qc qc qc qH qH qc qH qH) 1 ⟨14407, 2499⟩
          (.node (mkBox ⟨11469, 2499⟩ qc qc q4 qc qc qc ⟨14407, 2499⟩ qH qc qH qH) 2 ⟨14407, 2499⟩
            (.node (mkBox ⟨11469, 2499⟩ qc qc q4 qc qc qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ qc qH qH) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ qc qc q4 qc qc qc ⟨14407, 2499⟩ ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH) 4 ⟨14407, 2499⟩ (.leaf (leafB 138) (h 138)) (.leaf (leafB 139) (h 139)))
              (.leaf (leafB 140) (h 140)))
            (.node (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 qc qc qc ⟨14407, 2499⟩ qH qc qH qH) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ qc ⟨14407, 2499⟩ q4 qc qc qc ⟨14407, 2499⟩ qH ⟨11469, 2499⟩ qH qH) 4 ⟨14407, 2499⟩ (.leaf (leafB 141) (h 141)) (.leaf (leafB 142) (h 142)))
              (.leaf (leafB 143) (h 143))))
          (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 qc qc qc qH qH qc qH qH) 2 ⟨14407, 2499⟩
            (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 qc qc qc qH ⟨14407, 2499⟩ qc qH qH) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ qc q4 qc qc qc qH ⟨14407, 2499⟩ ⟨11469, 2499⟩ qH qH) 4 ⟨14407, 2499⟩ (.leaf (leafB 144) (h 144)) (.leaf (leafB 145) (h 145)))
              (.leaf (leafB 146) (h 146)))
            (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc qc qc qH qH qc qH qH) 3 ⟨11469, 2499⟩
              (.node (mkBox ⟨11469, 2499⟩ ⟨14407, 2499⟩ ⟨14407, 2499⟩ q4 qc qc qc qH qH ⟨11469, 2499⟩ qH qH) 4 ⟨14407, 2499⟩ (.leaf (leafB 147) (h 147)) (.leaf (leafB 148) (h 148)))
              (.leaf (leafB 149) (h 149))))))))

/-- One kernel reduction checks the whole 150-leaf shard tree (`rfl`; `decide`
itself rejects goals with the free hypothesis `h`, even with `+kernel` — the
same situation as `NLI6.Pilot.pilot_coversB` in `Cover6.lean`). -/
theorem shard_coversB {P : (Fin 6 → ℝ) → Prop}
    (h : ∀ j : Fin 150, ∀ x, (leafB j).mem x → P x) :
    (shardTree h).coversB = true := by
  rfl

/-- Coverage: every point of the shard box lies in some leaf, so the leaf
theorem `P` holds there (`PosTree6.covers_point`). -/
theorem shard_covers {P : (Fin 6 → ℝ) → Prop}
    (h : ∀ j : Fin 150, ∀ x, (leafB j).mem x → P x)
    (x : Fin 6 → ℝ) (hx : shardBox.mem x) : P x :=
  PosTree6.covers_point (shardTree h) (shard_coversB h) (x := x) hx

/-! ## Axiom audit -/

#print axioms shard_coversB
#print axioms shard_covers

end Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0110
