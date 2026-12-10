/-
Kepler.Text.TaylorSecond.NLI6.ChainCheck264 — lane `6d-segmented-fold-w1` (2026-11-30).

**Step 5, Phase 2 (verified part): the product chain and the shallow tail.**

`big264Cert` (264 nodes) is the object whose one-shot `decide +kernel` is
blocked by the default `maxRecDepth` (Step 4, `Measure264Blocked`).  The
measured wall is the **jet-data forcing** chain (`dVB`/`dPB`/`dErr`
recomputation nested along the DAG's data chains), not the fold
(`probes/p7_fold_take.lean` decides the whole 264-node fold):

* product chain (nodes 35..129, 95 muls): full comparisons decide at 60 chain
  muls and fail at 80 (`probes/p10_sizes.lean`) ⇒ prefix full compares cut at
  **77** and **130**;
* the tail (nodes 130..263) is checked by the compressed head chain over the
  fixed literal base `pre2` (= the fold accumulator after node 129).

**Verified here (default limits, no `set_option`):**

| theorem | nodes | content |
|---|---|---|
| `preCheck264_1` | 0..76 | 42 chain muls, full compare |
| `preCheck264_2` | 77..129 | 53 chain muls, full compare → the chain base |
| `firstLink264` | 130..139 | B + 5 `matan`, head link from the base |
| `link264_3` | 160..169 | 10 `sub` nodes, head link |
| `link264_4` | 170..179 | 10 `sub` nodes, head link |
| `link264_5` | 180..189 | 10 `sub` nodes, head link |

**Not closed** (measured, see DELIVERY.md §4): the `sqrt` / `inv` / linear-sum
links (`link264_1`, `link264_2`, `link264_6` …) hit the default limit even as
10-node head links.  The pattern is per-*op*, not per-segment: 10 `sub` nodes
decide, while a segment containing `dSqrt`/`dInv`/`dAdd`-sum nodes at these
magnitudes does not — the `qi_inv` (division) and `dVB` recomputation depth of
those ops is itself at the budget.  No finer *fold* segmentation removes it;
the remaining fixes are representation-level (division-free unary steps or
literal (tag-7) hand-offs for those outputs).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.SegChain
import Kepler.Text.TaylorSecond.NLI6.ChainData264

namespace Kepler.Text.TaylorSecond
namespace NLI6

/-- Prefix segment 1 (nodes 0..76, 42 chain muls), full compare. -/
theorem preCheck264_1 :
    foldIsB (evalStep big264Cert) preSeg264_1 [] pre1 = true := by
  decide +kernel

/-- Prefix segment 2 (nodes 77..129, 53 chain muls), full compare; its result
is the fixed chain base. -/
theorem preCheck264_2 :
    foldIsB (evalStep big264Cert) preSeg264_2 pre1 pre2 = true := by
  decide +kernel

/-- First chain link (nodes 130..139: `B` plus five `matan` nodes) from the
base. -/
theorem firstLink264 :
    foldHeadIsB (evalStep big264Cert) firstSeg264 base264 h0 = true := by
  decide +kernel

/-- Chain link 3 (nodes 160..169, ten `sub` nodes). -/
theorem link264_3 :
    foldHeadIsB (evalStep big264Cert) (List.take 10 (List.drop 160 big264Cert.nodes))
      (h2 :: base264) h3 = true := by
  decide +kernel

/-- Chain link 4 (nodes 170..179). -/
theorem link264_4 :
    foldHeadIsB (evalStep big264Cert) (List.take 10 (List.drop 170 big264Cert.nodes))
      (h3 :: base264) h4 = true := by
  decide +kernel

/-- Chain link 5 (nodes 180..189). -/
theorem link264_5 :
    foldHeadIsB (evalStep big264Cert) (List.take 10 (List.drop 180 big264Cert.nodes))
      (h4 :: base264) h5 = true := by
  decide +kernel

#print axioms preCheck264_1
#print axioms preCheck264_2
#print axioms firstLink264
#print axioms link264_3
#print axioms link264_4
#print axioms link264_5

end NLI6
end Kepler.Text.TaylorSecond
