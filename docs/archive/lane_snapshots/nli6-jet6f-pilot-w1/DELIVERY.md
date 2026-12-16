# Lane `nli6-jet6f-pilot-w1` — DELIVERY

**Date**: 2026-12-01
**Toolchain**: Lean 4.32.2 (lane pool = byte-copy of `nli6-checker-opt-w1` pool432, 0 symlinks in the Kepler tree; the 4 pre-existing `shadow/` symlinks of the 4.32 pool lineage are inert and unused by this lane's LEAN_PATH)
**Trust**: every landed theorem `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]` (in fact ⊆ `[propext, Quot.sound]`); zero `sorryAx`; zero `native_decide`; zero new `axiom`; zero `set_option`; main repo tracked files zero changes (`git status --porcelain` = 0 lines).

## Executive verdict

**Jet6F (28-field flat concrete struct + hand-unrolled 6-way sums) is implemented, compiles clean, is proven bit-identical to the baseline checker on the probe leaf — and gives only ~1.28× net instructions / ~1.04× net wall on the C549NLI80 leaf decide. The 5–20× hypothesis is falsified by measurement.** Per the task's honesty clause (< 2× → record the data point and analyze), we recommend **NO-GO on the full-kit port** at this speedup; the analysis below identifies what actually dominates the decide cost.

## What was built (all in the lane snapshot)

1. **`src/Kepler/Text/TaylorSecond/NLI6F/Jet6F.lean`** (782 lines) — the data layer:
   - `Jet6F`: 28 concrete fields (`v`, `g0..g5`, 21 lower-triangle `e*` channels); no function-valued fields, no `Fin`, no `List`; derived `DecidableEq`/`Repr`.
   - Hand-unrolled sums `dRowAbsF`/`dSum2F`/`dErrF`/`dPBS0..5F`/`dPB0..5F`/`dInflF`/`dVBF`/`dSlackOkF` in the exact left-nested association of the baseline `List.foldl` folds.
   - F steps `dAddF`/`dSubF`/`dMulF`/`dInvF`/`dSqrtF`/`dAtanF` + constructors `dZeroJetF`/`dCstF`/`dRatF`/`dCoordKF` + guard `dAtanVOKF`/`dAtanOKF` — same `roundQI` at the same channels as baseline (bit-identical semantics).
   - **Per-channel soundness lemmas against the baseline ops** through the bridge `Jet6F.up`/`Jet6F.down`/`wOfF`: the six op lemmas are the conjunction of **all 28 channel equations each** (constructor lemmas: 9-channel spot check), each proved by kernel `rfl`. This is possible because both sides reduce to identical field expressions — i.e. the flattening is semantics-preserving by construction.
2. **`src/Kepler/Text/TaylorSecond/NLI6F/CheckF.lean`** (203 lines) — the replay layer: `NNodeF`/`NLICertF6` (explicit width scalars, no arrays), `evalStepF` (tags 0–7, 10 — the op mix of the C549/T11 leaves; 8/9/11 out of scope), `FoldF`, `boxOKF`, `checkNLI6F`; reuses `idxGetG`/`nthOptG` verbatim (generic in the entry type) so the DAG-replay shape is held fixed and the A/B isolates the jet representation.
3. **Five kernel-quirk probes, all under default `maxRecDepth`/`maxHeartbeats`, no `set_option`** (`probeP1..P5`):
   - P1 `down (up X) = X` round trip through the 28-field struct: `rfl` ✓ (axioms `[propext, Quot.sound]`)
   - P2 deep projection chain through nested `dMulF`: `rfl` ✓ `[propext]`
   - P3 derived-`DecidableEq` value inequality under `decide +kernel` ✓ `[propext]`
   - P4 computed channel equation to grid literals under `decide +kernel` ✓ `[propext]`
   - P5 zero-Hessian channel projection: `rfl` ✓ `[propext]`
   - Quirks confirmed benign: 28-field constructor/projection/decide all reduce fine; the one subtlety found is that derived `DecidableEq` decides **by value** (commutative sums of constant jets compare equal), not by term structure.
4. **`gen/make_leaf_f.py`** — 1:1 Python transliteration of the tracked leaf `C549NLI80.lean` (93 nodes) into the F leaf `gen/output/LeafC549NLI80F.lean`; same op/a/b/p0..p3/n0/n1, tag-7 pi literal as `dCstF`, explicit width scalars.
5. **`gen/make_root_match.py` → `gen/output/RootMatchProbe.lean`** — the bit-identical-semantics validation: pastes the baseline certificate verbatim next to the F certificate and **decides the equality of both replays' root value box, slack predicate, sum2 and err** (`rootMatch`/`slackMatch`/`sum2Match`/`errMatch`, each `decide +kernel`, axioms `[propext]`, zero `sorryAx`). **The A/B therefore compares the same arithmetic.**
6. **`gen/check_values.py`** — exact-rational Python cross-check reusing the `nli6-checker-opt-w1` simulator; it disagrees with the Lean value in the 11th digit because the prior lane's Python `atan_value` Taylor bracket is not bit-identical to Lean's `atanValue` (the prior lane only ever compared PASS/FAIL, not values). The Lean-level `rootMatch` above supersedes this check.

## The A/B measurement (same day, same machine, same pool, `logs/BENCH_SUMMARY.txt`)

| Arm | net instr (of floor) | net wall (of floor) | peak RSS |
|---|---:|---:|---:|
| Baseline `Jet 6` (Fin 6→QI, List.foldl, Jet.eL, array widths) | 55.96e9 | 5.29 s | 6.64 GB |
| **Jet6F** (28 flat fields, unrolled sums, scalar widths) | 43.79e9 | 5.11 s | 6.62 GB |
| **Speedup** | **1.28×** | **1.04×** | flat |

Import floors are equal (≈38.87e9 instr / ≈3.2 s / 5.56 GB for SegKit vs CheckF import), so the netting is apples-to-apples.

**Expansion ratio**: data layer 5.4× (43,185 B vs 8,055 B — ~60% of it is the per-channel soundness statements); leaf data payload ~1.2–1.3× (nodes are 1:1; widths spelled as 24 scalars). Both well under the 10× alarm line.

## Root-cause analysis: why not 5–20×

The prior lane's diagnosis ("~95% of decide cost is `Fin 6 → QI` / `List.foldl` / `Jet.eL` / `idxGetG` symbolic WHNF reduction") **over-attributed the dispatch share**. Jet6F removes exactly that dispatch class — and it was worth only **~21% of net decide instructions** (55.96 → 43.79e9). The remaining ~79% is structural, and Jet6F does not touch it:

1. **Cross-channel re-reduction of shared box quantities (dominant).** Baseline `dMul` (and `dInv`/`dSqrt`/`dAtan`) computes `VA/VB/PA_i/PB_j` as `let`s inside the node; Lean's kernel zeta-reduces lets by substitution **without memoization**, and constructor-field expressions are re-whnf'd **on every demand**. Each mul node's 21 stored e-channels therefore each re-run 2×`dVB` + 4×`dPB` of its children (~50 QR big-int ops each) — and those channels are demanded again by every parent channel that reads them. Jet6F mirrors the same let structure faithfully (that is what makes it semantics-preserving), so it pays the same re-computation cascade. This is an engine property of the kernel, not a representation choice: **no term-level restructuring can compute-once inside one `decide`** (a value is shared only if it is a literal).
2. **Unrounded `QR` denominator explosion + bignum arithmetic.** The fold's `QR.add/mul` never re-normalizes; through the 93-node DAG the intermediate denominators grow multiplicatively (the root's `err` sum evaluates to a ~900-digit numerator/denominator — see `logs/root_probe*`). The ~2^256-grid mantissa experiment (`nli6-checker-opt-w1` Arm 1) already showed this class responds weakly (~5%).
3. **Allocation/GC of boxed `Nat`/`Int` term nodes** — proportional to (1)+(2), unchanged by flattening.

**Consequence**: the only levers that can plausibly move the decide cost by ≥5× are (a) a kernel-engine change (memoized whnf / value sharing inside `decide`) — outside this repo's control; (b) an SF/DEF-FIX-level certificate-schema change that carries claimed box quantities as literals *with* a soundness story — note the checker would still have to verify claims by re-deriving them, so the win is unproven; (c) restructuring `dMul`'s channel semantics itself (SF channel, statement change). None of these is "Jet6F as specified".

## Full-kit port estimate [EST] (for the user's decision)

Scope not covered by this pilot, if one nevertheless ported: `dMatanF`+`dMatanOKF` (tags 8/9, ~150 lines + ~120 lines soundness), `dAtanWideF` (tag 11, ~100 lines), the semantic mirror (F-side `Sem`/`Steps`/`Sound` step lemmas + `checkNLI6F_sound` + SJet bridge, ~800–1,200 lines), emitter `jet6_v2.py` F mode (~300 lines Python) plus fleet re-emission (C549 v2 table + T11 farm) and Assembly integration. **Effort ≈ 2–4 lane-days for a measured ~1.0–1.3× wall gain.** Verdict: **do not port**; keep Jet6F as the archived data point (`nli6-jet6f-pilot-w1`) and re-open only if a kernel-sharing lever appears.

## Operational findings worth recording (pool mechanics)

- The main `.lake-432` pool **cannot** be imported with plain `lean` for the NLI6 chain: main-pool `Jet6.olean` predates HEAD's `Wt0MatanData` (`dP9`/`dGMD` missing → Jet6 rebuild fails) and its header's import records fail plain-lean resolution ("unknown module prefix 'Wt0MatanData'"); main-pool `AccKit.olean` (and `Cell6.olean`) record bare `import CellSound`, which resolves only inside a lake build (the 4.36 default tree has `CellSound.olean`; the 4.32 pool does not). The prior lane's pool432 contains HEAD-faithful rebuilds (verified: `Wt0RoundKit.olean` byte-identical to main, `Wt0MatanData` exports `dP9`; their bench file also swaps the leaf's `AccKit` import → `SegKit`). This lane therefore cloned that pool (0 symlinks verified; Kepler tree 0 symlinks).
- Fresh rebuilds of NLI6 modules from HEAD sources in a lane pool work with the island protocol (`lean -o` from pool cwd with pool-first LEAN_PATH).
- Baseline wall today (8.35–8.75 s) is slightly faster than the prior lane's 9.83 s (same file, same pool family) — cross-day wall comparisons have ~±10% machine noise; instruction counts are stable (94.82–94.91e9 across days).

## Acceptance

- `logs/build_LeafF.log`: `c549CheckF : checkNLI6F preF c549CertF = true := by decide +kernel` — `'Kepler.Text.TaylorSecond.Nli6F.c549CheckF' depends on axioms: [propext]`.
- `logs/build_Jet6F.log`: 11 soundness lemmas — all `[propext, Quot.sound]` (or no axioms for `dVBF_sound`).
- `logs/build_CheckF.log`: 5 quirk probes — all `[propext]` or `[propext, Quot.sound]`.
- `logs/root_match.log`: 4 bitwise-agreement theorems — all `[propext]`.
- Zero `sorryAx` anywhere; zero `axiom`/`admit`/`native_decide` added; zero `set_option` in lane sources; main repo tracked files zero changes.

## Scope notes

- Task listed 4 core steps (add/mul/inv/sqrt); the pilot additionally needed `dSubF` (14 nodes in the leaf) and `dAtanF` (tag 10) for the leaf to run at all; both are delivered with the same per-channel soundness. Tags 8/9/11 (`matan`/wide-atan) are **not** in the pilot.
- The probe leaf is C549NLI80 (93 nodes; the prior lane's A/B leaf — directly comparable baselines). T11 `L5557288534` leaves have the same op mix plus nothing new; per-op cost structure is the same, so the verdict transfers qualitatively, not by separate measurement.
