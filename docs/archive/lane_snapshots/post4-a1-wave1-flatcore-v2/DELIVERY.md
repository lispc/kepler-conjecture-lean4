# Lane A1 — Wave 1 (`post4-a1-wave1-flatcore-v2`) Delivery Report

## Executive Summary

Upgraded the `2^-56` kernel interval/jet engine (`FlatCoreV2`) with **ZERO shard `.lean` edits**, **ZERO statement changes**, and **True Standard Three axioms** (`[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`, 0 `native_decide`).

- **Exact Farm-0 Savings (all 1,178 `FlatCore`-backed Zero-Mathlib modules)**:
  - **Before (`/tmp/stage4_logs/farm0.tsv`)**: **`25.57 CPU·h`**
  - **After (`flatcore_v2.tsv`)**: **`7.81 CPU·h`**
  - **Net Savings**: **`-17.76 CPU·h` (`-69.4%`, `3.27×` aggregate speedup)**
  - **Regressions**: **0 / 1,178** shards slower by >1s (`0` failures across all 1,178 shards)
- **Full Phase 2 Downstream DAG Rebuild (`Kepler.Final` + `Kepler.Spec` + 3 `NegCtl` suites)**:
  - **`1,404 / 1,404` modules rebuilt cleanly (`rc = 0`, 0 failures)** in `281.7m` wall / `9.19 CPU·h` on ≤2 global slots (`/tmp/lean_slot{1..5}.d`).
- **End-to-End Audits**:
  - `lean/scripts/AxiomAudit.lean`: **5/5** `[propext, Classical.choice, Quot.sound]` (`rc = 0`)
  - `lean/Kepler/Spec.lean`: **4/4** `[propext, Classical.choice, Quot.sound]` (`rc = 0`)
  - `python3 scripts/check_antipatterns.py`: **PASS** (0 violations across all 6 static checks on 801 tracked files)
  - Negative controls (`LpCompact.NegCtlFlat56`, `RestCompact.NegCtlFlat56`, `FlatJet56.NegControls`): **3/3 PASS**

---

## Optimizations Landed in `FlatCoreV2.lean`

All optimizations were benchmarked individually on Lean `v4.36.0` `lean --threads=1` kernel reduction (`decide +kernel`) and formally proved sound in `FlatCoreV2ArithSound.lean` + `FlatCoreV2Sound.lean` (zero `Taylor*` imports):

1. **Sign-Tagged Pure-`Nat` Interval Representation (`SI : zero | pos | neg | mix`)**:
   - Replaces signed `Int` endpoints + `Int.ediv` (which allocate GMP bignums and invoke signed division on every kernel step) with unsigned `Nat` magnitudes + native `Nat.shiftRight` (`>>> 56`).
   - Zero-first operand ordering short-circuits `.zero` inputs in `siAdd`, `siSub`, `siMul56`, `siDbl`, `siInflate`, and `wAbs`.
2. **Structural `≤ 6`-Field Sparse 3-Tier Jet (`SJet56 : const | lin | full`) & Row-Grouped Hessian (`SHess6`)**:
   - Eliminates `lean::buffer<expr, 16>` heap spills caused by the 29-field `FlatJet6` struct (every `FlatCoreV2` struct has `≤ 6` fields: `SBoxC`, `SBoxW`, `SBoxA`, `SVec6`, `SRow012`, `SRow3`, `SRow4`, `SRow5`, `SHess6`).
   - `.const` and `.lin` tiers skip Hessian allocation/arithmetic completely; `.full` stores rows 3/4/5 as `Option SRow{3,4,5}` (`none` for inactive dimensions, giving 3D/4D/5D coordinate sparsity automatically).
   - Direct `sSlackOk56` fast path on `.k2t` leaves skips `sJetToFlatJet6` conversion entirely.
3. **Structural O(1) 4-ary Radix Tree (`Tree4`)**:
   - Replaces `idxGetFlat` O(N²) linear `List` scan across DAG nodes with a 5-field 4-ary radix tree (`setAux 8`, covering up to `16,384 = 4^7` nodes with zero `WellFounded.fix`, structurally terminating on fuel/index).
4. **Half-Range Pure-`Nat` `atan` (`siAtanValue56`, `siAtanFirst56`, `siCapTight56`) + Hoisted `mulKG PA uSb`**:
   - Applies the exact half-range reduction `arctan(x) = π/4 - arctan((1 - x)/(1 + x))` for `x > 1/2` (and symmetry for `x < 0`) so all polynomial evaluations run on `u ∈ [0, 1/4]` using pure-`Nat` `Nat.shiftRight` Horner directly on `SI`, with full real-number monotonicity/derivative soundness proofs.
   - Hoists `S := mulKG PA uSb` once per unary node in `sUnaryJet56` instead of recomputing `uSb * PA_j` per Hessian entry.

---

## Owned Files Modified / Added (10 Files, 0 Shard Edits)

Base commit: `d02808162`. All 3 new files are strictly `< 2,000` LOC:

| File | Status | LOC / Diff | Purpose |
|---|---:|---:|---|
| `lean/Kepler/Nli/Engines/LpCompact/FlatCoreV2.lean` | New | 956 LOC | Zero-Mathlib `SI` + `Tree4` + `SJet56` + half-range `atan` engine |
| `lean/Kepler/Nli/Engines/LpCompact/FlatCoreV2ArithSound.lean` | New | 1,838 LOC | Zero-`Taylor*` `SI` arithmetic, half-range `atan`, and `Tree4.get_setAux` soundness |
| `lean/Kepler/Nli/Engines/LpCompact/FlatCoreV2Sound.lean` | New | 1,837 LOC | Zero-`Taylor*` `SBoxOk`, `SActiveEncl`, `sFuseNodes56_sound`, `sEvalRoot56_invPos_sound`, `sEvalRoot56_prefix_sqrt_pos` |
| `lean/Kepler/Nli/Engines/LpCompact/FlatCore.lean` | Mod | `+52/-` | Wire `pEvalRootFlat56` & `.k2t` `checkLpLeafFlat56` to `FlatCoreV2` |
| `lean/Kepler/Nli/Engines/LpCompact/FlatCoreSound.lean` | Mod | `+116/-` | Delegate `pEvalRootFlat56_sound`, `checkLpLeafFlat56_sound` to `FlatCoreV2Sound` |
| `lean/Kepler/Nli/Engines/RestCompact/Flat56Core.lean` | Mod | `+14/-` | Wire `pEvalOxRootFlat56` & `.k2t` `checkRestLeafFlat56` to `FlatCoreV2` |
| `lean/Kepler/Nli/Engines/RestCompact/Flat56Sound.lean` | Mod | `+113/-` | Delegate `pEvalOxRootFlat56_sound` (incl. `InvPosCond`) & `.k2t` to `FlatCoreV2Sound` |
| `lean/Kepler/Nli/Engines/FlatJet56/Sound.lean` | Mod | `+227/-` | Delegate `.k2t` & `pEvalRootFlat56_lpDelta_pos` to `FlatCoreV2Sound` |
| `lean/Kepler/Nli/Certs/T11Direct/K2Flat56Sound.lean` | Mod | `+101/-` | Delegate `k2EvalRootFlat56_sound` to `FlatCoreV2Sound` (zero `Taylor*`) |
| `lean/Kepler/Nli/Certs/T11Direct/K2Align.lean` | Mod | `+64/-` | Align `pFuse_evalPt_align` / `coreLeaf_pos` with `sFuseNodes56` |

---

## Exact Before vs After `CPU·h` Across All 11 Families (1,178 Farm-0 Modules)

Measured directly from `/tmp/stage4_logs/farm0.tsv` (Before) vs `/tmp/post4-a1-wave1/flatcore_v2.tsv` (After):

| Family | Modules | Before (`CPU·h`) | After (`CPU·h`) | Saved (`CPU·h`) | % Saved | Speedup | Peak RSS After (`MiB`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `PentHexDirect` | 316 | 5.83 | 1.72 | 4.11 | 70.6% | **3.40×** | 1,155 |
| `LpCompact` | 198 | 4.62 | 1.46 | 3.16 | 68.4% | **3.16×** | 1,216 |
| `QuadDirect` | 93 | 3.41 | 0.82 | 2.59 | 76.0% | **4.16×** | 947 |
| `RestCompact` | 180 | 2.86 | 0.89 | 1.97 | 69.0% | **3.22×** | 2,732 |
| `OxCompact` | 107 | 2.62 | 0.66 | 1.96 | 74.8% | **3.97×** | 4,452 |
| `T11Direct` | 100 | 2.00 | 0.82 | 1.18 | 59.2% | **2.45×** | 1,264 |
| `Masters` | 25 | 1.19 | 0.48 | 0.71 | 60.0% | **2.50×** | 2,641 |
| `Tier1Diet` | 81 | 0.93 | 0.27 | 0.67 | 71.4% | **3.50×** | 1,520 |
| `Has140` | 35 | 0.93 | 0.38 | 0.55 | 59.4% | **2.46×** | 1,120 |
| `Backport3` | 14 | 0.84 | 0.24 | 0.60 | 71.4% | **3.50×** | 6,200 |
| `TskCell3` | 26 | 0.34 | 0.09 | 0.24 | 72.6% | **3.65×** | 1,029 |
| `Nli.Engines` (core) | 3 | 0.00 | 0.00 | 0.00 | 34.2% | 1.52× | 342 |
| **TOTAL (Farm-0 Overlap)** | **1,178** | **25.57** | **7.81** | **17.76** | **69.4%** | **3.27×** | **6,200** |

*(Full 1,404-module Phase 2 DAG rebuild including all Mathlib soundness/glue/LP/Assembly/`Kepler.Final`/`Kepler.Spec` + 3 NegCtl suites: `9.19 CPU·h` total, `0` failures.)*

---

## Representative Heavy Shards & Peak RSS (Top 15 Heaviest Baseline Shards)

| Module | Before (`s`) | After (`s`) | Speedup | Peak RSS (`MiB`) |
|---|---:|---:|---:|---:|
| `Kepler.Nli.Certs.Backport3.W0.Cert181212899S4` | 491.7 | 125.3 | 3.92× | 809 |
| `Kepler.Nli.Masters.Shards.RM3b_Bands` | 446.8 | 200.1 | 2.23× | 1,648 |
| `Kepler.Nli.Masters.Shards.TM1_Q5Slope_S00` | 416.1 | 145.8 | 2.85× | 1,840 |
| `Kepler.Nli.Certs.Backport3.W0.Cert181212899S0` | 396.0 | 112.2 | 3.53× | 745 |
| `Kepler.Nli.Masters.Shards.TM1_Q5Slope_S01` | 375.9 | 131.1 | 2.87× | 1,811 |
| `Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7863247282_fermat_5d_y56_S11` | 366.2 | 95.1 | 3.85× | 1,216 |
| `Kepler.Nli.Masters.Shards.TM1_Q5Slope_S02` | 364.1 | 127.8 | 2.85× | 1,844 |
| `Kepler.Nli.Certs.Backport3.W0.Cert3862621143Side` | 359.0 | 115.0 | 3.12× | 910 |
| `Kepler.Nli.Masters.Shards.RM5_M1_D3_S00` | 355.1 | 123.6 | 2.87× | 1,647 |
| `Kepler.Nli.Certs.Has140.Cert001` | 354.6 | 142.7 | 2.49× | 1,091 |
| `Kepler.Nli.Certs.Backport3.W0.Cert4667071578` | 350.0 | 107.2 | 3.26× | 757 |
| `Kepler.Nli.Certs.Backport3.IxpotpaFlat56Cert` | 344.9 | 113.8 | 3.03× | 6,200 |
| `Kepler.Nli.Masters.Shards.TM1_SecB` | 341.3 | 161.8 | 2.11× | 2,641 |
| `Kepler.Nli.Certs.Has140.Cert000` | 323.3 | 129.8 | 2.49× | 1,120 |
| `Kepler.Nli.Certs.Tier1Diet.L2T11_2468.MainCertS02` | 295.7 | 74.6 | 3.97× | 1,002 |

---

## End-to-End Verification Outputs

### `lean/scripts/AxiomAudit.lean` (`rc = 0`, 5/5 True Standard Three)
```text
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `lean/Kepler/Spec.lean` (`rc = 0`, 4/4 True Standard Three)
```text
'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `python3 scripts/check_antipatterns.py` (`rc = 0`)
```text
=== Kepler Static Antipattern Guard (801 tracked lean/Kepler/**/*.lean files) ===
[PASS] Zero forbidden trust tokens (sorry/admit/native_decide/axiom/unsafe/implemented_by/@[extern): 0 violations
[PASS] Zero stray `-/` inside line comments or string literals: 0 violations
[PASS] No new proof blocks with >=3 `all_goals`: 0 violations (grandfathered baseline: 23 blocks across 14 files)
[PASS] No new large computable list defs (>=80L without `noncomputable def`): 0 violations (grandfathered baseline: 2 archive files)
[PASS] No new tracked files > 2,000 LOC: 0 violations (grandfathered baseline: 35 / 35 files)
[PASS] Zero author-local paths in lean/Kepler, codegen, and live scripts: 0 violations

ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)
```

---

## Fast-Sync & Workspace State

- Snapshot directory (0 symlinks): `~/c17_backup/lane_snapshots/post4-a1-wave1-flatcore-v2/`
  - `patch.diff` (10 files strictly inside approved ownership, `a/lean/... b/lean/...`)
  - `flatcore_v2.tsv` (1,404 rebuilt modules, all `rc = 0`)
  - `DELIVERY.md`
- Isolated workspace `/tmp/post4-a1-wave1/` is left intact (0 symlinks) with all 1,404 freshly rebuilt `.olean`, `.olean.server`, and `.olean.private` files in `/tmp/post4-a1-wave1/lean/.lake/build/lib/lean/` ready for orchestrator fast-sync (`rsync -a --update`).
- Main repository `~/repos/kepler-conjecture-lean4` was kept strictly read-only (`0` modified/untracked files).
