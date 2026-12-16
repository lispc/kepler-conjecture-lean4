# Post-Stage-4 Lane A2 Wave 4b (`post4-a2-wave4b-penthex-quad-direct`) Delivery

- **Base commit**: `154c6034ec59700d5f528520e15bb6c73de2fd8e` (Lean `v4.36.0` Release + `module` system + `FlatCoreV2` + `FermatPoly` v2)
- **Clean-apply verified on current main `HEAD` (`796c92a46`)**: YES (`git apply --check` exit 0, zero conflicts; `git apply --check --reverse` on workspace exit 0)
- **Isolated workspace (left intact with fresh `.olean` / `.olean.server` / `.olean.private`, 0 symlinks)**: `/tmp/post4-a2-wave4b/`
- **Snapshot directory (0 symlinks)**: `~/c17_backup/lane_snapshots/post4-a2-wave4b-penthex-quad-direct/`
- **Trust base**: **100% True Standard Three** (`[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0` theorem statement changes)

---

## 1. Executive Summary — Before vs After (`flatcore_v2.tsv` Baseline)

Baseline reference: `~/c17_backup/lane_snapshots/post4-a1-wave1-flatcore-v2/flatcore_v2.tsv`.
All rebuilt timings recorded with single-threaded `nice -n 19 lean --threads=1` under the global 5-slot lock (max 2 concurrent slots) in `w4b_timings.tsv` (**425 modules**, **425/425 `rc = 0`**).

| Scope | Modules | Before (`flatcore_v2.tsv`) | After (`w4b_timings.tsv`) | Delta (CPU·h) | Speedup | Peak RSS Before → After |
|---|---:|---:|---:|---:|---:|---:|
| **`QuadDirect` Shards** | 90 → 90 | 2,919.36 s (`0.8109 CPU·h`) | **1,738.75 s (`0.4830 CPU·h`)** | **-0.3279 CPU·h** | **1.68×** | 898.8 MiB → **620.2 MiB** (`-31%`) |
| **`QuadDirect` Rebuilt** (`CertCoreQuad`, `CertSoundDirect`, 90 shards, `CertSound`, `Root`) | 93 → 94 | 2,968.91 s (`0.8247 CPU·h`) | **1,772.18 s (`0.4923 CPU·h`)** | **-0.3324 CPU·h** | **1.68×** | 2,167.4 MiB → **1,907.4 MiB** |
| **`PentHexDirect` Shards** | 315 → 315 | 6,176.66 s (`1.7157 CPU·h`) | **3,149.32 s (`0.8748 CPU·h`)** | **-0.8409 CPU·h** | **1.96×** | 1,154.9 MiB → **769.7 MiB** (`-33%`) |
| **`PentHexDirect` Rebuilt** (`CertCore56`, `CertSoundDirect56`, 315 shards, `CertSoundFolds56A/B`, `Analytic1A/1B/5T1/6T1`, `PentContracts`, `HexContract`, `Root`) | 325 → 326 | 6,341.75 s (`1.7616 CPU·h`) | **3,329.91 s (`0.9250 CPU·h`)** | **-0.8366 CPU·h** | **1.90×** | 2,385.8 MiB → **2,356.8 MiB** |
| **COMBINED Shards (`QuadDirect` + `PentHexDirect`)** | **405 → 405** | **9,096.02 s (`2.5267 CPU·h`)** | **4,888.07 s (`1.3578 CPU·h`)** | **-1.1689 CPU·h** | **1.86×** | 1,154.9 MiB → **769.7 MiB** (`-33%`) |
| **COMBINED Full Families** (incl. 3 unchanged `QuadDirect` modules: `CertCore`, `CertSoundFolds`, `CertSmall`) | **421 → 423** | **9,353.92 s (`2.5983 CPU·h`)** | **5,145.35 s (`1.4293 CPU·h`)** | **-1.1690 CPU·h** | **1.82×** | 2,385.8 MiB → **2,356.8 MiB** (`2.30 GiB < 2.5 GiB`) |
| **Downstream Verification** (`JejtvgbDirect`, `Text.Capstone`, `Assembly`, `Final`, `Spec`) | 5 → 5 | 33.99 s (`0.0094 CPU·h`) | **16.67 s (`0.0046 CPU·h`)** | -0.0048 CPU·h | 2.04× | 3,953.4 MiB → **2,196.7 MiB** |

Notable single-module wins:
- `QuadDirect.CertSound`: `40.2 s` → **`19.75 s`** (**`2.04×`**) — eliminated all 5 `cond_ineq*` 64-corner `deltaX4` `decide +kernel` checks.
- `PentHexDirect.Shards.Cert6EarB0S14`: `28.14 s (895.5 MiB)` → **`10.64 s (511.8 MiB)`** (**`2.64×`**, **`-43%` RSS**).
- `PentHexDirect.Shards.Cert6MidB0`: `24.46 s (803.2 MiB)` → **`9.10 s (484.7 MiB)`** (**`2.69×`**, **`-40%` RSS**).
- `QuadDirect.Shards.CertIneq3S17`: `62.45 s` → **`34.93 s (558.2 MiB)`** (**`1.79×`**).

---

## 2. Technical Changes

1. **Direct `SJet56` Evaluators (Zero Per-Leaf DAG Allocation, Zero `FlatJet6` Round-Trips, Pre-Packed `SI` Constants)**:
   - **`QuadDirect`** (`CertCoreQuad.lean` + new `CertSoundDirect.lean`, 1,030 LOC):
     - Added direct `SJet56` evaluators `evalDeltaDirect56`, `evalSolDirect56`, `evalDihDirect56` (supporting Möbius tags `0/1/2` with pole-free `tag = 0` and self-certifying `sInvJet56 true` for `tag = 1/2`), `evalTetraGeom56`, `evalEulerDirect56`, `evalLagrangeDirect56`, plus pre-packed adapters `evIneq2`, `evIneq4a`, `evIneq4b`, `evIneq3`, `evIneq5` and tree checker `checkQuadTreeDirect` (`_bisect_eq`).
     - Eliminated per-leaf `mkNodes` DAG construction (~150 `NNode`s + `fPackQR56` on every leaf), replaced 6×6 general jet products with specialized 1-variable affine multiplies (`qMulAff0/1/2`), and proved full soundness directly on `SActiveEncl` (`checkQuadTreeDirect_sound`, `eulerTaum_pos_direct_quad`, `lagrangeTaum_pos_direct_quad`).
     - Self-certifying Möbius tags (`sInvJet56 true` proves `t < 1` / `-1 < t` from `(V2Sound.sActiveEncl_inv ...).1 rfl`) completely removed all 5 `cond_ineq*` 64-corner `deltaX4` root preconditions from `QuadDirect/CertSound.lean`.
   - **`PentHexDirect`** (`CertCore56.lean` + new `CertSoundDirect56.lean`, 1,550 LOC):
     - Added direct `SJet56` evaluators for all 4 `PentHexDirect` transcendental families:
       1. Euler `taum` (`evalPhEulerDirect56` / `evPh1AEar*`, `evPh1AMid*`, `evPhEulerMid5`),
       2. Lagrange `taum` (`evalPhLagrangeDirect56` / `evPh1BQ*`),
       3. 3D direct `taum` without `sol` (`evalPhLin3DDirect56` / `evPhEarLin3`, `evPh6T1Mid`, with `.const` fast-path for zero slopes via `phLin3DJet3/4/5`),
       4. O(1) linear guards (`evalPhLinearDirect56` / `evPhLinear`).
     - Added multi-evaluator direct tree checker `checkPhTreeDirect` (`_bisect_eq`, `_monoPin_eq`, `_concaveSplit_eq`) and proved `PhDirectSpec`, `checkPhTreeDirect_sound`, `disj2_direct56_sound`, `disj3_direct56_sound`, `euler1ADirect_pos_ph`, `lagrangeDirect_pos_ph`, `earLin3Direct_spec_ph`, `mid6T1_pos_direct56`, `eulerMid5Direct_spec_ph`, and `linearDirect_spec_ph`.
     - Switched `Analytic1A.lean`, `Analytic1B.lean`, `Analytic5T1.lean`, and `Analytic6T1.lean` transcendental proofs to direct soundness, dropping all `mk_lpCond_*` 64-corner `decide +kernel` preconditions (while leaving the 5 pure-poly modules `CertSmall`, `CertSmall6`, `Cert5E1_L20D1`, `Cert5E1_L20D2`, `Cert5E2_Flat` cleanly on `checkLpTreeFlat56`).
2. **Single-Word `2^20`-Denominator Outward-Rounded `sqrt` Hint Shrinking**:
   - Updated `codegen/quad_direct/emit_quad_direct.py` and `codegen/penthex_direct/emit_penthex_direct.py` to emit `checkQuadTreeDirect` / `checkPhTreeDirect` and shrink 10¹²-denominator sqrt hints to outward-rounded `2^20 = 1,048,576` single-word rationals while preserving exact Möbius `tags` (100.0% first-try pass rate across all 405 shards with zero C-solver re-search).
   - Re-materialized all 405 shards via `scripts/materialize_certs.py` (Lean `v4.36.0 + module` postprocessing) and updated `manifest_quad_direct.sha256` (90/90) and `manifest_penthex_direct.sha256` (315/315).

---

## 3. File Inventory & Module Count Delta

### Tracked Files (13 total: 11 modified, 2 added, 0 deleted)
**Added (2 new tracked `.lean` files, both `< 2,000` LOC, `0` blanket `import Mathlib`)**:
- `lean/Kepler/Text/Local/QuadDirect/CertSoundDirect.lean` (1,030 LOC)
- `lean/Kepler/Text/Local/PentHexDirect/CertSoundDirect56.lean` (1,550 LOC)

**Modified (11 tracked files)**:
- `codegen/quad_direct/emit_quad_direct.py`
- `codegen/quad_direct/manifest_quad_direct.sha256`
- `codegen/penthex_direct/emit_penthex_direct.py`
- `codegen/penthex_direct/manifest_penthex_direct.sha256`
- `lean/Kepler/Text/Local/QuadDirect/CertCoreQuad.lean`
- `lean/Kepler/Text/Local/QuadDirect/CertSound.lean`
- `lean/Kepler/Text/Local/PentHexDirect/CertCore56.lean`
- `lean/Kepler/Text/Local/PentHexDirect/Analytic1A.lean`
- `lean/Kepler/Text/Local/PentHexDirect/Analytic1B.lean`
- `lean/Kepler/Text/Local/PentHexDirect/Analytic5T1.lean`
- `lean/Kepler/Text/Local/PentHexDirect/Analytic6T1.lean`

**Deleted**: None (0).

**Module Count Delta** (for orchestrator `scripts/check_acceptance_targets.py` update on landing):
- **Delta = `+2`** (`Kepler.Text.Local.QuadDirect.CertSoundDirect` and `Kepler.Text.Local.PentHexDirect.CertSoundDirect56`).
- Relative to base commit `154c6034e`: `Kepler.Final` closure `2,843 → 2,845` (`+2`), `Kepler.Spec` closure `2,844 → 2,846` (`+2`).

---

## 4. Verbatim Verification Outputs

### 4.1 `lean/scripts/AxiomAudit.lean` (5/5 True Standard Three)
```text
rc=0 wall=4.55s rss=4197.8 MiB
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]

                   0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
```

### 4.2 `lean/Kepler/Spec.lean` (4/4 True Standard Three)
```text
rc=0 wall=3.03s rss=2145.9 MiB
'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]

                   0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
```

### 4.3 `python3 scripts/check_antipatterns.py` (0 violations)
```text
=== Kepler Static Antipattern Guard (708 tracked lean/Kepler/**/*.lean files) ===
[PASS] Zero forbidden trust tokens (sorry/admit/native_decide/axiom/unsafe/implemented_by/@[extern): 0 violations
[PASS] Zero stray `-/` inside line comments or string literals: 0 violations
[PASS] No new proof blocks with >=3 `all_goals`: 0 violations (grandfathered baseline: 16 blocks across 11 files)
[PASS] No new large computable list defs (>=80L without `noncomputable def`): 0 violations (grandfathered baseline: 2 archive files)
[PASS] No new tracked files > 2,000 LOC: 0 violations (grandfathered baseline: 13 / 13 files)
[PASS] Zero author-local paths in lean/Kepler, codegen, and live scripts: 0 violations

ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)
```

### 4.4 `python3 scripts/materialize_certs.py --all --verify-only` (2,169/2,169 100% SHA-256 OK)
```text
=== SHA-256 Manifest Verification (24 families, scope: ALL manifest entries) ===
[PASS] graphs_static_peel_s7        170/170 OK  (codegen/static_peel/manifest_tri_quad_static_s7.sha256)
[PASS] graphs_static_peel_hex_s7    119/119 OK  (codegen/static_peel/manifest_hex_static_s7.sha256)
[PASS] graphs_static_peel_pent_s7   240/240 OK  (codegen/static_peel/manifest_pent_static_s7.sha256)
[PASS] lp_densecore_s7              282/282 OK  (codegen/lp_densecore/manifest_dense_s7.sha256)
[PASS] nli_has140                   18/18 OK  (codegen/nli_has140/manifest_has140.sha256)
[PASS] nli_has140_has1              15/15 OK  (codegen/nli_has140/manifest_has140_has1.sha256)
[PASS] nli_t11_direct               121/121 OK  (codegen/nli_t11_direct/manifest_t11_direct.sha256)
[PASS] nli_ox_4masters              151/151 OK  (codegen/nli_ox_4masters/manifest_ox_4masters.sha256)
[PASS] nli_tier1_diet               72/72 OK  (codegen/nli_tier1_diet/manifest_tier1_diet.sha256)
[PASS] nli_tier1_w64b5b             47/47 OK  (codegen/nli_tier1_w64b5b/manifest_tier1_w64b5b.sha256)
[PASS] nli_masters_rest_t11         83/83 OK  (codegen/nli_masters/manifest_nli_masters.sha256)
[PASS] nli_backport3                17/17 OK  (codegen/nli_backport3/manifest_backport3.sha256)
[PASS] nli_tsk_cell3                26/26 OK  (codegen/nli_tsk_cell3/manifest_tsk_cell3.sha256)
[PASS] nli_lp_w1                    52/52 OK  (codegen/nli_lp_compact/manifest_lp_w1.sha256)
[PASS] nli_lp_w2                    78/78 OK  (codegen/nli_lp_compact/manifest_lp_w2.sha256)
[PASS] nli_lp_w3                    49/49 OK  (codegen/nli_lp_compact/manifest_lp_w3.sha256)
[PASS] nli_lp_fermat_r3             21/21 OK  (codegen/nli_lp_compact/manifest_lp_r3.sha256)
[PASS] nli_lp_fermat_nextwave       3/3 OK  (codegen/nli_lp_compact/manifest_lp_nextwave.sha256)
[PASS] nli_lp_w3_7863_fermat        2/2 OK  (codegen/nli_lp_compact/manifest_lp_w3_7863_fermat.sha256)
[PASS] nli_lp_w3_7863_flat56        19/19 OK  (codegen/nli_lp_compact/manifest_lp_w3_7863_flat56.sha256)
[PASS] nli_rest_compact             153/153 OK  (codegen/nli_rest_compact/manifest_rest_all36.sha256)
[PASS] nli_rest_fhb_m0              26/26 OK  (codegen/nli_rest_compact/manifest_fhb_m0.sha256)
[PASS] local_quad_direct            90/90 OK  (codegen/quad_direct/manifest_quad_direct.sha256)
[PASS] penthex_direct               315/315 OK  (codegen/penthex_direct/manifest_penthex_direct.sha256)

MATERIALIZE/VERIFY PASS: 2169/2169 files verified 100% SHA-256 OK across 24 families (0 skipped, 0.5s)
```

### 4.5 `leanchecker` Kernel Verification (8/8 `rc = 0`: Top-4 Heaviest Shards + 4 Core Soundness Modules)
```text
[leanchecker rc=0] Kepler.Text.Local.QuadDirect.Shards.CertIneq3S17          39.40s   688.6 MiB
0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
[leanchecker rc=0] Kepler.Text.Local.QuadDirect.Shards.CertIneq3S48          36.36s   692.8 MiB
0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
[leanchecker rc=0] Kepler.Text.Local.QuadDirect.Shards.CertIneq3S41          36.37s   720.7 MiB
0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
[leanchecker rc=0] Kepler.Text.Local.PentHexDirect.Shards.Cert1BQStdS36      27.30s   785.7 MiB
0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
[leanchecker rc=0] Kepler.Text.Local.QuadDirect.CertSoundDirect               7.57s  2606.8 MiB
0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
[leanchecker rc=0] Kepler.Text.Local.QuadDirect.CertSound                     7.58s  2635.6 MiB
0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
[leanchecker rc=0] Kepler.Text.Local.PentHexDirect.CertSoundDirect56          7.58s  2612.0 MiB
0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
[leanchecker rc=0] Kepler.Text.Local.PentHexDirect.Analytic5T1                7.58s  2668.8 MiB
0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
```
