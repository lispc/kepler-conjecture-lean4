# Stage 5 Surgical RSS & Top-Tail Micro-Optimization Lane (`stage5-v437-rss-tail-diet`) — Delivery Report

- **Base Commit**: `ca5bab6e6` (Lean + Mathlib `v4.37.0` Release + `module` system + 5-pillar layout)
- **Workspace**: `/tmp/stage5-v437-rss-tail` (intact, `0` symlinks, fresh `v4.37.0` `.olean` / `.olean.server` / `.olean.private` ready for fast-sync)
- **Snapshot Dir**: `~/c17_backup/lane_snapshots/stage5-v437-rss-tail-diet` (`0` symlinks)
- **Theorem Statement Changes**: **0** (100% identical exported theorem signatures and public definitions across all 4 targets)
- **Closure Delta**: **0** (`Kepler.Final` = `2,847` modules, `Kepler.Spec` = `2,848` modules — unchanged)
- **Trust Class**: **True Standard Three** (`[propext, Classical.choice, Quot.sound]`, `0` `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `implemented_by` / `@[extern`)

---

## 1. Before vs. After Telemetry (`v4.37.0`, `lean --threads=1` & `leanchecker`)

Baseline values from `~/c17_backup/lane_snapshots/stage5-v437-upgrade-cold-build/v437_cold_build.tsv`.

| Target | Module | Before `wall_s` | Before RSS | After `lean` `wall_s` | After `lean` RSS | After `leanchecker` `wall_s` | After `leanchecker` RSS | Delta (RSS / Speed) |
|---|---|---:|---:|---:|---:|---:|---:|---|
| 1 (`#1` RSS) | `Kepler.Nli.Certs.Tier1Diet.Lp989Shard02` | 28.38 s | **6,841.0 MiB** (6.68 GiB) | **24.82 s** | **1,059.5 MiB** (1.03 GiB) | 31.90 s | **1,046.6 MiB** (1.02 GiB) | **6.46× RSS drop**, 1.14× faster |
| 1 (`#2` RSS) | `Kepler.Nli.Certs.Tier1Diet.Lp989Shard04` | 26.79 s | **6,527.3 MiB** (6.37 GiB) | **23.70 s** | **1,059.1 MiB** (1.03 GiB) | 28.10 s | **1,006.6 MiB** (0.98 GiB) | **6.16× RSS drop**, 1.13× faster |
| 1 (`#4` RSS) | `Kepler.Nli.Certs.Tier1Diet.Lp989Shard01` | 17.82 s | **4,635.0 MiB** (4.53 GiB) | **16.54 s** | **1,092.1 MiB** (1.07 GiB) | 23.86 s | **1,046.4 MiB** (1.02 GiB) | **4.24× RSS drop**, 1.08× faster |
| 1 (`#6` RSS) | `Kepler.Nli.Certs.Tier1Diet.Lp989Shard00` | 14.89 s | **3,702.4 MiB** (3.62 GiB) | **13.15 s** | **1,094.2 MiB** (1.07 GiB) | 20.44 s | **1,034.1 MiB** (1.01 GiB) | **3.38× RSS drop**, 1.13× faster |
| 1 (unchanged 1L) | `Kepler.Nli.Certs.Tier1Diet.Lp989Shard03` | 3.03 s | 1,014.1 MiB (0.99 GiB) | — | — | 10.28 s | **1,004.1 MiB** (0.98 GiB) | 1-leaf unchanged (`< 1.0 GiB`) |
| 1 (2L -> 2×1L) | `Kepler.Nli.Certs.Tier1Diet.Lp989Shard07` | 5.09 s | 1,535.6 MiB (1.50 GiB) | **4.83 s** | **983.0 MiB** (0.96 GiB) | 10.80 s | **941.1 MiB** (0.92 GiB) | **1.56× RSS drop**, 1.05× faster |
| 2 (`#3` RSS) | `Kepler.Nli.Certs.TskCell3.Shards.Cell3Certs` | 81.09 s | **4,913.3 MiB** (4.80 GiB) | **60.15 s** | **831.3 MiB** (0.81 GiB) | 65.74 s | **722.1 MiB** (0.71 GiB) | **5.91× RSS drop**, 1.35× faster |
| 3 (`#2` wall, `#5` RSS) | `Kepler.Nli.Engines.BernPoly.Taud969` | **190.19 s** | **4,199.0 MiB** (4.10 GiB) | **32.13 s** | **2,109.0 MiB** (2.06 GiB) | 38.01 s | **1,966.0 MiB** (1.92 GiB) | **5.92× faster**, **1.99× RSS drop** |
| 4 (`#1` wall) | `Kepler.Nli.Banks.Rest.Nli8673686234` | **229.44 s** | 2,117.5 MiB (2.07 GiB) | **16.36 s** | **1,953.8 MiB** (1.91 GiB) | 8.03 s | **1,439.8 MiB** (1.41 GiB) | **14.02× faster**, 1.08× RSS drop |

### Global Impact Across All `2,848` Modules
- **Global Peak Single-File RSS**: **`6,841.0 MiB` (`6.68 GiB`) -> `3,433.9 MiB` (`3.35 GiB`, `L2Omk.OmkCert`)** — **EVERY module in the entire 2,848-module repo is now `< 3.4 GiB`!**
- **Global Single-File Wall-Time Ceiling**: **`229.44 s` -> `186.65 s` (`RM3b_Bands`)** — **net `-402.8 s` saved across just these 8 files (`593.6 s -> 190.8 s`, 3.11× faster combined)!**
- **Downstream Cone Rebuilt**: All 19 transitive downstream modules through `Kepler.Nli.Assembly.Nli`, `Kepler.Assembly`, `Kepler.Final`, and `Kepler.Spec` compiled cleanly (`rc = 0`, max RSS `2,293.9 MiB`).
- **Full `leanchecker` Sweep**: All 13 checked modules (`Lp989Shard00..07`, `Cell3Certs`, `Taud969`, `Nli8673686234`, `Kepler.Final`, `Kepler.Spec`) passed `rc = 0` with max RSS **`1,966.0 MiB` (`1.92 GiB`)** (`< 3.0 GiB`!).

---

## 2. Summary of Surgical Changes (6 Tracked Files)

1. **`codegen/nli_tier1_diet/emit_bernpoly_all.py`** + **`codegen/nli_tier1_diet/manifest_tier1_diet.sha256`**:
   - For multi-leaf `Lp989Shard{00,01,02,04,07}` (`count_leaves > 1`), emitted one `private theorem leaf_k ... := by decide +kernel` per leaf and composed them into the unchanged public `theorem sub_ok` via private zero-Mathlib `fin6_ext` + `checkBoxTree_split_eq`.
   - Allows the Lean 4 kernel WHNF cache to reset after each leaf in both `lean` and `leanchecker`.
   - Updated the 5 corresponding SHA-256 entries in `manifest_tier1_diet.sha256` (`Lp989Shard{03,05,06}` are 1-leaf and byte-identical).
2. **`codegen/nli_tsk_cell3/emit_tsk_cell3.py`** + **`codegen/nli_tsk_cell3/manifest_tsk_cell3.sha256`**:
   - Micro-batched `emit_cell3_certs` (`Cell3Certs.lean`) into 1-leaf `private theorem ok_<name>_L<k> ... := by decide +kernel` declarations composed via the existing `checkMatanTree_bisect_eq` (opening `cbox_ext`), keeping `box_*`, `tree_*`, and `ok_*` verbatim identical.
   - Updated the 1 SHA-256 entry for `Cell3Certs.lean` in `manifest_tsk_cell3.sha256`.
3. **`lean/Kepler/Nli/Engines/BernPoly/Taud969.lean`** (`1,112` LOC `< 2,000`, `0` blanket `import Mathlib`):
   - Switched all `pD_lit_eq`..`pDGt15_lit_eq` from bare `by decide` to `by decide +kernel`.
   - Replaced the slow `BernPoly.Box.ubBoxComb` 8-leaf check (`Function.update` + nested `ubElevateN`) with a self-contained private separable outer-to-inner tensor-contraction Bernstein kernel (`checkBernCols` + `checkSlice4`) and complete soundness proof (`checkBernCols_sound`), splitting each of the 8 leaves into two 4-slice `decide +kernel` halves (`p969_l1a..l8b`).
   - All public definitions and theorems (`pY1..pDGt15_lit`, `EvalCtx`, `eval_*`, `mkCtx`, `mainEstimate_9692636487_proved`) remain 100% identical.
4. **`lean/Kepler/Nli/Banks/Rest/Nli8673686234.lean`** (`542` LOC `< 2,000`, `0` blanket `import Mathlib`):
   - Replaced bare `nlinarith [...]` and unscoped `linarith [...]` calls inside `deltaY_867_branch_neg` (which were generating `O(N^2)` pairwise products over ~95 local hypotheses and required `maxHeartbeats 8000000`) with exact `linarith only [...]` / `mul_nonneg` / `mul_self_nonneg` steps, removing `set_option maxHeartbeats 8000000`.

---

## 3. Verbatim Verification Outputs

### `lean/scripts/AxiomAudit.lean` (5/5 True Standard Three)
```text
=== AxiomAudit.lean (rc=0, 3.08s, 2421.6 MiB) ===
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `lean/Kepler/Spec.lean` (4/4 True Standard Three)
```text
=== Kepler/Spec.lean (rc=0, 1.24s, 1508.8 MiB) ===
'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `python3 scripts/check_antipatterns.py` (0 violations)
```text
=== Kepler Static Antipattern Guard (708 tracked lean/Kepler/**/*.lean files) ===
[PASS] Zero forbidden trust tokens (sorry/admit/native_decide/axiom/unsafe/implemented_by/@[extern): 0 violations
[PASS] Zero stray `-/` inside line comments or string literals: 0 violations
[PASS] No new proof blocks with >=3 `all_goals`: 0 violations (grandfathered baseline: 15 blocks across 10 files)
[PASS] No new large computable list defs (>=80L without `noncomputable def`): 0 violations (grandfathered baseline: 2 archive files)
[PASS] No new tracked files > 2,000 LOC: 0 violations (grandfathered baseline: 6 / 6 files)
[PASS] Zero author-local paths in lean/Kepler, codegen, and live scripts: 0 violations

ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)
```

### `python3 scripts/materialize_certs.py --all --verify-only` (2170/2170 across 24 families)
```text
=== SHA-256 Manifest Verification (24 families, scope: ALL manifest entries) ===
[PASS] graphs_static_peel_s7        170/170 OK  (codegen/static_peel/manifest_tri_quad_static_s7.sha256)
[PASS] graphs_static_peel_hex_s7    119/119 OK  (codegen/static_peel/manifest_hex_static_s7.sha256)
[PASS] graphs_static_peel_pent_s7   240/240 OK  (codegen/static_peel/manifest_pent_static_s7.sha256)
[PASS] lp_densecore_s7              282/282 OK  (codegen/lp_densecore/manifest_dense_s7.sha256)
[PASS] nli_has140                   18/18 OK  (codegen/nli_has140/manifest_has140.sha256)
[PASS] nli_has140_has1              15/15 OK  (codegen/nli_has140/manifest_has140_has1.sha256)
[PASS] nli_t11_direct               122/122 OK  (codegen/nli_t11_direct/manifest_t11_direct.sha256)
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

MATERIALIZE/VERIFY PASS: 2170/2170 files verified 100% SHA-256 OK across 24 families (0 skipped, 0.1s)
```

### Patch & Hygiene Checks
- `git -C /tmp/stage5-v437-rss-tail apply --check --reverse .../patch.diff`: **PASS (`rc = 0`)**
- `git -C ~/repos/kepler-conjecture-lean4 apply --check .../patch.diff`: **PASS (`rc = 0`)**
- `python3 scripts/check_acceptance_targets.py`: **CHECK PASS (`0` FAIL; `Kepler.Final` = `2847`, `Kepler.Spec` = `2848`)**
- Symlinks in `/tmp/stage5-v437-rss-tail`: **0**
- Symlinks in `~/c17_backup/lane_snapshots/stage5-v437-rss-tail-diet`: **0**
