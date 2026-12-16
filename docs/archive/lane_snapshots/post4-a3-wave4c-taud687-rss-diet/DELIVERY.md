# Delivery Report — Post-Stage-4 Lane A3 Wave 4c (`post4-a3-wave4c-taud687-rss-diet`)

- **Base Commit**: `154c6034e` (`v4.36.0` Release + `module` system + `FlatCoreV2` + `FermatPoly` v2)
- **Workspace** (left intact with fresh `.olean`/`.olean.server`/`.olean.private`, `0` symlinks): `/tmp/post4-a3-wave4c/`
- **Snapshot** (`0` symlinks): `~/c17_backup/lane_snapshots/post4-a3-wave4c-taud687-rss-diet/`
  - `patch.diff` (double-sided `a/... b/...`, `0` `.gitignore`d materialized shards, `git apply --check --reverse` PASS)
  - `w4c_timings.tsv` (all 54 rebuilt modules through `Kepler.Final` & `Kepler.Spec`, all `rc = 0`)
  - `DELIVERY.md` (this report)
- **Trust Status**: **True Standard Three** (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`@[extern`, 0 theorem statement changes, 0 antipattern violations.

---

## 1. Before vs After Summary (CPU·h & Peak RSS)

| Target | Baseline Wall / CPU·h | After Wall / CPU·h | CPU·h Delta | Baseline Peak RSS (`lean`) | After Peak RSS (`lean`) | After Peak RSS (`leanchecker`) | Target Met? |
|---|---:|---:|---:|---:|---:|---:|:---:|
| **1. `T11Direct.CertTaud687S0..S12`** *(13 shards)* | `~1,332s` (`0.370 CPU·h`) | **`134.36s` (`0.0373 CPU·h`)** *(+ `CertTaud687Core` `0.32s`)* | **`-0.333 CPU·h`** *(~9.9× faster)* | `> 3.5 GiB` *(unreduced `10¹¹` `by decide`)* | **`1,836.6 MiB` (`1.79 GiB`)** | **`1,958.7 MiB` (`1.91 GiB`)** *(top-4 shards)* | **YES** (`< 0.05 CPU·h`) |
| **1b. `T11Direct.CertTaud134S0..S4`** *(5 shards, bonus via shared `gen_a2c.py`)* | `by decide` *(without `+kernel`)* | **`37.30s` (`0.0104 CPU·h`)** | *(included in `gen_a2c.py`)* | — | **`1,741.0 MiB` (`1.70 GiB`)** | — | **YES** |
| **2. `Backport3.IxpotpaFlat56Cert`** | `113.75s` (`0.0316 CPU·h`) | **`36.59s` (`0.0102 CPU·h`)** | **`-0.021 CPU·h`** *(3.1× faster)* | `6,199.8 MiB` (`6.05 GiB`) | **`765.9 MiB` (`0.75 GiB`)** | **`760.7 MiB` (`0.74 GiB`)** | **YES** (`< 2.0 GiB`, 8.1× drop) |
| **3. `LpCompact.CloseW1Helpers`** | `137.98s` (`0.0383 CPU·h`) | **`33.19s` (`0.0092 CPU·h`)** | **`-0.029 CPU·h`** *(4.2× faster)* | `6,940.6 MiB` (`6.78 GiB`) | **`3,026.0 MiB` (`2.96 GiB`)** | **`2,967.6 MiB` (`2.90 GiB`)** | **YES** (`< 3.2 GiB` & `< 60s`) |
| **4. `RestCompact.CloseW0C2`** | `166.20s` (`0.0462 CPU·h`) | **`5.00s` (`0.0014 CPU·h`)** | **`-0.045 CPU·h`** *(33.2× faster)* | `4,343.6 MiB` (`4.24 GiB`) | **`1,763.5 MiB` (`1.72 GiB`)** | **`2,614.9 MiB` (`2.55 GiB`)** | **YES** (`< 3.2 GiB` & `< 60s`) |
| **Total (Targets 1–4)** | **`0.486 CPU·h`** | **`0.058 CPU·h`** | **`-0.428 CPU·h`** *(8.4× faster)* | **`6,940.6 MiB` (`6.78 GiB`)** | **`3,026.0 MiB` (`2.96 GiB`)** | **`2,967.6 MiB` (`2.90 GiB`)** | **ALL TARGETS MET** |

### `leanchecker` Verification Table (All `< 3.0 GiB`, All `rc = 0`)

| Module | `leanchecker` Wall (s) | `leanchecker` Peak RSS (MiB) | Peak RSS (GiB) | `rc` |
|---|---:|---:|---:|:---:|
| `Kepler.Nli.Certs.Backport3.IxpotpaFlat56Cert` | `42.23` | `760.7` | `0.74` | `0` |
| `Kepler.Nli.Certs.LpCompact.CloseW1Helpers` | `5.63` | `2,967.6` | `2.90` | `0` |
| `Kepler.Nli.Certs.RestCompact.CloseW0C2` | `3.54` | `2,614.9` | `2.55` | `0` |
| `Kepler.Nli.Certs.T11Direct.CertTaud687S6` *(slowest shard)* | `13.77` | `1,958.7` | `1.91` | `0` |
| `Kepler.Nli.Certs.T11Direct.CertTaud687S4` *(2nd slowest)* | `12.29` | `1,858.2` | `1.81` | `0` |
| `Kepler.Nli.Certs.T11Direct.CertTaud687S11` *(highest RSS shard)* | `9.89` | `1,955.7` | `1.91` | `0` |
| `Kepler.Nli.Certs.T11Direct.CertTaud687S12` *(3rd slowest / 2nd RSS)* | `12.83` | `1,953.7` | `1.91` | `0` |

---

## 2. Engineering Summary by Target

1. **`T11Direct.CertTaud687S0..S12` (+ `CertTaud134S0..S4`)**:
   - Naive `by decide +kernel` on original `BernBoxCore.checkLeaf` still took `18–21s` / `3.1–4.5 GiB` per 2-leaf shard due to `2^d` `Expr` thunk duplication and nested `ubElevateN` calls.
   - Emitted a tiny (`130`-line) zero-Mathlib materialized module `lean/Kepler/Nli/Certs/T11Direct/CertTaud687Core.lean` from `codegen/nli_t11_direct/gen_a2c.py` implementing a specialized outside-in 4D Bernstein matrix-dot checker (`check4Spec` / `checkLeafFast4` / `checkBoxTreeFast4`, zero `ubElevateN`), keeping `BernBoxCore.lean` **100% untouched** (avoiding invalidation of 200+ downstream `LP.DenseCore` / `StaticPeel` / `Tier1Diet` / `Backport3` modules!).
   - Updated `gen_a2c.py` to rescale leaf weights into equivalent reduced power-basis weights (`rescale_tree_weights` with `gcd`), eliminating the `10¹¹` unreduced weights and switching all `Taud{134,687}Polys` and `CertTaud{134,687}S*` theorems to `by decide +kernel`.
   - Proved `checkBoxTreeFast4_sound` in `lean/Kepler/Nli/Certs/T11Direct/CloseA2c.lean` (`1,094` LOC) and wired both `mainEstimate_1347067436_proved` and `mainEstimate_6877738680_proved` to it.
2. **`Backport3.IxpotpaFlat56Cert`**:
   - Updated `codegen/nli_backport3/emit_ixpotpa_flat56.py` to micro-batch `IxpotpaFlat56Cert.lean` (`MAX_BATCH_LEAVES = 6` eval leaves per private `by decide +kernel` sub-theorem, joined via private `check_bisect` into the exact same 4 public `cert_m{0,1}_z{0,1}` theorems; `616` LOC).
   - Peak RSS dropped `6,199.8 MiB → 765.9 MiB` (`760.7 MiB` in `leanchecker`), an **8.1× reduction**.
3. **`LpCompact.CloseW1Helpers.lean`**:
   - Switched the 3 `deltaX_pos_of_allCornersDeltaXZ` calls (24 args) from `(by decide)` to `(by decide +kernel)`.
   - Replaced bare `nlinarith` calls in `abs_t_lt_one_252` with targeted `nlinarith only [...]`.
   - Factored the degree-19 9-variable `ring` identity `hsym45` in `hasDerivAt_taum_simplex_second_deriv` by `(rho y1, rho y2, rho y3)` and `x_i = y_i^2` into 3 small degree-5..7 identities combined via `linear_combination`.
   - Kept single file (`1,414` LOC, 0 downstream changes): `137.98s / 6,940.6 MiB → 33.19s / 3,026.0 MiB` (`2,967.6 MiB` in `leanchecker`).
4. **`RestCompact.CloseW0C2.lean`**:
   - Replaced ~1,050 inline `norm_num`s, ~450 `linarith`s, and 8× `rcases` explosions with `decide +kernel` `boxOK_of_bool`, `boxLmOK_of_bool`, `tBox_mem_of_sub`, `qr_pin2`, `bnd_*` helpers, and 12 standalone `private theorem band_{0011,1001}_*` helpers.
   - Kept single file (`582` LOC, 0 downstream changes): `166.20s / 4,343.6 MiB → 5.00s / 1,763.5 MiB` (`2,614.9 MiB` in `leanchecker`).
5. **`Tier1Diet.LpTaumClose.lean` (Bonus Quick Check — Left Untouched)**:
   - Already below the `< 3.5 GiB` RSS bar (`3,372.4 MiB = 3.29 GiB`).
   - `lean/Kepler/Nli/Certs/Tier1Diet/LpTaumClose.lean` is SHA-256-pinned in `codegen/nli_tier1_diet/manifest_tier1_diet.sha256` (line 68), which is outside Wave 4c's strict file ownership list. Editing it without touching `manifest_tier1_diet.sha256` would break `materialize_certs.py --all --verify-only`.
   - **Diagnosis for any follow-up lane owning `manifest_tier1_diet.sha256`**: (a) `lp1611_delta_gt33` (lines 79–82) invokes `deltaX_gt_of_allCorners` with 8× `(by decide)` without `+kernel`; (b) `lp5429_G_nonneg_5d` (lines 724–728) uses a 5-line `all_goals` cascade generating 16+ branches; (c) 6 independent LP whales share one `1,864`-line file importing 24 `L2Lp_*` cert modules plus repetitive `fin_cases i <;> dsimp/simp/norm_num/linarith` box membership checks (same pattern as `CloseW0C2`). Replacing `(by decide)` → `(by decide +kernel)` and adding a `decide +kernel` box-membership helper (just like `CloseW0C2`) would cut `195s → ~40s`.

---

## 3. Exact File & Module Count Delta

### Tracked Files Modified (7 modified, 0 added, 0 deleted)
- `codegen/nli_backport3/emit_ixpotpa_flat56.py`
- `codegen/nli_backport3/manifest_backport3.sha256`
- `codegen/nli_t11_direct/gen_a2c.py`
- `codegen/nli_t11_direct/manifest_t11_direct.sha256`
- `lean/Kepler/Nli/Certs/LpCompact/CloseW1Helpers.lean` (`1,414` LOC, `0` blanket `import Mathlib`)
- `lean/Kepler/Nli/Certs/RestCompact/CloseW0C2.lean` (`582` LOC, `0` blanket `import Mathlib`)
- `lean/Kepler/Nli/Certs/T11Direct/CloseA2c.lean` (`1,094` LOC, `0` blanket `import Mathlib`)

### `.gitignore`d Materialized Files Added / Re-emitted
- **Added (+1 materialized module)**: `lean/Kepler/Nli/Certs/T11Direct/CertTaud687Core.lean` (`130` LOC, zero-Mathlib, registered in `codegen/nli_t11_direct/manifest_t11_direct.sha256`)
- **Re-emitted**: `Taud134Polys.lean`, `CertTaud134S0..S4.lean`, `CertTaud134All.lean`, `Taud687Polys.lean`, `CertTaud687S0..S12.lean`, `CertTaud687All.lean`, `IxpotpaFlat56Cert.lean`

### Module Closure Count Delta (for Orchestrator Update of `scripts/check_acceptance_targets.py`)
- `EXPECTED_FINAL_CLOSURE`: `2843 → 2844` (**`+1`**, solely `Kepler.Nli.Certs.T11Direct.CertTaud687Core`)
- `EXPECTED_SPEC_CLOSURE`: `2844 → 2845` (**`+1`**, solely `Kepler.Nli.Certs.T11Direct.CertTaud687Core`)
- Total affected modules in `Final + Spec` closure: **54** (all 54 freshly compiled in `/tmp/post4-a3-wave4c/` with `rc = 0`, max RSS `3,026.0 MiB`).

---

## 4. Verbatim Verification Outputs

### 4.1 `lean/scripts/AxiomAudit.lean` (5/5 True Standard Three)
```text
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.2 `lean/Kepler/Spec.lean` (4/4 True Standard Three)
```text
'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.3 `leanchecker` Peak RSS Verification (7/7 PASS, All `< 3.0 GiB`)
```text
CHECK	Kepler.Nli.Certs.Backport3.IxpotpaFlat56Cert	42.23	760.7	0
CHECK	Kepler.Nli.Certs.LpCompact.CloseW1Helpers	5.63	2967.6	0
CHECK	Kepler.Nli.Certs.RestCompact.CloseW0C2	3.54	2614.9	0
CHECK	Kepler.Nli.Certs.T11Direct.CertTaud687S6	13.77	1958.7	0
CHECK	Kepler.Nli.Certs.T11Direct.CertTaud687S4	12.29	1858.2	0
CHECK	Kepler.Nli.Certs.T11Direct.CertTaud687S11	9.89	1955.7	0
CHECK	Kepler.Nli.Certs.T11Direct.CertTaud687S12	12.83	1953.7	0
```

### 4.4 `python3 scripts/check_antipatterns.py` (0 Violations)
```text
=== Kepler Static Antipattern Guard (706 tracked lean/Kepler/**/*.lean files) ===
[PASS] Zero forbidden trust tokens (sorry/admit/native_decide/axiom/unsafe/implemented_by/@[extern): 0 violations
[PASS] Zero stray `-/` inside line comments or string literals: 0 violations
[PASS] No new proof blocks with >=3 `all_goals`: 0 violations (grandfathered baseline: 16 blocks across 11 files)
[PASS] No new large computable list defs (>=80L without `noncomputable def`): 0 violations (grandfathered baseline: 2 archive files)
[PASS] No new tracked files > 2,000 LOC: 0 violations (grandfathered baseline: 13 / 13 files)
[PASS] Zero author-local paths in lean/Kepler, codegen, and live scripts: 0 violations

ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)
```

### 4.5 `python3 scripts/materialize_certs.py --all --verify-only` (2170/2170 OK)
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

MATERIALIZE/VERIFY PASS: 2170/2170 files verified 100% SHA-256 OK across 24 families (0 skipped, 0.3s)
```
