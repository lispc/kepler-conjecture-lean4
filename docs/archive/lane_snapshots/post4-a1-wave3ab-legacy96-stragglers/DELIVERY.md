# Post-Stage-4 Lane A1 Wave 3ab (`post4-a1-wave3ab-legacy96-stragglers`) — Delivery Report

- **Base Commit**: `154c6034e` (Lean `v4.36.0` Release + `module` system + `FlatCoreV2` + `FermatPoly` v2)
- **Workspace**: `/tmp/post4-a1-wave3ab/` (intact, `0` symlinks, all 132 rebuilt modules have fresh `.olean`/`.olean.server`/`.olean.private`)
- **Snapshot**: `~/c17_backup/lane_snapshots/post4-a1-wave3ab-legacy96-stragglers/` (`0` symlinks)
- **Main Repo**: `~/repos/kepler-conjecture-lean4` (100% read-only / untouched)
- **Trust Status**: **True Standard Three (`[propext, Classical.choice, Quot.sound]`)** — 5/5 `AxiomAudit.lean`, 4/4 `Kepler/Spec.lean`, 7/7 `leanchecker`, 0 antipattern violations, 2,169/2,169 manifest SHA-256 OK, 0 statement changes.

---

## 1. Executive Summary — Before vs After

| Sub-group | Modules | Before CPU·h | After CPU·h | Delta CPU·h | Speedup | Peak RSS Before → After |
|---|---:|---:|---:|---:|---:|---:|
| **1. `Nli/Masters/Shards/`** (`RM2_Wing_*`, `RM1_M2D*`, `RM2_M2D*` + `RM1_M2D_Lo_Tree` micro-batch) | 56 | `1.1720` (`4,219s`) | `0.1424` (`512.51s`) | **`-1.0296`** | **`8.23×`** | `5,175.5` → **`1,825.9 MiB`** |
| **2a. `Nli/Certs/OxCompact/Masters/Shards/` `M2D_*`** (32 shards + 9 trees → Direct+Packed `SJet2`) | 41 | `0.4200` (`1,512s`) | `0.0268` (`96.31s`) | **`-0.3932`** | **`15.70×`** | `2,410.0` → **`705.6 MiB`** |
| **2b. `Nli/Certs/OxCompact/Masters/Shards/` `Wing_*_Tree`** (6 trees, `PlainTreeBatch` RSS micro-batch) | 6 | `0.0104` (`37.49s`) | `0.0114` (`41.05s`) | `+0.0010` | `0.91×` | **`4,451.6` → `1,928.5 MiB`** (`-2.46 GiB`!) |
| **3a. `W6` Shards** (`W6_Qitnpea` `499.5→58.5s`, `W6_Wt0` `409.0→25.9s`, `W6_Wt1` `371.5→26.8s`) | 3 | `0.3556` (`1,280.0s`) | `0.0309` (`111.19s`) | **`-0.3247`** | **`11.51×`** | `2,500+` → **`1,737.1 MiB`** |
| **3b. `W5bClose.lean`** (12 bare `nlinarith` hotspots → `nlinarith only`/`linarith only`/`mul_le_mul`) | 1 | `0.0981` (`353.0s`; `360.1s` w1) | `0.0130` (`46.82s`) | **`-0.0851`** (`-0.0870` w1) | **`7.54×`** | `2,730.9` → **`2,587.0 MiB`** |
| **4. New Engine / Soundness Modules** (`+5` modules, zero `FlatCoreV2` edits) | +5 | `0.0000` | `0.0128` (`45.96s`) | `+0.0128` | — | — → **`1,957.0 MiB`** |
| **Subtotal (All Migrated Shards + `W5bClose` + New Engines)** | **112** | **`2.0561`** | **`0.2373`** | **`-1.8188`** | **`8.66×`** | **`5,175.5` → `2,587.0 MiB`** |
| **5. Modified Callers / Bridges** (`MasterCommon`, `MasterM1..4`, `CloseAll230`, `RM1_RestQ6`, `RM2_RestHQB0`, `W6Close`) | 9 | `0.1307` (`470.64s`) | `0.1438` (`517.74s`) | `+0.0131` | `0.91×` | `3,328.4` → **`3,327.3 MiB`** |
| **TOTAL NET OWNED SCOPE** | **121** | **`2.1868`** | **`0.3811`** | **`-1.8057`** | **`5.74×`** | **`5,175.5` → `3,327.3 MiB` (`3.25 GiB`)** |
| **6. Rebuilt Downstream Closure** (`NliLp`, `NliOx`, `CloseW1B`, `CloseW0A2`, `CloseW0`, `NliRest`, `NliTskCell3`, `Nli`, `Assembly`, `Final`, `Spec`) | 11 | `0.0577` (`207.82s`) | `0.0590` (`212.29s`) | `+0.0012` | — | `3,953.4` → **`2,607.4 MiB`** |

- **Overall Peak RSS across all 132 rebuilt modules**: **`3,327.3 MiB` (`3.25 GiB`)** in `Kepler.Nli.Masters.RM2_RestHQB0` — **strictly `< 3.5 GiB`**!
- **Key RSS Wins**:
  - `Wing_QH_H_merged_d2_hi_Tree`: **`4,451.6 MiB` → `1,928.5 MiB`** (`-2,523.1 MiB`, `14.86s`)
  - `Wing_QH_H_merged_d2_lo_Tree`: **`4,168.5 MiB` → `1,278.5 MiB`** (`-2,890.0 MiB`, `13.91s`)
  - `RM1_M2D_Lo_Tree`: **`5,175.5 MiB` → `1,825.9 MiB`** (`-3,349.6 MiB`, `16.11s`)
- **Key Per-Shard Wall Wins**:
  - `W6_Qitnpea`: **`499.47s` → `58.49s`** (`8.54×` faster, `1,737.1 MiB`)
  - `W6_Wt0`: **`408.99s` → `25.86s`** (`15.82×` faster, `665.3 MiB`)
  - `W6_Wt1`: **`371.50s` → `26.84s`** (`13.84×` faster, `698.8 MiB`)
  - `W5bClose.lean`: **`353.00s` → `46.82s`** (`7.54×` faster, `2,587.0 MiB`)
  - `RM2_Wing_H_HH_B0_S00..S08`: **`~180s` → `~28.3s` each** (`6.4×` faster, `1,008 MiB`)
  - `OxCompact` `M2D_*` & `Masters` `RM1_M2D*`: **`~45–55s` → `~3.3–3.8s` each** (`~15×` faster, `459 MiB`)

---

## 2. Tracked File Inventory & Module Count Delta

- **Module Count Delta**: **`+5` new tracked `.lean` modules** (`0` deleted, `0` new materialized shards — all 106 modified shards are `.gitignore`d materialized outputs):
  - All 5 new modules are in the `Kepler.Final` / `Kepler.Spec` import closure (orchestrator note: increment `EXPECTED_FINAL_CLOSURE` and `EXPECTED_SPEC_CLOSURE` by **`+5`** on landing; we did NOT touch `scripts/**`).
  - Zero edits to `lean/Kepler/Nli/Engines/LpCompact/FlatCore*` or any file outside the 6 owned directories.

### Added Tracked Files (5, all `< 2,000` LOC, `0` blanket `import Mathlib`)
1. `lean/Kepler/Nli/Certs/OxCompact/Masters/PJet2Flat56Core.lean` (`503` LOC, zero-Mathlib): direct+packed 2D `SJet2` (`FlatCoreV2` `SI` `2^-56`) engine `checkLeaf2DBatchFlat56`.
2. `lean/Kepler/Nli/Certs/OxCompact/Masters/PJet2Flat56Sound.lean` (`1,113` LOC): kernel-checked soundness `oxCorner2D_gt_poly_flat56` (exact drop-in for `oxCorner2D_gt_poly`).
3. `lean/Kepler/Nli/Certs/OxCompact/Masters/PlainTreeBatch.lean` (`38` LOC, zero-Mathlib): `checkPlainTree_node_eq` micro-batching helper for `Wing_*_Tree`.
4. `lean/Kepler/Nli/Certs/Tier1Diet/W64b5b/W6Flat56Core.lean` (`416` LOC, zero-Mathlib): `checkQitBatchFlat56` (`W6_Qitnpea`), pure-`Nat`/shift `2^-56` `siMatanPt56`/`sMatanJet56` (reusing `FlatCoreV2`'s 1-step `atanLoNonNeg56`/`atanHiNonNeg56`), and direct 3D `SJet56` `evalWtFlat56`/`checkWtTreeFlat56` (`W6_Wt0`, `W6_Wt1`).
5. `lean/Kepler/Nli/Certs/Tier1Diet/W64b5b/W6Flat56Sound.lean` (`1,426` LOC): kernel-checked soundness `oxDebt_pos_of_qitFlat56` and `checkWtTreeFlat56_sound`.

### Modified Tracked Files (15)
- `codegen/nli_masters/emit_rm1_rm2.py`
- `codegen/nli_masters/manifest_nli_masters.sha256`
- `codegen/nli_ox_4masters/emit_ox_4masters.py`
- `codegen/nli_ox_4masters/manifest_ox_4masters.sha256`
- `codegen/nli_tier1_w64b5b/emit_w6.py`
- `codegen/nli_tier1_w64b5b/manifest_tier1_w64b5b.sha256`
- `lean/Kepler/Nli/Certs/OxCompact/Masters/MasterCommon.lean`
- `lean/Kepler/Nli/Certs/OxCompact/Masters/MasterM1.lean`
- `lean/Kepler/Nli/Certs/OxCompact/Masters/MasterM2.lean`
- `lean/Kepler/Nli/Certs/OxCompact/Masters/MasterM3.lean`
- `lean/Kepler/Nli/Certs/OxCompact/Masters/MasterM4.lean`
- `lean/Kepler/Nli/Certs/Tier1Diet/W64b5b/W5bClose.lean`
- `lean/Kepler/Nli/Certs/Tier1Diet/W64b5b/W6Close.lean`
- `lean/Kepler/Nli/Masters/RM1_RestQ6.lean`
- `lean/Kepler/Nli/Masters/RM2_RestHQB0.lean`

### Deleted Tracked Files
- None (`0`).

---

## 3. Verbatim Verification Gate Outputs

### 3.1 `lean/scripts/AxiomAudit.lean` (5/5 True Standard Three)
```text
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.2 `lean/Kepler/Spec.lean` (4/4 True Standard Three)
```text
'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.3 `python3 scripts/check_antipatterns.py` (0 Violations)
```text
=== Kepler Static Antipattern Guard (711 tracked lean/Kepler/**/*.lean files) ===
[PASS] Zero forbidden trust tokens (sorry/admit/native_decide/axiom/unsafe/implemented_by/@[extern): 0 violations
[PASS] Zero stray `-/` inside line comments or string literals: 0 violations
[PASS] No new proof blocks with >=3 `all_goals`: 0 violations (grandfathered baseline: 16 blocks across 11 files)
[PASS] No new large computable list defs (>=80L without `noncomputable def`): 0 violations (grandfathered baseline: 2 archive files)
[PASS] No new tracked files > 2,000 LOC: 0 violations (grandfathered baseline: 13 / 13 files)
[PASS] Zero author-local paths in lean/Kepler, codegen, and live scripts: 0 violations

ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)
```

### 3.4 `python3 scripts/materialize_certs.py --all --verify-only` (2,169/2,169 SHA-256 OK)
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

MATERIALIZE/VERIFY PASS: 2169/2169 files verified 100% SHA-256 OK across 24 families (0 skipped, 0.4s)
```

### 3.5 `leanchecker` Verification (7/7 PASS)
```text
=== leanchecker Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W6_Qitnpea ===
  PASS Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W6_Qitnpea (rc=0)
=== leanchecker Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_S01 ===
  PASS Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_S01 (rc=0)
=== leanchecker Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W6_Wt1 ===
  PASS Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W6_Wt1 (rc=0)
=== leanchecker Kepler.Nli.Certs.Tier1Diet.W64b5b.W5bClose ===
  PASS Kepler.Nli.Certs.Tier1Diet.W64b5b.W5bClose (rc=0)
=== leanchecker Kepler.Nli.Certs.OxCompact.Masters.PJet2Flat56Sound ===
  PASS Kepler.Nli.Certs.OxCompact.Masters.PJet2Flat56Sound (rc=0)
=== leanchecker Kepler.Nli.Certs.Tier1Diet.W64b5b.W6Flat56Sound ===
  PASS Kepler.Nli.Certs.Tier1Diet.W64b5b.W6Flat56Sound (rc=0)
=== leanchecker Kepler.Nli.Certs.OxCompact.Masters.PlainTreeBatch ===
  PASS Kepler.Nli.Certs.OxCompact.Masters.PlainTreeBatch (rc=0)
```

### 3.6 Patch & Symlink Integrity
- `git -C /tmp/post4-a1-wave3ab apply --check --reverse patch.diff` → **OK**
- `git -C ~/repos/kepler-conjecture-lean4 apply --check patch.diff` → **OK**
- `find /tmp/post4-a1-wave3ab -type l | wc -l` = **`0`**
- `find ~/c17_backup/lane_snapshots/post4-a1-wave3ab-legacy96-stragglers -type l | wc -l` = **`0`**
