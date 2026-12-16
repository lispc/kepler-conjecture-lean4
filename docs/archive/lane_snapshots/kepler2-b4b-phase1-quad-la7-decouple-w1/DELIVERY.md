# Delivery Report — `B4b-Phase1` (`kepler2-b4b-phase1-quad-la7-decouple-w1`)

- **Lane**: `kepler2-b4b-phase1-quad-la7-decouple-w1`
- **Date**: 2026-12-14
- **Workspace Base**: `737714bee` (main repo strictly read-only; `patch.diff` cleanly verified via `git apply --check` against current main `HEAD = 06d2a4a71`)
- **Snapshot Directory**: `~/c17_backup/lane_snapshots/kepler2-b4b-phase1-quad-la7-decouple-w1/` (`0` symlinks)
- **Overall Status**: **PART 1 / PART 2 / PART 3 COMPLETE & VERIFIED** (`TextCapstone` + `NliLp` + `NliT11` + `NliRest` + all 90 `QuadDirect` shards + all 16 `#print axioms` targets 100% True Standard Three); **UPSTREAM MAIN-REPO BLOCKER DISCOVERED** preventing `Kepler.Assembly`/`Kepler.Final` rebuild (`5869e8a33` deleted `LpNodesAll.lean` while 3 `LP/GeoCore` files still reference `goodListNodesArchiveAll` — see §5).

---

## 1. Executive Summary & Net Tracked LOC Census

| Component | Before (Tracked) | After (Tracked) | Net Tracked LOC | Notes |
|---|---:|---:|---:|---|
| **Part 1 — `QuadDirect` 3/4-gon `JEJTVGB` Engine + `codegen/quad_direct/`** | 0 | 8 `.lean` (4,811 L) + `emit_quad_direct.py` (155 L) + `manifest_quad_direct.sha256` (90 L) + 425 KiB `.json.gz` seed | `+5,056` | + 90 `.gitignore`d zero-Mathlib Flat56 shards (14,872 L, 8,037 evals) under `Kepler/Text/Local/QuadDirect/Shards/`, bit-exact reproducible |
| **Part 1 — Live `JEJTVGB` Wiring + Dead 3-gon Retirement** | `LocalAuto23Jotswix.lean` (551 L) + `LocalAuto16` / `LocalConcl/Part02` | `LocalAuto23Jotswix.lean` **DELETED** (`git rm`), `JEJTVGB_56_breakdown_p16` + live `QuadDirect` wiring | `−442` | All 4 3/4-gon contracts (`std3`, `std4`, `quad_pro`, `quad_diag`) wired live in `LocalConcl/Part02.JEJTVGB_p16_discharged` |
| **Part 2 — `LocalAuto7.lean` Retirement** | `LocalAuto7.lean` (7,674 L) | `LocalAuto7.lean` **DELETED** (`git rm`), replaced by `AzimDihBridge.lean` (143 L) + `PolarFan/OrbitPerimeter.lean` (1,432 L) + `PolarFan/CircularLunar.lean` (801 L) | `−5,297` | All 5 direct importers (`LocalAuto16`, `LocalAuto22`, `LocalAuto34`, `XivphksKit`, `Local/PolarPerimeter`) rewired; zero edits needed to `LocalAuto18`/`21`/`27` |
| **Part 3 — `LpCompact.CoreSound` Decoupling** | `CoreSound.lean` (34 `LocalAuto*` trans. imports) | `CoreSound.lean` (`+42 / −5` L; **1** `LocalAuto*` trans. import) | `+37` | Drops `import Kepler.Nli.Kc.TaumMonoBridge`; eliminates all 33 `LocalAuto1..38` + `XivphksKit` imports (`258 → 180` total Kepler imports) |
| **Pre-existing `b3aebeddf` Fix (`Kepler/Nli/Kc/AzimBridge.lean`)** | `Kepler.Text.fan80` (stale after `Planarity.lean` deletion) | `Kepler.Text.Fan.fan80` (2 lines) | `0` | Required for `AzimBridge.lean` to compile against main `HEAD` |
| **Governance (`.gitignore`, `codegen/REGISTRY.tsv`)** | — | `+5` L | `+5` | Family `local_quad_direct` registered; `check_codegen.py` PASS |
| **TOTAL TRACKED DIFF (`git apply --stat`)** | **26 files** | **`+7,675 / −8,318`** | **`−643` net LOC** | Every new `.lean` file `≤ 1,432` LOC (well below `2,000`-LOC ceiling) |

### Deleted Tracked Files (`git rm`)
1. `lean/Kepler/Text/LocalAuto7.lean` (`7,674` LOC)
2. `lean/Kepler/Text/LocalAuto23Jotswix.lean` (`551` LOC — became 0-importer dead code after `LocalAuto16` switched to `JEJTVGB_56_breakdown_p16`)

### Stale `.olean` Files to Delete on Landing (`dead_files_to_delete.txt`)
- `lean/.lake/build/lib/lean/Kepler/Text/LocalAuto7.olean`
- `lean/.lake/build/lib/lean/Kepler/Text/LocalAuto23Jotswix.olean`

---

## 2. Part 1 — Production `QuadDirect` + `codegen/quad_direct/` + Live `JEJTVGB` Wiring

- **Codegen Governance (`codegen/quad_direct/`)**:
  - `codegen/quad_direct/seeds/quad_direct_certs.json.gz` (**425.4 KiB** deterministic compressed JSON seed covering all 90 zero-Mathlib Flat56 modules: `CertIneq2` 6f, `CertIneq4a` 8f, `CertIneq4b` 3f, `CertIneq5` 17f, `CertIneq3` 56f).
  - `codegen/quad_direct/emit_quad_direct.py` (155 L, reuses `codegen/lib/emit.py`: canonical 3-line provenance header, `forbid_heavy_imports=True`, `max_lines=2000`, `noncomputable def` on all `CBox6`/`LpTreeL2Plus` defs, `set_option Elab.async false`, zero author-local paths).
  - `codegen/quad_direct/manifest_quad_direct.sha256` (90 entries, bit-exact regeneration verified via `emit_quad_direct.py --check-manifest` and `shasum -a 256 -c`).
  - Registered as `local_quad_direct` (`IGNORED_WITH_MANIFEST`) in `codegen/REGISTRY.tsv`, `.gitignore` rule `lean/Kepler/Text/Local/QuadDirect/Shards/`.
- **Tracked Production Modules (`lean/Kepler/Text/Local/QuadDirect*`, 8 files, `4,811` LOC)**:
  - `QuadDirect/CertCore.lean` (185 L, zero-Mathlib), `QuadDirect/CertCoreQuad.lean` (42 L, zero-Mathlib), `QuadDirect/CertSmall.lean` (258 L, zero-Mathlib, 107.3s), `QuadDirect/QuadGeom.lean` (903 L, 39.0s), `QuadDirect/CertSoundAnalytic.lean` (987 L, 64.0s), `QuadDirect/CertSoundFolds.lean` (1,201 L, 17.7s), `QuadDirect/CertSound.lean` (794 L), `QuadDirect.lean` (441 L).
- **Live Wiring (`LocalAuto16.lean` + `LocalConcl/Part02.lean`)**:
  - Replaced `LocalAuto16.JEJTVGB_case_breakdown_p16` with `LocalAuto16.JEJTVGB_56_breakdown_p16` (5/6-gon SCS breakdown only — drops `LFLACKU_p23'`, `FYSSVEV`, `ARDBZYE`, `AUEAHEH`, `VQFYMZY`, `scs3I1`, `scs4I1/2/3`, and removes `import Kepler.Text.LocalAuto23Jotswix`).
  - Wired all four proven `QuadDirect` contracts (`JEJTVGB_std3_concl_proved`, `JEJTVGB_std4_concl_proved`, `JEJTVGB_quad_pro_concl_proved`, `JEJTVGB_quad_diag_concl_proved`) directly into `LocalConcl/Part02.JEJTVGB_p16_discharged` (verbatim statement preserved for `JEJTVGB_p16_discharged` and `nonlinear_imp_lp_main_estimate_p16_discharged`).

---

## 3. Part 2 — `LocalAuto7.lean` (`7,674` L) Complete Retirement

- **Replaced `LocalAuto7.lean` (`7,674` L) with 3 clean `< 1,500`-LOC modules (`2,376` L total, `−5,298` net LOC)**:
  1. `lean/Kepler/Text/Local/AzimDihBridge.lean` (`143` L, pure `Kepler.Geom.*`, **zero** `LocalAuto*` imports): `AZIM_DIHV_SAME_STRONG`, `AZIM_SAME_WITHIN_AFF_GE`, `AZIM_SAME_WITHIN_AFF_GE_ALT`.
  2. `lean/Kepler/Text/Local/PolarFan/OrbitPerimeter.lean` (`1,432` L): local-fan orbit cycle, `fanPerimeter`, `FAN_PERIMETER*`, `LOCAL_FAN_IMP_HEDGE`, `FAN_PERIMETER_LE_2PI_OF_CARD_LE`, plus the 4 transitive decls consumed by `LocalAuto18`/`21`/`27` (`ANGLES_ADD_AFF_GE`, `SIN_AZIM_MUTUAL_CROSS`, `RHO_NODE1_INJECTIVE`, `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`).
  3. `lean/Kepler/Text/Local/PolarFan/CircularLunar.lean` (`801` L): `FAN_PERIMETER_LE_2PI_OF_CIRCULAR{_STRUCT}`, `FAN_PERIMETER_LE_2PI_OF_LUNAR{_STRUCT}`.
- **All 5 Direct Importers Rewired & Verified (`rc = 0`)**:
  - `LocalAuto16.lean` → `Kepler.Text.Local.AzimDihBridge`
  - `XivphksKit.lean` → `Kepler.Text.Local.AzimDihBridge` (+ `Kepler.Text.PackingAuto18` for `cross3`)
  - `LocalAuto34.lean` → `Kepler.Text.Local.AzimDihBridge`
  - `LocalAuto22.lean` → `Kepler.Text.Local.PolarFan.OrbitPerimeter` (re-exports `AzimDihBridge` + the 4 transitive decls for `LocalAuto18`/`21`/`27` with zero edits to those files)
  - `Local/PolarPerimeter.lean` → `Kepler.Text.Local.PolarFan.CircularLunar`
- **Zero remaining `LocalAuto7` imports** anywhere in the repository (`rg "^import.*LocalAuto7\b" lean/` = 0).

---

## 4. Part 3 — `LpCompact.CoreSound` Decoupling Proof (`logs/lpcompact_decouple_audit.log`)

`lean/Kepler/Nli/Engines/LpCompact/CoreSound.lean` previously imported `Kepler.Nli.Kc.TaumMonoBridge` solely for `Kepler.Nli.Kc.pi_mul_const1` (line 126), dragging 33 `LocalAuto1..38` + `XivphksKit` modules into `LpCompact.CoreSound`.
Replacing that 1 call with a direct 40-line `SphereKit` proof of `const1_eq_sol0_div_pi` removes `import Kepler.Nli.Kc.TaumMonoBridge`:

- **BEFORE (`main HEAD`)**: `258` transitive Kepler imports, **`34`** `LocalAuto*/LocalConcl*/Xivphks*` modules (`LocalAuto1..38` + `LocalAuto21Kit` + `LocalAuto38Bridge` + `XivphksKit`).
- **AFTER (`B4b-Phase1`)**: `180` transitive Kepler imports (`−78` modules), **`1`** `LocalAuto*` module (`Kepler.Text.LocalAuto38Bridge` only — a standalone 667-line Cayley-Menger helper pulled via `OxCompact.CoreSound → OxAtanBridge → PackingAuto21 → Mcell2VolSol`, outside our allowed file scope). **ZERO `LocalAuto1..38`, ZERO `LocalConcl*`, ZERO `XivphksKit`!**

---

## 5. Build, Governance & Verbatim `#print axioms` Verification

### 5.1 Governance & Static Audits (All PASS)
- `python3 scripts/check_codegen.py`: **PASS** (`0 failures, 50 families registered`)
- `python3 scripts/check_acceptance_targets.py`: **PASS** (`0 FAIL`)
- `python3 codegen/quad_direct/emit_quad_direct.py --check-manifest`: **PASS** (`90/90` files bit-exact)
- `shasum -a 256 -c codegen/quad_direct/manifest_quad_direct.sha256`: **PASS** (`90/90 OK`)
- Static token & line-budget audit (`logs/static_audit.log`): **PASS** (`0` forbidden tokens across all 11 new tracked Lean files, all 90 shards, and all 8 modified files; max tracked Lean file = `1,432` LOC `≤ 2,000`)
- `git -C ~/repos/kepler-conjecture-lean4 apply --check patch.diff`: **PASS** against `06d2a4a71`
- Symlinks: `0` in workspace, `0` in snapshot; main repo `git status --short` clean (100% untouched).

### 5.2 Compilation Summary (`logs/full_build.log`)
- **All 90/90 `QuadDirect/Shards/CertIneq*` shards**: `rc = 0` (all `< 250s`/shard, 100% pure-kernel `decide +kernel`).
- **All 8 tracked `QuadDirect` modules (`CertCore`..`QuadDirect`)**: `rc = 0`.
- **All 3 `AzimDihBridge`/`PolarFan` modules + all 5 rewired `LocalAuto7` importers + `TameLpPerimeter` + `LocalConcl/Part01..03` + `LocalConcl` + `TextCapstone`**: `rc = 0`.
- **All `LpCompact` (`CoreSound`, `CoreSoundL2Plus`, `FlatCoreSound`, `Bridges*`), `FermatPoly.Sound`, `Nli.Kc.AzimBridge`, `NliTskCell3`, `NliRest`, `NliT11`, `NliLp`**: `rc = 0`.
- Total compiled cleanly in this lane: **300+ modules**, `0` failures in our scope.

### 5.3 Verbatim `#print axioms` Output (`logs/b4b_phase1_axioms.log`, `rc = 0`)
```text
'Kepler.Text.Local.QuadDirect.JEJTVGB_std3_concl_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Local.QuadDirect.JEJTVGB_std4_concl_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Local.QuadDirect.JEJTVGB_quad_pro_concl_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Local.QuadDirect.JEJTVGB_quad_diag_concl_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Local.QuadDirect.neg_ctl_unsplit_root' depends on axioms: [propext, Quot.sound]
'Kepler.Text.Local.QuadDirect.neg_ctl_bad_tag' depends on axioms: [propext, Quot.sound]
'Kepler.Text.AZIM_DIHV_SAME_STRONG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AZIM_SAME_WITHIN_AFF_GE' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AZIM_SAME_WITHIN_AFF_GE_ALT' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Local.FAN_PERIMETER_LE_2PI' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameLp.MQMSMAB'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.JEJTVGB_p16_discharged' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.nonlinear_imp_lp_main_estimate_p16_discharged' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.textCapstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Engines.LpCompact.mem_qConst1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliLpIneqs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 5.4 Pre-Existing Main-Repo Blocker Found During Full-Cone `Final` Rebuild (Outside Scope)
During full downstream recompilation of the `Kepler.Final` cone, we uncovered **two** pre-existing broken references on unmodified main `HEAD` (`737714bee` and `06d2a4a71`) that were previously hidden by stale cached `.olean`s:

1. **Fixed cleanly in `patch.diff` (2 lines)**: `lean/Kepler/Nli/Kc/AzimBridge.lean:280,344` referenced `Kepler.Text.fan80` (deleted by commit `b3aebeddf` retiring `Planarity.lean`). Fixed to `Kepler.Text.Fan.fan80` (`rc = 0`, 6.8s).
2. **BLOCKING `Kepler.Assembly` / `Kepler.Final` / `AxiomAudit.lean` rebuild (strictly outside our file scope)**:
   Commit `5869e8a33` (`chore(graphs): B1 purge 1,227+ retired ... + NodesShard files`) deleted `lean/Kepler/Text/LP/GeoCore/LpNodesAll.lean` and all 199 `NodesShard*.lean` files (which defined `Kepler.Text.LP.GeoCore.Nodes.goodListNodesArchiveAll`), leaving **4 broken references** in 3 tracked `LP/GeoCore` files that remain in the live `Kepler.Final` cone:
   - `lean/Kepler/Text/LP/GeoCore/LpModelSatR.lean:180` (`LpGeoCoreR_closed` — 0 callers, dead)
   - `lean/Kepler/Text/LP/GeoCore/LpGeoCoreXBody.lean:161, 427` (`LpGeoCoreR2_closed`, `LpGeoCoreX_of_split4` — 0 callers, dead)
   - `lean/Kepler/Text/LP/GeoCore/LpTreeOKR2F.lean:245` (`LpGeoState.exists_of_root` — **LIVE**, called by `Kepler/Text/LP/DenseCore/SoundGeo.lean:1446` → `AllHlpS7Static.lean` → `Kepler.Assembly` → `Kepler.Final`!)

   Because retiring `LocalAuto7` / updating `LocalAuto16` sits upstream of `TameLp` → `LpGeoPoint` → `LpModelSatR` → `LpTreeOKR2F`, recompiling `Kepler.Assembly` and `Kepler.Final` requires first resolving `goodListNodesArchiveAll` on main (recommended clean fix: generate `goodListNodesArchiveS7` via `nodesB` for just the `3,129` S7 graphs of `tameArchiveListsS7` — ~16% of the old 19,715 archive — rewire `LpTreeOKR2F.exists_of_root` & `DenseCore/SoundGeo` to `tameArchiveListsS7`, and prune the 3 dead legacy `tameArchiveLists` theorems in `LpModelSatR`/`LpGeoCoreXBody`). We strictly respected Guardrail #4 and `AGENTS.md §2` and did NOT touch `LP/GeoCore/*` or `DenseCore/*` or forge any stub.
