# Lane B1 — Wave 2 Delivery (`post4-b1-wave2-text-mathlib-coefun`)

- **Base Commit**: `93143025549937478d2e2d856d8d6279caaed15f` (`v4.36.0 + module + 5-pillar`, B1 Wave 1 landed)
- **Isolated Workspace**: `/tmp/post4-b1-wave2/` (0 symlinks; left intact with fresh `.olean`/`.olean.private`/`.olean.server` artifacts for fast orchestrator sync)
- **Strict File Ownership**: 23 files modified, **100% inside `lean/Kepler/Text/**` and `lean/Kepler/Geom/**`** (`+118 / -42` LOC); zero overlap with `LP/`, `Graphs/`, `Nli/`, `lakefile.toml`, or `scripts/`.
- **Patch Check**: `git apply --check patch.diff` against main repo HEAD `931430255` → `PATCH_CHECK_OK`.

---

## 1. Blanket `import Mathlib` Elimination (All 7 Non-`LocalAuto*` Files in `Kepler/Text/`)

All 7 standalone blanket `public import Mathlib` lines in `Kepler/Text/` were completely eliminated. In every case, the module's existing `Kepler.*` imports already supplied all required Mathlib declarations and tactics — zero replacement `Mathlib.*` imports were needed, and all downstream consumers (including `LP`, `Nli`, `Graphs`, `Text.Capstone`, `Assembly`, `Final`, `Spec`) recompiled with `rc = 0`.

| # | Module | Imports (Before → After) | Wall Time (Before → After) | Delta | Notes |
|---:|---|---:|---:|---:|---|
| 1 | `Kepler.Text.Local.PentHexDirect.LegacyUtils` | 2 → 1 | 9.17s → 7.73s | -1.44s (-15.7%) | Verified 6 downstream consumers (`LegacyUtilsCompat`, `PentHexDirect.Root`, `LpModelSatXYapexIvt`, `LpGeoIneq106`, `TaumMonoBridge`, `JejtvgbDirect`) |
| 2 | `Kepler.Text.Fan.AzimBridge` | 6 → 5 | 4.49s → 4.28s | -0.21s (-4.7%) | Verified `LpGeoSplitFan`, `FullySurroundedSlice`, `OrbitPerimeter`, `TameLp.Part01` |
| 3 | `Kepler.Text.Packing.Upfzbzm` | 7 → 6 | 8.31s → 7.27s | -1.04s (-12.5%) | Also removed `instCoeFunSet436`; verified `PackConcl` |
| 4 | `Kepler.Text.Packing.Grutoti.BisectorRegion` | 7 → 6 | 11.35s → 10.28s | -1.07s (-9.4%) | Also removed `instCoeFunSet436`; verified full `Grutoti/*` + `Reuhady` |
| 5 | `Kepler.Text.Local.PolarFan.OrbitPerimeter` | 9 → 8 | 9.16s → 8.72s | -0.44s (-4.8%) | Verified `CircularLunar`, `PolarPerimeter` |
| 6 | `Kepler.Text.Packing.Ox3q1h.Defs` | 10 → 9 | 14.58s → 12.40s | -2.18s (-15.0%) | Also added `/-!` docstring; verified full `Ox3q1h/*` chain + `PackingAuto25` + `CloseAll230` + `NliOx` |
| 7 | `Kepler.Text.Packing.QzyzmjcKizhltl` | 8 → 7 | 13.28s → 10.41s | -2.87s (-21.6%) | Also removed `instCoeFunSet436` and deduplicated `p16q_volume_ball_real` / `p16_volume_ball_real` |
| | **Total (7 files)** | **49 → 42** | **70.34s → 61.09s** | **-9.25s (-13.2%)** | **Remaining blanket `Mathlib` in `Text/` = ONLY `LocalAuto{2,3,4,5,10}` (5 files for Wave 4)** |

### Internal Duplicate Cleanup in `QzyzmjcKizhltl.lean`
- Unified the earlier duplicate `p16q_volume_ball_real` (lines 149–156) and later identical `p16_volume_ball_real` (lines 1156–1163) into a single `private theorem p16_volume_ball_real` at line 151, updating its two call sites (lines 332, 732) and deleting the duplicate body.

---

## 2. Removal of `instCoeFunSet436` Mechanical v4.36.0 Shims (8 → 0)

All **8** occurrences of `private instance instCoeFunSet436 : CoeFun (Set α) (fun _ => α → Prop) := ⟨Set.Mem⟩` across `Kepler/Text/**` and `Kepler/Geom/**` were removed (all 8 were dead v4.32→v4.36 migration leftovers requiring zero call-site rewrites):

1. `lean/Kepler/Text/Local/LocalAuto1.lean`
2. `lean/Kepler/Text/Packing/Grutoti/BisectorRegion.lean`
3. `lean/Kepler/Text/Packing/Grutoti/RegionCover.lean`
4. `lean/Kepler/Text/Packing/Grutoti/CapWedgeVol.lean`
5. `lean/Kepler/Text/Packing/Grutoti/PivotCell.lean`
6. `lean/Kepler/Text/Packing/Grutoti/Capstone.lean`
7. `lean/Kepler/Text/Packing/QzyzmjcKizhltl.lean`
8. `lean/Kepler/Text/Packing/Upfzbzm.lean`

Verification: `rg -n "instCoeFunSet436" lean/Kepler/Text lean/Kepler/Geom` → **0 occurrences**.

*(Note for future De-Auto waves: two separately named local instances remain in oversized `PackingAuto*` files outside this target — `local instance instCoeFunSet` in `PackingAuto15.lean:168` and `local instance instCoeFunSet18` in `PackingAuto18.lean:251`.)*

---

## 3. Module Docstring Polish (`/-!`)

Added concise, accurate English `/-!` module docstrings to all **12** files lacking them:
- **`lean/Kepler/Text/Packing/Ox3q1h/*.lean` (0/9 → 9/9)**:
  - `Defs.lean`, `LeafRank.lean`, `LeafOrder.lean`, `CellWedge.lean`, `WedgePrep.lean`, `CellDomain.lean`, `OxMerge.lean`, `ZtgSpine.lean`, `RealModel.lean`
- **`lean/Kepler/Geom/*.lean` (7/10 → 10/10)**:
  - `Aff.lean`, `Coplanar.lean`, `SectorArea.lean`

---

## 4. Full Compilation & Verification Results (Lean `v4.36.0`, 5-Slot Guarded)

### Recompiled Modified + Downstream Modules (All `rc = 0`)
- Modified files (23/23): `Geom.{Aff,Coplanar,SectorArea}`, `LocalAuto1`, `PentHexDirect.LegacyUtils`, `Fan.AzimBridge`, `PolarFan.OrbitPerimeter`, `Grutoti.{BisectorRegion,RegionCover,CapWedgeVol,PivotCell,Capstone}`, `QzyzmjcKizhltl`, `Upfzbzm`, `Ox3q1h.{Defs,LeafRank,LeafOrder,CellWedge,WedgePrep,CellDomain,OxMerge,ZtgSpine,RealModel}`
- Direct & transitive downstream consumers verified:
  - `Kepler.Text.Local.LegacyUtilsCompat` (2.87s), `Kepler.Text.Local.PentHexDirect.Root` (2.13s), `Kepler.LP.GeoCore.LpModelSatXYapexIvt` (2.23s), `Kepler.LP.GeoCore.LpGeoIneq106` (29.09s), `Kepler.Nli.Certs.Kc.TaumMonoBridge` (10.06s), `Kepler.Text.Local.JejtvgbDirect` (1.80s)
  - `Kepler.Text.Packing.Reuhady` (3.00s), `Kepler.Text.Packing.PackingAuto25` (1.79s), `Kepler.Text.Packing.PackConcl` (2.20s), `Kepler.Nli.Certs.OxCompact.Masters.CloseAll230` (67.64s), `Kepler.Nli.Assembly.NliOx` (4.41s)
  - `Kepler.Text.Local.PolarFan.CircularLunar` (10.02s), `Kepler.Text.Local.PolarPerimeter` (46.23s), `Kepler.Text.Local.FullySurroundedSlice` (5.59s), `Kepler.LP.GeoCore.LpGeoSplitFan` (3.69s), `Kepler.Text.Local.TameLp.{Part01,Part02,Root}` (16.90s / 11.56s / 3.38s)
- Top-level acceptance targets:
  - `Kepler.Text.Capstone`: OK (15.76s)
  - `Kepler.Nli.Assembly.Nli`: OK (5.58s)
  - `Kepler.Assembly`: OK (6.59s)
  - `Kepler.Final`: OK (4.13s)
  - `Kepler.Spec`: OK (4.17s)

### `lean/scripts/AxiomAudit.lean` (5/5 True Standard Three)
```text
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
[check] /tmp/post4-b1-wave2/lean/scripts/AxiomAudit.lean rc=0 wall=10.75s
```

### `lean/Kepler/Spec.lean` (4/4 True Standard Three)
```text
'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
[check] /tmp/post4-b1-wave2/lean/Kepler/Spec.lean rc=0 wall=4.33s
```

### `python3 scripts/check_antipatterns.py`
```text
=== Kepler Static Antipattern Guard (805 tracked lean/Kepler/**/*.lean files) ===
[PASS] Zero forbidden trust tokens (sorry/admit/native_decide/axiom/unsafe/implemented_by/@[extern): 0 violations
[PASS] Zero stray `-/` inside line comments or string literals: 0 violations
[PASS] No new proof blocks with >=3 `all_goals`: 0 violations (grandfathered baseline: 23 blocks across 14 files)
[PASS] No new large computable list defs (>=80L without `noncomputable def`): 0 violations (grandfathered baseline: 2 archive files)
[PASS] No new tracked files > 2,000 LOC: 0 violations (grandfathered baseline: 35 / 35 files)
[PASS] Zero author-local paths in lean/Kepler, codegen, and live scripts: 0 violations

ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)
```
