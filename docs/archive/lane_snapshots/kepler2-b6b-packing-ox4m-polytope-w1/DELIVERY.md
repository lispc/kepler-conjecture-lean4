# Lane Delivery: `kepler2-b6b-packing-ox4m-polytope-w1`

- **Baseline commit**: `4b43c8853`
- **Mission**: Shortcut Wave 2A — `Packing` `OXLZLEZ` 3q1h Collapse (`Target 2a`) + `Polytope`/`PackingAuto22` `B5`+Mathlib Diet (`Target 2b`)
- **Net LOC Reduction**: **`−22,165` LOC** (`42,404 → 20,239`, **−52.3%** across touched files; target was `−18k to −30k`)
  - **Target 2a (`OXLZLEZ` / 3q1h)**: `21,825 → 15,684` (**`−6,141` LOC**, −28.1%)
  - **Target 2b (`Polytope` + `PackingAuto22`)**: `20,513 → 4,491` (**`−16,022` LOC**, −78.1%)
  - **Root manifest (`lean/Kepler.lean`)**: `66 → 64` (**`−2` LOC**, removed deleted `PolyAuto3` & `PolyAuto5` imports)
- **Max single-file LOC (all 22 modified/new Lean files)**: **`1,956` LOC** (`Ox3q1h/RealModel.lean`) `≤ 2,000`
- **Max peak RSS (all 22 modified/new Lean files)**: **`5.75 GiB`** (`PackingAuto3.lean`) `≤ 6.00 GiB`
- **Verification**:
  - `Kepler.TextCapstone` → `Kepler.Nli.Assembly.Nli` → `Kepler.Assembly` → `Kepler.Final`: **`rc=0`**
  - `lean/scripts/AxiomAudit.lean`: **5/5** theorems = **`[propext, Classical.choice, Quot.sound]`** (zero `sorryAx`, zero `native_decide`)
  - `python3 scripts/check_acceptance_targets.py`: **`CHECK PASS（0 条 FAIL）`**
  - `python3 scripts/check_codegen.py`: **`CHECK-CODEGEN PASS (0 failures, 48 families registered)`**
  - Static audit: **0** `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`@[extern`/stray `-/`; **0** symlinks in workspace & snapshot; main repo strictly untouched (`git status --short` = 0 lines); `git apply --check patch.diff` = `rc=0` against `4b43c8853`.

---

## 1. Key Architectural Refactors

### Target 2b — `Polytope` + `PackingAuto22` (`−16,022` LOC, −78.1%)
- **Deleted 5 legacy monoliths (`−17,110` LOC)**: `PolyAuto3.lean` (`−1,839`), `PolyAuto5.lean` (`−943`), and `PackingAuto22/Part01..03.lean` (`−14,328`).
- **Slimmed `PolyAuto1.lean` (`370 → 23` L) & `PolyAuto7.lean` (`3,004 → 212` L)**: preserved exact live exports (`cyclicSet`, `CYCLIC_SET`, `affDim_p7`, `FaceOf_p7`, `EXPAND_EDGE_POLYTOPE`) with zero `PolyAuto3`/`PolyAuto5` imports.
- **Direct $S^2$ spherical Voronoi / polar-polytope proof (`lean/Kepler/Text/Packing/CountSpheres/*`, 7 clean files, `4,249` LOC total)**:
  - `Defs.lean` (600 L): exact verbatim public defs (`acs`, `arclength22`, `WAZLDCD_bank`, `packIneqDefAP22`) and spherical primitives.
  - `JensenArea.lean` (640 L): strict concavity / Jensen area lower bound on spherical polygons.
  - `PolarPolytope.lean` (434 L), `FacePolygon.lean` (907 L), `FaceWedge.lean` (881 L): polar polytope face structure, convex-polygon vertex ordering, and face-wedge solid-angle accounting.
  - `SphericalVoronoi.lean` (635 L): Carathéodory-separated solid-angle partition & Euler/Gauss-Bonnet face-sum identity.
  - `Assembly.lean` (152 L): direct assembly of verbatim `DLWCHEM_full` & `XULJEPR_full`.
- **`PackingAuto22.lean` (`29 → 7` L)**: thin re-export of `Kepler.Text.Packing.CountSpheres.Assembly`.

### Target 2a — `OXLZLEZ` / 3q1h Cluster (`−6,141` LOC, −28.1%)
- **`PackingAuto4.lean` (`2,391 → 875` L, `−1,516` L)**: dropped `import Kepler.Text.PackingAuto3` and pruned 131 dead declarations (`_p4` `OXLZLEZ2` duplicates and dead helpers), preserving all 18 external exports (`betaBump`, `MCELL1..4`, `SUM_BETA_BUMP_LEMMA`, `BOUND_BETA_BUMP`, etc.).
- **`PackingAuto3.lean` (`3,575 → 726` L, `−2,849` L)**: pruned dead `TARJJUW` lemmas and replaced the 3,028-line HOL `OXLZLEZ2` port with a direct ~450-line charge-redistribution + 4-case linear-inequality proof of `GRHIDFA_concl`, preserving all external exports (`weakly_saturated`, `periodic*`, `MOD_INJ1_ALT`, `CcV11`, `cc_*_v11`, `cc_eps`, `a_spine5`, `b_spine5`, `GRHIDFA_concl`).
- **`PackingAuto25` (`15,859 → 14,083` L, `−1,776` L)**:
  - Replaced the 3 legacy monoliths `PackingAuto25/Part01..03.lean` (`15,838` L) with 9 clean modular files under `lean/Kepler/Text/Packing/Ox3q1h/` (every file `≤ 1,956` LOC, `≤ 5.71 GiB` peak RSS) + a 6-line `PackingAuto25.lean` thin re-export.
  - Preserved exact defeq `ox3q1hP25` and all 10 external exports (`ox3q1hP25`, `gamma4fgcyP25`, `RADV2`, `DIST_IMP_UPS_X_POS`, `rad2YP25_sym23P25`, `rad2YP25_sym26P25`, `dihY_sym23P25`, `gamma4fgcy_sym23P25`, `gamma4fgcy_sym26`, `OXLZLEZ`).
  - Collapsed the 16 copy-pasted branches of `ztg4w1_main` into a single parameterized `leaf (i3 i4 i5 i6 : ℕ)` helper in `Ox3q1h/ZtgSpine.lean`, deduplicated `gamma4fgcy_sym26`, stripped stale worker-diary comments, and inlined the 6 `pkrm*` forwarding wrappers directly into `cc_real_model_data` in `Ox3q1h/RealModel.lean`.

---

## 2. Exact Before → After File / LOC / RSS / Compile-Time Table

### Target 2a (`OXLZLEZ` / 3q1h)

| File | Before LOC | After LOC | Delta | Compile Time | Peak RSS |
|---|---:|---:|---:|---:|---:|
| `lean/Kepler/Text/PackingAuto3.lean` | 3,575 | 726 | −2,849 | 32.4s | 5.75 GiB |
| `lean/Kepler/Text/PackingAuto4.lean` | 2,391 | 875 | −1,516 | 8.0s | 5.36 GiB |
| `lean/Kepler/Text/PackingAuto25.lean` | 21 | 6 | −15 | 3.9s | 5.17 GiB |
| `lean/Kepler/Text/PackingAuto25/Part01.lean` | 6,409 | 0 | −6,409 | — | — |
| `lean/Kepler/Text/PackingAuto25/Part02.lean` | 4,864 | 0 | −4,864 | — | — |
| `lean/Kepler/Text/PackingAuto25/Part03.lean` | 4,565 | 0 | −4,565 | — | — |
| `lean/Kepler/Text/Packing/Ox3q1h/Defs.lean` | 0 | 1,816 | +1,816 | 20.1s | 5.71 GiB |
| `lean/Kepler/Text/Packing/Ox3q1h/LeafRank.lean` | 0 | 1,595 | +1,595 | 11.3s | 5.47 GiB |
| `lean/Kepler/Text/Packing/Ox3q1h/LeafOrder.lean` | 0 | 1,352 | +1,352 | 10.0s | 5.44 GiB |
| `lean/Kepler/Text/Packing/Ox3q1h/CellWedge.lean` | 0 | 1,205 | +1,205 | 12.1s | 5.43 GiB |
| `lean/Kepler/Text/Packing/Ox3q1h/WedgePrep.lean` | 0 | 1,674 | +1,674 | 17.9s | 5.55 GiB |
| `lean/Kepler/Text/Packing/Ox3q1h/CellDomain.lean` | 0 | 1,388 | +1,388 | 15.9s | 5.49 GiB |
| `lean/Kepler/Text/Packing/Ox3q1h/OxMerge.lean` | 0 | 1,444 | +1,444 | 15.3s | 5.70 GiB |
| `lean/Kepler/Text/Packing/Ox3q1h/ZtgSpine.lean` | 0 | 1,647 | +1,647 | 15.5s | 5.58 GiB |
| `lean/Kepler/Text/Packing/Ox3q1h/RealModel.lean` | 0 | 1,956 | +1,956 | 32.8s | 5.62 GiB |
| **Subtotal (Target 2a)** | **21,825** | **15,684** | **−6,141** | | **max 5.75 GiB** |

### Target 2b (`Polytope` + `PackingAuto22`)

| File | Before LOC | After LOC | Delta | Compile Time | Peak RSS |
|---|---:|---:|---:|---:|---:|
| `lean/Kepler/Text/PolyAuto1.lean` | 370 | 23 | −347 | 9.1s | 2.33 GiB |
| `lean/Kepler/Text/PolyAuto3.lean` | 1,839 | 0 | −1,839 | — | — |
| `lean/Kepler/Text/PolyAuto5.lean` | 943 | 0 | −943 | — | — |
| `lean/Kepler/Text/PolyAuto7.lean` | 3,004 | 212 | −2,792 | 6.7s | 5.30 GiB |
| `lean/Kepler/Text/PackingAuto22.lean` | 29 | 7 | −22 | 3.7s | 5.14 GiB |
| `lean/Kepler/Text/PackingAuto22/Part01.lean` | 6,388 | 0 | −6,388 | — | — |
| `lean/Kepler/Text/PackingAuto22/Part02.lean` | 5,404 | 0 | −5,404 | — | — |
| `lean/Kepler/Text/PackingAuto22/Part03.lean` | 2,536 | 0 | −2,536 | — | — |
| `lean/Kepler/Text/Packing/CountSpheres/Defs.lean` | 0 | 600 | +600 | 15.5s | 5.46 GiB |
| `lean/Kepler/Text/Packing/CountSpheres/JensenArea.lean` | 0 | 640 | +640 | 41.1s | 5.47 GiB |
| `lean/Kepler/Text/Packing/CountSpheres/PolarPolytope.lean` | 0 | 434 | +434 | 9.2s | 5.36 GiB |
| `lean/Kepler/Text/Packing/CountSpheres/FacePolygon.lean` | 0 | 907 | +907 | 24.4s | 5.61 GiB |
| `lean/Kepler/Text/Packing/CountSpheres/FaceWedge.lean` | 0 | 881 | +881 | 13.5s | 5.46 GiB |
| `lean/Kepler/Text/Packing/CountSpheres/SphericalVoronoi.lean` | 0 | 635 | +635 | 9.4s | 5.38 GiB |
| `lean/Kepler/Text/Packing/CountSpheres/Assembly.lean` | 0 | 152 | +152 | 5.2s | 5.31 GiB |
| **Subtotal (Target 2b)** | **20,513** | **4,491** | **−16,022** | | **max 5.61 GiB** |

### Root Manifest & Grand Total

| File | Before LOC | After LOC | Delta |
|---|---:|---:|---:|
| `lean/Kepler.lean` | 66 | 64 | −2 |
| **GRAND TOTAL (31 files changed)** | **42,404** | **20,239** | **−22,165** |

---

## 3. End-to-End Downstream Verification

All direct external consumers of `{PolyAuto1, PolyAuto7, PackingAuto3, PackingAuto4, PackingAuto22, PackingAuto25}`, plus `Upfzbzm`, `QzyzmjcKizhltl`, `TextCapstone`, `Nli.Assembly.Nli`, `Assembly`, `Final`, and `AxiomAudit.lean`, were compiled sequentially (`--threads=1`, 5-slot lock) with `rc=0`:

| Module | Result | Time | Peak RSS |
|---|---|---:|---:|
| `lean/Kepler/Text/PackingAuto18.lean` | `rc=0` | 97.1s | 6.61 GiB |
| `lean/Kepler/Text/Packing/PA21/ConvexBisector.lean` | `rc=0` | 16.9s | 5.50 GiB |
| `lean/Kepler/Text/Packing/PackConcl.lean` | `rc=0` | 4.6s | 5.33 GiB |
| `lean/Kepler/Text/Packing/Upfzbzm.lean` | `rc=0` | 12.3s | 5.42 GiB |
| `lean/Kepler/Text/Packing/QzyzmjcKizhltl.lean` | `rc=0` | 18.6s | 5.52 GiB |
| `lean/Kepler/Text/LocalAuto2.lean` | `rc=0` | 13.1s | 5.43 GiB |
| `lean/Kepler/Text/LocalAuto14.lean` | `rc=0` | 63.1s | 6.00 GiB |
| `lean/Kepler/Text/Local/Vasyyau/VasArcKit.lean` | `rc=0` | 7.4s | 5.48 GiB |
| `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hLin46.lean` | `rc=0` | 17.6s | 5.49 GiB |
| `lean/Kepler/Nli/OxCompact/Masters/CloseAll230.lean` | `rc=0` | 131.1s | 6.50 GiB |
| `lean/Kepler/Nli/Assembly/NliOx.lean` | `rc=0` | 7.9s | 5.53 GiB |
| `lean/Kepler/Nli/Banks/Rest/FhbHybridBridge.lean` | `rc=0` | 7.0s | 5.40 GiB |
| `lean/Kepler/Nli/Kernels/Ztg/Trio/ZTGTrioSym.lean` | `rc=0` | 4.2s | 5.33 GiB |
| `lean/Kepler/Nli/Tier1Diet/IntervalTrans1D2DClose.lean` | `rc=0` | 44.6s | 5.78 GiB |
| `lean/Kepler/TextCapstone.lean` | `rc=0` | 22.4s | 5.90 GiB |
| `lean/Kepler/Nli/Assembly/Nli.lean` | `rc=0` | 7.8s | 6.26 GiB |
| `lean/Kepler/Assembly.lean` | `rc=0` | 10.2s | 7.78 GiB |
| `lean/Kepler/Final.lean` | `rc=0` | 5.9s | 7.72 GiB |
| `lean/scripts/AxiomAudit.lean` | `rc=0` | 5.4s | 7.54 GiB |

---

## 4. Verbatim `#print axioms` (`lean/scripts/AxiomAudit.lean`)

```text
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Snapshot Contents

Archived at `~/c17_backup/lane_snapshots/kepler2-b6b-packing-ox4m-polytope-w1/` (0 symlinks):
- `DELIVERY.md`: this report.
- `patch.diff`: clean unified diff (`a/lean/... b/lean/...`, `31 files changed, 18977 insertions(+), 41142 deletions(-)`) verified via `git apply --check` against `4b43c8853`.
- `oleans.tar.gz`: 30 new/recompiled `Kepler/Text/**` `.olean` files (strictly excludes `TextCapstone.olean`, `Assembly.olean`, `Final.olean`).
- `logs/`: all compile logs, `axiom_audit.log`, `static_audit.log`, `check_acceptance_targets.log`, `check_codegen.log`.
- `SHA256SUMS`: SHA-256 checksums for all files in the snapshot.
