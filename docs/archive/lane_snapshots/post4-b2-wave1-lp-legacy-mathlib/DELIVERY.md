# Delivery Report — Lane B2 (`post4-b2-wave1-lp-legacy-mathlib`)

- **Base HEAD**: `106e5d4dd30b474e301dd3a70423b8346da0b2c9` (`v4.36.0 + module + 5-pillar`)
- **Isolated Workspace (left intact for fast `.olean` sync)**: `/tmp/post4-b2-wave1/` (`0` symlinks)
- **Snapshot Directory**: `~/c17_backup/lane_snapshots/post4-b2-wave1-lp-legacy-mathlib/` (`0` symlinks)
- **Patch**: `patch.diff` (`108` tracked files changed, `+15,859 / -17,175` lines; strict ownership: `lean/Kepler/LP/**` excl. `DenseCore/Fleet/**`, plus `lean/lakefile.toml` only)

---

## 1. 100% Retirement of `lean/Kepler/LP/Legacy/` (20 → 15 Clean Semantic Modules)

> **Count Note**: Scout B's `inventory-lp-legacy.tsv` maps all 20 legacy files via 5 two-file merges to **15** target modules (`4 Model + 5 Tables + 4 Farkas + 1 TreeCoverBridge + 1 GeoCore/U2FaceSplit = 15`; Scout B's prose summed `4+5+4+2` as `14`). All 15 target destinations from `inventory-lp-legacy.tsv` are followed verbatim, preserving Lean `v4.36.0` `module` headers, namespaces (`Kepler.Text.LP.G5`, `LpSparseCheck`, `LpPackedCheck`, `Kepler.LP`, `Kepler.Text.LP`), and exact public signatures.

| # | Legacy File(s) Retired (20 files) | Target Destination (15 files) | New LOC | Notes |
|---:|---|---|---:|---|
| 1 | `LpSemKit` + `LpSemKitX` | `lean/Kepler/LP/Model/SemKit.lean` | 373 | Merged cleanly (0 name overlap) |
| 2 | `LpSemFamX` | `lean/Kepler/LP/Model/Families.lean` | 1,456 | Stripped 2 `#print axioms` |
| 3 | `LpSemR` | `lean/Kepler/LP/Model/RealSem.lean` | 222 | Added minimal `Mathlib.Data.Real.Archimedean` + `Mathlib.Data.Rat.Cast.Lemmas` |
| 4 | `LpFamIdx` + `LpFamIdxRecon` | `lean/Kepler/LP/Model/FamIndex.lean` | 292 | Merged cleanly (cycle-free); stripped 5 `#print axioms` |
| 5 | `LpLitP3` | `lean/Kepler/LP/Tables/LitRowsP3.lean` | 2,169 | Stripped 2 `#print axioms` |
| 6 | `LpLitP4` | `lean/Kepler/LP/Tables/LitRowsP4.lean` | 2,169 | Stripped 2 `#print axioms` |
| 7 | `LpLitP5` | `lean/Kepler/LP/Tables/LitRowsP5.lean` | 2,169 | Stripped 2 `#print axioms` |
| 8 | `LpLitP6` | `lean/Kepler/LP/Tables/LitRowsP6.lean` | 2,169 | Stripped 2 `#print axioms` |
| 9 | `LpLitP7` | `lean/Kepler/LP/Tables/LitRowsP7.lean` | 2,169 | Stripped 2 `#print axioms` |
| 10 | `LpSoundR` | `lean/Kepler/LP/Farkas/ColMajorRealSound.lean` | 675 | Added minimal `Mathlib.Basic.Real.Basic` + `Mathlib.Tactic.Linarith` |
| 11 | `LpSparseCheck` + `LpPackedCheck` | `lean/Kepler/LP/Farkas/PackedCheck.lean` | 447 | Merged cleanly (`LpSparseCheck` + `LpPackedCheck` namespaces) |
| 12 | `LpCoreX` + `LpTermB` | `lean/Kepler/LP/Farkas/TermB.lean` | 453 | Merged cleanly |
| 13 | `LpTermBBound` + `LpPackedEq` | `lean/Kepler/LP/Farkas/TermBound.lean` | 663 | Merged cleanly (cycle-free) |
| 14 | `LpBridgeFix` | `lean/Kepler/LP/TreeCoverBridge.lean` | 235 | Stripped 10 `#print axioms` |
| 15 | `LpU2Asm` | `lean/Kepler/LP/GeoCore/U2FaceSplit.lean` | 168 | Stripped 3 `#print axioms` |

### External Tracked Callers Updated (8/8 inside `lean/Kepler/LP/`)
1. `lean/Kepler/LP/GeoCore/LpGeoPoint.lean`: `Kepler.LP.Legacy.LpFamIdx` → `Kepler.LP.Model.FamIndex`
2. `lean/Kepler/LP/GeoCore/LpModelSatR.lean`: `Kepler.LP.Legacy.LpBridgeFix` → `Kepler.LP.TreeCoverBridge`
3. `lean/Kepler/LP/GeoCore/LpRealConstBounds.lean`: `Kepler.LP.Legacy.LpSemR` → `Kepler.LP.Model.RealSem`
4. `lean/Kepler/LP/GeoCore/LpSplitListComb.lean`: `Kepler.LP.Legacy.LpU2Asm` → `Kepler.LP.GeoCore.U2FaceSplit`
5. `lean/Kepler/LP/GeoCore/LpTermBoundReal.lean`: `Kepler.LP.Legacy.LpTermBBound` → `Kepler.LP.Farkas.TermBound`
6. `lean/Kepler/LP/GeoCore/LpTreeOKR2F.lean`: `Kepler.LP.Legacy.LpPackedEq` → `Kepler.LP.Farkas.TermBound`
7. `lean/Kepler/LP/M05/PinKit.lean`: `Kepler.LP.Legacy.LpPackedCheck` → `Kepler.LP.Farkas.PackedCheck`
8. `lean/Kepler/LP/M3/M3CheckSoundBase.lean`: `Kepler.LP.Legacy.LpTermB` → `Kepler.LP.Farkas.TermB`

- **`lean/Kepler/LP/Legacy/`**: **0** files remaining; **0** references to `LP.Legacy` anywhere in `lean/Kepler/`.
- **`lean/lakefile.toml`**: Removed `KeplerLegacyRoots` library block and updated `KeplerAcceptance` (`4,360`) / `KeplerSpec` (`4,361`) closure comments.
- *(Out-of-ownership note: 31 non-live top-level legacy probe files `lean/Lp*.lean` and `lean/U2Probe.lean` outside `lean/Kepler/` still reference `Kepler.LP.Legacy.*` and were left untouched per ownership boundaries.)*

---

## 2. Elimination of Both Blanket `import Mathlib*` Files in `Kepler/LP/` (2 → 0)

- **`lean/Kepler/LP/Cert.lean`**: Replaced `public import Mathlib` with 6 targeted imports (`Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Algebra.BigOperators.Ring.Finset`, `Mathlib.Algebra.Order.BigOperators.Group.Finset`, `Mathlib.Algebra.Order.Field.Rat`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`).
  - Direct downstream modules that previously relied on `Cert`'s transitive blanket `Mathlib` received their exact minimal imports: `ColMajor.lean` (`+Mathlib.Data.List.GetD`), `LPRecipeG5Bridge.lean` (`+Mathlib.Algebra.Order.Floor.Ring`, `+Mathlib.Data.Rat.Floor`, `+Mathlib.Tactic.Linarith`), `Farkas/ColMajorRealSound.lean` (`+Mathlib.Basic.Real.Basic`, `+Mathlib.Tactic.Linarith`), `Model/RealSem.lean` (`+Mathlib.Data.Real.Archimedean`, `+Mathlib.Data.Rat.Cast.Lemmas`).
- **`lean/Kepler/LP/DenseCore/SoundTree.lean`**: Replaced `public import Mathlib.Tactic` with 5 targeted imports (`Mathlib.Basic.Real.Basic`, `Mathlib.Tactic.IntervalCases`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`) and a 1-line `simp only` adjustment in `PNTree8.eval_empty`.

### `leanchecker` Peak RSS & Wall-Time Comparison (Before vs After)

| Module | Before Wall | After Wall | Before Peak RSS | After Peak RSS | RSS Delta |
|---|---:|---:|---:|---:|---:|
| `Kepler.LP.Cert` | 24.99 s | **4.15 s** | 4,934.3 MiB | **1,234.5 MiB** | **-3,699.8 MiB (-75.0%)** |
| `Kepler.LP.LPCert` | 4.19 s | **2.72 s** | 4,936.8 MiB | **1,240.1 MiB** | **-3,696.7 MiB (-74.9%)** |
| `Kepler.LP.DenseCore.SoundTree` | 3.32 s | **3.24 s** | 2,445.0 MiB | **1,206.8 MiB** | **-1,238.2 MiB (-50.6%)** |
| `Kepler.Assembly` | 10.31 s | 14.94 s | 6,371.8 MiB | 6,372.2 MiB | +0.4 MiB (dominated by Text Mathlib imports) |
| `Kepler.Final` *(post-edit check)* | — | 5.54 s | — | 6,328.7 MiB | `rc = 0` |
| `Kepler.Spec` *(post-edit check)* | — | 5.51 s | — | 6,328.9 MiB | `rc = 0` |

---

## 3. Dead `LP/GeoCore/` Orphans & Stray `#print axioms` Cleanup

- **Deleted 2 verified dead orphans** (`0` importers in `Final ∪ Spec`, `0` active codegen/script reads):
  - `lean/Kepler/LP/GeoCore/LpKcQ3NoHlpineq.lean` (439 LOC)
  - `lean/Kepler/LP/GeoCore/LpModelSatXM2split.lean` (223 LOC)
- **Intentionally Retained `lean/Kepler/LP/GeoCore/LpModelSatXM2d3.lean`** (3,903 LOC):
  - Verified actively read at runtime by `codegen/lp_densecore/gen_dense_fleet.py:245` (`load_d3_boxes`, owned by Lane A2).
  - Stripped its 4 stray `#print axioms` lines and verified `gen_dense_fleet.load_d3_boxes(Path("/tmp/post4-b2-wave1"))` still parses all **85** box entries cleanly.
- **Stray `#print axioms` stripped across `lean/Kepler/LP/**` (excl. `DenseCore/Fleet/**`)**:
  - **452** lines stripped across **64** non-Legacy LP files + **30** lines stripped across the retired Legacy modules (**482** lines total).
  - Verified **0** remaining `#print axioms` lines in `lean/Kepler/LP/**` (excluding `DenseCore/Fleet/**`).
  - Verified `Kepler.LP.StaticBridge.LpIneqProps` produces bit-for-bit identical `.olean` / `.olean.private` / `.olean.server` SHA-256 (`6c81e505...`) before vs after stripping its 5 `#print axioms` lines, so zero `Text`/`Nli` downstream modules were invalidated.

---

## 4. Orchestrator Reconciliation Notes (Untouched Scripts)

Per strict file ownership, `scripts/check_acceptance_targets.py` and `scripts/check_antipatterns.py` were NOT modified by this lane. On landing, reconcile:

1. **`scripts/check_acceptance_targets.py`**:
   - Update `EXPECTED_FINAL_CLOSURE = 4360` (was `4365`, `-5` from Legacy merges).
   - Update `EXPECTED_SPEC_CLOSURE = 4361` (was `4366`, `-5` from Legacy merges).
   - `Kepler.Text.Capstone` closure remains **615** (unchanged).
   - Replace the `KeplerLegacyRoots` check (lines 87–92) with a zero-legacy assertion (no `KeplerLegacyRoots` lib and 0 `Kepler.LP.Legacy.*` modules).
2. **`scripts/check_antipatterns.py`**:
   - Rename the 5 literal-table allowlist entries in **both** `GRANDFATHERED_OVER_2000_LOC` (lines 75–79) and `GRANDFATHERED_ALL_GOALS` (lines 94–98):
     - `lean/Kepler/LP/Legacy/LpLitP3.lean` → `lean/Kepler/LP/Tables/LitRowsP3.lean`
     - `lean/Kepler/LP/Legacy/LpLitP4.lean` → `lean/Kepler/LP/Tables/LitRowsP4.lean`
     - `lean/Kepler/LP/Legacy/LpLitP5.lean` → `lean/Kepler/LP/Tables/LitRowsP5.lean`
     - `lean/Kepler/LP/Legacy/LpLitP6.lean` → `lean/Kepler/LP/Tables/LitRowsP6.lean`
     - `lean/Kepler/LP/Legacy/LpLitP7.lean` → `lean/Kepler/LP/Tables/LitRowsP7.lean`
   - Retain `"lean/Kepler/LP/GeoCore/LpModelSatXM2d3.lean"` in `GRANDFATHERED_OVER_2000_LOC` (line 54) since it is retained for `gen_dense_fleet.py`.
   - With those 5 renames applied, `check_antipatterns.py` passes **6/6** checks with **0** violations (verified: 0 forbidden trust tokens, 0 stray `-/`, 0 new computable list defs, 0 author-local paths).

---

## 5. Compilation & True Standard Three Verification

- **Recompiled**: All **127** new/modified/downstream modules in topological order under single-slot `/tmp/lean_slot*.d` guard (`Cert`, `ColMajor`, `LPFarkas`, `LPCert`, `LPSchema`, `LPRecipeG5Bridge`, `LPCoverBridge`, `SoundTree`, `LpIneqProps`, `M05.PinKit`, all 15 consolidated Legacy modules, all downstream `GeoCore`/`M25`/`M3`/`DenseCore`/`StaticPeel` modules, 8 `DenseCore/Fleet/Waves/W*Sound` `.olean` wrappers without modifying any `Fleet` `.lean` source, `AllHlpS7Static`, `Kepler.Assembly`, `Kepler.Final`, `Kepler.Spec`) — **127/127 `rc = 0`**.
- **`lean/scripts/AxiomAudit.lean` (`rc = 0`, 5.38 s — 5/5 True Standard Three)**:
  ```text
  'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **`lean/Kepler/Spec.lean` (`rc = 0`, 4.08 s — 4/4 True Standard Three)**:
  ```text
  'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
