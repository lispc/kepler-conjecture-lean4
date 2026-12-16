# Delivery Report — Lane B1 Wave 3 (`post4-b1-wave3-capstone-dartdeceq-polyauto7`)

**Base Commit**: `f93d22c13` (also verified zero-overlap / clean `--check` against main `d02808162`)  
**Toolchain**: Lean `v4.36.0` (`module` + 5-pillar layout, 5-slot `/tmp/lean_slot*.d` guarded single-file compilation)  
**Isolated Workspace (intact for fast `.olean` sync)**: `/tmp/post4-b1-wave3` (`0` symlinks)  
**File Ownership**: 100% strictly inside `lean/Kepler/Text/**` (zero edits to `Assembly.lean`, `LP/**`, `Graphs/**`, `Nli/**`, `lakefile.toml`, or `scripts/*`).

---

## 1. Summary of Completed Goals

### Goal 1 — Retire Last `Fan/*Auto*` File (`PolyAuto7.lean` → `PolytopeEdges.lean`)
- **Audit**: `rg -n "PolyAuto7" lean/Kepler` found **1** importer repo-wide (`lean/Kepler/Text/Packing/PackingAuto18.lean`, inside `Text/`) and **0** non-`Text` importers.
- **Disposition**:
  - `lean/Kepler/Text/Fan/Polytope.lean` is already `2,605` LOC (grandfathered `> 2,000` LOC, 448 transitive dependents). To avoid growing it past the ceiling or forcing a 448-module rebuild, `PolyAuto7.lean` was moved into a clean semantic sibling **`lean/Kepler/Text/Fan/PolytopeEdges.lean`** (`221` LOC) with an English `/-!` module doc, preserving exact `namespace Kepler.Text` and exact public exports (`affDim_p7`, `FaceOf_p7`, `EXPAND_EDGE_POLYTOPE`).
  - Rewired `lean/Kepler/Text/Packing/PackingAuto18.lean` to `public import Kepler.Text.Fan.PolytopeEdges` and updated its `EXPAND_EDGE_POLYTOPE` comments.
  - **Deleted** `lean/Kepler/Text/Fan/PolyAuto7.lean` (and its stale `.olean*` in `/tmp/post4-b1-wave3`). **0 `Fan/*Auto*` files remain.**

### Goal 2 — Eliminate `dartDecEq2` / `dartDecEq3` Local Instance Hacks Across `lean/Kepler/Text/**`
- **Root Cause**: `LocalAuto2.lean:100` (`dartDecEq2`) and `LocalAuto3.lean:100` (`dartDecEq3`) defined global priority-1000 `DecidableEq (V3 × V3)` instances as `Classical.decEq _`, clashing with `Fan.lean`'s canonical `instDecidableEqProd` (under `open Classical`) and forcing `@`-explicit re-tagging (`hypermap_toDart`, `hypermapOfFanTl`) and `attribute [-instance] dartDecEq3; attribute [local instance 0] dartDecEq2` hacks downstream.
- **Fix (100% compatible with untouched external files)**:
  - Unified both `dartDecEq2` (`LocalAuto2.lean`) and `dartDecEq3` (`LocalAuto3.lean`) to the canonical `fun a b => instDecidableEqProd a b` at **`priority := 0`**:
    ```lean
    noncomputable instance (priority := 0) dartDecEq2 : DecidableEq (V3 × V3) :=
      fun a b => instDecidableEqProd a b
    ```
    Now `dartDecEq2 =?= dartDecEq3 =?= fun a b => instDecidableEqProd a b` by `rfl`, and typeclass synthesis always picks `instDecidableEqProd` without clashing.
  - **Removed 100% of `dartDecEq2`/`dartDecEq3` workarounds across `lean/Kepler/Text/**`** (`41` workaround/annotation lines across 5 files → **`0` workarounds in `Text/`**):
    - `Capstone.lean`: removed `attribute [-instance] Kepler.Text.dartDecEq3` & `attribute [local instance 0] dartDecEq2` (`2 → 0`).
    - `Fan/AzimBridge.lean`: simplified `hypermap_toDart H := H`, `fanHyp`, `toDart_darts`, `Dih2k_toDart`, `exists_hypHyp_of_fan`, `Dih2k_of_dih2k_p3`, `dih2k_p3_of_Dih2k` and removed all `@Hypermap.* dartDecEq3` workarounds (`14 → 0`).
    - `Local/TameLp/Part01.lean`: simplified `hypermapOfFanTl V E hfan := hypermapOfFan 0 V E hfan`, `dartsTl_eq`/`edgeMapTl_eq`/`nodeMapTl_eq`/`faceMapTl_eq`, `SimpleTl`/`PlanarTl`/`ConnectedTl` (`15 → 0`).
    - `Local/TameLp/Part02.lean`: removed stale `dartDecEq2`/`dartDecEq3` instance notes (`3 → 0`).
    - `Local/FullySurroundedSlice.lean`: removed all `@Hypermap.* dartDecEq2`/`dartDecEq3` workarounds and added missing `[DecidableEq α]` to `p22d_simple_congr` (`7 → 0`); also translated its 12 Chinese `/-!` section headers into English.
  - **Untouched Non-`Text` Files Note**: Keeping `dartDecEq2`/`dartDecEq3` as zero-priority `[instance]` aliases to `instDecidableEqProd` guarantees all 4 external callers (`Assembly.lean:37-38`, `StaticCapstoneBridge.lean:30,60,63,70,90`, `VertexStarLP.lean:835-838`, `LpSplitTauPent.lean:106-107`) compile with `rc = 0` **without touching any file outside `lean/Kepler/Text/**`**. Once a follow-up wave removes those 4 external references, `dartDecEq2`/`dartDecEq3` can be deleted completely.

### Goal 3 — Clean Split & Polish of `lean/Kepler/Text/Capstone.lean`
- **Before**: `lean/Kepler/Text/Capstone.lean` = **`4,972` LOC** (mixed core defs, 4,500+ LOC of reduction proofs, stale 2026-10-08 debt-bridge notes, 35 Chinese `/-!` headers, and `dartDecEq` hacks).
- **After**: **`92` LOC** crystal-clear top-level entry point with concise English `/-!` overview, `0` Chinese `/-!` headers across all 7 files, `0` `dartDecEq` hacks, and **100% of public declarations, `namespace Kepler.Assembly`, and type signatures preserved** via `public import`:

| Module | LOC | Role / Key Public Exports (`namespace Kepler.Assembly`) |
|---|---:|---|
| `lean/Kepler/Text/Capstone.lean` | **92** | Top-level entry (`textCapstone`, English proof outline) |
| `lean/Kepler/Text/Defs.lean` | **204** | `ESTD`, `ECTC`, `scriptL`, `Contravening`, `HypermapIso`, `hypermapIsoTrans`, `IsHypermapOfList`, `FanHypermapIsoList`, `TheNonlinearInequalities`, `LinearProgrammingResults*`, `TheKeplerConjecture`, `oppositeHypermap`, `GoodListNodes`, `StaticTameClassification`, `TextCapstone`, `contraveningFan` |
| `lean/Kepler/Text/Reduction/Elllnyz.lean` | **528** | `isoOppositeEq`, `elllnyz` (`ELLLNYZ.hl:548-587`) |
| `lean/Kepler/Text/Reduction/NegationMirror.lean` | **1,182** | `isoMapFanNeg`, `hypermapOfFanNeg`, `contraveningNegative` (`ASFUTBF.hl`) |
| `lean/Kepler/Text/Reduction/SurroundedECTC.lean` | **1,479** | `localAnnulusInequalityScriptL`, `scriptLAttainsMaxInBallAnnulus`, `JBDNJJB` sine-sign bridge, `notSurroundedImpOnOneSideOfPlane`, `isolatedNodeNormECTC`, `notSurroundedNodeNormECTC` |
| `lean/Kepler/Text/Reduction/ContraveningExistence.lean` | **919** | `FNJLBXS` order-statistic normalization + `fcdjdot` (`FNJLBXS-compiled.hl:1766`) |
| `lean/Kepler/Text/Reduction/DensityDevolution.lean` | **251** | `cpnknxn`, `flyspeckDevolution`, `kcImpTheKc` (`the_main_statement.hl:82-107`) |
| **Total (7 files)** | **4,655** | Net **-317 LOC** (stale sprint/NEEDS chatter removed); **every file `< 1,500` LOC** |

---

## 2. Exact Module Count Deltas (For Orchestrator `check_acceptance_targets.py` Update)

- `PolyAuto7.lean` → `PolytopeEdges.lean`: `0` net modules (`-1 + 1`).
- `Capstone.lean` → `Capstone.lean` + 6 submodules (`Defs`, `Reduction.{Elllnyz,NegationMirror,SurroundedECTC,ContraveningExistence,DensityDevolution}`): **`+6`** net modules.

| Target / Closure | Before (`f93d22c13`) | After (Wave 3 B1) | Delta | Missing |
|---|---:|---:|---:|---:|
| `Kepler.Final` (`EXPECTED_FINAL_CLOSURE`) | `4,359` | **`4,365`** | **`+6`** | `0` |
| `Kepler.Spec` (`EXPECTED_SPEC_CLOSURE`) | `4,360` | **`4,366`** | **`+6`** | `0` |
| `Kepler.Text.Capstone` (`KeplerText` default) | `612` | **`618`** | **`+6`** | `0` |

*Bonus hygiene note for orchestrator*: `lean/Kepler/Text/Capstone.lean` is now `92` LOC (`≤ 2,000` LOC) and can be pruned from `GRANDFATHERED_OVER_2000_LOC` in `scripts/check_antipatterns.py` (`35 → 34`).

---

## 3. Verification Results (All `rc = 0`, Lean `v4.36.0`)

### 3.1 Recompiled Modules (33 modules, all `rc = 0`, `.olean` + `.olean.private` + `.olean.server` ready in `/tmp/post4-b1-wave3`)
- **Goal 1**: `Kepler.Text.Fan.PolytopeEdges`, `Kepler.Text.Packing.PackingAuto18`
- **Goal 2**: `Kepler.Text.Local.LocalAuto2`, `Kepler.Text.Local.LocalAuto3`, `Kepler.Text.Fan.AzimBridge`, `Kepler.Text.Local.LocalAuto10`, `Kepler.Text.Local.TameLp.Part01`, `Kepler.Text.Local.TameLp.Part02`, `Kepler.Text.Local.TameLp.Root`, `Kepler.Text.Local.FullySurroundedSlice`, `Kepler.Text.Local.LocalAuto5`, `Kepler.Text.Local.PolarFan.OrbitPerimeter`, `Kepler.Text.Local.PolarFan.CircularLunar`, `Kepler.Text.Local.PolarPerimeter`
- **Goal 3**: `Kepler.Text.Defs`, `Kepler.Text.Reduction.Elllnyz`, `Kepler.Text.Reduction.NegationMirror`, `Kepler.Text.Reduction.SurroundedECTC`, `Kepler.Text.Reduction.ContraveningExistence`, `Kepler.Text.Reduction.DensityDevolution`, `Kepler.Text.Capstone`
- **Untouched Downstream & Top-Level Spine**: `Kepler.LP.GeoCore.LpSplitTauPent`, `Kepler.LP.GeoCore.LpGeoStdNonlin`, `Kepler.LP.LPCoverBridge`, `Kepler.Graphs.StaticPeel.Tight.StarAtoms`, `Kepler.Graphs.StaticPeel.Tight.StarAgg`, `Kepler.Graphs.StaticPeel.Tight.VertexStarLP`, `Kepler.Graphs.StaticPeel.StaticCapstoneBridge`, `Kepler.Nli.Assembly.NliLp`, `Kepler.Nli.Assembly.Nli`, `Kepler.Assembly`, `Kepler.Final`, `Kepler.Spec`

### 3.2 `lean/scripts/AxiomAudit.lean` (5/5 True Standard Three)
```text
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.3 `lean/Kepler/Spec.lean` (4/4 True Standard Three)
```text
'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.4 `scripts/check_antipatterns.py` (6/6 PASS, 0 Violations)
```text
=== Kepler Static Antipattern Guard (805 tracked lean/Kepler/**/*.lean files) ===
[PASS] Zero forbidden trust tokens (sorry/admit/native_decide/axiom/unsafe/implemented_by/@[extern): 0 violations
[PASS] Zero stray `-/` inside line comments or string literals: 0 violations
[PASS] No new proof blocks with >=3 `all_goals`: 0 violations (grandfathered baseline: 23 blocks across 14 files)
[PASS] No new large computable list defs (>=80L without `noncomputable def`): 0 violations (grandfathered baseline: 2 archive files)
[PASS] No new tracked files > 2,000 LOC: 0 violations (grandfathered baseline: 34 / 35 files)
[PASS] Zero author-local paths in lean/Kepler, codegen, and live scripts: 0 violations

ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)
```
