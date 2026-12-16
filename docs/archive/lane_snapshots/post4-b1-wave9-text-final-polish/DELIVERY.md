# Lane B1 — Wave 9 Delivery (`post4-b1-wave9-text-final-polish`)

- **Base HEAD**: `2dbea4c86c83a458c24c6be5a064e9a191dc77ba` (`v4.36.0 + module + 5-pillar`)
- **Workspace (intact for `.olean` sync)**: `/tmp/post4-b1-wave9/` (`0` symlinks)
- **Snapshot**: `~/c17_backup/lane_snapshots/post4-b1-wave9-text-final-polish/` (`0` symlinks)
- **Ownership**: 100% strictly inside `lean/Kepler/Text/**` (`0` external files touched; main repo untouched)
- **Hard Guardrails**: `0` new `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`@[extern`/literal `-/`; `0` statement changes; `0` blanket `import Mathlib` / `import Mathlib.Tactic`; every created/modified file `< 1,650` LOC (max `1,610` LOC).

---

## 1. Final 4 `> 2,000`-LOC Splits (`Kepler/Text/`: `4 → 0` files `> 2,000` LOC!)

| Original Monolith | Before LOC | New Semantic Modules | After LOC | Notes |
|---|---:|---|---:|---|
| `Fan/ContraFanDeep.lean` (+ `Fan/ContraFan.lean`) | 3,939 (+ 1,026 = 4,965) | `Fan/ContraFan/Basic.lean`<br>`Fan/ContraFan/Separation.lean`<br>`Fan/ContraFan/ContinuousCross.lean`<br>`Fan/ContraFan/FourPoints.lean`<br>`Fan/ContraFan.lean` (`ContraFanDeep.lean` retired) | 565<br>1,062<br>1,055<br>1,477<br>493<br>(Σ = 4,652) | Deduplicated verbatim §0–§1 copy (`inBallAnnulus`, `two_h0`, `affGe_0_{1,2}_char`, `annulus_ray_absurd`, `estd_non_collinear_lemma`, `LEMMA_3_POINTS_FINAL`); **net −313 LOC saved**; `ContraFanDeep.lean` deleted. |
| `Fan/Polytope.lean` | 2,605 | `Fan/Polytope/Polyhedron.lean`<br>`Fan/Polytope/FacetsExposed.lean`<br>`Fan/Polytope.lean` (thin facade) | 1,138<br>1,487<br>13 | Preserves all 47 `Text/` importers via crisp `public import` facade; internal helpers scoped in `PolytopeInternal`. |
| `Fan/TopologyFan.lean` | 4,330 | `Fan/Topology/CyclicWedge.lean`<br>`Fan/Topology/WedgeDisjoint.lean`<br>`Fan/Topology/RconeFrame.lean`<br>`Fan/Topology/RwDart.lean`<br>`Fan/TopologyFan.lean` (thin facade) | 995<br>1,268<br>1,089<br>1,025<br>16 | Preserves all 17 `Text/` importers via crisp `public import` facade; internal helpers scoped in `TopologyInternal`; all 15 CJK `/-!` headers translated. |
| `Packing/QzyzmjcKizhltl.lean` | 2,188 | `Packing/Qzyzmjc/Qzyzmjc.lean`<br>`Packing/Qzyzmjc/Kizhltl.lean`<br>(`QzyzmjcKizhltl.lean` retired) | 736<br>1,481 | Rewired sole importer `Packing/Upfzbzm.lean` (846 LOC) directly; `QzyzmjcKizhltl.lean` deleted. |

### Bonus Splits (Strict `< 1,700`-LOC Modified-File Invariant)
To document all remaining Flyspeck-ID public theorems while keeping **every modified or created file strictly `< 1,700` LOC**:
- `Packing/Ox3q1h/Defs.lean` (1,830 LOC) → `Packing/Ox3q1h/CoreDefs.lean` (1,134 LOC) + `Packing/Ox3q1h/Defs.lean` (726 LOC, `public import Ox3q1h.CoreDefs`).
- `Packing/Ox3q1h/RealModel.lean` (1,969 LOC) → `Packing/Ox3q1h/MergedIneqs.lean` (997 LOC) + `Packing/Ox3q1h/RealModel.lean` (995 LOC, `public import Ox3q1h.MergedIneqs`).

---

## 2. Readability & Documentation Polish (`Kepler/Text/**`)

- **Chinese `/-!` headers**: **`68 → 0`** across ALL of `lean/Kepler/Text/**`:
  - Translated inside splits: `ContraFan.lean` (9), `ContraFanDeep.lean` (10), `TopologyFan.lean` (15).
  - Translated in place: `Fan/Fan.lean` (13), `Local/FullySurroundedSlice.lean` (1), `Packing/ConicCapVolume.lean` (7 + 48-line Chinese file header replaced with crisp English summary, 1,648 → 1,603 LOC), `Packing/Grutoti/CapWedgeVol.lean` (1), `Packing/PA21/Defs.lean` (3), `Trig/EulerSimplexGeom.lean` (9).
- **Undocumented `^[A-Z]{7}` public theorems**: **`17 → 0`** across ALL of `lean/Kepler/Text/**`:
  - 10 Flyspeck-ID theorems documented: `OZQVSFF` (`Local/LocalFan/InteriorAngle.lean`), `JEJTVGB_assume_v39_iff_lp_main_estimate` (`Local/LpMainEstimate.lean`), `JSPEVYT_EXPLICIT` (`Packing/Ox3q1h/CellWedge.lean`), `GDRQXLGv3` & `REUHADY` (`Packing/Ox3q1h/Defs.lean`), `TSKAJXY_3` (`Packing/Ox3q1h/LeafRank.lean`), `IXPOTPA_MERGED`, `TXQTPVC_MERGED`, `TEWNSCJ_MERGED`, `OXLZLEZ` (`Packing/Ox3q1h/RealModel.lean`).
  - Plus 7 uppercase descriptive theorems (`COLLINEAR_AZIM_0_OR_PI`, `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`, `PERIODIC_IMAGE`, `PERIODIC_REDUCE_MOD`, `PERIODIC_EQ_IMAGE`, `NULLSET_AFF_2_1`, `CRITICAL_WEIGHT_POS_LE`), reaching `0` under the strictest `^[A-Z][A-Z0-9]{6}` regex.
- **Top-level English `/-!` module docstrings**: verified present on all 31 created/modified files.

---

## 3. Orchestrator Follow-Up Items (Outside B1 File Ownership)

### 3.1 Prune 4 Entries from `GRANDFATHERED_OVER_2000_LOC` in `scripts/check_antipatterns.py` (`18 → 14`, `0` in `Kepler/Text/`)
1. `"lean/Kepler/Text/Fan/ContraFanDeep.lean"`
2. `"lean/Kepler/Text/Fan/Polytope.lean"`
3. `"lean/Kepler/Text/Fan/TopologyFan.lean"`
4. `"lean/Kepler/Text/Packing/QzyzmjcKizhltl.lean"`

### 3.2 Reconcile Closure Counts in `scripts/check_acceptance_targets.py` (net `+12` modules)
- `Kepler.Text.Capstone`: **`684`** modules (0 missing)
- `Kepler.Assembly`: **`4,257`** modules (0 missing)
- `Kepler.Final`: `4,247` → **`4,259`** modules (`+12`, 0 missing)
- `Kepler.Spec`: `4,248` → **`4,260`** modules (`+12`, 0 missing)

*(Delta breakdown: `ContraFanDeep` −1 + `ContraFan/*` +4 = +3; `Polytope/*` +2; `Topology/*` +4; `QzyzmjcKizhltl` −1 + `Qzyzmjc/*` +2 = +1; `Ox3q1h/{CoreDefs,MergedIneqs}` +2; total = +12.)*

---

## 4. Compilation & Verification Evidence (`Lean v4.36.0`)

- Recompiled all 31 created/modified modules + all 71 direct `Text/` importers + `Ox3q1h.ZtgSpine` + all 5 direct non-`Text/` importers (`LpGeoHeadSupply`, `LpGeoSplitFan`, `LpSplitTauPent`, `LPCoverBridge`, `SpecBridge`) + `Kepler.Text.Capstone`, `Kepler.Assembly`, `Kepler.Final`, `Kepler.Spec` under single-slot `/tmp/lean_slot{1..5}.d` guard: **100% `rc = 0`**.
- `git apply --check patch.diff` against clean main repo (`2dbea4c86`): **PASS**.

### `scripts/check_antipatterns.py` (6/6 PASS)
```text
=== Kepler Static Antipattern Guard (698 tracked lean/Kepler/**/*.lean files) ===
[PASS] Zero forbidden trust tokens (sorry/admit/native_decide/axiom/unsafe/implemented_by/@[extern): 0 violations
[PASS] Zero stray `-/` inside line comments or string literals: 0 violations
[PASS] No new proof blocks with >=3 `all_goals`: 0 violations (grandfathered baseline: 16 blocks across 11 files)
[PASS] No new large computable list defs (>=80L without `noncomputable def`): 0 violations (grandfathered baseline: 2 archive files)
[PASS] No new tracked files > 2,000 LOC: 0 violations (grandfathered baseline: 14 / 18 files)
[PASS] Zero author-local paths in lean/Kepler, codegen, and live scripts: 0 violations

ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)
```

### `lean/scripts/AxiomAudit.lean` (5/5 True Standard Three, `rc = 0`)
```text
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `lean/Kepler/Spec.lean` (4/4 True Standard Three, `rc = 0`)
```text
'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Bare C++ `leanchecker` (`v4.36.0`, 4/4 `rc = 0`)
- `leanchecker Kepler.Text.Capstone`: `rc = 0`
- `leanchecker Kepler.Assembly`: `rc = 0`
- `leanchecker Kepler.Final`: `rc = 0`
- `leanchecker Kepler.Spec`: `rc = 0`
