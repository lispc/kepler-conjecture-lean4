# Delivery — Lane `kepler-density-bridge-w1`

## 1. File Metrics & Build Verification

| Metric | Value |
|---|---|
| Source file | `/tmp/kepler-density-bridge-w1/src/Kepler/DensityBridge.lean` |
| Line count | **929 lines** |
| Compiled artifact | `/tmp/kepler-density-bridge-w1/olean/Kepler/DensityBridge.olean` |
| `.olean` size | **2,871,096 bytes** (2.74 MiB) |
| Compile wall time (`compile4.log`) | **14.76 s** (13.00 s user, 1.31 s sys) |
| Compile Peak RSS (`compile4.log`) | **2,839,838,720 bytes** (2.64 GiB) |
| Audit wall time (`audit.log`) | **2.22 s** (1.19 s user, 0.94 s sys) |
| Audit Peak RSS (`audit.log`) | **2,615,230,464 bytes** (2.44 GiB) |
| Compiler errors / warnings | **0 errors, 0 warnings** |
| Symlinks in `olean/` | **0** |
| Edits to main repo | **0** |

## 2. Verbatim Compatibility with External Statements

1. **`SAIR Mathathon P15 / Sphere-Packing-Lean` (`ℝ≥0∞`)**: `SpherePackingBridge.SpherePacking`, `SpherePacking.balls`, `SpherePacking.finiteDensity`, `SpherePacking.density`, `SpherePackingConstant` match `MathathonProblems/P15_Kepler.lean` / `thefundamentaltheor3m/Sphere-Packing-Lean` verbatim.
2. **`lean-eval` (`ℝ`)**: `LeanEvalBridge.E`, `LeanEvalBridge.IsPacking`, `LeanEvalBridge.coveredFraction`, `LeanEvalBridge.density`, `LeanEvalBridge.Δ` match `LeanEval/Geometry/KeplerConjecture.lean` verbatim.
3. **Flyspeck counting statement (`Kepler.Statement` / `Kepler.Final`)**: `Kepler.DensityBridge.CountingKepler` is definitionally equal (`rfl`) to the type of `Kepler.the_kepler_conjecture` and `Kepler.the_kepler_conjecture_e2e`; `src/AxiomAudit.lean` verifies both `rfl` type equality and direct plug-and-play application `spherePackingConstant_three_eq Kepler.the_kepler_conjecture` and `leanEval_delta_three_eq Kepler.the_kepler_conjecture`.

## 3. Summary of Proved Theorems

All theorems are in `namespace Kepler.DensityBridge`, pure Standard Three (`[propext, Classical.choice, Quot.sound]`):

1. **Packing equivalence**:
   - `disjoint_ball_one_iff_two_le_dist` : `Disjoint (Metric.ball x 1) (Metric.ball y 1) ↔ 2 ≤ dist x y`
   - `isPacking_iff_packing` : `LeanEvalBridge.IsPacking X ↔ Kepler.Packing X`
   - `packing_of_spherePacking_sep_two`, `packingToSpherePacking`, `packingToSpherePacking_balls`
2. **Scaling invariance for `SpherePacking 3`**:
   - `rescaleSpherePacking` (normalizes any `S : SpherePacking 3` with `S.separation > 0` to `separation = 2`)
   - `rescaleSpherePacking_finiteDensity` : `(rescaleSpherePacking S).finiteDensity ((2 / S.separation) * R) = S.finiteDensity R`
   - `rescaleSpherePacking_density` : `(rescaleSpherePacking S).density = S.density`
3. **Upper bound (`CountingKepler → ...`)**:
   - `spherePacking_density_le_of_counting (hK : CountingKepler) (S : SpherePacking 3) : S.density ≤ ENNReal.ofReal (Real.pi / Real.sqrt 18)`
   - `spherePackingConstant_three_le (hK : CountingKepler) : SpherePackingConstant 3 ≤ ENNReal.ofReal (Real.pi / Real.sqrt 18)`
4. **Unconditional FCC lattice lower bound (brick-covering argument, no `hK` needed)**:
   - `fccCenters`, `fcc_packing : Kepler.Packing fccCenters`, `fccSpherePacking : SpherePacking 3`
   - `fccBrick` (`√2 × √2 × 2√2` bricks of volume `4√2`), `fccBrickCenter`, `volume_fccBrick`, `exists_mem_fccBrick`, `dist_fccBrickCenter_lt_four`
   - `fcc_finiteDensity_ge` : for `6 ≤ R`, `ENNReal.ofReal ((Real.pi / Real.sqrt 18) * ((R - 5) / R) ^ 3) ≤ fccSpherePacking.finiteDensity R`
   - `fcc_density_ge` : `ENNReal.ofReal (Real.pi / Real.sqrt 18) ≤ fccSpherePacking.density`
   - `spherePackingConstant_three_ge` : `ENNReal.ofReal (Real.pi / Real.sqrt 18) ≤ SpherePackingConstant 3`
   - `spherePackingConstant_three_eq (hK : CountingKepler) : SpherePackingConstant 3 = ENNReal.ofReal (Real.pi / Real.sqrt 18)`
5. **Projection `ℝ≥0∞ → ℝ` for `lean-eval`**:
   - `spherePacking_finiteDensity_le_one`, `limsup_toReal_eq`
   - `leanEval_coveredFraction_eq`, `leanEval_density_eq`
   - `leanEval_delta_three_ge` : `Real.pi / Real.sqrt 18 ≤ LeanEvalBridge.Δ 3` (unconditional)
   - `leanEval_delta_three_le (hK : CountingKepler) : LeanEvalBridge.Δ 3 ≤ Real.pi / Real.sqrt 18`
   - `leanEval_delta_three_eq (hK : CountingKepler) : LeanEvalBridge.Δ 3 = Real.pi / Real.sqrt 18`

## 4. Verbatim `#print axioms` Output (`logs/audit.log`)

```text
'Kepler.DensityBridge.isPacking_iff_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.DensityBridge.rescaleSpherePacking_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.DensityBridge.spherePacking_density_le_of_counting' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.DensityBridge.spherePackingConstant_three_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.DensityBridge.fcc_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.DensityBridge.fcc_density_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.DensityBridge.spherePackingConstant_three_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.DensityBridge.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.DensityBridge.leanEval_coveredFraction_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.DensityBridge.leanEval_density_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.DensityBridge.leanEval_delta_three_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.DensityBridge.leanEval_delta_three_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.DensityBridge.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 5. Deliverable Paths

- `/tmp/kepler-density-bridge-w1/src/Kepler/DensityBridge.lean`
- `/tmp/kepler-density-bridge-w1/src/AxiomAudit.lean`
- `/tmp/kepler-density-bridge-w1/olean/Kepler/DensityBridge.olean`
- `/tmp/kepler-density-bridge-w1/run_lean.sh`
- `/tmp/kepler-density-bridge-w1/logs/compile4.log`
- `/tmp/kepler-density-bridge-w1/logs/audit.log`
- `/tmp/kepler-density-bridge-w1/DELIVERY.md`
