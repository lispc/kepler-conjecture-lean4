/-
  LpFamIdxProbe — WO-4 S3 acceptance probe, lane `lp-modelsatx-w1`
  (2026-12-08).

  Contents:
  * §1 G5 recipe reconciliation: every archived index of `sample00Recipe`
    (`Kepler/Text/LP/LPRecipeG5Sample00.lean:87-115`, 26 entries) lies in
    the `famIndicesX` universe of `g00` — kernel `decide`.
  * §2 one membership witness per instance rule (all 5+7 rule classes).
  * §3 boundaries: past-the-end indices are out; `main` has the empty
    universe; `tau6` is empty on `g00` (no 6-edge face).
  * §4 `ModelSatX` in the 225-family form and the terminal layer
    integration: `ModelSatX.hpre` feeds `TermBound.sound`.
  * §5 `#print axioms` (expected ⊆ [propext, Classical.choice, Quot.sound],
    zero sorryAx).

  Compile (lane island, 4.32.2):
    LEAN_PATH=<pool>:<island> lean -o <out> LpFamIdxProbe.lean
-/
import Kepler.LP.Legacy.LpFamIdx
import Kepler.LP.Legacy.LpTermB
import Kepler.LP.Legacy.LpSoundR
import Kepler.LP.Legacy.LpSemR
import Kepler.LP.Legacy.LpTermBBound
import Kepler.LP.LPRecipeG5Sample00

set_option maxHeartbeats 0

namespace Kepler.Text.LP.G5

/-! ## §1 G5 sample_00 recipe reconciliation (26 entries) -/

/-- Every index used by the archived `sample00Recipe` belongs to the
`famIndicesX` universe of the recipe's family on `g00`. -/
theorem recipe_indices_ok :
    sample00Recipe.all
      (fun e => e.idxs.all
        (fun i => decide (i ∈ famIndicesX g00 (.inl e.fam)))) = true := by
  decide

/-! ## §2 membership witnesses per instance rule

`g00` sizes: 13 nodes, 16 faces (12 triangles, 2 quads, 2 pentagons),
54 darts, 36 3-darts, 8 4-darts, 10 5-darts, 0 6-darts. -/

theorem spot_inl_node : (0 : Nat) ∈ famIndicesX g00 (.inl .ln_hi) := by decide
theorem spot_inl_faceK3 : (1 : Nat) ∈ famIndicesX g00 (.inl .tau_sum3_neg) := by decide
theorem spot_inl_faceK4 : (3 : Nat) ∈ famIndicesX g00 (.inl .tau_sum4_neg) := by decide
theorem spot_inl_faceK5 : (9 : Nat) ∈ famIndicesX g00 (.inl .tau_sum5_neg) := by decide
theorem spot_inl_face : (15 : Nat) ∈ famIndicesX g00 (.inl .tau_lo) := by decide
theorem spot_inl_dart : (53 : Nat) ∈ famIndicesX g00 (.inl .azim_hi) := by decide
theorem spot_inl_dartK3 : (35 : Nat) ∈ famIndicesX g00 (.inl .ineq114) := by decide
theorem spot_inl_dartK4 : (7 : Nat) ∈ famIndicesX g00 (.inl .ineq120) := by decide
theorem spot_inl_dartK5 : (9 : Nat) ∈ famIndicesX g00 (.inl .tau5) := by decide
theorem spot_dat_node : (12 : Nat) ∈ famIndicesX g00 .yy3 := by decide
theorem spot_dat_face : (15 : Nat) ∈ famIndicesX g00 .sol_lo := by decide
theorem spot_dat_dart : (53 : Nat) ∈ famIndicesX g00 .RHBHI := by decide
theorem spot_dat_dartK3 : (35 : Nat) ∈ famIndicesX g00 .ineq0 := by decide
theorem spot_dat_dartK4 : (7 : Nat) ∈ famIndicesX g00 .ineq118 := by decide
theorem spot_dat_dartK5 : (9 : Nat) ∈ famIndicesX g00 .tau5h := by decide

/-! ## §3 boundaries (out-of-universe is provably out) -/

theorem boundary_node : (13 : Nat) ∉ famIndicesX g00 (.inl .ln_hi) := by decide
theorem boundary_dart : (54 : Nat) ∉ famIndicesX g00 (.inl .azim_hi) := by decide
theorem boundary_dartK4 : (8 : Nat) ∉ famIndicesX g00 (.inl .ineq120) := by decide
theorem boundary_tau6_empty : (0 : Nat) ∉ famIndicesX g00 .tau6 := by decide
theorem main_universe_empty (g : GraphData) : famIndicesX g .main = [] :=
  famIndicesX_main g

/-! ## §4 `ModelSatX` form and terminal-layer integration -/

/-- The definition is exactly the 225 non-`main` expanded families. -/
theorem modelSatX_225 (g : GraphData) (P : LpPointX) :
    ModelSatX g P ↔
      ∀ f : FamX, f ≠ .main → ∀ i ∈ famIndicesX g f, semOfXR g P f i :=
  modelSatX_iff g P

/-- `ModelSatX` supplies the whole `TermB`-level `hpre`. -/
theorem hpre_of_modelSatX (T : TermB) (P : LpVarX → ℝ) (h : ModelSatX T.g P)
    (hi : ∀ e ∈ T.insts, e.2 ∈ famIndicesX T.g e.1) :
    ∀ e ∈ T.insts, semOfXR T.g P e.1 e.2 :=
  h.hpre T.insts hi

/-- **Joint layer check**: a passing dual certificate + the global model +
the per-record index membership refute the terminal (the full Phase A
soundness composed with the WO-4 global layer). -/
theorem termBound_refuted_of_modelSatX (T : TermB) (tb : TermBound T)
    (hp : 3 ≤ T.p ∧ T.p ≤ 7) (P : LpVarX → ℝ) (hpos : ∀ v, 0 ≤ P v)
    (h : ModelSatX T.g P)
    (hi : ∀ e ∈ T.insts, e.2 ∈ famIndicesX T.g e.1)
    (hcols : ∀ e ∈ T.insts,
      ∀ t ∈ (rowOfDatX T.g T.p e.1 e.2).terms, t.1 ∈ T.cols)
    (hln : T.cols.filter TermB.isLnVar =
      T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x)))
    (hmain : MainSatX T.g P) :
    False :=
  TermBound.sound T tb hp P hpos (h.hpre T.insts hi) hcols hln hmain

/-- The 79-family projection is available to WO-3 without importing
`LPCoverBridge` (per-instance form; `mSatRXModel` is definitionally the
landed `LPCoverBridge.mSatR`). -/
theorem modelSatX_inl_witness (g : GraphData) (P : LpPointX) (h : ModelSatX g P)
    (f : Fam) (i : Nat) (hi : i ∈ famIdxInl g f) :
    mSatRXModel (fun v => P (LpVarX.inl v)) (modelOf g f i) :=
  h.inl f i hi

/-! ## §5 Acceptance axioms -/

#print axioms famIndicesX
#print axioms ModelSatX
#print axioms ModelSatX.toSem
#print axioms ModelSatX.hpre
#print axioms mSatRX_castModelXR_liftModel
#print axioms ModelSatX.inl
#print axioms modelSatX_inl_witness
#print axioms recipe_indices_ok
#print axioms spot_inl_node
#print axioms spot_inl_dartK3
#print axioms spot_dat_dartK3
#print axioms boundary_node
#print axioms boundary_tau6_empty
#print axioms main_universe_empty
#print axioms modelSatX_225
#print axioms hpre_of_modelSatX
#print axioms termBound_refuted_of_modelSatX

end Kepler.Text.LP.G5
