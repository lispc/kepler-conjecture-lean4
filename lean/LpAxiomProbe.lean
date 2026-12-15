/-
  LpAxiomProbe — acceptance probe of lane `lp-archivecert-phaseA-w1`
  (WO-1 §3; 编排者可亲跑复核).

  Compile with the lane 4.32.2 pool:
    cd <lane>/src && lean -o ../lib/LpAxiomProbe.olean LpAxiomProbe.lean
  Acceptance: rc = 0 and every `#print axioms` below reports
  `[propext]` (pure-Int/Bool lemmas) or `[propext, Classical.choice,
  Quot.sound]` (Mathlib-consuming lemmas) — zero `sorryAx`, zero new
  axioms.
-/
import Kepler.LP.Legacy.LpTermB
import Kepler.LP.Legacy.LpSoundR
import Kepler.LP.Legacy.LpSemR
import Kepler.LP.Legacy.LpTermBBound

set_option maxHeartbeats 0

/-! ## gate kit (LpTermB) -/
#print axioms Kepler.Text.LP.G5.TermB.litRowB_spec
#print axioms Kepler.Text.LP.G5.TermB.coreOfLit
#print axioms Kepler.Text.LP.G5.LPCMdecEq

/-! ## ℝ soundness layer (LpSoundR) -/
#print axioms Kepler.Text.LP.cmRowEvalR
#print axioms Kepler.Text.LP.cmObjR
#print axioms Kepler.Text.LP.dotCTP_castR
#print axioms Kepler.Text.LP.bDotTP_castR
#print axioms Kepler.Text.LP.checkDualCMT_soundR
#print axioms Kepler.Text.LP.checkDualCMTF_soundR
#print axioms Kepler.Text.LP.farkasCheck_soundR
#print axioms Kepler.Text.LP.farkasCheckCol_soundR
#print axioms Kepler.Text.LP.farkasCheckCol_scaled_soundR

/-! ## ℝ semantics layer (LpSemR) -/
#print axioms Kepler.Text.LP.G5.emitRowDatXR_cast
#print axioms Kepler.Text.LP.G5.emitRowDatXR_valid
#print axioms Kepler.Text.LP.G5.rowValidOfDatXR

/-! ## bound-route terminal soundness (LpTermBBound) -/
#print axioms Kepler.Text.LP.G5.cmRowEvalR_cmOfMapped
#print axioms Kepler.Text.LP.G5.cmRowEvalR_eq_scatter
#print axioms Kepler.Text.LP.G5.rowSatXR_sparse
#print axioms Kepler.Text.LP.G5.objSum_eq_lsumR
#print axioms Kepler.Text.LP.G5.cmObjR_cmOfMapped_ln
#print axioms Kepler.Text.LP.G5.coreOfLit_eq_coreOfData
#print axioms Kepler.Text.LP.G5.TermBound.sound
