/-
  LpFamIdxRecon — transcription audit of the WO-4 `famIdxInl` rule against
  the landed `Kepler.Text.LP.Cover.famIndices` (all 79 `Fam` names; kernel
  `rfl`, no axioms beyond the standard three).  Lane `lp-modelsatx-w1`
  (2026-12-08).

  This file imports the heavy landed bridge (`LPCoverBridge` →
  `Kepler.TextCapstone` closure) by design: it is the single-source-of-truth
  check that the WO-4 explicit 79-name transcription has not drifted from
  `Kepler/Text/LP/LPCoverBridge.lean:112-125`.  It is evidence, not a
  library dependency of `LpFamIdx`.
-/
module

public import Kepler.LP.Legacy.LpFamIdx
public import Kepler.LP.LPCoverBridge

@[expose] public section

set_option maxHeartbeats 0

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-- The transcribed 79-family rule equals the landed one (all 79 names,
kernel `rfl`; the two `nodeIdx`/`faceIdx`/... helper families are
definitionally equal). -/
theorem famIdxInl_eq_cover (g : GraphData) (f : Fam) :
    famIdxInl g f = Kepler.Text.LP.Cover.famIndices g f := by
  cases f <;> rfl

/-- Corollary at the `FamX` interface (the form WO-3 consumes). -/
theorem famIndicesX_inl_eq_cover (g : GraphData) (f : Fam) :
    famIndicesX g (.inl f) = Kepler.Text.LP.Cover.famIndices g f :=
  famIdxInl_eq_cover g f

/-- The two `lsumR` recursions (g5 bridge / landed cover bridge) are the
same function. -/
theorem lsumR_eq_cover_lsumR (l : List ℝ) :
    lsumR l = Kepler.Text.LP.Cover.lsumR l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [lsumR, Kepler.Text.LP.Cover.lsumR, ih]

/-- The WO-4 real row satisfaction is the landed `LPCoverBridge.mSatR`
(same body after the `lsumR` identification). -/
theorem mSatRXModel_iff_cover (P : LpVar → ℝ) (m : ModelRow) :
    mSatRXModel P m ↔ Kepler.Text.LP.Cover.mSatR P m := by
  unfold mSatRXModel Kepler.Text.LP.Cover.mSatR
  rw [lsumR_eq_cover_lsumR]

/-- **The 79-family projection end-to-end**: `ModelSatX` at a real X point
implies the landed `LPCoverBridge.ModelSat` at the projected point.  This is
the WO-3 strengthening component (`LpGeoCoreX ⇒ LpGeoCore`). -/
theorem modelSatX_to_coverModelSat (g : GraphData) (P : LpPointX)
    (h : ModelSatX g P) :
    Kepler.Text.LP.Cover.ModelSat g (fun v => P (LpVarX.inl v)) := by
  intro f i hi
  have hi' : i ∈ famIdxInl g f := by
    rwa [famIdxInl_eq_cover]
  exact (mSatRXModel_iff_cover _ _).mp (h.inl f i hi')

#print axioms famIdxInl_eq_cover
#print axioms famIndicesX_inl_eq_cover
#print axioms lsumR_eq_cover_lsumR
#print axioms mSatRXModel_iff_cover
#print axioms modelSatX_to_coverModelSat

end Kepler.Text.LP.G5
