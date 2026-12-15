/-
  Packed semantic-bridge terminal `MED` — proofs (lane `lp-packed-bridge-p7-w1`).
  Data in `LpPackedMEDData`; statements are the dense lane's, unchanged. -/
import LpPackedMEDData
import Kepler.LP.Legacy.LpLitP3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open TermX

/-- The literal rows are the semantic `litRowP3` rows (kernel `decide`). -/
theorem MEDrows_eq : MEDrowsLit = MED.rowsOf litRowP3 := by decide

/-- The literal rhs vector is the semantic `litRowP3` rhs vector. -/
theorem MEDrhs_eq : MEDrhsLit = MED.rhsOf litRowP3 := by decide

/-- **Alignment data check** (kernel `decide`, O(nnz)). -/
theorem MEDalign :
    LpPackedAlign.alignOk MEDcols MEDrowsLit MEDrowIdx MEDsp = true := by decide

/-- **Rhs alignment** (kernel `decide`). -/
theorem MEDrhs_align : LpPackedAlign.rhsOk MEDrhsLit MEDsp = true := by decide

/-- Column-major sparse row sum = literal semantic row sum (row `j`). -/
theorem MED_align (j : Nat) (hj : j < MEDinsts.length) (P : LpVarX → ℚ) :
    LpSparseCheck.spRowSum MEDsp j (fun i => P (MEDcols.getD i LpVarX.dummy))
      = Kepler.Text.LP.G5.sparseSumX P (MEDrowsLit.getD j []) := by
  have hlen : MEDrowsLit.length = MEDinsts.length := by
    rw [MEDrows_eq]; simp only [TermX.rowsOf, List.length_map]; rfl
  have hj' : j < MEDrowsLit.length := by rw [hlen]; exact hj
  exact LpPackedAlign.spRowSum_eq_sparseSumX MEDsp MEDcols MEDrowsLit MEDrowIdx P j
    (LpPackedAlign.alignOk_col_len MEDalign)
    (fun i hi p hp => (LpPackedAlign.alignOk_stored MEDalign i hi p hp).2)
    (fun k hk =>
      let ht := LpPackedAlign.alignOk_term MEDalign j hj' k hk
      ⟨ht.1, ht.2.2⟩)
    (LpPackedAlign.alignOk_row_len MEDalign j hj')
    (fun k hk => (LpPackedAlign.alignOk_term MEDalign j hj' k hk).2.1)

/-- **Terminal soundness** for `MED`: nonnegative variables plus every
family instance's true linear statement are contradictory.  Same statement
as the dense terminal's `_sound`, proved through the packed certificate. -/
theorem MED_sound (w : Nat → ℚ)
    (hpos : ∀ i, i < MED.ncols → 0 ≤ w i)
    (hpre : ∀ e ∈ MEDinsts, semOfX MEDg (fun v => w (MED.colOf v)) e.1 e.2) :
    False := by
  set P : LpVarX → ℚ := fun v => w (MED.colOf v) with hP
  have hsp_rhs : MEDsp.rhs = MEDrhsLit := LpPackedAlign.rhsOk_eq MEDrhs_align
  have hlen : MEDsp.rhs.length = MEDinsts.length := by
    rw [hsp_rhs, MEDrhs_eq]; simp only [TermX.rhsOf, List.length_map]; rfl
  have hsat : ∀ j < MEDsp.rhs.length,
      LpSparseCheck.spRowSum MEDsp j (fun i => P (MEDcols.getD i LpVarX.dummy))
        ≤ (MEDsp.rhs.getD j 0 : ℚ) := by
    intro j hj
    have hjL : j < MEDinsts.length := by rw [← hlen]; exact hj
    set e := MEDinsts.getD j (FamX.main, 0) with he
    have hmem : e ∈ MEDinsts := getD_memX hjL
    have hsem : semOfX MEDg P e.1 e.2 := hpre e hmem
    have hnn : ∀ v, 0 ≤ P v := fun v => hpos _ (MED.colOf_lt v)
    have hrow := rowValidOfDatX MEDg 3 e.1 e.2 P hnn hsem
    rw [rowSatX] at hrow
    rw [lsum_eq_sparseSumX] at hrow
    rw [← litRowP3_spec] at hrow
    have hrowd : (MED.rowsOf litRowP3).getD j [] = (litRowP3 e.1 MEDg e.2).terms :=
      getD_map_of_ltX MEDinsts (fun e => (litRowP3 e.1 MEDg e.2).terms) [] _ hjL
    have hrhsd : (MED.rhsOf litRowP3).getD j 0 = (litRowP3 e.1 MEDg e.2).rhs :=
      getD_map_of_ltX MEDinsts (fun e => (litRowP3 e.1 MEDg e.2).rhs) 0 _ hjL
    rw [show LpSparseCheck.spRowSum MEDsp j (fun i => P (MEDcols.getD i LpVarX.dummy))
        = Kepler.Text.LP.G5.sparseSumX P (MEDrowsLit.getD j []) from MED_align j hjL P]
    rw [hsp_rhs, MEDrhs_eq, hrhsd, MEDrows_eq, hrowd]
    exact hrow
  exact LpSparseCheck.farkasCheckSp_sound MEDsp MEDsp_check _ hsat

#print axioms MEDsp_check
#print axioms MEDpacked_check
#print axioms MEDrows_eq
#print axioms MEDalign
#print axioms MEDrhs_align
#print axioms MED_sound

end Kepler.Text.LP.G5
