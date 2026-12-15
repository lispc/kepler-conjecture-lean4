/-
  Packed semantic-bridge terminal `H7` — proofs (lane `lp-packed-bridge-p7-w1`).
  Data in `LpPackedH7Data`; statements are the dense lane's, unchanged. -/
import LpPackedH7Data
import Kepler.LP.Legacy.LpLitP4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open TermX

/-- The literal rows are the semantic `litRowP4` rows (kernel `decide`). -/
theorem H7rows_eq : H7rowsLit = H7.rowsOf litRowP4 := by decide

/-- The literal rhs vector is the semantic `litRowP4` rhs vector. -/
theorem H7rhs_eq : H7rhsLit = H7.rhsOf litRowP4 := by decide

/-- **Alignment data check** (kernel `decide`, O(nnz)). -/
theorem H7align :
    LpPackedAlign.alignOk H7cols H7rowsLit H7rowIdx H7sp = true := by decide

/-- **Rhs alignment** (kernel `decide`). -/
theorem H7rhs_align : LpPackedAlign.rhsOk H7rhsLit H7sp = true := by decide

/-- Column-major sparse row sum = literal semantic row sum (row `j`). -/
theorem H7_align (j : Nat) (hj : j < H7insts.length) (P : LpVarX → ℚ) :
    LpSparseCheck.spRowSum H7sp j (fun i => P (H7cols.getD i LpVarX.dummy))
      = Kepler.Text.LP.G5.sparseSumX P (H7rowsLit.getD j []) := by
  have hlen : H7rowsLit.length = H7insts.length := by
    rw [H7rows_eq]; simp only [TermX.rowsOf, List.length_map]; rfl
  have hj' : j < H7rowsLit.length := by rw [hlen]; exact hj
  exact LpPackedAlign.spRowSum_eq_sparseSumX H7sp H7cols H7rowsLit H7rowIdx P j
    (LpPackedAlign.alignOk_col_len H7align)
    (fun i hi p hp => (LpPackedAlign.alignOk_stored H7align i hi p hp).2)
    (fun k hk =>
      let ht := LpPackedAlign.alignOk_term H7align j hj' k hk
      ⟨ht.1, ht.2.2⟩)
    (LpPackedAlign.alignOk_row_len H7align j hj')
    (fun k hk => (LpPackedAlign.alignOk_term H7align j hj' k hk).2.1)

/-- **Terminal soundness** for `H7`: nonnegative variables plus every
family instance's true linear statement are contradictory.  Same statement
as the dense terminal's `_sound`, proved through the packed certificate. -/
theorem H7_sound (w : Nat → ℚ)
    (hpos : ∀ i, i < H7.ncols → 0 ≤ w i)
    (hpre : ∀ e ∈ H7insts, semOfX H7g (fun v => w (H7.colOf v)) e.1 e.2) :
    False := by
  set P : LpVarX → ℚ := fun v => w (H7.colOf v) with hP
  have hsp_rhs : H7sp.rhs = H7rhsLit := LpPackedAlign.rhsOk_eq H7rhs_align
  have hlen : H7sp.rhs.length = H7insts.length := by
    rw [hsp_rhs, H7rhs_eq]; simp only [TermX.rhsOf, List.length_map]; rfl
  have hsat : ∀ j < H7sp.rhs.length,
      LpSparseCheck.spRowSum H7sp j (fun i => P (H7cols.getD i LpVarX.dummy))
        ≤ (H7sp.rhs.getD j 0 : ℚ) := by
    intro j hj
    have hjL : j < H7insts.length := by rw [← hlen]; exact hj
    set e := H7insts.getD j (FamX.main, 0) with he
    have hmem : e ∈ H7insts := getD_memX hjL
    have hsem : semOfX H7g P e.1 e.2 := hpre e hmem
    have hnn : ∀ v, 0 ≤ P v := fun v => hpos _ (H7.colOf_lt v)
    have hrow := rowValidOfDatX H7g 4 e.1 e.2 P hnn hsem
    rw [rowSatX] at hrow
    rw [lsum_eq_sparseSumX] at hrow
    rw [← litRowP4_spec] at hrow
    have hrowd : (H7.rowsOf litRowP4).getD j [] = (litRowP4 e.1 H7g e.2).terms :=
      getD_map_of_ltX H7insts (fun e => (litRowP4 e.1 H7g e.2).terms) [] _ hjL
    have hrhsd : (H7.rhsOf litRowP4).getD j 0 = (litRowP4 e.1 H7g e.2).rhs :=
      getD_map_of_ltX H7insts (fun e => (litRowP4 e.1 H7g e.2).rhs) 0 _ hjL
    rw [show LpSparseCheck.spRowSum H7sp j (fun i => P (H7cols.getD i LpVarX.dummy))
        = Kepler.Text.LP.G5.sparseSumX P (H7rowsLit.getD j []) from H7_align j hjL P]
    rw [hsp_rhs, H7rhs_eq, hrhsd, H7rows_eq, hrowd]
    exact hrow
  exact LpSparseCheck.farkasCheckSp_sound H7sp H7sp_check _ hsat

#print axioms H7sp_check
#print axioms H7packed_check
#print axioms H7rows_eq
#print axioms H7align
#print axioms H7rhs_align
#print axioms H7_sound

end Kepler.Text.LP.G5
