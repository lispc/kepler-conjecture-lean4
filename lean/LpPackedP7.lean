/-
  Packed semantic-bridge terminal `P7` — **thin** proof leaf, lane
  `lp-generic-sound-w1` (2026-12-02).

  Data in `LpPackedP7Core` / `LpPackedP7Data`; the generic packed soundness
  theorem in `LpTermSound`.  Compared with `lp-data-leaf-pack-w1`'s leaf this
  file drops the per-terminal generic replay (`_align` + the ~50-line `_sound`
  body): what remains is exactly the per-terminal **data checks** (`decide`)
  plus an application of `TermX.soundSp`.  `P7_sound`'s statement (binders,
  hypotheses, conclusion) is unchanged.

  Wall time is still dominated by the data checks, not by proof replay:
  `P7align` re-evaluates the semantic rows and re-decodes the packed core at
  every `getD` (see DELIVERY §3/§4); the generic replay that this leaf removed
  was ~0 s of kernel work.  Splitting the alignment cost across terminals is
  the queued `lp-align-share-w1` lane's job.
-/
import LpTermSound
import LpPackedP7Core
import LpPackedP7Data
import LpTermPack
import Kepler.LP.Legacy.LpLitP7
import LpPackedAlign

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open TermX

/-- Row `j` of the semantic literal rows, computed on its own (no prefix). -/
def P7rowAt (j : Nat) : List (LpVarX × Int) :=
  (P7insts[j]?).elim [] (fun e => (litRowP7 e.1 P7g e.2).terms)

/-- The derived row list, as a per-row function. -/
theorem P7rowAt_fun : (fun j => P7rowsLit.getD j []) = P7rowAt := by
  funext j
  rw [show P7rowsLit = P7insts.map (fun e => (litRowP7 e.1 P7g e.2).terms) from rfl]
  exact getD_map_elim P7insts (fun e => (litRowP7 e.1 P7g e.2).terms) [] j

/-- The literal rows are the semantic `litRowP7` rows (definitional). -/
theorem P7rows_eq : P7rowsLit = P7.rowsOf litRowP7 := rfl

/-- The literal rhs vector is the semantic `litRowP7` rhs vector (definitional). -/
theorem P7rhs_eq : P7rhsLit = P7.rhsOf litRowP7 := rfl

/-- **Packed checker PASS** (kernel `decide`, O(nnz)). -/
theorem P7sp_check : LpSparseCheck.farkasCheckSp P7sp = true := by decide

/-- The landed `farkasCheckPacked` on the same data (definitional). -/
theorem P7packed_check :
    LpPackedCheck.farkasCheckPacked P7Wc P7Wr P7Wm P7packed = true :=
  P7sp_check

/-- Landed dense checker on the scattered core (bridge, no dense decide). -/
theorem P7dense_check :
    Kepler.Text.LP.farkasCheckCol (LpSparseCheck.spToDense P7sp) = true :=
  LpSparseCheck.farkasCheckSp_toDense P7sp P7sp_check

/-- **Alignment data check** (one kernel `decide` per terminal): the
    function-based mirror of `LpPackedAlign.alignOk` on the single-row
    computations, definitionally the same check. -/
theorem P7align :
    LpPackedAlign.alignOk P7cols P7rowsLit P7rowIdx P7sp = true := by
  rw [LpPackedAlign.alignOk_eq_alignOkF, P7rowAt_fun]
  decide

/-- **Rhs alignment** (kernel `decide`). -/
theorem P7rhs_align : LpPackedAlign.rhsOk P7rhsLit P7sp = true := by decide

/-- Column-major sparse row sum = literal semantic row sum (row `j`).
    Kept with the terminal's historical statement/FQN; the proof is now the
    terminal-agnostic generic bridge under `P7align`. -/
theorem P7_align (j : Nat) (hj : j < P7insts.length) (P : LpVarX → ℚ) :
    LpSparseCheck.spRowSum P7sp j (fun i => P (P7cols.getD i LpVarX.dummy))
      = Kepler.Text.LP.G5.sparseSumX P (P7rowsLit.getD j []) := by
  have hlen : P7rowsLit.length = P7insts.length := by
    rw [P7rows_eq]; simp only [TermX.rowsOf, List.length_map]; rfl
  exact LpPackedAlign.spRowSum_eq_sparseSumX_of_alignOk P7sp P7cols P7rowsLit P7rowIdx P j
    P7align (by rw [hlen]; exact hj)

/-- **Terminal soundness** for `P7`: nonnegative variables plus every
family instance's true linear statement are contradictory.  Same statement
as the dense terminal's `_sound`, proved through the packed certificate and
the generic `TermX.soundSp` (the terminal-specific part is only the three
data checks above). -/
theorem P7_sound (w : Nat → ℚ)
    (hpos : ∀ i, i < P7.ncols → 0 ≤ w i)
    (hpre : ∀ e ∈ P7insts, semOfX P7g (fun v => w (P7.colOf v)) e.1 e.2) :
    False :=
  TermX.soundSp P7 litRowP7 (fun f g i => litRowP7_spec f g i) P7sp P7rowIdx
    P7align P7rhs_align P7sp_check w ⟨hpos, hpre⟩

#print axioms P7sp_check
#print axioms P7packed_check
#print axioms P7rows_eq
#print axioms P7_align
#print axioms P7align
#print axioms P7rhs_align
#print axioms P7_sound

end Kepler.Text.LP.G5
