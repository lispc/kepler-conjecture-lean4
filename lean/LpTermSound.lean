/-
  LpTermSound — the **generic packed terminal soundness** theorem, lane
  `lp-generic-sound-w1` (2026-12-02).

  The per-terminal proof leaf used to carry ~65 lines of *generic* replay
  (`_align` specialised to the terminal's `alignOk`, then the `_sound` body
  walking `insts`/`rowsOf`/`rhsOf` and applying `rowValidOfDatX`).  None of
  that replay is terminal-specific: it only uses

  * `alignOk T.cols (T.rowsOf lit) idxs sp = true`  (packed core ↔ rows),
  * `rhsOk (T.rhsOf lit) sp = true`                (packed rhs = rhs list),
  * `farkasCheckSp sp = true`                      (certificate validity),
  * the family-level literal-row identity `lit f g i = rowOfDatX g T.p f i`.

  This module proves it **once**, for every terminal and every precision:

  * `LpPackedAlign.spRowSum_eq_sparseSumX_of_alignOk` — the terminal-agnostic
    alignment bridge (column-major sparse row sum = literal row sum), derived
    from the decidable data check `alignOk` alone;
  * `TermX.soundSp` — nonnegative variables + every family instance's true
    linear statement + a passing packed certificate ⇒ `False`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; proofs only.  The
  landed checker (`farkasCheckSp_sound`), the alignment theorem
  (`spRowSum_eq_sparseSumX`) and the semantic kit (`rowValidOfDatX`) are
  untouched.
-/
import LpTermX
import LpPackedAlign

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

end Kepler.Text.LP.G5

namespace LpPackedAlign

open Kepler.Text.LP
open Kepler.Text.LP.G5

/-- **Alignment bridge, terminal-agnostic.**  The decidable data check
    `alignOk` alone yields, at every row `j`, the equality of the packed
    column-major sparse row sum and the literal row's semantic sparse sum.
    (This is the body of the per-terminal `_align` lemma, with the check kept
    as a hypothesis instead of a per-terminal `decide`.) -/
theorem spRowSum_eq_sparseSumX_of_alignOk (sp : LpSparseCheck.LpFarkasCoreSp)
    (cols : List LpVarX) (rows : List (List (LpVarX × Int)))
    (idxs : List (List Nat)) (P : LpVarX → ℚ) (j : Nat)
    (halign : alignOk cols rows idxs sp = true) (hj : j < rows.length) :
    LpSparseCheck.spRowSum sp j (fun i => P (cols.getD i LpVarX.dummy))
      = sparseSumX P (rows.getD j []) :=
  spRowSum_eq_sparseSumX sp cols rows idxs P j
    (alignOk_col_len halign)
    (fun i hi p hp => (alignOk_stored halign i hi p hp).2)
    (fun k hk =>
      let ht := alignOk_term halign j hj k hk
      ⟨ht.1, ht.2.2⟩)
    (alignOk_row_len halign j hj)
    (fun k hk => (alignOk_term halign j hj k hk).2.1)

end LpPackedAlign

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

namespace TermX

/-- **Generic packed terminal soundness.**  If

  * every literal row of the terminal is the `.dat`-convention emitted row of
    the corresponding family instance (`hlit`, one family lemma per precision),
  * the packed sparse core passes the O(nnz) certificate checker
    (`farkasCheckSp sp = true`),
  * the decidable data checks `alignOk` (core ↔ literal rows) and `rhsOk`
    (core rhs ↔ literal rhs) pass,

  then no nonnegative assignment satisfies every family instance's true
  linear statement — i.e. the terminal's linear system is infeasible.

  Same conclusion as `TermX.sound`; the difference is that the certificate is
  checked in packed form (one `Nat`) and the row/column alignment is a
  separate decidable data check.  Both checks are performed per terminal by
  the caller's `decide`; everything else is proved here once. -/
theorem soundSp (T : TermX) (lit : FamX → GraphData → Nat → RowX)
    (hlit : ∀ (f : FamX) (g : GraphData) (i : Nat), lit f g i = rowOfDatX g T.p f i)
    (sp : LpSparseCheck.LpFarkasCoreSp) (idxs : List (List Nat))
    (halign : LpPackedAlign.alignOk T.cols (T.rowsOf lit) idxs sp = true)
    (hrhs : LpPackedAlign.rhsOk (T.rhsOf lit) sp = true)
    (hcheck : LpSparseCheck.farkasCheckSp sp = true)
    (w : Nat → ℚ)
    (hpre : (∀ i, i < T.ncols → 0 ≤ w i) ∧
      (∀ e ∈ T.insts, semOfX T.g (fun v => w (T.colOf v)) e.1 e.2)) :
    False := by
  set P : LpVarX → ℚ := fun v => w (T.colOf v) with hP
  have hsp_rhs : sp.rhs = T.rhsOf lit := LpPackedAlign.rhsOk_eq hrhs
  have hlen : sp.rhs.length = T.insts.length := by
    rw [hsp_rhs]
    simp only [TermX.rhsOf, List.length_map]
  have hrows_len : (T.rowsOf lit).length = T.insts.length := by
    simp only [TermX.rowsOf, List.length_map]
  have hsat : ∀ j < sp.rhs.length,
      LpSparseCheck.spRowSum sp j (fun i => P (T.cols.getD i LpVarX.dummy))
        ≤ (sp.rhs.getD j 0 : ℚ) := by
    intro j hj
    have hjL : j < T.insts.length := by rw [← hlen]; exact hj
    have hjR : j < (T.rowsOf lit).length := by rw [hrows_len]; exact hjL
    set e := T.insts.getD j (FamX.main, 0) with he
    have hmem : e ∈ T.insts := getD_memX hjL
    have hsem : semOfX T.g P e.1 e.2 := hpre.2 e hmem
    have hnn : ∀ v, 0 ≤ P v := fun v => hpre.1 _ (T.colOf_lt v)
    have hrow := rowValidOfDatX T.g T.p e.1 e.2 P hnn hsem
    rw [rowSatX] at hrow
    rw [lsum_eq_sparseSumX] at hrow
    rw [← hlit e.1 T.g e.2] at hrow
    have hrowd : (T.rowsOf lit).getD j [] = (lit e.1 T.g e.2).terms :=
      getD_map_of_ltX T.insts (fun e => (lit e.1 T.g e.2).terms) [] _ hjL
    have hrhsd : (T.rhsOf lit).getD j 0 = (lit e.1 T.g e.2).rhs :=
      getD_map_of_ltX T.insts (fun e => (lit e.1 T.g e.2).rhs) 0 _ hjL
    rw [LpPackedAlign.spRowSum_eq_sparseSumX_of_alignOk sp T.cols (T.rowsOf lit)
      idxs P j halign hjR]
    rw [hsp_rhs, hrhsd, hrowd]
    exact hrow
  exact LpSparseCheck.farkasCheckSp_sound sp hcheck _ hsat

end TermX

end Kepler.Text.LP.G5
