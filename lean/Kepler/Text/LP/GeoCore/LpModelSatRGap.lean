/-
  Kepler.Text.LP.GeoCore.LpModelSatRGap — S0 structural probe of the
  `LpArchiveCertifiedR` supply (lane `lp-hlp-x2r-bridge-w1`, 2026-12-09).

  ## What this module records (all `rfl` / landed-theorem composition)

  The WO-3 R bridge consumes one supply term
  `hcert : LpArchiveCertifiedR` (`LpModelSatR.lean`).  This module records the
  two machine facts that decide whether that supply is closable:

  1. **`famGuard` for every non-root family is the row statement itself**
     (`famGuard_*_eq_row`, `rfl`).  `ModelSatR` therefore asserts *only* the 97
     root-unconditional families' rows (`famGuard_*_eq_true`, `rfl`); for the
     109 conditional body/ad-hoc families, `ineq119`/`ineq120`, `yy*`,
     `crossdiag`, ... the guarded implication is `row → row` and carries no
     information.  A `TreeOKR` terminal can therefore obtain those rows only
     from its path condition `acc` — never from `ModelSatR.hpre`.
  2. **`LpArchiveCertifiedR` forces an unconditional refutation at every
     archive graph** (`hcert_implies_refutation`): any tree supply yields
     `∀ P, NonnegX P → ModelSatR ⟨L⟩ true P → MainSatX ⟨L⟩ P → False`.

  The lane's S0 verdict (HLP-X2R-NO-GO) is that statement (2) is *false* at
  `L = QuadData[418]` (= the archive graph of `.dat` record `204880136538_t0000`,
  `easy_1.dat` #1, single-terminal): the lane artifact
  `out/exact_witness.json` gives a point with `NonnegX`, `ModelSatR` and
  `MainSatX` for that graph, checked row-by-row (4,347 rows) in exact rational
  arithmetic.  The semantic counterexample itself is not formalized here (a
  kernel formalization would have to evaluate all 4,347 rows); this module only
  fixes the two structural halves on which the verdict rests.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.LP.GeoCore.LpModelSatR

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.GeoCore.X2RGap

open Kepler.Text.LP Kepler.Text.LP.G5 Kepler.Graphs
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.RealEmit

/-! ## §1 Non-root guards are the rows themselves -/

theorem famGuard_ineq119_eq_row (g : GraphData) (P : LpPointX) (i : Nat) :
    famGuard g true (.inl .ineq119) P i = mSatRX P (modelOfReal g (.inl .ineq119) i) := rfl

theorem famGuard_ineq120_eq_row (g : GraphData) (P : LpPointX) (i : Nat) :
    famGuard g true (.inl .ineq120) P i = mSatRX P (modelOfReal g (.inl .ineq120) i) := rfl

theorem famGuard_ineq0_eq_row (g : GraphData) (P : LpPointX) (i : Nat) :
    famGuard g true (.ineq0) P i = mSatRX P (modelOfReal g .ineq0 i) := rfl

theorem famGuard_yy1_eq_row (g : GraphData) (P : LpPointX) (i : Nat) :
    famGuard g true (.yy1) P i = mSatRX P (modelOfReal g .yy1 i) := rfl

theorem famGuard_crossdiag_eq_row (g : GraphData) (P : LpPointX) (i : Nat) :
    famGuard g true (.crossdiag) P i = mSatRX P (modelOfReal g .crossdiag i) := rfl

/-! ## §2 Root guards are `True` (the only rows `ModelSatR` asserts) -/

theorem famGuard_azim_sum_eq_true (g : GraphData) (P : LpPointX) (i : Nat) :
    famGuard g true (.inl .azim_sum) P i = True := rfl

theorem famGuard_y1_def_eq_true (g : GraphData) (P : LpPointX) (i : Nat) :
    famGuard g true (.inl .y1_def) P i = True := rfl

/-! ## §3 `LpArchiveCertifiedR` forces the unconditional terminal refutation -/

/-- Any `hcert : LpArchiveCertifiedR` yields, for each archive graph, a
`TreeOKR` over the root path condition `MainSatX`. -/
theorem hcert_tree {L : fgraph ℕ} (h : LpArchiveCertifiedR)
    (hL : L ∈ Kepler.Assembly.tameArchiveLists) :
    ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)
      (cg : LpSplitNode → Nat → GraphData → GraphData),
      TreeOKR bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t :=
  h L hL

/-- **The obligation `LpArchiveCertifiedR` imposes at every archive graph**:
no nonnegative point satisfies the guarded model together with the main row.
Refuted at `QuadData[418]` by the lane's exact witness. -/
theorem hcert_implies_refutation {L : fgraph ℕ} (h : LpArchiveCertifiedR)
    (hL : L ∈ Kepler.Assembly.tameArchiveLists) :
    ∀ P, NonnegX P → ModelSatR ⟨L⟩ true P → MainSatX ⟨L⟩ P → False := by
  obtain ⟨t, bc, cg, ht⟩ := hcert_tree h hL
  exact fun P hP hM hMn => treeWalkR bc cg ht P hP hM hMn

#print axioms famGuard_ineq119_eq_row
#print axioms famGuard_yy1_eq_row
#print axioms famGuard_azim_sum_eq_true
#print axioms hcert_implies_refutation

end Kepler.Text.LP.GeoCore.X2RGap
