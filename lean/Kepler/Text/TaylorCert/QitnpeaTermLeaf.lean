/-
Kepler.Text.TaylorCert.QitnpeaTermLeaf — lane `qitnpea-packed-terminal-w1` (2026-12-03).

**Phase 1: the packed terminal on the tag-10 fleet leaf `L0000`.**

* `L0000W` — the packed width table (`packQRup` of the leaf widths);
* `L0000Term` — **one kernel decision**: `pCheckTerm L0000W L0000Cert 57/5000 = true`
  (the packed rule walk plus the root margin);
* `L0000TermPos` — the packed terminal's positivity on the whole certificate
  box, for the aligned root `f412`;
* `L0000TermBank` — the leaf's local bank form `γ4/2 > 0.0057` on the leaf box
  ∩ statement box (the `G4Leaf.hpos` shape);
* `L0000TermCheckM` — the same leaf's *exact* margin check still passes
  (`checkNLI6M`), i.e. the two terminals agree;
* controls: the inverted box is rejected by the packed terminal.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.QitnpeaTermSound
import Kepler.Text.TaylorCert.QAL0000Cert
import Kepler.Text.TaylorCert.QAL0000Leaf

namespace Kepler.Text.QitnpeaAlign

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.QitnpeaTerm

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-! ## 1. The packed width table -/

/-- The packed width table of `L0000`. -/
def L0000W : Fin 6 → PInt := fun i => packQRup (L0000Cert.wq i)

theorem L0000W_le : ∀ i, (L0000Cert.wq i).toQ ≤ (L0000W i).toQ :=
  fun i => packQRup_le _

theorem L0000W_nonneg : ∀ i, 0 ≤ (L0000Cert.wq i).toQ := by
  intro i
  fin_cases i <;> norm_num [L0000Cert, L0000Wq, QR.toQ]

/-- Every node of the leaf's DAG is in the S1 vocabulary or the tag-`7` table. -/
theorem L0000Vocab : ∀ nd ∈ L0000Cert.nodes, s1TagOK nd = true ∨ nd.op = 7 :=
  vocab_of_vocabB (by decide +kernel)

theorem L0000NodesPos : 0 < L0000Cert.nodes.length := by
  decide +kernel

/-! ## 2. The packed terminal (one kernel decision) -/

/-- **The packed terminal accepts `L0000`** — the packed rule walk plus the
root margin `γ4_lin > 57/5000` on the packed fold root. -/
theorem L0000Term : pCheckTerm L0000W L0000Cert (((57 : ℚ) / 5000)) = true := by
  decide +kernel

/-- The packed terminal's positivity on the whole certificate box. -/
theorem L0000TermPos :
    ∀ x ∈ L0000Ctx.D,
      (((57 : ℚ) / 5000 : ℚ) : ℝ) < f412 x :=
  pCheckTerm_sound L0000W_le L0000W_nonneg L0000Vocab L0000NodesPos
    L0000Shape hpos hfoldPS L0000Term

/-! ## 3. The leaf's local bank form -/

/-- `f412` is the bank function `γ4_lin` on the statement box. -/
theorem L0000F412_eq {x : Fin 6 → ℝ} (hs : stmtBox x) :
    f412 x = gamma4Lin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  obtain ⟨h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h⟩ := hs
  exact Fcert_eq_target x h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- **The leaf's local bank form**: `γ4 / 2 > 0.0057` on the leaf box ∩
statement box. -/
theorem L0000TermBank {x : Fin 6 → ℝ} (hx : x ∈ L0000Ctx.D) (hs : stmtBox x) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 := by
  have hleaf := L0000TermPos x hx
  rw [L0000F412_eq hs] at hleaf
  obtain ⟨h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h⟩ := hs
  have hp0 : (0 : ℝ) < (x 0) := by linarith [h1l, two_hminus_bounds.1]
  have hp1 : (0 : ℝ) < (x 1) := by linarith
  have hp2 : (0 : ℝ) < (x 2) := by linarith [h3l, two_hminus_bounds.1]
  have hp3 : (0 : ℝ) < (x 3) := by linarith [h4l, hplus_eq]
  have hp4 : (0 : ℝ) < (x 4) := by linarith
  have hp5 : (0 : ℝ) < (x 5) := by linarith
  have hle := gamma4Lin_le_gamma4 hp0 hp1 hp2 hp3 hp4 hp5
  have h57 : (((57 : ℚ) / 5000 : ℚ) : ℝ) = 0.0114 := by norm_num
  rw [h57] at hleaf
  linarith

/-! ## 4. Agreement with the exact terminal + controls -/

/-- The exact margin checker also passes on the same leaf (the two terminals
agree on `L0000`). -/
theorem L0000TermCheckM : checkNLI6M preC L0000Cert (((57 : ℚ) / 5000)) = true :=
  L0000CheckM

/-- **Negative control**: the inverted leaf box (raising `lo 0` above `hi 0`)
is rejected by the packed terminal. -/
theorem L0000TermNegBox :
    pCheckTerm L0000W
      { L0000Cert with lo := fun i => if i = 0 then ⟨(53 : Int), 19⟩ else L0000Lo i }
      (((57 : ℚ) / 5000)) = false := by
  decide +kernel

/-- **Boundary control**: the leaf's box is well-formed (`dBoxOK`), and the
cover's rational super-box edge contains `2*hminus`. -/
theorem L0000TermBoundary :
    dBoxOK L0000Cert = true ∧ (2 * hminus ≤ (2.46352 : ℝ)) :=
  ⟨L0000BoxOK, two_hminus_bounds.2⟩


end Kepler.Text.QitnpeaAlign
