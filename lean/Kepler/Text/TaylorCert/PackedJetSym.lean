/-
Kepler.Text.TaylorCert.PackedJetSym — lane `t11-222-packed-muls-w1` (2026-12-06).

**The symmetric-Hessian packed product rule.**  `pMulJetS` is the landed
`PackedRule.pMulJet` with

* every interval product replaced by the sign-dispatched `PQI.mulS`
  (`PackedMulS`), and
* the Hessian channel computed by the symmetric accessor: `e i j` for `j ≤ i`
  is the direct formula, for `j > i` it is the transposed formula (which is the
  entry `e j i` the kit's `dMul` is *read* at through `Jet.eL`).

`coversJet` only tests the lower triangle (`if j ≤ i then covers … else true`),
and the inflation (`pVB`/`pPB`/`pErr`) reads the Hessian exclusively through
`eL`, so the mirrored branch needs validity only — which `wfI_mulS` gives.

`coversJet_pMulJetS` mirrors `PackedCheck.coversJet_pMulJet` line for line with
`PQI.covers_mul` replaced by `PQI.covers_mulS`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; this file only adds
definitions and lemmas (no landed statement or definition is modified).
-/
import Kepler.Text.TaylorCert.PackedMulS
import Kepler.Text.TaylorCert.PackedCheck

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_add toQ_sub toQ_neg toQ_mul dZero dOne dTwo dZeroI
   dInvOK dSqrtOK dSqrtOK_sound dVB dPB)
open Kepler.Text.TaylorSecond.NLI6
  (Jet NNode NLICert NLCtx SJet Fold evalStep dRat dCoordK dZeroJet dMul
   idxGetG)
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl)

set_option autoImplicit false

/-! ## The symmetric packed product -/

/-- **`dMul` mirror with `mulS` and the symmetric Hessian accessor.**  Value and
gradient are `pMulJet`'s formulas with `mulS`; the Hessian at `(i,j)` is the
`(i,j)` formula for `j ≤ i` and the transposed `(j,i)` formula otherwise. -/
def pMulJetS {n : Nat} (w : Fin n → PInt) (A B : PJet n) : PJet n :=
  let VA := pVB w A
  let VB := pVB w B
  let PA : Fin n → PQI := fun i => pPB w A i
  let PB : Fin n → PQI := fun i => pPB w B i
  { v := A.v.mulS B.v
    g := fun i => (A.v.mulS (B.g i)).add (B.v.mulS (A.g i))
    e := fun i j =>
      if j ≤ i then
        (((VA.mulS (B.e i j)).add ((PB i).mulS (PA j))).add
          (((VB.mulS (A.e i j)).add ((PA i).mulS (PB j)))))
      else
        (((VA.mulS (B.e j i)).add ((PB j).mulS (PA i))).add
          (((VB.mulS (A.e j i)).add ((PA j).mulS (PB i))))) }

/-- Packed multiplication covers the exact `QI.mul` of the exact images. -/
theorem covers_mulS_exact {I J : PQI} (hI : wfI I) (hJ : wfI J) :
    covers (I.mulS J).toQI (I.toQI.mul J.toQI) = true :=
  PQI.covers_mulS (covers_refl I.toQI) (covers_refl J.toQI) (wfI_toQI hI) (wfI_toQI hJ)

/-- **Validity of `pMulJetS`** (all channels; the mirrored Hessian entries are
the same four `mulS`/`add` shape at the transposed indices). -/
theorem wfP_pMulJetS {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (A B : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A) (hB : wfP B) : wfP (pMulJetS wp A B) := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hBval : wfJet B.toJet := wfJet_toJet B hB
  have hVA : wfI (pVB wp A) :=
    wfI_of_toQI (wfI_of_covers (covers_pVB_dom w wp A hW hw hA)
      (dVB_valid w A.toJet hw hAval))
  have hVB : wfI (pVB wp B) :=
    wfI_of_toQI (wfI_of_covers (covers_pVB_dom w wp B hW hw hB)
      (dVB_valid w B.toJet hw hBval))
  have hPA : ∀ j, wfI (pPB wp A j) := fun j =>
    wfI_of_toQI (wfI_of_covers (covers_pPB_dom w wp A hW hw hA j)
      (dPB_valid w A.toJet hw hAval j))
  have hPB : ∀ j, wfI (pPB wp B j) := fun j =>
    wfI_of_toQI (wfI_of_covers (covers_pPB_dom w wp B hW hw hB j)
      (dPB_valid w B.toJet hw hBval j))
  unfold pMulJetS
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · exact PQI.wfI_mulS hA.1 hB.1
  · exact wfI_add (PQI.wfI_mulS hA.1 (hB.2.1 i)) (PQI.wfI_mulS hB.1 (hA.2.1 i))
  · by_cases hij : j ≤ i
    · simp only [if_pos hij]
      exact wfI_add
        (wfI_add (PQI.wfI_mulS hVA (hB.2.2 i j)) (PQI.wfI_mulS (hPB i) (hPA j)))
        (wfI_add (PQI.wfI_mulS hVB (hA.2.2 i j)) (PQI.wfI_mulS (hPA i) (hPB j)))
    · simp only [if_neg hij]
      exact wfI_add
        (wfI_add (PQI.wfI_mulS hVA (hB.2.2 j i)) (PQI.wfI_mulS (hPB j) (hPA i)))
        (wfI_add (PQI.wfI_mulS hVB (hA.2.2 j i)) (PQI.wfI_mulS (hPA j) (hPB i)))

/-- **`pMulJetS` contains the kit's `dMul`** (the landed
`PackedCheck.coversJet_pMulJet` with `PQI.covers_mul` replaced by
`PQI.covers_mulS`; the mirrored upper triangle is unconstrained by `coversJet`). -/
theorem coversJet_pMulJetS {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (A B : PJet n) (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A) (hB : wfP B) :
    coversJet (pMulJetS wp A B).toJet (NLI6.dMul w A.toJet B.toJet) = true := by
  have hVA := covers_pVB_dom w wp A hW hw hA
  have hVB := covers_pVB_dom w wp B hW hw hB
  have hPA : ∀ j, covers (pPB wp A j).toQI (NLI6.dPB w A.toJet j) = true :=
    fun j => covers_pPB_dom w wp A hW hw hA j
  have hPB : ∀ j, covers (pPB wp B j).toQI (NLI6.dPB w B.toJet j) = true :=
    fun j => covers_pPB_dom w wp B hW hw hB j
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hBval : wfJet B.toJet := wfJet_toJet B hB
  unfold coversJet PJet.toJet pMulJetS NLI6.dMul
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- value channel
    exact covers_roundQI_p (covers_mulS_exact hA.1 hB.1)
  · -- gradient channels
    exact List.all_eq_true.mpr fun i _ => by
      have h1 : covers ((A.v.mulS (B.g i)).toQI) ((A.v.toQI).mul ((B.g i).toQI)) = true :=
        covers_mulS_exact hA.1 (hB.2.1 i)
      have h2 : covers ((B.v.mulS (A.g i)).toQI) ((B.v.toQI).mul ((A.g i).toQI)) = true :=
        covers_mulS_exact hB.1 (hA.2.1 i)
      exact covers_roundQI_p (PQI.covers_add h1 h2)
  · -- Hessian channels (lower triangle only)
    exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · simp only [if_pos hij]
        have h1 : covers (((pVB wp A).mulS (B.e i j)).toQI)
            ((NLI6.dVB w A.toJet).mul ((B.e i j).toQI)) = true :=
          PQI.covers_mulS hVA (covers_refl (B.e i j).toQI)
            (dVB_valid w A.toJet hw hAval) (wfI_toQI (hB.2.2 i j))
        have h2 : covers (((pPB wp B i).mulS (pPB wp A j)).toQI)
            ((NLI6.dPB w B.toJet i).mul ((NLI6.dPB w A.toJet j))) = true :=
          PQI.covers_mulS (hPB i) (hPA j)
            (dPB_valid w B.toJet hw hBval i) (dPB_valid w A.toJet hw hAval j)
        have h3 : covers (((pVB wp B).mulS (A.e i j)).toQI)
            ((NLI6.dVB w B.toJet).mul ((A.e i j).toQI)) = true :=
          PQI.covers_mulS hVB (covers_refl (A.e i j).toQI)
            (dVB_valid w B.toJet hw hBval) (wfI_toQI (hA.2.2 i j))
        have h4 : covers (((pPB wp A i).mulS (pPB wp B j)).toQI)
            ((NLI6.dPB w A.toJet i).mul ((NLI6.dPB w B.toJet j))) = true :=
          PQI.covers_mulS (hPA i) (hPB j)
            (dPB_valid w A.toJet hw hAval i) (dPB_valid w B.toJet hw hBval j)
        exact covers_roundQI_p (PQI.covers_add (PQI.covers_add h1 h2) (PQI.covers_add h3 h4))
      · simp only [if_neg hij]

#print axioms pMulJetS
#print axioms wfP_pMulJetS
#print axioms coversJet_pMulJetS

end Packed
end Kepler.Text.TaylorCert
