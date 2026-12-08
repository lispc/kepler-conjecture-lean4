/-
Kepler.Text.TaylorCert.PackedJetSymT10 — lane `t11-prulex-tag10-jet-w1`
(2026-12-08).  **The tight tag-10 packed `atan` jet.**

The landed tag-10 jet `PackedJetX.pAtanJet` carries the constant brackets
`v = pPM1 = [-1,1]`, `g = pUnit = [0,1]`, `e`-second = `pPM1`; every tag-10
node therefore widens the packed root value box by O(1) and the fused
terminal's root-slack test rejects leaves whose slack is below that width
(lane `t11-prulex-k2-chain-w1`, Checkpoint 2: Box B `10_10_11` Leaf0 packed
root `[-1.823, 3.010]`, `pInfl = 0.460` vs exact slack `0.266`; 5546
`12_10_10` Leaf104 `v.lo ≈ -2.25`, `pInfl = 0.358` vs slack `0.144`).

This module replaces the three constant brackets by the **tight** channels
under the *same rule guard* (`dAtanVOK` on the child value and `atanR ≤ 1` on
the packed `pVB`):

* value `packQI (atanValue A.v.toQI)` — the narrow `atanValue` bracket of the
  child's own value box (`covers_atanValueN`, via the landed
  `PackedAtanMono2.covers_atanValue`);
* gradient `packQI (atanFirstRaw A.v.toQI) ⊗ A.g` — the landed `mulS` tail
  (`PackedAtanNative.covers_atanFirst`);
* Hessian `packQI (atanSecondRaw (pVB wp A).toQI) ⊗ pPB ⊗ pPB +
  packQI (atanFirstRaw (pVB wp A).toQI) ⊗ A.e` — the narrow second channel
  (`covers_atanSecondN`, new: the raw `atanSecondRaw` bracket is antitone
  under containment on `atanR ≤ 1` boxes, via the landed `tight_mono`).

Why the landed `pCapTight` channel cannot be reused: on `atanR ≤ 1` boxes the
wide bracket `atanSecondWideRaw` is capped at `13/20`
(`atanWideBQR = min(2R/((1+R²)(1+r2)), 13/20)`), while the narrow target
`atanSecondRaw = [-2R/((1+R²)(1+r2)), …]` is uncapped and can exceed `13/20`
(e.g. `R = 1/2`, `r2 = 0`: `b = 4/5 > 13/20`).  Hence
`atanSecond ⊄ atanSecondWide` on such boxes and no packed interval inside the
capped bracket can cover the narrow target — the second channel must be
recomputed from the uncapped expression.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement
or definition is modified (this file only adds definitions and lemmas).
-/
import Kepler.Text.TaylorCert.PackedAtanMono2

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_add toQ_sub toQ_neg toQ_mul toQ_inv toQ_min toQ_max
   dZero dOne dTwo dZeroI dPos dNeg dInvOK dInvOK_sound)
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## The packed narrow `atanValue` bracket -/

/-- The narrow `atanValue` bracket of a packed interval's image covers the
bracket of any covered interval (same guard shape as the rule's `dAtanVOK`). -/
theorem covers_atanValueN {V : PQI} {W : QI}
    (h : covers V.toQI W = true)
    (hsign : (dPos V.toQI.lo || dNeg V.toQI.hi) = true) (hV : wfI V)
    (hWv : W.lo.toQ ≤ W.hi.toQ) (hR : (atanR V.toQI).toQ ≤ 1) :
    covers (packQI (atanValue V.toQI)).toQI (atanValue W) = true :=
  covers_trans (covers_packQI _) (covers_atanValue h hsign (wfI_toQI hV) hWv hR)

/-! ## The packed narrow `atanSecond` channel -/

/-- The narrow (uncapped) second-derivative bracket of a packed interval's
image covers the rounded narrow bracket of any covered interval, under
`atanR ≤ 1` on the packed image (the tag-10 rule's `pVB` guard).

Proof shape: the raw bracket `atanSecondRaw = ±2R/((1+R²)(1+r2))` is monotone
in `R` on `[0,1]` and antitone in `r2 = atanSqMin` (the landed `tight_mono`),
and containment gives `R_W ≤ R_V`, `r2_V ≤ r2_W`; the grid rounding is
absorbed by `covers_packQI` + `covers_roundQI_p`. -/
theorem covers_atanSecondN {V : PQI} {W : QI}
    (h : covers V.toQI W = true) (hV : wfI V) (hWv : W.lo.toQ ≤ W.hi.toQ)
    (hR : (atanR V.toQI).toQ ≤ 1) :
    covers (packQI (atanSecondRaw V.toQI)).toQI (atanSecond W) = true := by
  have hRW : (atanR W).toQ ≤ (atanR V.toQI).toQ := atanR_covers_mono h hWv
  have hmin : (atanSqMin V.toQI).toQ ≤ (atanSqMin W).toQ :=
    atanSqMin_mono h (wfI_toQI hV) hWv
  have hW0 : 0 ≤ (atanR W).toQ := atanR_nonneg W
  have hI0 : 0 ≤ (atanSqMin V.toQI).toQ := atanSqMin_nonneg V.toQI
  have hbmono :
      2 * (atanR W).toQ
        / ((1 + (atanR W).toQ * (atanR W).toQ) * (1 + (atanSqMin W).toQ))
      ≤ 2 * (atanR V.toQI).toQ
        / ((1 + (atanR V.toQI).toQ * (atanR V.toQI).toQ)
          * (1 + (atanSqMin V.toQI).toQ)) :=
    tight_mono hW0 hRW hR hmin hI0
  have hraw : covers (atanSecondRaw V.toQI) (atanSecondRaw W) = true := by
    rw [covers, Bool.and_eq_true]
    constructor
    · rw [toQ_le, atanSecondRaw_lo_toQ, atanSecondRaw_lo_toQ]
      linarith
    · rw [toQ_le, atanSecondRaw_hi_toQ, atanSecondRaw_hi_toQ]
      exact hbmono
  exact covers_roundQI_p (covers_trans (covers_packQI _) hraw)

/-! ## The tight tag-10 jet -/

/-- **The tight tag-10 `atan` jet**: narrow value bracket on the child's own
value box, tight `atanFirst` gradient, narrow `atanSecond` Hessian channel on
the packed inflation box (same `mulS` tail shape as the landed
`pAtanNativeJetTS`, with the capped `pCapTight` second channel replaced by the
uncapped `packQI (atanSecondRaw ·)`). -/
def pAtanJetT {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  let UFv : PQI := packQI (atanFirstRaw A.v.toQI)
  let UFb : PQI := packQI (atanFirstRaw VB.toQI)
  let US : PQI := packQI (atanSecondRaw VB.toQI)
  { v := packQI (atanValue A.v.toQI)
    g := fun i => UFv.mulS (A.g i)
    e := fun i j => (((US.mulS (PA j)).mulS (PA i)).add (UFb.mulS (A.e i j))) }

/-- Validity of the tight jet under the tag-10 rule's guards. -/
theorem wfP_pAtanJetT {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A) (hVOK : NLI6.dAtanVOK A.toJet = true)
    (hRVBp : (atanR (pVB wp A).toQI).toQ ≤ 1) :
    wfP (pAtanJetT wp A) := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hVBcov : covers (pVB wp A).toQI (NLI6.dVB w A.toJet) = true :=
    covers_pVB_dom w wp A hW hw hA
  have hVBval : (NLI6.dVB w A.toJet).lo.toQ ≤ (NLI6.dVB w A.toJet).hi.toQ :=
    dVB_valid w A.toJet hw hAval
  have hVBwf : wfI (pVB wp A) := wfI_of_toQI (wfI_of_covers hVBcov hVBval)
  have hPA : ∀ j, wfI (pPB wp A j) := fun j =>
    wfI_of_toQI (wfI_of_covers (covers_pPB_dom w wp A hW hw hA j)
      (dPB_valid w A.toJet hw hAval j))
  have hsign := NLI6.dAtanVOK_sign hVOK
  have hVv : wfI (packQI (atanValue A.v.toQI)) :=
    wfI_packQI (validQI_atanValue hsign (wfI_toQI hA.1))
  have hUFv : wfI (packQI (atanFirstRaw A.v.toQI)) :=
    wfI_of_toQI (wfI_of_covers (covers_atanFirst (covers_refl _) hA.1 (wfI_toQI hA.1))
      (validQI_atanFirst _))
  have hUFb : wfI (packQI (atanFirstRaw (pVB wp A).toQI)) :=
    wfI_of_toQI (wfI_of_covers (covers_atanFirst hVBcov hVBwf hVBval)
      (validQI_atanFirst _))
  have hUS : wfI (packQI (atanSecondRaw (pVB wp A).toQI)) :=
    wfI_of_toQI (wfI_of_covers (covers_atanSecondN hVBcov hVBwf hVBval hRVBp)
      (validQI_atanSecond _))
  refine ⟨hVv, fun i => PQI.wfI_mulS hUFv (hA.2.1 i), fun i j => ?_⟩
  exact wfI_add (PQI.wfI_mulS (PQI.wfI_mulS hUS (hPA j)) (hPA i))
    (PQI.wfI_mulS hUFb (hA.2.2 i j))

set_option maxHeartbeats 2000000 in
/-- **The tight jet dominates the kit's narrow `dAtan`** under the tag-10
rule's guards (`dAtanVOK` on the child value, `atanR ≤ 1` on the packed
`pVB`) — same guard surface as the landed `coversJet_pAtanJet`. -/
theorem coversJet_pAtanJetT {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A)
    (hVOK : NLI6.dAtanVOK A.toJet = true)
    (hRVBp : (atanR (pVB wp A).toQI).toQ ≤ 1) :
    coversJet (pAtanJetT wp A).toJet (NLI6.dAtan w A.toJet) = true := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hVBcov : covers (pVB wp A).toQI (NLI6.dVB w A.toJet) = true :=
    covers_pVB_dom w wp A hW hw hA
  have hVBval : (NLI6.dVB w A.toJet).lo.toQ ≤ (NLI6.dVB w A.toJet).hi.toQ :=
    dVB_valid w A.toJet hw hAval
  have hVBwf : wfI (pVB wp A) := wfI_of_toQI (wfI_of_covers hVBcov hVBval)
  have hPBcov : ∀ j, covers (pPB wp A j).toQI (NLI6.dPB w A.toJet j) = true :=
    fun j => covers_pPB_dom w wp A hW hw hA j
  have hPBval : ∀ j, (NLI6.dPB w A.toJet j).lo.toQ ≤ (NLI6.dPB w A.toJet j).hi.toQ :=
    fun j => dPB_valid w A.toJet hw hAval j
  have hsign := NLI6.dAtanVOK_sign hVOK
  have hRv := NLI6.dAtanVOK_R hVOK
  have hUS : covers (packQI (atanSecondRaw (pVB wp A).toQI)).toQI
      (atanSecond (NLI6.dVB w A.toJet)) = true :=
    covers_atanSecondN hVBcov hVBwf hVBval hRVBp
  have hUFb : covers (packQI (atanFirstRaw (pVB wp A).toQI)).toQI
      (atanFirst (NLI6.dVB w A.toJet)) = true :=
    covers_atanFirst hVBcov hVBwf hVBval
  have hUFv : covers (packQI (atanFirstRaw A.v.toQI)).toQI
      (atanFirst A.toJet.v) = true :=
    covers_atanFirst (covers_refl _) hA.1 (wfI_toQI hA.1)
  unfold coversJet PJet.toJet pAtanJetT NLI6.dAtan
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- value: narrow `atanValue` bracket of the child's own value box
    exact covers_roundQI_p (covers_atanValueN (covers_refl (A.v.toQI)) hsign hA.1
      (wfI_toQI hA.1) hRv)
  · -- gradient: `atanFirst` at the child value (`dAtan`'s `g` channel)
    exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_p (PQI.covers_mulS hUFv (covers_refl _)
        (validQI_atanFirst _) (wfI_toQI (hA.2.1 i)))
  · -- Hessian: narrow `atanSecond` at the packed inflation box
    exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        have h1 : covers (((packQI (atanSecondRaw (pVB wp A).toQI)).mulS
              (pPB wp A j)).mulS (pPB wp A i)).toQI
            ((((atanSecond (NLI6.dVB w A.toJet)).mul (NLI6.dPB w A.toJet j)).mul
              (NLI6.dPB w A.toJet i))) = true :=
          PQI.covers_mulS
            (PQI.covers_mulS hUS (hPBcov j) (validQI_atanSecond _) (hPBval j))
            (hPBcov i) (validQI_mul _ _) (hPBval i)
        have h2 : covers ((packQI (atanFirstRaw (pVB wp A).toQI)).mulS
            (A.e i j)).toQI
            ((atanFirst (NLI6.dVB w A.toJet)).mul (A.toJet.e i j)) = true :=
          PQI.covers_mulS hUFb (covers_refl _)
            (validQI_atanFirst _) (wfI_toQI (hA.2.2 i j))
        exact covers_roundQI_p (PQI.covers_add h1 h2)
      · rw [if_neg hij]

#print axioms covers_atanValueN
#print axioms covers_atanSecondN
#print axioms wfP_pAtanJetT
#print axioms coversJet_pAtanJetT

end Packed
end Kepler.Text.TaylorCert
