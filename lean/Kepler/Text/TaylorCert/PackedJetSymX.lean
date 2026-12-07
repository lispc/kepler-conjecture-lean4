/-
Kepler.Text.TaylorCert.PackedJetSymX — lane `t11-222-perfopt-w1` (2026-12-07).

**Sign-dispatched (`mulS`) mirrors of the packed `inv` / `sqrt` / `atan` jets.**

The landed `pInvJet` / `pSqrtJet` / `pAtanNativeJetT` use the four-corner
`PQI.mul` in their Hessian channels.  The T11 packed-price probe
(`t11-222-perfprobe-w1`) measured the kernel price of `PQI.mul` at ~447 µs vs
~77 µs for the sign-dispatched `PQI.mulS`, and the landed `pMulJetS`
(`t11-222-packed-muls-w1`) already uses `mulS` for tag `4`.  The remaining
`inv`/`sqrt`/`atan` nodes of the 755 main template (6+15+3 of 407) still pay
`PQI.mul`.

This module adds the `mulS` mirrors, proved to contain the *same* kit rules on
the exact image of the packed children (the hypotheses are the landed ones):

* `pInvJetS`   — `pInvJet` with every product `mulS`;
* `pSqrtJetS`  — `pSqrtJet` with every product `mulS`;
* `pAtanNativeJetTS` — `pAtanNativeJetT` with every product `mulS`.

`mulS` is *exactly* `PQI.mul` on valid intervals (`PQI.mulS_eq`), so the
produced intervals are the same; only the kernel price changes.  Every
containment proof is the landed one with `PQI.covers_mul` replaced by
`PQI.covers_mulS` (plus the `wfI` side conditions it requires).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement or
definition is modified (this file only adds definitions and lemmas).
-/
import Kepler.Text.TaylorCert.PackedJetSym
import Kepler.Text.TaylorCert.PackedJetX
import Kepler.Text.TaylorCert.PackedAtanTightNative

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt dZero dOne dTwo dZeroI dInvOK dSqrtOK
   invFirst invSecond sqFirst sqSecond)
open Kepler.Text.TaylorSecond.NLI6
  (Jet Jet.eL dVB dPB dInv dSqrt dAtanWide dAtanVOK
   atanR atanValue atanFirst atanSecond atanSecondWide atanFirstRaw dZeroJet)
open Kepler.Text.TaylorCert.S1Trace
  (coversJet covers_refl coversJet_fst)

set_option autoImplicit false
set_option maxHeartbeats 8000000

/-! ## Validity of the fixed derivative brackets -/

theorem wfI_pInvFirstX (I : PQI) : wfI (pInvFirst I) := by
  show wfI (((pInv I).mul (pInv I)).neg)
  exact wfI_neg (wfI_mul _ _)

theorem wfI_pInvSecondX (I : PQI) : wfI (pInvSecond I) := by
  show wfI (pTwo.mul (((pInv I).mul (pInv I)).mul (pInv I)))
  exact wfI_mul _ _

theorem wfI_pSqSecondX (V : QI) (W : PQI) : wfI (pSqSecond V W) := by
  show wfI (((pSqFactor V).mul (pSqFactorP W)).neg)
  exact wfI_neg (wfI_mul _ _)

/-! ## The packed `inv` jet with `mulS` -/

/-- `pInvJet` with every interval product replaced by the sign-dispatched
`mulS` (same intervals on valid inputs). -/
def pInvJetS {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := pInv A.v
    g := fun i => (pInvFirst A.v).mulS (A.g i)
    e := fun i j => (((pInvSecond VB).mulS (PA j)).mulS (PA i)).add
      ((pInvFirst VB).mulS (A.e i j)) }

theorem wfP_pInvJetS {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A) :
    wfP (pInvJetS wp A) := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hVB : wfI (pVB wp A) :=
    wfI_of_toQI (wfI_of_covers (covers_pVB_dom w wp A hW hw hA)
      (dVB_valid w A.toJet hw hAval))
  have hPA : ∀ j, wfI (pPB wp A j) := fun j =>
    wfI_of_toQI (wfI_of_covers (covers_pPB_dom w wp A hW hw hA j)
      (dPB_valid w A.toJet hw hAval j))
  unfold pInvJetS
  refine ⟨wfI_pInv A.v, fun i => ?_, fun i j => ?_⟩
  · exact PQI.wfI_mulS (wfI_pInvFirstX A.v) (hA.2.1 i)
  · exact wfI_add (PQI.wfI_mulS (PQI.wfI_mulS (wfI_pInvSecondX (pVB wp A)) (hPA j)) (hPA i))
      (PQI.wfI_mulS (wfI_pInvFirstX (pVB wp A)) (hA.2.2 i j))

/-- **`pInvJetS` contains the kit's `dInv`** (the landed `coversJet_pInvJet`
with `PQI.covers_mul` replaced by `PQI.covers_mulS`). -/
theorem coversJet_pInvJetS {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A) (hs : dInvOK A.toJet.v = true) (hsv : dInvOK (pVB wp A).toQI = true) :
    coversJet (pInvJetS wp A).toJet (NLI6.dInv w A.toJet) = true := by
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
  have hPBwf : ∀ j, wfI (pPB wp A j) := fun j =>
    wfI_of_toQI (wfI_of_covers (hPBcov j) (hPBval j))
  have hsv' : dInvOK (NLI6.dVB w A.toJet) = true := dInvOK_mono hVBcov hsv
  have hvSelf : covers (pInv A.v).toQI (A.toJet.v).inv = true :=
    covers_pInv (covers_refl _) hA.1 (wfI_toQI hA.1) hs
  have hfSelf : covers (pInvFirst A.v).toQI (invFirst A.toJet.v) = true :=
    covers_pInvFirst (covers_refl _) hA.1 (wfI_toQI hA.1) hs
  have hfVB : covers (pInvFirst (pVB wp A)).toQI
      (invFirst (NLI6.dVB w A.toJet)) = true :=
    covers_pInvFirst hVBcov hVBwf hVBval hsv
  have hsVB : covers (pInvSecond (pVB wp A)).toQI
      (invSecond (NLI6.dVB w A.toJet)) = true :=
    covers_pInvSecond hVBcov hVBwf hVBval hsv
  unfold coversJet PJet.toJet pInvJetS NLI6.dInv
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_p hvSelf
  · exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_p (PQI.covers_mulS hfSelf (covers_refl _)
        (validQI_invFirst _) (wfI_toQI (hA.2.1 i)))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        have h1 : covers (((pInvSecond (pVB wp A)).mulS (pPB wp A j)).mulS
            (pPB wp A i)).toQI
            ((((invSecond (NLI6.dVB w A.toJet)).mul (NLI6.dPB w A.toJet j)).mul
              (NLI6.dPB w A.toJet i))) = true :=
          PQI.covers_mulS
            (PQI.covers_mulS hsVB (hPBcov j) (validQI_invSecond _) (hPBval j))
            (hPBcov i) (validQI_mul _ _) (hPBval i)
        have h2 : covers ((pInvFirst (pVB wp A)).mulS (A.e i j)).toQI
            ((invFirst (NLI6.dVB w A.toJet)).mul (A.toJet.e i j)) = true :=
          PQI.covers_mulS hfVB (covers_refl _) (validQI_invFirst _) (wfI_toQI (hA.2.2 i j))
        exact covers_roundQI_p (PQI.covers_add h1 h2)
      · rw [if_neg hij]

/-! ## The packed `sqrt` jet with `mulS` -/

def pSqrtJetS {n : Nat} (w : Fin n → PInt) (V1 V2 : QI) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := packQI V1
    g := fun i => (pSqFactor V1).mulS (A.g i)
    e := fun i j => (((pSqSecond V2 VB).mulS (PA j)).mulS (PA i)).add
      ((pSqFactor V2).mulS (A.e i j)) }

theorem wfP_pSqrtJetS {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (V1 V2 : QI) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A) (hV1 : V1.lo.toQ ≤ V1.hi.toQ) :
    wfP (pSqrtJetS wp V1 V2 A) := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hVB : wfI (pVB wp A) :=
    wfI_of_toQI (wfI_of_covers (covers_pVB_dom w wp A hW hw hA)
      (dVB_valid w A.toJet hw hAval))
  have hPA : ∀ j, wfI (pPB wp A j) := fun j =>
    wfI_of_toQI (wfI_of_covers (covers_pPB_dom w wp A hW hw hA j)
      (dPB_valid w A.toJet hw hAval j))
  unfold pSqrtJetS
  refine ⟨wfI_packQI hV1, fun i => ?_, fun i j => ?_⟩
  · exact PQI.wfI_mulS (wfI_pSqFactor V1) (hA.2.1 i)
  · exact wfI_add (PQI.wfI_mulS (PQI.wfI_mulS (wfI_pSqSecondX V2 (pVB wp A)) (hPA j)) (hPA i))
      (PQI.wfI_mulS (wfI_pSqFactor V2) (hA.2.2 i j))

/-- **`pSqrtJetS` contains the kit's `dSqrt`** (the landed `coversJet_pSqrtJet`
with `PQI.covers_mul` replaced by `PQI.covers_mulS`). -/
theorem coversJet_pSqrtJetS {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (V1 V2 : QI) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A)
    (hV1 : V1.lo.toQ ≤ V1.hi.toQ) (hV2 : V2.lo.toQ ≤ V2.hi.toQ)
    (hokV1 : pScaleTwoOK V1 = true) (hokV2 : pScaleTwoOK V2 = true)
    (hokVB : pScaleTwoPOK (pVB wp A) = true) :
    coversJet (pSqrtJetS wp V1 V2 A).toJet (NLI6.dSqrt w V1 V2 A.toJet) = true := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hVBcov : covers (pVB wp A).toQI (NLI6.dVB w A.toJet) = true :=
    covers_pVB_dom w wp A hW hw hA
  have hVBval : (NLI6.dVB w A.toJet).lo.toQ ≤ (NLI6.dVB w A.toJet).hi.toQ :=
    dVB_valid w A.toJet hw hAval
  have hPBcov : ∀ j, covers (pPB wp A j).toQI (NLI6.dPB w A.toJet j) = true :=
    fun j => covers_pPB_dom w wp A hW hw hA j
  have hPBval : ∀ j, (NLI6.dPB w A.toJet j).lo.toQ ≤ (NLI6.dPB w A.toJet j).hi.toQ :=
    fun j => dPB_valid w A.toJet hw hAval j
  have hPBwf : ∀ j, wfI (pPB wp A j) := fun j =>
    wfI_of_toQI (wfI_of_covers (hPBcov j) (hPBval j))
  have hsVB : covers (pSqSecond V2 (pVB wp A)).toQI
      (sqSecond V2 (NLI6.dVB w A.toJet)) = true :=
    covers_pSqSecond hVBcov hVBval hokV2 hokVB
  have hf1 : covers (pSqFactor V1).toQI (sqFirst V1) = true := covers_pSqFactor hokV1
  have hf2 : covers (pSqFactor V2).toQI (sqFirst V2) = true := covers_pSqFactor hokV2
  unfold coversJet PJet.toJet pSqrtJetS NLI6.dSqrt
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_p (covers_packQI V1)
  · exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_p (PQI.covers_mulS hf1 (covers_refl _)
        (validQI_sqFirst _) (wfI_toQI (hA.2.1 i)))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        have h1 : covers (((pSqSecond V2 (pVB wp A)).mulS (pPB wp A j)).mulS
            (pPB wp A i)).toQI
            ((((sqSecond V2 (NLI6.dVB w A.toJet)).mul (NLI6.dPB w A.toJet j)).mul
              (NLI6.dPB w A.toJet i))) = true :=
          PQI.covers_mulS
            (PQI.covers_mulS hsVB (hPBcov j) (validQI_sqSecond _ _) (hPBval j))
            (hPBcov i) (validQI_mul _ _) (hPBval i)
        have h2 : covers ((pSqFactor V2).mulS (A.e i j)).toQI
            ((sqFirst V2).mul (A.toJet.e i j)) = true :=
          PQI.covers_mulS hf2 (covers_refl _) (validQI_sqFirst _) (wfI_toQI (hA.2.2 i j))
        exact covers_roundQI_p (PQI.covers_add h1 h2)
      · rw [if_neg hij]

/-! ## The packed native `atan` jet with `mulS` -/

def pAtanNativeJetTS {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  let UFv : PQI := packQI (atanFirstRaw A.v.toQI)
  let UFb : PQI := packQI (atanFirstRaw VB.toQI)
  let CT : PQI := pCapTight VB
  { v := pAtanValueP A.v
    g := fun i => UFv.mulS (A.g i)
    e := fun i j => (((CT.mulS (PA j)).mulS (PA i)).add (UFb.mulS (A.e i j))) }

theorem wfP_pAtanNativeJetTS {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A) (hOK : pAtanValOK A.v = true) :
    wfP (pAtanNativeJetTS wp A) := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hVBcov : covers (pVB wp A).toQI (NLI6.dVB w A.toJet) = true :=
    covers_pVB_dom w wp A hW hw hA
  have hVBval : (NLI6.dVB w A.toJet).lo.toQ ≤ (NLI6.dVB w A.toJet).hi.toQ :=
    dVB_valid w A.toJet hw hAval
  have hVBwf : wfI (pVB wp A) := wfI_of_toQI (wfI_of_covers hVBcov hVBval)
  have hPA : ∀ j, wfI (pPB wp A j) := fun j =>
    wfI_of_toQI (wfI_of_covers (covers_pPB_dom w wp A hW hw hA j)
      (dPB_valid w A.toJet hw hAval j))
  have hUFv : wfI (packQI (atanFirstRaw A.v.toQI)) :=
    wfI_of_toQI (wfI_of_covers (covers_atanFirst (covers_refl _) hA.1 (wfI_toQI hA.1))
      (validQI_atanFirst _))
  have hUFb : wfI (packQI (atanFirstRaw (pVB wp A).toQI)) :=
    wfI_of_toQI (wfI_of_covers (covers_atanFirst hVBcov hVBwf hVBval)
      (validQI_atanFirst _))
  have hCT : wfI (pCapTight (pVB wp A)) :=
    wfI_of_toQI (wfI_of_covers (covers_pCapTight_atanSecondWide hVBcov hVBwf hVBval)
      (validQI_atanSecondWide _))
  have hV : wfI (pAtanValueP A.v) :=
    wfI_of_toQI (wfI_of_covers (covers_pAtanValueP hA.1 hOK)
      (validQI_atanValueWide A.v.toQI (wfI_toQI hA.1)))
  unfold pAtanNativeJetTS
  refine ⟨hV, fun i => ?_, fun i j => ?_⟩
  · exact PQI.wfI_mulS hUFv (hA.2.1 i)
  · exact wfI_add (PQI.wfI_mulS (PQI.wfI_mulS hCT (hPA j)) (hPA i))
      (PQI.wfI_mulS hUFb (hA.2.2 i j))

/-- **`pAtanNativeJetTS` contains the kit's wide `atan` step** (the landed
`coversJet_pAtanNativeJetT` with `PQI.covers_mul` replaced by
`PQI.covers_mulS`). -/
theorem coversJet_pAtanNativeJetTS {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A)
    (hOK : pAtanValOK A.v = true) :
    coversJet (pAtanNativeJetTS wp A).toJet (NLI6.dAtanWide w A.toJet) = true := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hVBcov : covers (pVB wp A).toQI (NLI6.dVB w A.toJet) = true :=
    covers_pVB_dom w wp A hW hw hA
  have hVBval : (NLI6.dVB w A.toJet).lo.toQ ≤ (NLI6.dVB w A.toJet).hi.toQ :=
    dVB_valid w A.toJet hw hAval
  have hVBp : wfI (pVB wp A) := wfI_of_toQI (wfI_of_covers hVBcov hVBval)
  have hPBcov : ∀ j, covers (pPB wp A j).toQI (NLI6.dPB w A.toJet j) = true :=
    fun j => covers_pPB_dom w wp A hW hw hA j
  have hPBval : ∀ j, (NLI6.dPB w A.toJet j).lo.toQ ≤ (NLI6.dPB w A.toJet j).hi.toQ :=
    fun j => dPB_valid w A.toJet hw hAval j
  have hPBwf : ∀ j, wfI (pPB wp A j) := fun j =>
    wfI_of_toQI (wfI_of_covers (hPBcov j) (hPBval j))
  have hCT : covers (pCapTight (pVB wp A)).toQI (atanSecondWide (NLI6.dVB w A.toJet)) = true :=
    covers_pCapTight_atanSecondWide hVBcov hVBp hVBval
  have hUFb : covers (packQI (atanFirstRaw (pVB wp A).toQI)).toQI
      (atanFirst (NLI6.dVB w A.toJet)) = true :=
    covers_atanFirst hVBcov hVBp hVBval
  have hUFv : covers (packQI (atanFirstRaw A.v.toQI)).toQI (atanFirst A.toJet.v) = true :=
    covers_atanFirst (covers_refl _) hA.1 (wfI_toQI hA.1)
  have hwfCT : wfI (pCapTight (pVB wp A)) :=
    wfI_of_toQI (wfI_of_covers (covers_pCapTight_atanSecondWide hVBcov hVBp hVBval)
      (validQI_atanSecondWide _))
  have hwfUFb : wfI (packQI (atanFirstRaw (pVB wp A).toQI)) :=
    wfI_of_toQI (wfI_of_covers (covers_atanFirst hVBcov hVBp hVBval)
      (validQI_atanFirst _))
  have hwfUFv : wfI (packQI (atanFirstRaw A.v.toQI)) :=
    wfI_of_toQI (wfI_of_covers (covers_atanFirst (covers_refl _) hA.1 (wfI_toQI hA.1))
      (validQI_atanFirst _))
  unfold coversJet PJet.toJet pAtanNativeJetTS NLI6.dAtanWide
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_p (covers_pAtanValueP hA.1 hOK)
  · exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_p (PQI.covers_mulS hUFv (covers_refl _)
        (validQI_atanFirst _) (wfI_toQI (hA.2.1 i)))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        have h1 : covers (((pCapTight (pVB wp A)).mulS (pPB wp A j)).mulS
            (pPB wp A i)).toQI
            ((((atanSecondWide (NLI6.dVB w A.toJet)).mul (NLI6.dPB w A.toJet j)).mul
              (NLI6.dPB w A.toJet i))) = true :=
          PQI.covers_mulS
            (PQI.covers_mulS hCT (hPBcov j) (validQI_atanSecondWide _) (hPBval j))
            (hPBcov i) (validQI_mul _ _) (hPBval i)
        have h2 : covers ((packQI (atanFirstRaw (pVB wp A).toQI)).mulS
            (A.e i j)).toQI
            ((atanFirst (NLI6.dVB w A.toJet)).mul (A.toJet.e i j)) = true :=
          PQI.covers_mulS hUFb (covers_refl _)
            (validQI_atanFirst _) (wfI_toQI (hA.2.2 i j))
        exact covers_roundQI_p (PQI.covers_add h1 h2)
      · rw [if_neg hij]

#print axioms pInvJetS
#print axioms wfP_pInvJetS
#print axioms coversJet_pInvJetS
#print axioms pSqrtJetS
#print axioms wfP_pSqrtJetS
#print axioms coversJet_pSqrtJetS
#print axioms pAtanNativeJetTS
#print axioms wfP_pAtanNativeJetTS
#print axioms coversJet_pAtanNativeJetTS

end Packed
end Kepler.Text.TaylorCert
