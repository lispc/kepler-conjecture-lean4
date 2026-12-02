/-
Kepler.Text.TaylorCert.PackedJetX — lane `packed-ops-ext-w1` (2026-12-03).

**The packed `inv` / `sqrt` / `atan` rule outputs and their domination.**

`pInvJet` (mirror of `NLI6.dInv`), `pSqrtJet` (mirror of `NLI6.dSqrt`) and
`pAtanJet` (mirror of `NLI6.dAtan`) are the packed replacements for the three
`evalStep` delegations of `PackedRule.pRuleWith`.  Each is proved to *contain*
the kit rule on the exact image of the packed children (`coversJet_p*`), under
the guards the packed rule tests:

* `inv`: `dInvOK` on the child's value (identical image) and on the packed
  `pVB` (which contains the exact `dVB`, so the test is stricter);
* `sqrt`: the kit's `dSqrtOK` on the child value / packed `pVB`, plus the
  grid sign tests `pScaleTwoOK V1`, `pScaleTwoOK V2`, `pScaleTwoPOK (pVB …)`;
* `atan`: `dAtanVOK` on the child (identical image) and `atanR ≤ 1` on the
  packed `pVB` (which contains the exact `dVB`).

The `atan` value/derivative channels use the constant brackets `pPM1`/`pUnit`
(see `PackedExt`): this trades interval width on the `atan` outputs for a rule
that never evaluates a Taylor polynomial in the kernel.  The widening only
propagates into *hints* (enclosures), never into a tightened guard: a wider
interval can only make a guard fail, and no `inv`/`sqrt` node of the T11 leaf
depends on an `atan` output (checked on the DAG).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.PackedExt

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.HOL2 (roundB roundB_pos)
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_add toQ_sub toQ_neg toQ_mul toQ_inv toQ_min toQ_max
   toQ_dZero toQ_dOne toQ_dTwo dZero dOne dTwo dZeroI dHalf
   dInvOK dInvOK_sound dSqrtOK dSqrtOK_sound dPos dPos_sound dNeg dNeg_sound
   invFirst invSecond sqFirst sqSecond)
open Kepler.Text.TaylorSecond.NLI6
  (Jet Jet.eL dSum2 dErr dInfl dVB dPB dMul dInv dSqrt dAtan dAtanOK dAtanVOK dAtanFOK
   atanR atanValue atanFirst atanSecond dZeroJet)
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl covers_refl coversJet_fst)

set_option autoImplicit false

/-! ## The packed `inv` jet -/

/-- Packed mirror of `NLI6.dInv`: value `pInv A.v`, gradient
`invFirst A.v ⊗ A.g`, Hessian `(invSecond VB · PA_j)·PA_i + invFirst VB · A.e`. -/
def pInvJet {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := pInv A.v
    g := fun i => (pInvFirst A.v).mul (A.g i)
    e := fun i j => (((pInvSecond VB).mul (PA j)).mul (PA i)).add
      ((pInvFirst VB).mul (A.e i j)) }

theorem wfP_pInvJet {n : Nat} (w : Fin n → PInt) (A : PJet n) (hA : wfP A) :
    wfP (pInvJet w A) :=
  ⟨wfI_pInv A.v, fun i => wfI_mul _ _, fun i j =>
    wfI_add (wfI_mul _ _) (wfI_mul _ _)⟩

set_option maxHeartbeats 2000000 in
/-- **Packed `inv` dominates the kit's `dInv`.** -/
theorem coversJet_pInvJet {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A) (hs : dInvOK A.toJet.v = true) (hsv : dInvOK (pVB wp A).toQI = true) :
    coversJet (pInvJet wp A).toJet (NLI6.dInv w A.toJet) = true := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hVBcov : covers (pVB wp A).toQI (NLI6.dVB w A.toJet) = true :=
    covers_pVB_dom w wp A hW hw hA
  have hVBval : (NLI6.dVB w A.toJet).lo.toQ ≤ (NLI6.dVB w A.toJet).hi.toQ :=
    dVB_valid w A.toJet hw hAval
  have hVBwf : wfI (pVB wp A) := wfI_of_toQI (wfI_of_covers hVBcov hVBval)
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
  unfold coversJet PJet.toJet pInvJet NLI6.dInv
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- value
    exact covers_roundQI_p hvSelf
  · -- gradient
    exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_p (PQI.covers_mul hfSelf (covers_refl _)
        (validQI_invFirst _) (wfI_toQI (hA.2.1 i)))
  · -- Hessian (lower triangle)
    exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        have h1 : covers (((pInvSecond (pVB wp A)).mul (pPB wp A j)).mul (pPB wp A i)).toQI
            ((((invSecond (NLI6.dVB w A.toJet)).mul (NLI6.dPB w A.toJet j)).mul
              (NLI6.dPB w A.toJet i))) = true :=
          PQI.covers_mul
            (PQI.covers_mul hsVB (covers_pPB_dom w wp A hW hw hA j)
              (validQI_invSecond _) (dPB_valid w A.toJet hw hAval j))
            (covers_pPB_dom w wp A hW hw hA i)
            (validQI_mul _ _) (dPB_valid w A.toJet hw hAval i)
        have h2 : covers ((pInvFirst (pVB wp A)).mul (A.e i j)).toQI
            ((invFirst (NLI6.dVB w A.toJet)).mul (A.toJet.e i j)) = true :=
          PQI.covers_mul hfVB (covers_refl _) (validQI_invFirst _) (wfI_toQI (hA.2.2 i j))
        exact covers_roundQI_p (PQI.covers_add h1 h2)
      · rw [if_neg hij]

/-! ## The packed `sqrt` jet -/

/-- Packed mirror of `NLI6.dSqrt`: value `packQI V1`, gradient
`sqFirst V1 ⊗ A.g`, Hessian `(sqSecond V2 VB · PA_j)·PA_i + sqFirst V2 · A.e`. -/
def pSqrtJet {n : Nat} (w : Fin n → PInt) (V1 V2 : QI) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := packQI V1
    g := fun i => (pSqFactor V1).mul (A.g i)
    e := fun i j => (((pSqSecond V2 VB).mul (PA j)).mul (PA i)).add
      ((pSqFactor V2).mul (A.e i j)) }

theorem wfP_pSqrtJet {n : Nat} (w : Fin n → PInt) (V1 V2 : QI) (A : PJet n)
    (hV1 : V1.lo.toQ ≤ V1.hi.toQ) : wfP (pSqrtJet w V1 V2 A) :=
  ⟨wfI_packQI hV1, fun i => wfI_mul _ _, fun i j =>
    wfI_add (wfI_mul _ _) (wfI_mul _ _)⟩

set_option maxHeartbeats 2000000 in
/-- **Packed `sqrt` dominates the kit's `dSqrt`.** -/
theorem coversJet_pSqrtJet {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (V1 V2 : QI) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A)
    (hV1 : V1.lo.toQ ≤ V1.hi.toQ) (hV2 : V2.lo.toQ ≤ V2.hi.toQ)
    (hokV1 : pScaleTwoOK V1 = true) (hokV2 : pScaleTwoOK V2 = true)
    (hokVB : pScaleTwoPOK (pVB wp A) = true) :
    coversJet (pSqrtJet wp V1 V2 A).toJet (NLI6.dSqrt w V1 V2 A.toJet) = true := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hVBcov : covers (pVB wp A).toQI (NLI6.dVB w A.toJet) = true :=
    covers_pVB_dom w wp A hW hw hA
  have hVBval : (NLI6.dVB w A.toJet).lo.toQ ≤ (NLI6.dVB w A.toJet).hi.toQ :=
    dVB_valid w A.toJet hw hAval
  unfold coversJet PJet.toJet pSqrtJet NLI6.dSqrt
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- value
    exact covers_roundQI_p (covers_packQI V1)
  · -- gradient
    exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_p (PQI.covers_mul (covers_pSqFactor hokV1) (covers_refl _)
        (validQI_sqFirst _) (wfI_toQI (hA.2.1 i)))
  · -- Hessian (lower triangle)
    exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        have h1 : covers (((pSqSecond V2 (pVB wp A)).mul (pPB wp A j)).mul (pPB wp A i)).toQI
            ((((sqSecond V2 (NLI6.dVB w A.toJet)).mul (NLI6.dPB w A.toJet j)).mul
              (NLI6.dPB w A.toJet i))) = true :=
          PQI.covers_mul
            (PQI.covers_mul (covers_pSqSecond hVBcov hVBval hokV2 hokVB)
              (covers_pPB_dom w wp A hW hw hA j)
              (validQI_sqSecond _ _) (dPB_valid w A.toJet hw hAval j))
            (covers_pPB_dom w wp A hW hw hA i)
            (validQI_mul _ _) (dPB_valid w A.toJet hw hAval i)
        have h2 : covers ((pSqFactor V2).mul (A.e i j)).toQI
            ((sqFirst V2).mul (A.toJet.e i j)) = true :=
          PQI.covers_mul (covers_pSqFactor hokV2) (covers_refl _)
            (validQI_sqFirst _) (wfI_toQI (hA.2.2 i j))
        exact covers_roundQI_p (PQI.covers_add h1 h2)
      · rw [if_neg hij]

/-! ## The packed `atan` jet -/

/-- Packed mirror of `NLI6.dAtan`: the constant `[-1,1]` value bracket, the
constant `[0,1]` first-derivative bracket and the constant `[-1,1]`
second-derivative bracket (see `PackedExt`), combined with the packed partial
boxes. -/
def pAtanJet {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := pPM1
    g := fun i => pUnit.mul (A.g i)
    e := fun i j => ((pPM1.mul (PA j)).mul (PA i)).add (pUnit.mul (A.e i j)) }

theorem wfP_pAtanJet {n : Nat} (w : Fin n → PInt) (A : PJet n) : wfP (pAtanJet w A) :=
  ⟨pPM1_wf, fun i => wfI_mul _ _, fun i j => wfI_add (wfI_mul _ _) (wfI_mul _ _)⟩

set_option maxHeartbeats 2000000 in
/-- **Packed `atan` dominates the kit's `dAtan`.**  The gradient/Hessian
brackets are constants; the value bracket is the constant `[-1,1]`. -/
theorem coversJet_pAtanJet {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A) (hVOK : NLI6.dAtanVOK A.toJet = true)
    (hRVBp : (atanR (pVB wp A).toQI).toQ ≤ 1) :
    coversJet (pAtanJet wp A).toJet (NLI6.dAtan w A.toJet) = true := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hVBcov : covers (pVB wp A).toQI (NLI6.dVB w A.toJet) = true :=
    covers_pVB_dom w wp A hW hw hA
  have hVBval : (NLI6.dVB w A.toJet).lo.toQ ≤ (NLI6.dVB w A.toJet).hi.toQ :=
    dVB_valid w A.toJet hw hAval
  have hRsign : (dPos A.toJet.v.lo || dNeg A.toJet.v.hi) = true :=
    NLI6.dAtanVOK_sign hVOK
  have hRv : (atanR A.toJet.v).toQ ≤ 1 := NLI6.dAtanVOK_R hVOK
  have hRVB : (atanR (NLI6.dVB w A.toJet)).toQ ≤ 1 :=
    le_trans (atanR_mono hVBcov hVBval) hRVBp
  have hIv : A.toJet.v.lo.toQ ≤ A.toJet.v.hi.toQ := hAval.v
  unfold coversJet PJet.toJet pAtanJet NLI6.dAtan
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- value: constant `[-1,1]` bracket
    exact covers_pPM1_atanValue hRsign hIv hRv
  · -- gradient: constant `[0,1]` bracket
    exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_p (PQI.covers_mul (covers_pUnit_atanFirst _) (covers_refl _)
        (validQI_atanFirst _) (wfI_toQI (hA.2.1 i)))
  · -- Hessian: constant `[-1,1]` / `[0,1]` brackets
    exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        have h1 : covers (((pPM1.mul (pPB wp A j)).mul (pPB wp A i))).toQI
            ((((atanSecond (NLI6.dVB w A.toJet)).mul (NLI6.dPB w A.toJet j)).mul
              (NLI6.dPB w A.toJet i))) = true :=
          PQI.covers_mul
            (PQI.covers_mul (covers_pPM1_atanSecond hRVB)
              (covers_pPB_dom w wp A hW hw hA j)
              (validQI_atanSecond _) (dPB_valid w A.toJet hw hAval j))
            (covers_pPB_dom w wp A hW hw hA i)
            (validQI_mul _ _) (dPB_valid w A.toJet hw hAval i)
        have h2 : covers ((pUnit.mul (A.e i j))).toQI
            ((atanFirst (NLI6.dVB w A.toJet)).mul (A.toJet.e i j)) = true :=
          PQI.covers_mul (covers_pUnit_atanFirst _) (covers_refl _)
            (validQI_atanFirst _) (wfI_toQI (hA.2.2 i j))
        exact covers_roundQI_p (PQI.covers_add h1 h2)
      · rw [if_neg hij]

#print axioms wfP_pInvJet
#print axioms coversJet_pInvJet
#print axioms wfP_pSqrtJet
#print axioms coversJet_pSqrtJet
#print axioms wfP_pAtanJet
#print axioms coversJet_pAtanJet

end Packed
end Kepler.Text.TaylorCert
