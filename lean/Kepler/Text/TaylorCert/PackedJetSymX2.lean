/-
Kepler.Text.TaylorCert.PackedJetSymX2 — lane `t11-prulex-k2-chain-w1`
(2026-12-07).  The tag-11 **general wide** and tag-12 **tight** packed jets.

Both are the landed `pAtanNativeJetTS` with the value channel swapped:

* `pAtanNativeJetSX`: value `pAtanValuePX` (endpoint-wise wide bracket, no
  guard, both signs) — covers `NLI6.dAtanWide`;
* `pAtanNativeJetST`: value `pAtanValuePT` (tag-12 tight bracket, no guard) —
  covers `NLI6.dAtanT`.

The gradient/Hessian channels are the landed `mulS` ones (`pCapTight`,
`atanFirstRaw`, `pVB`/`pPB` inflation), so the dominance proofs are the landed
`coversJet_pAtanNativeJetTS` body with the value bullet replaced.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement
or definition is modified.
-/
import Kepler.Text.TaylorCert.PackedAtanValueX
import Kepler.Text.TaylorCert.PackedJetSymX

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## The jets -/

/-- The tag-11 general wide jet: value `pAtanValuePX`, landed tail. -/
def pAtanNativeJetSX {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  { v := pAtanValuePX A.v
    g := (pAtanNativeJetTS w A).g
    e := (pAtanNativeJetTS w A).e }

/-- The tag-12 tight jet: value `pAtanValuePT`, landed tail. -/
def pAtanNativeJetST {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  { v := pAtanValuePT A.v
    g := (pAtanNativeJetTS w A).g
    e := (pAtanNativeJetTS w A).e }

/-! ## Generic value-swap validity -/

theorem wfP_pAtanJetTail {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (A : PJet n)
    (V : PQI)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A) (hV : wfI V) :
    wfP ({ v := V, g := (pAtanNativeJetTS wp A).g,
           e := (pAtanNativeJetTS wp A).e } : PJet n) := by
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
  refine ⟨hV, fun i => ?_, fun i j => ?_⟩
  · exact PQI.wfI_mulS hUFv (hA.2.1 i)
  · exact wfI_add (PQI.wfI_mulS (PQI.wfI_mulS hCT (hPA j)) (hPA i))
      (PQI.wfI_mulS hUFb (hA.2.2 i j))

/-! ## Generic value-swap dominance (wide target) -/

theorem coversJet_pAtanJetTailWide {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (A : PJet n) (V : PQI)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A)
    (hval : covers V.toQI (atanValueWide A.toJet.v) = true) :
    coversJet ({ v := V, g := (pAtanNativeJetTS wp A).g,
                 e := (pAtanNativeJetTS wp A).e } : PJet n).toJet
      (NLI6.dAtanWide w A.toJet) = true := by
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
  have hCT : covers (pCapTight (pVB wp A)).toQI (atanSecondWide (NLI6.dVB w A.toJet)) = true :=
    covers_pCapTight_atanSecondWide hVBcov hVBp hVBval
  have hUFb : covers (packQI (atanFirstRaw (pVB wp A).toQI)).toQI
      (atanFirst (NLI6.dVB w A.toJet)) = true :=
    covers_atanFirst hVBcov hVBp hVBval
  have hUFv : covers (packQI (atanFirstRaw A.v.toQI)).toQI (atanFirst A.toJet.v) = true :=
    covers_atanFirst (covers_refl _) hA.1 (wfI_toQI hA.1)
  unfold coversJet PJet.toJet pAtanNativeJetTS NLI6.dAtanWide
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_p hval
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

/-! ## Generic value-swap dominance (tag-12 tight target) -/

theorem coversJet_pAtanJetTailTight {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (A : PJet n) (V : PQI)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A)
    (hval : covers V.toQI (atanValueT A.toJet.v) = true) :
    coversJet ({ v := V, g := (pAtanNativeJetTS wp A).g,
                 e := (pAtanNativeJetTS wp A).e } : PJet n).toJet
      (NLI6.dAtanT w A.toJet) = true := by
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
  have hCT : covers (pCapTight (pVB wp A)).toQI (atanSecondWide (NLI6.dVB w A.toJet)) = true :=
    covers_pCapTight_atanSecondWide hVBcov hVBp hVBval
  have hUFb : covers (packQI (atanFirstRaw (pVB wp A).toQI)).toQI
      (atanFirst (NLI6.dVB w A.toJet)) = true :=
    covers_atanFirst hVBcov hVBp hVBval
  have hUFv : covers (packQI (atanFirstRaw A.v.toQI)).toQI (atanFirst A.toJet.v) = true :=
    covers_atanFirst (covers_refl _) hA.1 (wfI_toQI hA.1)
  unfold coversJet PJet.toJet pAtanNativeJetTS NLI6.dAtanT
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_p hval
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

/-! ## Instances -/

theorem wfP_pAtanNativeJetSX {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A) :
    wfP (pAtanNativeJetSX wp A) :=
  wfP_pAtanJetTail w wp A (pAtanValuePX A.v) hW hw hA (wfI_pAtanValuePX hA.1)

theorem coversJet_pAtanNativeJetSX {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A) :
    coversJet (pAtanNativeJetSX wp A).toJet (NLI6.dAtanWide w A.toJet) = true :=
  coversJet_pAtanJetTailWide w wp A (pAtanValuePX A.v) hW hw hA
    (covers_pAtanValuePX hA.1)

theorem wfP_pAtanNativeJetST {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A) :
    wfP (pAtanNativeJetST wp A) :=
  wfP_pAtanJetTail w wp A (pAtanValuePT A.v) hW hw hA (wfI_pAtanValuePT hA.1)

theorem coversJet_pAtanNativeJetST {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A) :
    coversJet (pAtanNativeJetST wp A).toJet (NLI6.dAtanT w A.toJet) = true :=
  coversJet_pAtanJetTailTight w wp A (pAtanValuePT A.v) hW hw hA
    (covers_pAtanValuePT hA.1)

#print axioms wfP_pAtanNativeJetSX
#print axioms coversJet_pAtanNativeJetSX
#print axioms wfP_pAtanNativeJetST
#print axioms coversJet_pAtanNativeJetST

end Packed
end Kepler.Text.TaylorCert
