/-
Kepler.Text.TaylorCert.PackedJetSymW — lane `t11-prulex-tag-coverage-w1`
(2026-12-07).  The wide-negative tag-11 packed jet: `pAtanNativeJetTS` with
the value channel swapped to the wide-negative bracket `pAtanValuePW`
(guard `pAtanValOKW`: upper endpoint below zero), with its well-formedness
and dominance lemmas against the kit's `dAtanWide`.

Every existing declaration is untouched.  Trust: no `axiom` / `sorry` /
`admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedJetSymX
import Kepler.Text.TaylorCert.PackedAtanValueW

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The packed wide-negative `atan` value guard: the child's packed value
box has its upper endpoint below zero (the corpus-wide invariant of every
wide tag-11 site). -/
def pAtanValOKW (V : PQI) : Bool := PInt.lt V.hi pZero

/-- The wide-negative `atan` jet: value channel `pAtanValuePW`, first and
second channels as in the landed `pAtanNativeJetTS`. -/
def pAtanNativeJetTSW {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  { v := pAtanValuePW A.v
    g := (pAtanNativeJetTS w A).g
    e := (pAtanNativeJetTS w A).e }

theorem wfP_pAtanNativeJetTSW {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A) (hOK : pAtanValOKW A.v = true) :
    wfP (pAtanNativeJetTSW wp A) := by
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
  have hV : wfI (pAtanValuePW A.v) := wfI_pAtanValuePW hA.1 hOK
  unfold pAtanNativeJetTSW
  refine ⟨hV, fun i => ?_, fun i j => ?_⟩
  · exact PQI.wfI_mulS hUFv (hA.2.1 i)
  · exact wfI_add (PQI.wfI_mulS (PQI.wfI_mulS hCT (hPA j)) (hPA i))
      (PQI.wfI_mulS hUFb (hA.2.2 i j))

/-- **`pAtanNativeJetTSW` contains the kit's wide `atan` step** for
negative-box children: the landed `coversJet_pAtanNativeJetTS` with the
value channel's guard replaced by `pAtanValOKW`. -/
theorem coversJet_pAtanNativeJetTSW {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A)
    (hOK : pAtanValOKW A.v = true) :
    coversJet (pAtanNativeJetTSW wp A).toJet (NLI6.dAtanWide w A.toJet) = true := by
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
  have hOKV : covers (pAtanValuePW A.v).toQI (atanValueWide A.toJet.v) = true :=
    covers_pAtanValuePW hA.1 hOK
  unfold coversJet PJet.toJet pAtanNativeJetTSW pAtanNativeJetTS NLI6.dAtanWide
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_p hOKV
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
          PQI.covers_mulS hUFb (covers_refl _) (validQI_atanFirst _)
            (wfI_toQI (hA.2.2 i j))
        exact covers_roundQI_p (PQI.covers_add h1 h2)
      · rw [if_neg hij]

end Packed
end Kepler.Text.TaylorCert
