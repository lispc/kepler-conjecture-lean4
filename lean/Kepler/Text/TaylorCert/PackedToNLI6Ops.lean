
/-
Kepler.Text.TaylorCert.PackedToNLI6Ops — lane `t11-222-land-w1` (2026-12-06).

**C1-a..d: `coversJet` monotonicity of the exact data rules `dAdd`/`dSub`/
`dMul`/`dInv`/`dSqrt`.**

Each theorem is the exact-vs-exact counterpart of a landed packed-coverage
lemma (`PackedCheck.coversJet_pAddJet`/`pSubJet`/`pMulJet`,
`PackedExt`-style `pInv`/`pSqrt` coverage): the interval work is done by
`covers_add_QI`/`covers_neg_QI`/`covers_mul_QI`/`covers_roundQI_mono`
(`PackedToNLI6Guards`), and the `dVB`/`dPB` inflation monotonicity by
`covers_dVB`/`covers_dPB`.

Hypotheses follow the packed walk's own guards: `dInvOK A.v` for tag `5` and
`dSqrtOK (dVB w A) V2` for tag `6`, both checked on the *wider* (packed) child.
The inner (exact) child must be valid (`wfJet`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; this file only adds
definitions and lemmas.
-/
import Kepler.Text.TaylorCert.PackedToNLI6Guards
import Kepler.Text.TaylorCert.PackedToNLI6Atan

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI toQ_le toQ_lt toQ_neg toQ_add toQ_sub toQ_mul toQ_inv toQ_min toQ_max
   toQ_dZero toQ_dOne toQ_dTwo roundQI dZero dOne dTwo dInvOK dSqrtOK dPos
   invFirst invSecond sqFirst sqSecond dPos_sound dSqrtOK_sound)
open Kepler.Text.TaylorCert.S1Trace (coversJet coversJet_fst coversJet_g coversJet_e covers_refl)

set_option autoImplicit false

/-! ## Interval-level add / sub -/

/-- `QI.sub` containment. -/
theorem covers_sub_QI {A A' B B' : QI} (hA : covers A A' = true) (hB : covers B B' = true) :
    covers (A.sub B) (A'.sub B') = true :=
  covers_add_QI hA (covers_neg_QI hB)

/-! ## `dAdd` / `dSub` -/

theorem coversJet_dAdd {n : Nat} {A A' B B' : Jet n}
    (hA : coversJet A A') (hB : coversJet B B') :
    coversJet (NLI6.dAdd A B) (NLI6.dAdd A' B') = true := by
  unfold coversJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_mono (covers_add_QI (coversJet_fst hA) (coversJet_fst hB))
  · exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_mono (covers_add_QI (coversJet_g hA i) (coversJet_g hB i))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        exact covers_roundQI_mono
          (covers_add_QI (coversJet_e hA i j hij) (coversJet_e hB i j hij))
      · rw [if_neg hij]

theorem coversJet_dSub {n : Nat} {A A' B B' : Jet n}
    (hA : coversJet A A') (hB : coversJet B B') :
    coversJet (NLI6.dSub A B) (NLI6.dSub A' B') = true := by
  unfold coversJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_mono (covers_sub_QI (coversJet_fst hA) (coversJet_fst hB))
  · exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_mono (covers_sub_QI (coversJet_g hA i) (coversJet_g hB i))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        exact covers_roundQI_mono
          (covers_sub_QI (coversJet_e hA i j hij) (coversJet_e hB i j hij))
      · rw [if_neg hij]

/-! ## `dMul` -/

theorem coversJet_dMul {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' B B' : Jet n} (hA : coversJet A A') (hB : coversJet B B')
    (hwfA' : wfJet A') (hwfB' : wfJet B') :
    coversJet (NLI6.dMul w A B) (NLI6.dMul w A' B') = true := by
  have hVA : covers (NLI6.dVB w A) (NLI6.dVB w A') = true := covers_dVB w hw hA
  have hVB : covers (NLI6.dVB w B) (NLI6.dVB w B') = true := covers_dVB w hw hB
  have hPA : ∀ i, covers (NLI6.dPB w A i) (NLI6.dPB w A' i) = true :=
    fun i => covers_dPB w hw hA i
  have hPB : ∀ i, covers (NLI6.dPB w B i) (NLI6.dPB w B' i) = true :=
    fun i => covers_dPB w hw hB i
  have hPAv : ∀ i, QV (NLI6.dPB w A' i) := fun i => dPB_valid w A' hw hwfA' i
  have hPBv : ∀ i, QV (NLI6.dPB w B' i) := fun i => dPB_valid w B' hw hwfB' i
  have hVAv : QV (NLI6.dVB w A') := dVB_valid w A' hw hwfA'
  have hVBv : QV (NLI6.dVB w B') := dVB_valid w B' hw hwfB'
  unfold coversJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_mono
      (covers_mul_QI (coversJet_fst hA) (coversJet_fst hB) hwfA'.v hwfB'.v)
  · exact List.all_eq_true.mpr fun i _ => covers_roundQI_mono
      (covers_add_QI
        (covers_mul_QI (coversJet_fst hA) (coversJet_g hB i) hwfA'.v (hwfB'.g i))
        (covers_mul_QI (coversJet_fst hB) (coversJet_g hA i) hwfB'.v (hwfA'.g i)))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        refine covers_roundQI_mono (covers_add_QI (covers_add_QI ?_ ?_) (covers_add_QI ?_ ?_))
        · exact covers_mul_QI hVA (coversJet_e hB i j hij) hVAv
            (hwfB'.e i j hij)
        · exact covers_mul_QI (hPB i) (hPA j) (hPBv i) (hPAv j)
        · exact covers_mul_QI hVB (coversJet_e hA i j hij) hVBv
            (hwfA'.e i j hij)
        · exact covers_mul_QI (hPA i) (hPB j) (hPAv i) (hPBv j)
      · rw [if_neg hij]

/-! ## `dInv` -/

/-- `invFirst` containment. -/
theorem covers_invFirst_QI {I J : QI} (h : covers I J = true)
    (hI : I.lo.toQ ≤ I.hi.toQ) (hJ : J.lo.toQ ≤ J.hi.toQ) (hs : dInvOK I = true) :
    covers (invFirst I) (invFirst J) = true := by
  have h1 : covers (QI.inv I) (QI.inv J) = true := covers_inv_hom h hI hJ hs
  exact covers_neg_QI (covers_mul_QI h1 h1 (QV.inv _) (QV.inv _))

/-- `invSecond` containment. -/
theorem covers_invSecond_QI {I J : QI} (h : covers I J = true)
    (hI : I.lo.toQ ≤ I.hi.toQ) (hJ : J.lo.toQ ≤ J.hi.toQ) (hs : dInvOK I = true) :
    covers (invSecond I) (invSecond J) = true := by
  have h1 : covers (QI.inv I) (QI.inv J) = true := covers_inv_hom h hI hJ hs
  have h2 : covers (QI.mul (QI.inv I) (QI.inv I)) (QI.mul (QI.inv J) (QI.inv J)) = true :=
    covers_mul_QI h1 h1 (QV.inv _) (QV.inv _)
  have h3 : covers (QI.mul (QI.mul (QI.inv I) (QI.inv I)) (QI.inv I))
      (QI.mul (QI.mul (QI.inv J) (QI.inv J)) (QI.inv J)) = true :=
    covers_mul_QI h2 h1 (QV.mul _ _) (QV.inv _)
  exact covers_mul_QI (covers_refl (QI.const dTwo)) h3 (QV.const _) (QV.mul _ _)

theorem coversJet_dInv {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') (hinv : dInvOK A.v = true)
    (hinvB : dInvOK (NLI6.dVB w A) = true)
    (hwfA : wfJet A) (hwfA' : wfJet A') :
    coversJet (NLI6.dInv w A) (NLI6.dInv w A') = true := by
  have hVB : covers (NLI6.dVB w A) (NLI6.dVB w A') = true := covers_dVB w hw hA
  have hVBv : QV (NLI6.dVB w A) := dVB_valid w A hw hwfA
  have hVB'v : QV (NLI6.dVB w A') := dVB_valid w A' hw hwfA'
  have hUF : covers (invFirst (NLI6.dVB w A)) (invFirst (NLI6.dVB w A')) = true :=
    covers_invFirst_QI hVB hVBv hVB'v hinvB
  have hUS : covers (invSecond (NLI6.dVB w A)) (invSecond (NLI6.dVB w A')) = true :=
    covers_invSecond_QI hVB hVBv hVB'v hinvB
  have hVF : covers (invFirst A.v) (invFirst A'.v) = true :=
    covers_invFirst_QI (coversJet_fst hA) hwfA.v hwfA'.v hinv
  have hPA : ∀ i, covers (NLI6.dPB w A i) (NLI6.dPB w A' i) = true :=
    fun i => covers_dPB w hw hA i
  have hPAv : ∀ i, QV (NLI6.dPB w A' i) := fun i => dPB_valid w A' hw hwfA' i
  unfold coversJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_mono (covers_inv_hom (coversJet_fst hA) hwfA.v hwfA'.v hinv)
  · exact List.all_eq_true.mpr fun i _ => covers_roundQI_mono
      (covers_mul_QI hVF (coversJet_g hA i) (QV.invFirst _) (hwfA'.g i))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        refine covers_roundQI_mono (covers_add_QI ?_ ?_)
        · exact covers_mul_QI (covers_mul_QI hUS (hPA j) (QV.invSecond _) (hPAv j))
            (hPA i) (QV.mul _ _) (hPAv i)
        · exact covers_mul_QI hUF (coversJet_e hA i j hij) (QV.invFirst _) (hwfA'.e i j hij)
      · rw [if_neg hij]

/-! ## `dSqrt` -/

/-- `sqSecond` containment (fixed value bracket `V2`). -/
theorem covers_sqSecond_QI {V2 : QI} {I J : QI} (h : covers I J = true)
    (hI : I.lo.toQ ≤ I.hi.toQ) (hJ : J.lo.toQ ≤ J.hi.toQ)
    (hIok : dPos I.lo = true) :
    covers (sqSecond V2 I) (sqSecond V2 J) = true := by
  have h2 : covers (QI.scale dTwo I) (QI.scale dTwo J) = true :=
    covers_mul_QI (covers_refl (QI.const dTwo)) h (QV.const _) hJ
  have h2v : (QI.scale dTwo I).lo.toQ ≤ (QI.scale dTwo I).hi.toQ :=
    scale_two_valid I
  have h2jv : (QI.scale dTwo J).lo.toQ ≤ (QI.scale dTwo J).hi.toQ :=
    scale_two_valid J
  have hok : dInvOK (QI.scale dTwo I) = true := by
    rw [dInvOK, Bool.or_eq_true]
    left
    show dPos (QI.mul (QI.const dTwo) I).lo = true
    apply dPos_of_toQ
    rw [PQI.QI_mul_lo_toQ]
    have hcl : (QI.const dTwo).lo.toQ = (2 : ℚ) := by
      show dTwo.toQ = (2 : ℚ)
      exact toQ_dTwo
    have hch : (QI.const dTwo).hi.toQ = (2 : ℚ) := by
      show dTwo.toQ = (2 : ℚ)
      exact toQ_dTwo
    have hpos : 0 < I.lo.toQ := dPos_sound hIok
    rw [hcl, hch]
    rw [show min4 (2 * I.lo.toQ) (2 * I.hi.toQ) (2 * I.lo.toQ) (2 * I.hi.toQ)
        = 2 * I.lo.toQ from by
      simp only [min4]
      rw [min_eq_left (by linarith : (2:ℚ) * I.lo.toQ ≤ 2 * I.hi.toQ), min_self]]
    linarith
  have h1 : covers (QI.inv (QI.scale dTwo I)) (QI.inv (QI.scale dTwo J)) = true :=
    covers_inv_hom h2 h2v h2jv hok
  have h3 : covers (QI.inv (QI.scale dTwo V2)) (QI.inv (QI.scale dTwo V2)) = true :=
    covers_refl _
  exact covers_neg_QI (covers_mul_QI h3 h1 (QV.inv _) (QV.inv _))

theorem coversJet_dSqrt {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    (V1 V2 : QI) {A A' : Jet n} (hA : coversJet A A')
    (hV1 : QV V1) (hsqrt : dSqrtOK (NLI6.dVB w A) V2 = true)
    (hwfA : wfJet A) (hwfA' : wfJet A') :
    coversJet (NLI6.dSqrt w V1 V2 A) (NLI6.dSqrt w V1 V2 A') = true := by
  have hVB : covers (NLI6.dVB w A) (NLI6.dVB w A') = true := covers_dVB w hw hA
  have hVBv : QV (NLI6.dVB w A) := dVB_valid w A hw hwfA
  have hVB'v : QV (NLI6.dVB w A') := dVB_valid w A' hw hwfA'
  have hside := dSqrtOK_sound hsqrt
  have hPOS : dPos (NLI6.dVB w A).lo = true := dPos_of_toQ hside.lo_pos
  have hUS : covers (sqSecond V2 (NLI6.dVB w A)) (sqSecond V2 (NLI6.dVB w A')) = true :=
    covers_sqSecond_QI hVB hVBv hVB'v hPOS
  have hPA : ∀ i, covers (NLI6.dPB w A i) (NLI6.dPB w A' i) = true :=
    fun i => covers_dPB w hw hA i
  have hPAv : ∀ i, QV (NLI6.dPB w A' i) := fun i => dPB_valid w A' hw hwfA' i
  unfold coversJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_mono (covers_refl V1)
  · exact List.all_eq_true.mpr fun i _ => covers_roundQI_mono
      (covers_mul_QI (covers_refl _) (coversJet_g hA i) (QV.sqFirst _) (hwfA'.g i))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        refine covers_roundQI_mono (covers_add_QI ?_ ?_)
        · exact covers_mul_QI (covers_mul_QI hUS (hPA j) (QV.sqSecond _ _) (hPAv j))
            (hPA i) (QV.mul _ _) (hPAv i)
        · exact covers_mul_QI (covers_refl _) (coversJet_e hA i j hij) (QV.sqFirst _)
            (hwfA'.e i j hij)
      · rw [if_neg hij]

end Packed
end Kepler.Text.TaylorCert
