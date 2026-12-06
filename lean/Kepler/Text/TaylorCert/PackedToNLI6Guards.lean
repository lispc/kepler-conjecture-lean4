/-
Kepler.Text.TaylorCert.PackedToNLI6Guards — lane `t11-222-land-w1` (2026-12-06).

**Bridge, part C1b/C3a: containment monotonicity of the kit's derived
quantities (`dSum2`/`dErr`/`dInfl`/`dVB`/`dPB`) and transfer of the only two
data-step guards (`dInvOK`, `dSqrtOK`), plus validity (`wfJet`) of every exact
constructor.**

These are the exact-vs-exact counterparts of the landed packed-domination
lemmas (`PackedDom.pInfl_dom`, `covers_pVB_dom`, `covers_pPB_dom`,
`PackedExt.dInvOK_mono`, `dSqrtOK_mono`): where the landed lemmas compare a
*packed* enclosure against the exact image of the same jet, the bridge needs
"a wider exact jet has a wider inflation / box".  All are proved from
`PQI.covers_*`/`S1Trace.coversJet_*` only.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; this file only adds
definitions and lemmas.
-/
import Kepler.Text.TaylorCert.PackedAtanTightNative
import Kepler.Text.TaylorSecond.NLI6.Sound

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI toQ_le toQ_lt toQ_neg toQ_add toQ_sub toQ_mul toQ_inv toQ_min toQ_max
   toQ_dZero toQ_dOne toQ_dHalf roundQI dZero dOne dInvOK dSqrtOK dVB dPB)
open Kepler.Text.TaylorCert.S1Trace
  (coversJet coversJet_fst coversJet_g coversJet_e coversJet_refl covers_refl)

set_option autoImplicit false

/-! ## Interval validity as a predicate with closure lemmas -/

/-- A valid (`lo ≤ hi`) exact interval. -/
def QV (I : QI) : Prop := I.lo.toQ ≤ I.hi.toQ

theorem QV.const (q : QR) : QV (QI.const q) := le_refl _

theorem QV.add {I J : QI} (hI : QV I) (hJ : QV J) : QV (I.add J) := by
  rw [QV] at hI hJ ⊢
  rw [show (I.add J).lo.toQ = I.lo.toQ + J.lo.toQ from toQ_add I.lo J.lo,
      show (I.add J).hi.toQ = I.hi.toQ + J.hi.toQ from toQ_add I.hi J.hi]
  linarith

theorem QV.neg {I : QI} (hI : QV I) : QV I.neg := by
  rw [QV] at hI ⊢
  rw [show I.neg.lo.toQ = -I.hi.toQ from toQ_neg I.hi,
      show I.neg.hi.toQ = -I.lo.toQ from toQ_neg I.lo]
  linarith

theorem QV.sub {I J : QI} (hI : QV I) (hJ : QV J) : QV (I.sub J) :=
  QV.add hI (QV.neg hJ)

theorem QV.mul (I J : QI) : QV (I.mul J) :=
  validQI_mul I J

theorem QV.inv (I : QI) : QV I.inv :=
  validQI_inv I

theorem QV.round {I : QI} (hI : QV I) : QV (roundQI I) :=
  validQI_roundQI hI

theorem QV.atanFirst (V : QI) : QV (NLI6.atanFirst V) :=
  validQI_atanFirst V

theorem QV.atanValueWide {I : QI} (hI : QV I) : QV (NLI6.atanValueWide I) :=
  validQI_atanValueWide I hI

theorem QV.atanSecondWide (V : QI) : QV (NLI6.atanSecondWide V) :=
  validQI_atanSecondWide V

theorem QV.invFirst (I : QI) : QV (Kepler.Text.TaylorSecond.Wt0Jet.invFirst I) :=
  validQI_invFirst I

theorem QV.invSecond (I : QI) : QV (Kepler.Text.TaylorSecond.Wt0Jet.invSecond I) :=
  validQI_invSecond I

theorem QV.sqFirst (V : QI) : QV (Kepler.Text.TaylorSecond.Wt0Jet.sqFirst V) :=
  validQI_sqFirst V

theorem QV.sqSecond (V W : QI) : QV (Kepler.Text.TaylorSecond.Wt0Jet.sqSecond V W) :=
  validQI_sqSecond V W

/-! ## `|·|` and the inflation are monotone under containment -/

/-- `QI.iabs` is monotone under containment (`I ⊇ J ⇒ |J| ≤ |I|`). -/
theorem iabs_mono_of_covers {I J : QI} (h : covers I J = true) :
    J.iabs.toQ ≤ I.iabs.toQ := by
  rw [covers, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [toQ_le] at h1 h2
  rw [show (J.iabs).toQ = Max.max J.hi.toQ (-J.lo.toQ) from PInt.toQ_iabs_QI J,
      show (I.iabs).toQ = Max.max I.hi.toQ (-I.lo.toQ) from PInt.toQ_iabs_QI I]
  exact max_le_max h2 (by linarith)

/-- `dSum2` is monotone under containment (nonnegative weights). -/
theorem dSum2_covers_mono {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') :
    (NLI6.dSum2 w A').toQ ≤ (NLI6.dSum2 w A).toQ := by
  rw [dSum2_toQ, dSum2_toQ]
  refine foldl_sum_le (List.finRange n) _ _ (fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (iabs_mono_of_covers (coversJet_g hA i)) (hw i)

/-- The inner `Σ_k w_k |e_ik|` fold is monotone under containment. -/
theorem dErrInner_covers_mono {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') (i : Fin n) :
    ((List.finRange n).foldl (fun s j => s + (w j).toQ * ((A'.eL i j).iabs).toQ) 0)
      ≤ ((List.finRange n).foldl (fun s j => s + (w j).toQ * ((A.eL i j).iabs).toQ) 0) := by
  refine foldl_sum_le (List.finRange n) _ _ (fun j _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (hw j)
  unfold Jet.eL
  by_cases hij : j ≤ i
  · rw [dif_pos hij, dif_pos hij]
    exact iabs_mono_of_covers (coversJet_e hA i j hij)
  · rw [dif_neg hij, dif_neg hij]
    exact iabs_mono_of_covers (coversJet_e hA j i (le_of_lt (lt_of_not_ge hij)))

/-- `dErr` is monotone under containment (nonnegative weights). -/
theorem dErr_covers_mono {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') :
    (NLI6.dErr w A').toQ ≤ (NLI6.dErr w A).toQ := by
  rw [dErr_toQ, dErr_toQ]
  refine foldl_sum_le (List.finRange n) _ _ (fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (dErrInner_covers_mono w hw hA i) (hw i)

/-- `dInfl` is monotone under containment (nonnegative weights). -/
theorem dInfl_covers_mono {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') :
    (NLI6.dInfl w A').toQ ≤ (NLI6.dInfl w A).toQ := by
  have h1 : (NLI6.dInfl w A').toQ
      = (NLI6.dSum2 w A').toQ + (1 / 2 : ℚ) * (NLI6.dErr w A').toQ := by
    unfold NLI6.dInfl
    rw [toQ_add, toQ_mul, toQ_dHalf]
  have h2 : (NLI6.dInfl w A).toQ
      = (NLI6.dSum2 w A).toQ + (1 / 2 : ℚ) * (NLI6.dErr w A).toQ := by
    unfold NLI6.dInfl
    rw [toQ_add, toQ_mul, toQ_dHalf]
  rw [h1, h2]
  have h3 := dSum2_covers_mono w hw hA
  have h4 := dErr_covers_mono w hw hA
  linarith

/-- `dVB` is monotone under containment. -/
theorem covers_dVB {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') :
    covers (NLI6.dVB w A) (NLI6.dVB w A') = true := by
  have hf := dInfl_covers_mono w hw hA
  have hv := coversJet_fst hA
  rw [covers, Bool.and_eq_true] at hv
  obtain ⟨hv1, hv2⟩ := hv
  rw [toQ_le] at hv1 hv2
  have hlo : (NLI6.dVB w A).lo.toQ ≤ (NLI6.dVB w A').lo.toQ := by
    rw [dVB_lo_toQ, dVB_lo_toQ]; linarith
  have hhi : (NLI6.dVB w A').hi.toQ ≤ (NLI6.dVB w A).hi.toQ := by
    rw [dVB_hi_toQ, dVB_hi_toQ]; linarith
  rw [covers, Bool.and_eq_true]
  exact ⟨(toQ_le _ _).mpr hlo, (toQ_le _ _).mpr hhi⟩

/-- `dPB` is monotone under containment. -/
theorem covers_dPB {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') (i : Fin n) :
    covers (NLI6.dPB w A i) (NLI6.dPB w A' i) = true := by
  have hf := dErrInner_covers_mono w hw hA i
  have hg := coversJet_g hA i
  rw [covers, Bool.and_eq_true] at hg
  obtain ⟨hg1, hg2⟩ := hg
  rw [toQ_le] at hg1 hg2
  have hlo : (NLI6.dPB w A i).lo.toQ ≤ (NLI6.dPB w A' i).lo.toQ := by
    rw [dPB_lo_toQ, dErrInner_toQ, dPB_lo_toQ, dErrInner_toQ]; linarith
  have hhi : (NLI6.dPB w A' i).hi.toQ ≤ (NLI6.dPB w A i).hi.toQ := by
    rw [dPB_hi_toQ, dErrInner_toQ, dPB_hi_toQ, dErrInner_toQ]; linarith
  rw [covers, Bool.and_eq_true]
  exact ⟨(toQ_le _ _).mpr hlo, (toQ_le _ _).mpr hhi⟩


/-- **`roundQI` is monotone under containment** (the floor/ceiling grid is
one-sided but order-preserving). -/
theorem covers_roundQI_mono {I J : QI} (h : covers I J = true) :
    covers (roundQI I) (roundQI J) = true := by
  have hB : (0 : ℚ) < (Kepler.Text.TaylorSecond.HOL2.roundB : ℚ) := by
    exact_mod_cast Kepler.Text.TaylorSecond.HOL2.roundB_pos
  have h1 : I.lo.toQ ≤ J.lo.toQ := (toQ_le _ _).mp ((Bool.and_eq_true_iff.mp h).1)
  have h2 : J.hi.toQ ≤ I.hi.toQ := (toQ_le _ _).mp ((Bool.and_eq_true_iff.mp h).2)
  have hlo : (roundQI I).lo.toQ ≤ (roundQI J).lo.toQ := by
    rw [roundQI_lo_toQ, roundQI_lo_toQ, div_le_div_iff_of_pos_right hB]
    exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_right h1 (le_of_lt hB))
  have hhi : (roundQI J).hi.toQ ≤ (roundQI I).hi.toQ := by
    rw [roundQI_hi_toQ, roundQI_hi_toQ, div_le_div_iff_of_pos_right hB]
    exact_mod_cast Int.ceil_mono (mul_le_mul_of_nonneg_right h2 (le_of_lt hB))
  rw [covers, Bool.and_eq_true]
  exact ⟨(toQ_le _ _).mpr hlo, (toQ_le _ _).mpr hhi⟩

/-! ## Guard transfer -//-! ## Guard transfer -/

/-- `dInvOK` transfers from the wider to the narrower interval. -/
theorem dInvOK_of_covers {I J : QI} (h : covers I J = true) (hI : dInvOK I = true) :
    dInvOK J = true :=
  dInvOK_mono h hI

/-- `dSqrtOK` transfers from the wider to the narrower interval (the value
bracket `V` is unchanged). -/
theorem dSqrtOK_of_covers {I J V : QI} (h : covers I J = true)
    (hJv : QV J) (hI : dSqrtOK I V = true) :
    dSqrtOK J V = true :=
  dSqrtOK_mono h hJv hI

/-! ## A decidable validity test -/

/-- Decidable validity of an exact jet (every channel's `lo ≤ hi`). -/
def wfJetB {n : Nat} (X : Jet n) : Bool :=
  (X.v.lo.le X.v.hi) && (List.finRange n).all (fun i => (X.g i).lo.le (X.g i).hi)
    && (List.finRange n).all (fun i =>
         (List.finRange n).all (fun j => (X.e i j).lo.le (X.e i j).hi))

theorem wfJetB_sound {n : Nat} {X : Jet n} (h : wfJetB X = true) :
    X.v.lo.toQ ≤ X.v.hi.toQ ∧ (∀ i, (X.g i).lo.toQ ≤ (X.g i).hi.toQ) ∧
      (∀ i j, (X.e i j).lo.toQ ≤ (X.e i j).hi.toQ) := by
  unfold wfJetB at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hv, hg⟩, he⟩ := h
  exact ⟨(toQ_le _ _).mp hv,
    fun i => (toQ_le _ _).mp (List.all_eq_true.mp hg i (List.mem_finRange i)),
    fun i j => (toQ_le _ _).mp
      (List.all_eq_true.mp (List.all_eq_true.mp he i (List.mem_finRange i))
        j (List.mem_finRange j))⟩

theorem wfJet_of_wfJetB {n : Nat} {X : Jet n} (h : wfJetB X = true) : wfJet X := by
  obtain ⟨hv, hg, he⟩ := wfJetB_sound h
  exact ⟨hv, hg, fun i j _ => he i j⟩

/-! ## Validity of the exact constructors -/

theorem wfJet_dRat {n : Nat} (q : QR) : wfJet (NLI6.dRat (n := n) q) :=
  ⟨QV.round (QV.const q), fun _ => QV.round (QV.const dZero),
    fun _ _ _ => QV.round (QV.const dZero)⟩

theorem wfJet_dCoordK {n : Nat} (cq : QR) (gi : Fin n → QI) (hgi : ∀ i, QV (gi i)) :
    wfJet (NLI6.dCoordK (n := n) cq gi) :=
  ⟨QV.round (QV.const cq), fun i => QV.round (hgi i),
    fun _ _ _ => QV.round (QV.const dZero)⟩

theorem wfJet_dAdd {n : Nat} {A B : Jet n} (hA : wfJet A) (hB : wfJet B) :
    wfJet (NLI6.dAdd A B) where
  v := QV.round (QV.add hA.v hB.v)
  g := fun i => QV.round (QV.add (hA.g i) (hB.g i))
  e := fun i j hij => QV.round (QV.add (hA.e i j hij) (hB.e i j hij))

theorem wfJet_dSub {n : Nat} {A B : Jet n} (hA : wfJet A) (hB : wfJet B) :
    wfJet (NLI6.dSub A B) where
  v := QV.round (QV.sub hA.v hB.v)
  g := fun i => QV.round (QV.sub (hA.g i) (hB.g i))
  e := fun i j hij => QV.round (QV.sub (hA.e i j hij) (hB.e i j hij))

theorem wfJet_dMul {n : Nat} (w : Fin n → QR) (A B : Jet n) :
    wfJet (NLI6.dMul w A B) where
  v := QV.round (QV.mul _ _)
  g := fun i => QV.round (QV.add (QV.mul _ _) (QV.mul _ _))
  e := fun i j _ => QV.round
    (QV.add (QV.add (QV.mul _ _) (QV.mul _ _)) (QV.add (QV.mul _ _) (QV.mul _ _)))

theorem wfJet_dInv {n : Nat} (w : Fin n → QR) (A : Jet n) :
    wfJet (NLI6.dInv w A) where
  v := QV.round (QV.inv _)
  g := fun i => QV.round (QV.mul _ _)
  e := fun i j _ => QV.round (QV.add (QV.mul _ _) (QV.mul _ _))

theorem wfJet_dSqrt {n : Nat} (w : Fin n → QR) (V1 V2 : QI) (A : Jet n)
    (hV1 : QV V1) :
    wfJet (NLI6.dSqrt w V1 V2 A) where
  v := QV.round hV1
  g := fun i => QV.round (QV.mul _ _)
  e := fun i j _ => QV.round (QV.add (QV.mul _ _) (QV.mul _ _))

theorem wfJet_dAtanWide {n : Nat} (w : Fin n → QR) (A : Jet n) (hA : QV A.v) :
    wfJet (NLI6.dAtanWide w A) where
  v := QV.round (QV.atanValueWide hA)
  g := fun i => QV.round (QV.mul _ _)
  e := fun i j _ => QV.round (QV.add (QV.mul _ _) (QV.mul _ _))

end Packed
end Kepler.Text.TaylorCert
