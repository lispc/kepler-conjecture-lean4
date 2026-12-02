/-
Kepler.Text.TaylorCert.PackedDom — lane `taylor-cert-packed-sound-w1` (2026-12-02).

**The weight bridge: validity of the kit inflation is monotone in the
weights, and the packed inflation dominates it under `w ≤ wp`.**

The certificate widths `w` are non-dyadic rationals (e.g. `113/4000`), while
the packed weights `wp` live on the `2^-96` grid and are rounded *up*, so the
packed rule has to be sound for `w ≤ wp`, not only `w = wp` (the previous
lane's `covers_pVB`/`covers_pPB`).  This module supplies:

* `dSum2_toQ` / `dErr_toQ`: `toQ` forms of the kit folds;
* `dSum2_toQ_mono` / `dErr_toQ_mono` / `dInfl_toQ_mono`: monotonicity in `w`;
* `pSum2_dom` / `pPSum_dom` / `pErr_dom` / `pInfl_dom`: packed domination;
* `covers_pVB_dom` / `covers_pPB_dom`: the containment restatements.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.PackedJet

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.HOL2 (roundB roundB_pos)
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_add toQ_sub toQ_neg toQ_mul toQ_min toQ_max
   dZero dOne dTwo dZeroI dHalf toQ_dZero toQ_dHalf)
open Kepler.Text.TaylorSecond.NLI6
  (Jet Jet.eL dSum2 dErr dInfl dVB dPB dMul dZeroJet)

set_option autoImplicit false

/-! ## Validity preservation for the interval operations -/

theorem wfI_add {I J : PQI} (hI : wfI I) (hJ : wfI J) : wfI (I.add J) := by
  have h1 : I.lo.n ≤ I.hi.n := (PInt.toQ_le_iff I.lo I.hi).mp hI
  have h2 : J.lo.n ≤ J.hi.n := (PInt.toQ_le_iff J.lo J.hi).mp hJ
  exact (PInt.toQ_le_iff _ _).mpr (by simp only [PQI.add, PInt.add]; omega)

theorem wfI_neg {I : PQI} (hI : wfI I) : wfI I.neg := by
  have h1 : I.lo.n ≤ I.hi.n := (PInt.toQ_le_iff I.lo I.hi).mp hI
  exact (PInt.toQ_le_iff _ _).mpr (by simp only [PQI.neg, PInt.neg]; omega)

theorem wfI_sub {I J : PQI} (hI : wfI I) (hJ : wfI J) : wfI (I.sub J) :=
  wfI_add hI (wfI_neg hJ)

/-- `PQI.mul` is valid unconditionally (`floor(min) ≤ ceil(max)`). -/
theorem wfI_mul (I J : PQI) : wfI (I.mul J) := by
  have hm : min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
        (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
      ≤ max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
        (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) :=
    le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  unfold wfI
  rw [← PQI.toQI_lo (I.mul J), ← PQI.toQI_hi (I.mul J), PQI.mul_lo_toQ, PQI.mul_hi_toQ]
  apply div_le_div_of_nonneg_right _ (le_of_lt pS_pos)
  exact (pFloor_le _).trans ((div_le_div_of_nonneg_right (by exact_mod_cast hm)
    (le_of_lt pS_pos)).trans (le_pCeil _))

/-- Outward packing of a valid `QI` is valid. -/
theorem wfI_packQI {I : QI} (h : I.lo.toQ ≤ I.hi.toQ) : wfI (packQI I) := by
  have h1 : ((PQI.pack I).lo.n : ℚ) ≤ I.lo.toQ * (pS : ℚ) := by
    rw [pack_lo_cast]; exact Int.floor_le _
  have h2 : I.hi.toQ * (pS : ℚ) ≤ ((PQI.pack I).hi.n : ℚ) := by
    rw [pack_hi_cast]; exact Int.le_ceil _
  have h3 : ((PQI.pack I).lo.n : ℚ) ≤ ((PQI.pack I).hi.n : ℚ) :=
    h1.trans ((mul_le_mul_of_nonneg_right h (le_of_lt pS_pos)).trans h2)
  unfold wfI
  simp only [packQI, PInt.toQ]
  exact (div_le_div_iff_of_pos_right pS_pos).mpr h3

/-- `roundQI` of a valid `QI` is valid. -/
theorem validQI_roundQI {I : QI} (h : I.lo.toQ ≤ I.hi.toQ) :
    (roundQI I).lo.toQ ≤ (roundQI I).hi.toQ := by
  have hB : (0 : ℚ) < (roundB : ℚ) := by exact_mod_cast roundB_pos
  have hab : I.lo.toQ * (roundB : ℚ) ≤ I.hi.toQ * (roundB : ℚ) :=
    mul_le_mul_of_nonneg_right h (le_of_lt hB)
  rw [roundQI_lo_toQ, roundQI_hi_toQ]
  rw [div_le_div_iff_of_pos_right hB]
  exact (Int.floor_le _).trans (hab.trans (Int.le_ceil _))

/-- Outward packing of a jet with valid channels is a valid packed jet. -/
theorem wfP_packJet {n : Nat} {X : Jet n}
    (hv : X.v.lo.toQ ≤ X.v.hi.toQ) (hg : ∀ i, (X.g i).lo.toQ ≤ (X.g i).hi.toQ)
    (he : ∀ i j, (X.e i j).lo.toQ ≤ (X.e i j).hi.toQ) : wfP (packJet X) :=
  ⟨wfI_packQI hv, fun i => wfI_packQI (hg i), fun i j => wfI_packQI (he i j)⟩

/-! ## Validity of the kit's `QI` operations and of `dInv`/`dSqrt` outputs -/

theorem validQI_add {I J : QI} (hI : I.lo.toQ ≤ I.hi.toQ) (hJ : J.lo.toQ ≤ J.hi.toQ) :
    (I.add J).lo.toQ ≤ (I.add J).hi.toQ := by
  rw [show (I.add J).lo.toQ = I.lo.toQ + J.lo.toQ from toQ_add I.lo J.lo,
      show (I.add J).hi.toQ = I.hi.toQ + J.hi.toQ from toQ_add I.hi J.hi]
  linarith

theorem validQI_neg {I : QI} (h : I.lo.toQ ≤ I.hi.toQ) :
    I.neg.lo.toQ ≤ I.neg.hi.toQ := by
  rw [show I.neg.lo.toQ = -I.hi.toQ from toQ_neg I.hi,
      show I.neg.hi.toQ = -I.lo.toQ from toQ_neg I.lo]
  linarith

/-- `QI.mul` is always a valid interval (`min4 ≤ max4`). -/
theorem validQI_mul (I J : QI) : (I.mul J).lo.toQ ≤ (I.mul J).hi.toQ := by
  rw [show (I.mul J).lo.toQ = min4 (I.lo.toQ * J.lo.toQ) (I.lo.toQ * J.hi.toQ) (I.hi.toQ * J.lo.toQ) (I.hi.toQ * J.hi.toQ) from PQI.QI_mul_lo_toQ I J,
      show (I.mul J).hi.toQ = max4 (I.lo.toQ * J.lo.toQ) (I.lo.toQ * J.hi.toQ) (I.hi.toQ * J.lo.toQ) (I.hi.toQ * J.hi.toQ) from PQI.QI_mul_hi_toQ I J]
  exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))

/-- `QI.inv` is always a valid interval (`min ≤ max`). -/
theorem validQI_inv (I : QI) : I.inv.lo.toQ ≤ I.inv.hi.toQ := by
  show (QR.min I.lo.inv I.hi.inv).toQ ≤ (QR.max I.lo.inv I.hi.inv).toQ
  rw [toQ_min, toQ_max]
  exact min_le_max

theorem validQI_const (q : QR) : (QI.const q).lo.toQ ≤ (QI.const q).hi.toQ := le_refl _

/-- **`dInv` is valid unconditionally**: every channel is a `roundQI` of
`inv`/`mul`/`add`/`neg`, and `QI.inv`/`QI.mul` are min/max intervals. -/
theorem wfP_packJet_dInv {n : Nat} (w : Fin n → QR) (A : Jet n) :
    wfP (packJet (NLI6.dInv w A)) :=
  wfP_packJet (validQI_roundQI (validQI_inv A.v))
    (fun i => validQI_roundQI (validQI_mul _ _))
    (fun i j => validQI_roundQI (validQI_add (validQI_mul _ _) (validQI_mul _ _)))

/-- **`dSqrt` is valid** given the value bracket `V1` (the first `dSqrtOK`
guard): the gradient/Hessian channels are `mul`/`add` of `sqFirst`/`sqSecond`
(always-valid min/max intervals) and the child's channels. -/
theorem wfP_packJet_dSqrt {n : Nat} (w : Fin n → QR) (V1 V2 : QI) (A : Jet n)
    (hV1 : V1.lo.toQ ≤ V1.hi.toQ) : wfP (packJet (NLI6.dSqrt w V1 V2 A)) :=
  wfP_packJet (validQI_roundQI hV1)
    (fun i => validQI_roundQI (validQI_mul _ _))
    (fun i j => validQI_roundQI (validQI_add (validQI_mul _ _) (validQI_mul _ _)))

/-- `atanValue` is valid on a sign-definite child (from the membership theorem). -/
theorem validQI_atanValue {I : QI}
    (hI : (Kepler.Text.TaylorSecond.Wt0Jet.dPos I.lo || Kepler.Text.TaylorSecond.Wt0Jet.dNeg I.hi) = true)
    (hvalid : I.lo.toQ ≤ I.hi.toQ) :
    (NLI6.atanValue I).lo.toQ ≤ (NLI6.atanValue I).hi.toQ := by
  have hmem : I.toQI.mem ((I.lo.toQ : ℚ) : ℝ) := by
    refine ⟨le_refl _, ?_⟩
    exact_mod_cast hvalid
  have h := NLI6.atanValue_mem hI ((I.lo.toQ : ℚ) : ℝ) hmem
  have hle : ((NLI6.atanValue I).lo.toQ : ℝ) ≤ ((NLI6.atanValue I).hi.toQ : ℝ) :=
    le_trans h.1 h.2
  exact_mod_cast hle

/-- **`dAtan` is valid** given the value-side `atan` guard and a valid child:
the value channel is `roundQI (atanValue A.v)`, every other channel is a
`mul`/`add` of min/max intervals. -/
theorem wfP_packJet_dAtan {n : Nat} (w : Fin n → QR) (A : Jet n)
    (hOK : NLI6.dAtanOK w A = true) (hA : wfJet A) : wfP (packJet (NLI6.dAtan w A)) :=
  wfP_packJet
    (validQI_roundQI (validQI_atanValue (NLI6.dAtanVOK_sign (NLI6.dAtanOK_v hOK)) hA.v))
    (fun i => validQI_roundQI (validQI_mul _ _))
    (fun i j => validQI_roundQI (validQI_add (validQI_mul _ _) (validQI_mul _ _)))

/-! ## `toQ` forms of the kit sums -/

theorem foldl_congr {α β : Type} (l : List α) (f g : β → α → β)
    (h : ∀ b a, f b a = g b a) (x : β) : l.foldl f x = l.foldl g x := by
  induction l generalizing x with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons]; rw [h, ih]

theorem dSum2_toQ {n : Nat} (w : Fin n → QR) (X : Jet n) :
    (NLI6.dSum2 w X).toQ
      = (List.finRange n).foldl (fun s i => s + (w i).toQ * (X.g i).iabs.toQ) 0 := by
  unfold NLI6.dSum2
  rw [foldl_QRadd_toQ, show dZero.toQ = 0 from by simp [QR.toQ, dZero], zero_add]
  exact foldl_congr _ _ _ (fun s i => by rw [toQ_mul]) _

theorem dErrInner_toQ {n : Nat} (w : Fin n → QR) (X : Jet n) (i : Fin n) :
    ((List.finRange n).foldl
      (fun racc j => QR.add racc (QR.mul (w j) ((X.eL i j).iabs))) dZero).toQ
      = (List.finRange n).foldl (fun s j => s + (w j).toQ * ((X.eL i j).iabs).toQ) 0 := by
  rw [foldl_QRadd_toQ, show dZero.toQ = 0 from by simp [QR.toQ, dZero], zero_add]
  exact foldl_congr _ _ _ (fun s j => by rw [toQ_mul]) _

theorem dErr_toQ {n : Nat} (w : Fin n → QR) (X : Jet n) :
    (NLI6.dErr w X).toQ
      = (List.finRange n).foldl (fun s i => s + (w i).toQ *
          ((List.finRange n).foldl (fun s j => s + (w j).toQ * ((X.eL i j).iabs).toQ) 0)) 0 := by
  unfold NLI6.dErr
  rw [foldl_QRadd_toQ, show dZero.toQ = 0 from by simp [QR.toQ, dZero], zero_add]
  exact foldl_congr _ _ _ (fun s i => by rw [toQ_mul, dErrInner_toQ]) _

/-! ## Monotonicity of the kit inflation in the weight vector -/

theorem dSum2_toQ_mono {n : Nat} {w w' : Fin n → QR} (X : Jet n)
    (h : ∀ i, (w i).toQ ≤ (w' i).toQ)
    (hg : ∀ i, (X.g i).lo.toQ ≤ (X.g i).hi.toQ) :
    (NLI6.dSum2 w X).toQ ≤ (NLI6.dSum2 w' X).toQ := by
  rw [dSum2_toQ, dSum2_toQ]
  refine foldl_sum_le (List.finRange n)
    (fun i => (w i).toQ * (X.g i).iabs.toQ)
    (fun i => (w' i).toQ * (X.g i).iabs.toQ) ?_
  intro i _
  exact mul_le_mul_of_nonneg_right (h i) (iabs_nonneg (hg i))

theorem dErrInner_toQ_mono {n : Nat} {w w' : Fin n → QR} (X : Jet n) (i : Fin n)
    (h : ∀ j, (w j).toQ ≤ (w' j).toQ)
    (heL : ∀ j, 0 ≤ ((X.eL i j).iabs).toQ) :
    ((List.finRange n).foldl (fun s j => s + (w j).toQ * ((X.eL i j).iabs).toQ) 0)
      ≤ ((List.finRange n).foldl (fun s j => s + (w' j).toQ * ((X.eL i j).iabs).toQ) 0) := by
  refine foldl_sum_le (List.finRange n)
    (fun j => (w j).toQ * ((X.eL i j).iabs).toQ)
    (fun j => (w' j).toQ * ((X.eL i j).iabs).toQ) ?_
  intro j _
  exact mul_le_mul_of_nonneg_right (h j) (heL j)

theorem dErr_toQ_mono {n : Nat} {w w' : Fin n → QR} (X : Jet n)
    (h : ∀ i, (w i).toQ ≤ (w' i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (he : ∀ i j, j ≤ i → (X.e i j).lo.toQ ≤ (X.e i j).hi.toQ) :
    (NLI6.dErr w X).toQ ≤ (NLI6.dErr w' X).toQ := by
  have heL : ∀ i j, 0 ≤ ((X.eL i j).iabs).toQ := by
    intro i j
    unfold Jet.eL
    by_cases hij : j ≤ i
    · rw [dif_pos hij]; exact iabs_nonneg (he i j hij)
    · rw [dif_neg hij]; exact iabs_nonneg (he j i (le_of_lt (lt_of_not_ge hij)))
  have h0 : ∀ i, 0 ≤ ((List.finRange n).foldl
      (fun s j => s + (w j).toQ * ((X.eL i j).iabs).toQ) 0) := by
    intro i
    refine foldl_nonneg (List.finRange n)
      (fun j => (w j).toQ * ((X.eL i j).iabs).toQ) ?_ 0 (le_refl 0)
    intro j _
    exact mul_nonneg (hw j) (heL i j)
  rw [dErr_toQ, dErr_toQ]
  refine foldl_sum_le (List.finRange n)
    (fun i => (w i).toQ * ((List.finRange n).foldl
      (fun s j => s + (w j).toQ * ((X.eL i j).iabs).toQ) 0))
    (fun i => (w' i).toQ * ((List.finRange n).foldl
      (fun s j => s + (w' j).toQ * ((X.eL i j).iabs).toQ) 0)) ?_
  intro i _
  exact mul_le_mul (h i) (dErrInner_toQ_mono X i h (fun j => heL i j))
    (h0 i) (le_trans (hw i) (h i))

theorem dInfl_toQ_mono {n : Nat} {w w' : Fin n → QR} (X : Jet n)
    (h : ∀ i, (w i).toQ ≤ (w' i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hg : ∀ i, (X.g i).lo.toQ ≤ (X.g i).hi.toQ)
    (he : ∀ i j, j ≤ i → (X.e i j).lo.toQ ≤ (X.e i j).hi.toQ) :
    (NLI6.dInfl w X).toQ ≤ (NLI6.dInfl w' X).toQ := by
  have hw1 : (NLI6.dInfl w X).toQ
      = (NLI6.dSum2 w X).toQ + (1 / 2 : ℚ) * (NLI6.dErr w X).toQ := by
    unfold NLI6.dInfl
    rw [toQ_add, toQ_mul, toQ_dHalf]
  have hw2 : (NLI6.dInfl w' X).toQ
      = (NLI6.dSum2 w' X).toQ + (1 / 2 : ℚ) * (NLI6.dErr w' X).toQ := by
    unfold NLI6.dInfl
    rw [toQ_add, toQ_mul, toQ_dHalf]
  rw [hw1, hw2]
  have h1 := dSum2_toQ_mono X h hg
  have h2 := dErr_toQ_mono X h hw he
  linarith

/-! ## Packed domination under `w ≤ wp` -/

/-- `wp` read back as exact `QR` (same rational values). -/
def pW {n : Nat} (wp : Fin n → PInt) : Fin n → QR := fun i => (wp i).toQR

theorem pW_toQ {n : Nat} (wp : Fin n → PInt) (i : Fin n) :
    (pW wp i).toQ = (wp i).toQ := PInt.toQR_toQ (wp i)

/-- `dSum2 w ≤ pSum2 wp` for `w ≤ wp`. -/
theorem pSum2_dom {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hg : ∀ i, wfI (X.g i)) :
    (NLI6.dSum2 w X.toJet).toQ ≤ (pSum2 wp X).toQ := by
  have h : ∀ i ∈ List.finRange n,
      (QR.mul (w i) (X.toJet.g i).iabs).toQ
        ≤ ((wp i).mulUp (PInt.iabsUp (X.g i))).toQ := by
    intro i _
    rw [toQ_mul]
    have hP : ((X.toJet.g i).iabs).toQ ≤ (PInt.iabsUp (X.g i)).toQ :=
      PInt.iabs_le_iabsUp (I := X.g i) (A := X.toJet.g i)
        (by rw [PJet.toJet_g_lo]) (by rw [PJet.toJet_g_hi])
    calc (w i).toQ * ((X.toJet.g i).iabs).toQ
        ≤ (w i).toQ * ((PInt.iabsUp (X.g i)).toQ) :=
          mul_le_mul_of_nonneg_left hP (hw i)
      _ ≤ (wp i).toQ * ((PInt.iabsUp (X.g i)).toQ) :=
          mul_le_mul_of_nonneg_right (hW i) (iabsUp_nonneg (hg i))
      _ ≤ ((wp i).mulUp (PInt.iabsUp (X.g i))).toQ := PInt.toQ_mulUp _ _
  unfold NLI6.dSum2 pSum2
  rw [foldl_QRadd_toQ _ _ dZero, foldl_padd_toQ _ _ ⟨0⟩]
  rw [show dZero.toQ = 0 from by simp [QR.toQ, dZero]]
  rw [show ((⟨0⟩ : PInt)).toQ = 0 from by simp [PInt.toQ]]
  simpa using foldl_sum_le (List.finRange n)
    (fun i => (QR.mul (w i) (X.toJet.g i).iabs).toQ)
    (fun i => ((wp i).mulUp (PInt.iabsUp (X.g i))).toQ) h

/-- `Σ_k w_k |e_ik| ≤ pPSum wp i` for `w ≤ wp`. -/
theorem pPSum_dom {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (he : ∀ i j, wfI (X.e i j)) (i : Fin n) :
    ((List.finRange n).foldl (fun acc k => QR.add acc (QR.mul (w k) ((X.toJet.eL i k).iabs)))
        dZero).toQ ≤ (pPSum wp X i).toQ := by
  have heL : ∀ k, wfI (X.eL i k) := by
    intro k
    unfold PJet.eL
    by_cases hik : k ≤ i
    · rw [dif_pos hik]; exact he i k
    · rw [dif_neg hik]; exact he k i
  have h : ∀ k ∈ List.finRange n,
      (QR.mul (w k) ((X.toJet.eL i k).iabs)).toQ
        ≤ ((wp k).mulUp (PInt.iabsUp (X.eL i k))).toQ := by
    intro k _
    rw [toQ_mul]
    have hP : ((X.toJet.eL i k).iabs).toQ ≤ (PInt.iabsUp (X.eL i k)).toQ := by
      rw [PJet.toJet_eL]
      exact PInt.iabs_le_iabsUp (I := X.eL i k) (A := (X.eL i k).toQI)
        (by rw [PQI.toQI_lo]) (by rw [PQI.toQI_hi])
    calc (w k).toQ * ((X.toJet.eL i k).iabs).toQ
        ≤ (w k).toQ * ((PInt.iabsUp (X.eL i k)).toQ) :=
          mul_le_mul_of_nonneg_left hP (hw k)
      _ ≤ (wp k).toQ * ((PInt.iabsUp (X.eL i k)).toQ) :=
          mul_le_mul_of_nonneg_right (hW k) (iabsUp_nonneg (heL k))
      _ ≤ ((wp k).mulUp (PInt.iabsUp (X.eL i k))).toQ := PInt.toQ_mulUp _ _
  unfold pPSum
  rw [foldl_QRadd_toQ _ _ dZero, foldl_padd_toQ _ _ ⟨0⟩]
  rw [show dZero.toQ = 0 from by simp [QR.toQ, dZero]]
  rw [show ((⟨0⟩ : PInt)).toQ = 0 from by simp [PInt.toQ]]
  simpa using foldl_sum_le (List.finRange n)
    (fun k => (QR.mul (w k) ((X.toJet.eL i k).iabs)).toQ)
    (fun k => ((wp k).mulUp (PInt.iabsUp (X.eL i k))).toQ) h

/-- `dErr w ≤ pErr wp` for `w ≤ wp`. -/
theorem pErr_dom {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (he : ∀ i j, wfI (X.e i j)) :
    (NLI6.dErr w X.toJet).toQ ≤ (pErr wp X).toQ := by
  have heL : ∀ i j, 0 ≤ ((X.toJet.eL i j).iabs).toQ := by
    intro i j
    rw [PJet.toJet_eL]
    apply iabs_nonneg
    rw [PQI.toQI_lo, PQI.toQI_hi]
    unfold PJet.eL
    by_cases hij : j ≤ i
    · rw [dif_pos hij]; exact he i j
    · rw [dif_neg hij]; exact he j i
  have h0 : ∀ i, 0 ≤ ((List.finRange n).foldl
      (fun racc j => QR.add racc (QR.mul (w j) ((X.toJet.eL i j).iabs))) dZero).toQ := by
    intro i
    rw [dErrInner_toQ]
    refine foldl_nonneg (List.finRange n)
      (fun j => (w j).toQ * ((X.toJet.eL i j).iabs).toQ) ?_ 0 (le_refl 0)
    intro j _
    exact mul_nonneg (hw j) (heL i j)
  have h : ∀ i ∈ List.finRange n,
      (QR.mul (w i) ((List.finRange n).foldl
        (fun racc j => QR.add racc (QR.mul (w j) ((X.toJet.eL i j).iabs))) dZero)).toQ
        ≤ ((wp i).mulUp (pPSum wp X i)).toQ := by
    intro i _
    rw [toQ_mul]
    have hle : ((List.finRange n).foldl
        (fun racc j => QR.add racc (QR.mul (w j) ((X.toJet.eL i j).iabs))) dZero).toQ
        ≤ (pPSum wp X i).toQ := pPSum_dom w wp X hW hw he i
    calc (w i).toQ * ((List.finRange n).foldl
          (fun racc j => QR.add racc (QR.mul (w j) ((X.toJet.eL i j).iabs))) dZero).toQ
        ≤ (w i).toQ * (pPSum wp X i).toQ := mul_le_mul_of_nonneg_left hle (hw i)
      _ ≤ (wp i).toQ * (pPSum wp X i).toQ :=
          mul_le_mul_of_nonneg_right (hW i) ((h0 i).trans hle)
      _ ≤ ((wp i).mulUp (pPSum wp X i)).toQ := PInt.toQ_mulUp _ _
  unfold NLI6.dErr pErr
  rw [foldl_QRadd_toQ _ _ dZero, foldl_padd_toQ _ _ ⟨0⟩]
  rw [show dZero.toQ = 0 from by simp [QR.toQ, dZero]]
  rw [show ((⟨0⟩ : PInt)).toQ = 0 from by simp [PInt.toQ]]
  simpa only [pPSum, zero_add] using foldl_sum_le (List.finRange n)
    (fun i => (QR.mul (w i) ((List.finRange n).foldl
      (fun racc j => QR.add racc (QR.mul (w j) ((X.toJet.eL i j).iabs))) dZero)).toQ)
    (fun i => ((wp i).mulUp (pPSum wp X i)).toQ) h

/-- The weight bridge: the **kit** inflation at `w` is below the **packed**
inflation at any `wp ≥ w`. -/
theorem pInfl_dom {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hg : ∀ i, wfI (X.g i)) (he : ∀ i j, wfI (X.e i j)) :
    (NLI6.dInfl w X.toJet).toQ ≤ (pInfl wp X).toQ := by
  have hwp0 : ∀ i, 0 ≤ (pW wp i).toQ := by
    intro i; rw [pW_toQ]; exact le_trans (hw i) (hW i)
  have hmono : (NLI6.dInfl w X.toJet).toQ ≤ (NLI6.dInfl (pW wp) X.toJet).toQ :=
    dInfl_toQ_mono X.toJet (fun i => by rw [pW_toQ]; exact hW i) hw
      (fun i => wfI_toQI (hg i)) (fun i j _ => wfI_toQI (he i j))
  have hle : (NLI6.dInfl (pW wp) X.toJet).toQ ≤ (pInfl wp X).toQ :=
    pInfl_le (pW wp) wp X (fun i => pW_toQ wp i) hwp0 he hg
  exact hmono.trans hle

/-- Packed box dominance: `pVB wp` contains the kit's `dVB w` for `wp ≥ w`. -/
theorem covers_pVB_dom {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hX : wfP X) :
    covers (pVB wp X).toQI (NLI6.dVB w X.toJet) = true := by
  have h := pInfl_dom w wp X hW hw hX.2.1 hX.2.2
  rw [covers, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [toQ_le, pVB_lo_toQ, dVB_lo_toQ, PJet.toJet_v_lo]
    linarith
  · rw [toQ_le, pVB_hi_toQ, dVB_hi_toQ, PJet.toJet_v_hi]
    linarith

/-- Packed partial-box dominance: `pPB wp i` contains the kit's `dPB w i`. -/
theorem covers_pPB_dom {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hX : wfP X) (i : Fin n) :
    covers (pPB wp X i).toQI (NLI6.dPB w X.toJet i) = true := by
  have hs := pPSum_dom w wp X hW hw hX.2.2 i
  rw [covers, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [toQ_le, pPB_lo_toQ, dPB_lo_toQ, PJet.toJet_g_lo]
    linarith
  · rw [toQ_le, pPB_hi_toQ, dPB_hi_toQ, PJet.toJet_g_hi]
    linarith

#print axioms wfI_mul
#print axioms wfI_packQI
#print axioms dSum2_toQ_mono
#print axioms dErr_toQ_mono
#print axioms dInfl_toQ_mono
#print axioms pSum2_dom
#print axioms pPSum_dom
#print axioms pErr_dom
#print axioms pInfl_dom
#print axioms covers_pVB_dom
#print axioms covers_pPB_dom

end Packed
end Kepler.Text.TaylorCert
