/-
Kepler.Text.TaylorCert.PackedExt — lane `packed-ops-ext-w1` (2026-12-03).

**Packed `inv` / `sqrt` / `atan` primitives and their outward containment.**

The landed packed checker (`PackedRule.pRuleWith`) delegates tags `5`/`6`/`10`
to the kit's exact `evalStep` and re-packs the result (`packJet`), which makes
those nodes the whole cost of a leaf (13 exact nodes = 96% of the T11 3.18 s).
This module supplies the packed replacements:

* `pInv` — packed outward reciprocal: the kit's `QI.inv` of the exact image,
  packed to the `2^-S` grid (`packQI I.toQI.inv`).  Every endpoint is one
  `Int.ediv` on 96/192-bit numbers, no rational composition.  `covers_pInv`
  is the domination step: a covering, sign-definite packed interval's
  reciprocal contains the exact `QI.inv` of any covered interval (both signs
  use the same formula because `x ↦ x⁻¹` is antitone on each half-line).
* `pInvFirst` / `pInvSecond` — the `(I⁻¹·I⁻¹).neg` / `2·((I⁻¹·I⁻¹)·I⁻¹)`
  brackets of `dInv`, mirrored through packed multiplication.
* `pSqFactor` / `pSqSecond` — the `dSqrt` brackets
  (`sqFirst V = (2V)⁻¹`, `sqSecond V W = ((2V)⁻¹·(2W)⁻¹).neg`); the packed
  rule tests `dInvOK` on the `2^-S` image of `2V` so the reciprocal is
  sign-definite on the grid.
* `pPM1` / `pUnit` — the two **constant** `atan` brackets: the `arctan` value
  bracket `atanValue` lies in `[-1, 1]`, the first-derivative bracket
  `atanFirst` in `[0, 1]` (unconditional), and the second-derivative bracket
  `atanSecond` in `[-1, 1]` under the node's `atanR ≤ 1` guard (proved here
  from the Taylor windows of `AtanN`).  The `atan` rule therefore never
  evaluates a Taylor polynomial in the kernel.
* Guard monotonicity (`dInvOK_mono`, `dSqrtOK_mono`, `dAtanFOK_mono`,
  `atanR_mono`): a test that passes on the *covering* packed interval passes on
  the exact one, so the packed rule's guards dominate the kit's.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.PackedCheck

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
   atanR atanValue atanFirst atanFirstRaw atanSecond atanSecondRaw atanSqMax atanSqMin
   toQ_atanR toQ_atanSqMax toQ_atanSqMin toQI_atanFirstRaw toQI_atanSecondRaw
   atanNLo atanNHi atanNLoQ' atanNHiQ' atanNLoQR atanNHiQR
   toQ_atanNLoQR toQ_atanNHiQR atanNLoQ'_cast atanNHiQ'_cast
   deriv_arctan_sub_atanNLo deriv_atanNHi_sub_arctan
   differentiable_atanNLo differentiable_atanNHi
   continuous_atanNLo continuous_atanNHi)
open Kepler.Text.TaylorCert.S1Trace (covers_refl)

set_option autoImplicit false

/-! ## Containment transitivity -/

/-- `covers` is transitive. -/
theorem covers_trans {P A B : QI} (h1 : covers P A = true) (h2 : covers A B = true) :
    covers P B = true := by
  simp only [covers, Bool.and_eq_true, toQ_le] at h1 h2 ⊢
  exact ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩

/-- A covering interval of a valid interval is valid. -/
theorem wfI_of_covers {I J : QI} (h : covers I J = true) (hJ : J.lo.toQ ≤ J.hi.toQ) :
    I.lo.toQ ≤ I.hi.toQ := by
  simp only [covers, Bool.and_eq_true, toQ_le] at h
  exact le_trans h.1 (le_trans hJ h.2)

/-! ## `QI`-level reciprocal bounds (`min`/`max` of endpoint inverses) -/

/-- The reciprocal's low end, at the `ℚ` level. -/
theorem inv_lo_toQ (I : QI) : ((I.inv).lo).toQ = min (I.lo.toQ)⁻¹ (I.hi.toQ)⁻¹ := by
  simp only [QI.inv, toQ_min, toQ_inv]

theorem inv_hi_toQ (I : QI) : ((I.inv).hi).toQ = max (I.lo.toQ)⁻¹ (I.hi.toQ)⁻¹ := by
  simp only [QI.inv, toQ_max, toQ_inv]

/-- `y⁻¹ ≤ x⁻¹` for `0 < x ≤ y`. -/
theorem inv_le_inv_pos {x y : ℚ} (hx : 0 < x) (h : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le hx h

/-- `y⁻¹ ≤ x⁻¹` for `x ≤ y < 0`. -/
theorem inv_le_inv_neg {x y : ℚ} (hy : y < 0) (h : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_neg_of_le hy h

/-- `min i⁻¹ j⁻¹ ≤ min a⁻¹ b⁻¹` under containment and sign definiteness. -/
theorem inv_min_bound {i0 i1 a0 a1 : ℚ} (h0 : i0 ≤ a0) (h1 : a1 ≤ i1) (hIv : i0 ≤ i1)
    (hAv : a0 ≤ a1) (hs : 0 < i0 ∨ i1 < 0) :
    min i0⁻¹ i1⁻¹ ≤ min a0⁻¹ a1⁻¹ := by
  have hii : i1⁻¹ ≤ i0⁻¹ := by
    rcases hs with h | h
    · exact inv_le_inv_pos h hIv
    · exact inv_le_inv_neg h hIv
  have haa : a1⁻¹ ≤ a0⁻¹ := by
    rcases hs with h | h
    · exact inv_le_inv_pos (lt_of_lt_of_le h h0) hAv
    · exact inv_le_inv_neg (lt_of_le_of_lt h1 h) hAv
  have hgt : i1⁻¹ ≤ a1⁻¹ := by
    rcases hs with h | h
    · exact inv_le_inv_pos (lt_of_lt_of_le (lt_of_lt_of_le h h0) hAv) h1
    · exact inv_le_inv_neg h h1
  rw [min_eq_right hii, min_eq_right haa]
  exact hgt

/-- `max a⁻¹ b⁻¹ ≤ max i⁻¹ j⁻¹` under containment and sign definiteness. -/
theorem inv_max_bound {i0 i1 a0 a1 : ℚ} (h0 : i0 ≤ a0) (h1 : a1 ≤ i1) (hIv : i0 ≤ i1)
    (hAv : a0 ≤ a1) (hs : 0 < i0 ∨ i1 < 0) :
    max a0⁻¹ a1⁻¹ ≤ max i0⁻¹ i1⁻¹ := by
  have hii : i1⁻¹ ≤ i0⁻¹ := by
    rcases hs with h | h
    · exact inv_le_inv_pos h hIv
    · exact inv_le_inv_neg h hIv
  have haa : a1⁻¹ ≤ a0⁻¹ := by
    rcases hs with h | h
    · exact inv_le_inv_pos (lt_of_lt_of_le h h0) hAv
    · exact inv_le_inv_neg (lt_of_le_of_lt h1 h) hAv
  have hle : a0⁻¹ ≤ i0⁻¹ := by
    rcases hs with h | h
    · exact inv_le_inv_pos h h0
    · exact inv_le_inv_neg (lt_of_le_of_lt (le_trans hAv h1) h) h0
  rw [max_eq_left haa, max_eq_left hii]
  exact hle

/-- Packed validity from the `toQI` image's validity. -/
theorem wfI_of_toQI {I : PQI} (h : I.toQI.lo.toQ ≤ I.toQI.hi.toQ) : wfI I := by
  unfold wfI
  rwa [PQI.toQI_lo, PQI.toQI_hi] at h

/-- **`QI.inv` containment**: the reciprocal of a containing sign-definite
interval contains the reciprocal of the covered interval. -/
theorem covers_inv_hom {I A : QI} (h : covers I A = true) (hIv : I.lo.toQ ≤ I.hi.toQ)
    (hAv : A.lo.toQ ≤ A.hi.toQ) (hs : dInvOK I = true) : covers I.inv A.inv = true := by
  rw [covers, Bool.and_eq_true] at h ⊢
  obtain ⟨hlo, hhi⟩ := h
  rw [toQ_le] at hlo hhi
  have hs' : 0 < I.lo.toQ ∨ I.hi.toQ < 0 := dInvOK_sound hs
  refine ⟨?_, ?_⟩
  · rw [toQ_le, inv_lo_toQ, inv_lo_toQ]
    exact inv_min_bound hlo hhi hIv hAv hs'
  · rw [toQ_le, inv_hi_toQ, inv_hi_toQ]
    exact inv_max_bound hlo hhi hIv hAv hs'

/-! ## The packed reciprocal -/

/-- **Packed outward reciprocal**: the kit's `QI.inv` on the exact image, packed
to the `2^-S` grid.  Two `Int.ediv`s, no rational composition. -/
def pInv (I : PQI) : PQI := packQI I.toQI.inv

theorem wfI_pInv (I : PQI) : wfI (pInv I) := by
  unfold pInv
  exact wfI_packQI (validQI_inv I.toQI)

/-- **Packed reciprocal dominates the exact `QI.inv`.** -/
theorem covers_pInv {I : PQI} {A : QI} (hI : covers I.toQI A = true) (hIv : wfI I)
    (hAv : A.lo.toQ ≤ A.hi.toQ) (hs : dInvOK I.toQI = true) :
    covers (pInv I).toQI A.inv = true := by
  unfold pInv
  exact covers_trans (covers_packQI _) (covers_inv_hom hI (wfI_toQI hIv) hAv hs)

/-- **Packed reciprocal of the exact image** (the shape the rule needs). -/
theorem covers_pInv_self {I : PQI} (hIv : wfI I) (hs : dInvOK I.toQI = true) :
    covers (pInv I).toQI I.toQI.inv = true :=
  covers_pInv (covers_refl _) hIv (wfI_toQI hIv) hs

/-! ## `dInv`'s derivative brackets, mirrored -/

/-- The point `2` on the packed grid. -/
def pTwo : PQI := packQI (QI.const dTwo)

theorem covers_pTwo : covers pTwo.toQI (QI.const dTwo) = true := covers_packQI _

/-- Packed `invFirst I = (I⁻¹·I⁻¹).neg`. -/
def pInvFirst (I : PQI) : PQI := ((pInv I).mul (pInv I)).neg

/-- Packed `invSecond I = 2·((I⁻¹·I⁻¹)·I⁻¹)`. -/
def pInvSecond (I : PQI) : PQI := pTwo.mul (((pInv I).mul (pInv I)).mul (pInv I))

theorem validQI_invFirst (I : QI) : (invFirst I).lo.toQ ≤ (invFirst I).hi.toQ := by
  unfold Kepler.Text.TaylorSecond.Wt0Jet.invFirst
  exact validQI_neg (validQI_mul _ _)

theorem validQI_invSecond (I : QI) : (invSecond I).lo.toQ ≤ (invSecond I).hi.toQ := by
  unfold Kepler.Text.TaylorSecond.Wt0Jet.invSecond
  exact validQI_mul _ _

/-- Packed `invFirst` coverage. -/
theorem covers_pInvFirst {I : PQI} {A : QI} (hI : covers I.toQI A = true) (hIv : wfI I)
    (hAv : A.lo.toQ ≤ A.hi.toQ) (hs : dInvOK I.toQI = true) :
    covers (pInvFirst I).toQI (invFirst A) = true := by
  have h1 : covers (pInv I).toQI A.inv = true := covers_pInv hI hIv hAv hs
  have h2 : covers ((pInv I).mul (pInv I)).toQI (A.inv.mul A.inv) :=
    PQI.covers_mul h1 h1 (validQI_inv A) (validQI_inv A)
  exact PQI.covers_neg h2

/-- Packed `invSecond` coverage. -/
theorem covers_pInvSecond {I : PQI} {A : QI} (hI : covers I.toQI A = true) (hIv : wfI I)
    (hAv : A.lo.toQ ≤ A.hi.toQ) (hs : dInvOK I.toQI = true) :
    covers (pInvSecond I).toQI (invSecond A) = true := by
  have h1 : covers (pInv I).toQI A.inv = true := covers_pInv hI hIv hAv hs
  have h2 : covers ((pInv I).mul (pInv I)).toQI (A.inv.mul A.inv) :=
    PQI.covers_mul h1 h1 (validQI_inv A) (validQI_inv A)
  have h3 : covers (((pInv I).mul (pInv I)).mul (pInv I)).toQI
      ((A.inv.mul A.inv).mul A.inv) :=
    PQI.covers_mul h2 h1 (validQI_mul _ _) (validQI_inv A)
  exact PQI.covers_mul covers_pTwo h3 (validQI_const dTwo) (validQI_mul _ _)

/-! ## `dSqrt`'s derivative brackets, mirrored

`sqFirst V = (2V)⁻¹`, `sqSecond V W = ((2V)⁻¹·(2W)⁻¹).neg`.  The packed rule
tests `dInvOK` on the `2^-S` image of `2V`, which makes the packed reciprocal
sign-definite on the grid. -/

theorem scale_two_valid (V : QI) :
    (QI.scale dTwo V).lo.toQ ≤ (QI.scale dTwo V).hi.toQ := by
  unfold QI.scale
  rw [PQI.QI_mul_lo_toQ, PQI.QI_mul_hi_toQ]
  simp only [QI.const, toQ_dTwo]
  exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))

/-- **`QI.mul` containment** (exact interval multiplication is monotone in
both arguments on valid intervals). -/
theorem covers_mul_QI {A A' B B' : QI} (hA : covers A A' = true) (hB : covers B B' = true)
    (hAv : A'.lo.toQ ≤ A'.hi.toQ) (hBv : B'.lo.toQ ≤ B'.hi.toQ) :
    covers (A.mul B) (A'.mul B') = true := by
  simp only [covers, Bool.and_eq_true, toQ_le] at hA hB ⊢
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  refine ⟨?_, ?_⟩
  · rw [PQI.QI_mul_lo_toQ, PQI.QI_mul_lo_toQ]
    exact min4_mono hA1 hAv hA2 hB1 hBv hB2
  · rw [PQI.QI_mul_hi_toQ, PQI.QI_mul_hi_toQ]
    exact max4_mono hA1 hAv hA2 hB1 hBv hB2

/-- `dInvOK` on the packed image of `2V` (the extra grid sign test). -/
def pScaleTwoOK (V : QI) : Bool := dInvOK (packQI (QI.scale dTwo V)).toQI

/-- Packed `sqFirst`: `(2V)⁻¹` packed outward. -/
def pSqFactor (V : QI) : PQI := pInv (packQI (QI.scale dTwo V))

theorem wfI_pSqFactor (V : QI) : wfI (pSqFactor V) :=
  wfI_pInv (packQI (QI.scale dTwo V))

/-- `pSqFactor V` covers `sqFirst V`. -/
theorem covers_pSqFactor {V : QI} (hok : pScaleTwoOK V = true) :
    covers (pSqFactor V).toQI (sqFirst V) = true := by
  show covers (pInv (packQI (QI.scale dTwo V))).toQI (QI.scale dTwo V).inv = true
  exact covers_pInv (covers_packQI _) (wfI_packQI (scale_two_valid V))
    (scale_two_valid V) hok

/-- Packed factor of a covering packed interval (`(2B)⁻¹` for `B ⊆ W`). -/
def pSqFactorP (W : PQI) : PQI := pInv (packQI (QI.scale dTwo W.toQI))

theorem wfI_pSqFactorP (W : PQI) : wfI (pSqFactorP W) :=
  wfI_pInv (packQI (QI.scale dTwo W.toQI))

/-- `dInvOK` on the packed image of `2W` (the extra grid sign test). -/
def pScaleTwoPOK (W : PQI) : Bool := dInvOK (packQI (QI.scale dTwo W.toQI)).toQI

/-- `pSqFactorP W` covers `sqFirst B` when `W` covers `B`. -/
theorem covers_pSqFactorP {W : PQI} {B : QI} (hW : covers W.toQI B = true)
    (hBv : B.lo.toQ ≤ B.hi.toQ) (hok : pScaleTwoPOK W = true) :
    covers (pSqFactorP W).toQI (sqFirst B) = true := by
  show covers (pInv (packQI (QI.scale dTwo W.toQI))).toQI (QI.scale dTwo B).inv = true
  have h2 : covers (packQI (QI.scale dTwo W.toQI)).toQI (QI.scale dTwo B) = true :=
    covers_trans (covers_packQI (QI.scale dTwo W.toQI))
      (covers_mul_QI (covers_refl (QI.const dTwo)) hW (le_refl _) hBv)
  exact covers_pInv h2 (wfI_packQI (scale_two_valid W.toQI)) (scale_two_valid B) hok

/-- Packed `sqSecond V W = ((2V)⁻¹·(2W)⁻¹).neg`. -/
def pSqSecond (V : QI) (W : PQI) : PQI := ((pSqFactor V).mul (pSqFactorP W)).neg

theorem validQI_sqFirst (V : QI) : (sqFirst V).lo.toQ ≤ (sqFirst V).hi.toQ := by
  unfold Kepler.Text.TaylorSecond.Wt0Jet.sqFirst
  exact validQI_inv _

/-- `pSqSecond V W` covers `sqSecond V B` when `W` covers `B`. -/
theorem covers_pSqSecond {V : QI} {W : PQI} {B : QI} (hW : covers W.toQI B = true)
    (hBv : B.lo.toQ ≤ B.hi.toQ) (hokV : pScaleTwoOK V = true)
    (hokW : pScaleTwoPOK W = true) :
    covers (pSqSecond V W).toQI (sqSecond V B) = true := by
  unfold pSqSecond Kepler.Text.TaylorSecond.Wt0Jet.sqSecond
  exact PQI.covers_neg (PQI.covers_mul (covers_pSqFactor hokV)
    (covers_pSqFactorP hW hBv hokW) (validQI_sqFirst V) (validQI_sqFirst B))

/-! ## The `atan` constant brackets

`atanValue I` (the `arctan` value bracket) lies in `[-1, 1]` for sign-definite
`I` with `atanR I ≤ 1`; `atanFirst V` (first derivative `1/(1+t²)`) lies in
`[0, 1]` unconditionally; `atanSecond V` (second derivative `-2t/(1+t²)²`)
lies in `[-1, 1]` for `atanR V ≤ 1`.  All three are proved from the Taylor
windows of `AtanN` (`atanNLo`/`atanNHi` are monotone on `[0, 1]`, and both
`atanNLo s ≥ 0` and `atanNHi s ≤ 1` there). -/

/-! ### Taylor-window endpoints -/

theorem deriv_atanNLo_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ deriv atanNLo x := by
  have hd : DifferentiableAt ℝ (fun y : ℝ => Real.arctan y - atanNLo y) x :=
    (Real.differentiable_arctan.sub differentiable_atanNLo).differentiableAt
  have hsum : deriv (fun y : ℝ => atanNLo y + (Real.arctan y - atanNLo y)) x
      = deriv atanNLo x + deriv (fun y : ℝ => Real.arctan y - atanNLo y) x :=
    deriv_add differentiable_atanNLo.differentiableAt hd
  have hfun : (fun y : ℝ => atanNLo y + (Real.arctan y - atanNLo y)) = Real.arctan := by
    funext y; ring
  rw [hfun, Real.deriv_arctan, deriv_arctan_sub_atanNLo] at hsum
  have hsum' : deriv atanNLo x = 1 / (1 + x ^ 2) - x ^ 20 / (1 + x ^ 2) := by
    beta_reduce at hsum
    linarith
  have hx20 : x ^ 20 ≤ 1 := by
    calc x ^ 20 ≤ 1 ^ 20 := pow_le_pow_left₀ h0 h1 20
      _ = 1 := one_pow 20
  have hpos : (0:ℝ) < 1 + x ^ 2 := by positivity
  have h2 : x ^ 20 / (1 + x ^ 2) ≤ 1 / (1 + x ^ 2) := by
    rw [div_le_div_iff_of_pos_right hpos]
    exact hx20
  rw [hsum']
  linarith

theorem deriv_atanNHi_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ deriv atanNHi x := by
  have hd : DifferentiableAt ℝ (fun y : ℝ => atanNHi y - Real.arctan y) x :=
    (differentiable_atanNHi.sub Real.differentiable_arctan).differentiableAt
  have hsum : deriv (fun y : ℝ => (atanNHi y - Real.arctan y) + Real.arctan y) x
      = deriv (fun y : ℝ => atanNHi y - Real.arctan y) x + deriv Real.arctan x :=
    deriv_add hd (Real.differentiableAt_arctan x)
  have hfun : (fun y : ℝ => (atanNHi y - Real.arctan y) + Real.arctan y) = atanNHi := by
    funext y; ring
  rw [hfun, deriv_atanNHi_sub_arctan, Real.deriv_arctan] at hsum
  have hsum' : deriv atanNHi x = x ^ 18 / (1 + x ^ 2) + 1 / (1 + x ^ 2) := by
    beta_reduce at hsum
    linarith
  have hx18 : 0 ≤ x ^ 18 := pow_nonneg h0 18
  have hpos : (0:ℝ) < 1 + x ^ 2 := by positivity
  have h3 : (0:ℝ) ≤ x ^ 18 / (1 + x ^ 2) := div_nonneg hx18 (le_of_lt hpos)
  have h4 : (0:ℝ) ≤ 1 / (1 + x ^ 2) := le_of_lt (div_pos one_pos hpos)
  rw [hsum']
  linarith

theorem atanNLo_nonneg {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ atanNLo s := by
  have hm : MonotoneOn atanNLo (Set.Icc (0:ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) continuous_atanNLo.continuousOn
      (differentiable_atanNLo.differentiableOn.mono interior_subset)
      (fun x hx => by
        have hx' : x ∈ Set.Icc (0:ℝ) 1 := interior_subset hx
        exact deriv_atanNLo_nonneg hx'.1 hx'.2)
  have hmem0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmems : s ∈ Set.Icc (0:ℝ) 1 := ⟨h0, h1⟩
  have h := hm hmem0 hmems h0
  have h0v : atanNLo 0 = 0 := by norm_num [atanNLo]
  linarith

theorem atanNHi_le_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : atanNHi s ≤ 1 := by
  have hm : MonotoneOn atanNHi (Set.Icc (0:ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) continuous_atanNHi.continuousOn
      (differentiable_atanNHi.differentiableOn.mono interior_subset)
      (fun x hx => by
        have hx' : x ∈ Set.Icc (0:ℝ) 1 := interior_subset hx
        exact deriv_atanNHi_nonneg hx'.1 hx'.2)
  have hmem1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmems : s ∈ Set.Icc (0:ℝ) 1 := ⟨h0, h1⟩
  have h := hm hmems hmem1 h1
  have h1v : atanNHi 1 ≤ (1:ℝ) := by norm_num [atanNHi]
  linarith

/-! ### `atanR` endpoint bounds -/

theorem atanR_bound_lo (V : QI) : V.lo.toQ ≤ (atanR V).toQ := by
  rw [toQ_atanR]
  exact le_trans (le_max_left _ _) (le_max_left _ _)

theorem atanR_bound_lo_neg (V : QI) : -V.lo.toQ ≤ (atanR V).toQ := by
  rw [toQ_atanR]
  exact le_trans (le_max_right _ _) (le_max_left _ _)

theorem atanR_bound_hi (V : QI) : V.hi.toQ ≤ (atanR V).toQ := by
  rw [toQ_atanR]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

theorem atanR_bound_hi_neg (V : QI) : -V.hi.toQ ≤ (atanR V).toQ := by
  rw [toQ_atanR]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- **`atanR` is monotone under interval containment.** -/
theorem atanR_mono {I J : QI} (h : covers I J = true) (hJv : J.lo.toQ ≤ J.hi.toQ) :
    (atanR J).toQ ≤ (atanR I).toQ := by
  simp only [covers, Bool.and_eq_true, toQ_le] at h
  obtain ⟨hlo, hhi⟩ := h
  have hJhi : J.lo.toQ ≤ I.hi.toQ := le_trans hJv hhi
  rw [toQ_atanR, toQ_atanR]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · exact le_trans hJhi (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (neg_le_neg hlo) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans hhi (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (neg_le_neg hJv) (le_trans (neg_le_neg hlo)
      (le_trans (le_max_right _ _) (le_max_left _ _)))

/-! ### `atanValue` bracket (raw, before grid rounding) -/

/-- **The `atan` value bracket lies in `[-1, 1]`.** -/
theorem atanValue_bracket {I : QI} (hsign : (dPos I.lo || dNeg I.hi) = true)
    (hIv : I.lo.toQ ≤ I.hi.toQ) (hR : (atanR I).toQ ≤ 1) :
    -1 ≤ (atanValue I).lo.toQ ∧ (atanValue I).hi.toQ ≤ 1 := by
  have hRlo : (I.lo.toQ : ℝ) ≤ 1 := by
    have h := atanR_bound_lo I
    exact_mod_cast le_trans h hR
  have hRlo' : (-1:ℝ) ≤ (I.lo.toQ : ℝ) := by
    have h := atanR_bound_lo_neg I
    have h3 : -I.lo.toQ ≤ (1:ℚ) := le_trans h hR
    have h2 : (-1:ℚ) ≤ I.lo.toQ := by linarith
    exact_mod_cast h2
  have hRhi : (I.hi.toQ : ℝ) ≤ 1 := by
    have h := atanR_bound_hi I
    exact_mod_cast le_trans h hR
  have hRhi' : (-1:ℝ) ≤ (I.hi.toQ : ℝ) := by
    have h := atanR_bound_hi_neg I
    have h3 : -I.hi.toQ ≤ (1:ℚ) := le_trans h hR
    have h2 : (-1:ℚ) ≤ I.hi.toQ := by linarith
    exact_mod_cast h2
  have hIvR : (I.lo.toQ : ℝ) ≤ (I.hi.toQ : ℝ) := by exact_mod_cast hIv
  by_cases hneg : I.lo.le dZero = true
  · -- negative branch
    have hl0 : (I.lo.toQ : ℝ) ≤ 0 := by
      have h1 := (toQ_le I.lo dZero).mp hneg
      rw [toQ_dZero] at h1
      exact_mod_cast h1
    have hnegHi : dNeg I.hi = true := by
      rcases (Bool.or_eq_true _ _).mp hsign with hp | hn
      · exfalso
        have hpos : (0:ℚ) < I.lo.toQ := dPos_sound hp
        exact absurd hl0 (by exact_mod_cast (not_le.mpr hpos))
      · exact hn
    have hhi0 : (I.hi.toQ : ℝ) < 0 := by
      have h := dNeg_sound hnegHi
      exact_mod_cast h
    constructor
    · have he : ((atanValue I).lo.toQ : ℝ) = - atanNHi (-(I.lo.toQ) : ℝ) := by
        have h1 : ((atanValue I).lo.toQ : ℚ) = -(atanNHiQ' (-(I.lo.toQ))) := by
          simp only [atanValue, if_pos hneg]
          rw [toQ_neg, toQ_atanNHiQR, toQ_neg]
        rw [h1, Rat.cast_neg, atanNHiQ'_cast]
        push_cast
        ring
      have hm : atanNHi (-(I.lo.toQ) : ℝ) ≤ 1 := atanNHi_le_one (by linarith) (by linarith)
      have h1 : (-1 : ℝ) ≤ ((atanValue I).lo.toQ : ℝ) := by rw [he]; linarith
      exact_mod_cast h1
    · have he : ((atanValue I).hi.toQ : ℝ) = - atanNLo (-(I.hi.toQ) : ℝ) := by
        have h1 : ((atanValue I).hi.toQ : ℚ) = -(atanNLoQ' (-(I.hi.toQ))) := by
          simp only [atanValue, if_pos hneg]
          rw [toQ_neg, toQ_atanNLoQR, toQ_neg]
        rw [h1, Rat.cast_neg, atanNLoQ'_cast]
        push_cast
        ring
      have hm : 0 ≤ atanNLo (-(I.hi.toQ) : ℝ) := atanNLo_nonneg (by linarith) (by linarith)
      have h1 : ((atanValue I).hi.toQ : ℝ) ≤ 1 := by rw [he]; linarith
      exact_mod_cast h1
  · -- positive branch
    have hlo0 : (0:ℚ) < I.lo.toQ := by
      rcases (Bool.or_eq_true _ _).mp hsign with hp | hn
      · exact dPos_sound hp
      · exfalso
        have h1 : I.hi.toQ < 0 := dNeg_sound hn
        have hb : I.lo.le dZero = true := (toQ_le _ _).mpr (by rw [toQ_dZero]; linarith)
        exact hneg hb
    have hlo0R : (0:ℝ) < (I.lo.toQ : ℝ) := by exact_mod_cast hlo0
    have hhi0R : (0:ℝ) < (I.hi.toQ : ℝ) := by linarith [hIvR]
    constructor
    · have he : ((atanValue I).lo.toQ : ℝ) = atanNLo (I.lo.toQ : ℝ) := by
        have h1 : ((atanValue I).lo.toQ : ℚ) = atanNLoQ' I.lo.toQ := by
          simp only [atanValue, if_neg hneg]
          rw [toQ_atanNLoQR]
        rw [h1, atanNLoQ'_cast]
      have hm : 0 ≤ atanNLo (I.lo.toQ : ℝ) := atanNLo_nonneg (by linarith) (by linarith)
      have h1 : (-1 : ℝ) ≤ ((atanValue I).lo.toQ : ℝ) := by rw [he]; linarith
      exact_mod_cast h1
    · have he : ((atanValue I).hi.toQ : ℝ) = atanNHi (I.hi.toQ : ℝ) := by
        have h1 : ((atanValue I).hi.toQ : ℚ) = atanNHiQ' I.hi.toQ := by
          simp only [atanValue, if_neg hneg]
          rw [toQ_atanNHiQR]
        rw [h1, atanNHiQ'_cast]
      have hm : atanNHi (I.hi.toQ : ℝ) ≤ 1 := atanNHi_le_one (by linarith) (by linarith)
      have h1 : ((atanValue I).hi.toQ : ℝ) ≤ 1 := by rw [he]; exact hm
      exact_mod_cast h1

/-! ### `atanFirst` / `atanSecond` brackets -/

/-- `atanSqMax` is nonnegative. -/
theorem atanSqMax_nonneg (V : QI) : 0 ≤ (atanSqMax V).toQ := by
  rw [toQ_atanSqMax]
  exact mul_self_nonneg _

/-- `atanSqMin` is nonnegative. -/
theorem atanSqMin_nonneg (V : QI) : 0 ≤ (atanSqMin V).toQ := by
  unfold atanSqMin
  by_cases h : (V.lo.le dZero && QR.le dZero V.hi) = true
  · rw [if_pos h, toQ_dZero]
  · rw [if_neg h, toQ_min, toQ_mul, toQ_mul]
    exact le_min (mul_self_nonneg _) (mul_self_nonneg _)

/-! ### Raw bracket endpoint values (matching `toQI_atanFirstRaw` / `toQI_atanSecondRaw`) -/

theorem atanFirstRaw_lo_toQ (V : QI) :
    (atanFirstRaw V).lo.toQ = (1 + (atanR V).toQ * (atanR V).toQ)⁻¹ := by
  have h := congrArg (fun I : QInterval => I.lo) (toQI_atanFirstRaw V)
  simpa only [QI.toQI] using h

theorem atanFirstRaw_hi_toQ (V : QI) :
    (atanFirstRaw V).hi.toQ = (1 + (atanSqMin V).toQ)⁻¹ := by
  have h := congrArg (fun I : QInterval => I.hi) (toQI_atanFirstRaw V)
  simpa only [QI.toQI] using h

theorem atanSecondRaw_lo_toQ (V : QI) :
    (atanSecondRaw V).lo.toQ
      = -(2 * (atanR V).toQ
          / ((1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ))) := by
  have h := congrArg (fun I : QInterval => I.lo) (toQI_atanSecondRaw V)
  simpa only [QI.toQI] using h

theorem atanSecondRaw_hi_toQ (V : QI) :
    (atanSecondRaw V).hi.toQ
      = 2 * (atanR V).toQ
          / ((1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ)) := by
  have h := congrArg (fun I : QInterval => I.hi) (toQI_atanSecondRaw V)
  simpa only [QI.toQI] using h

/-- **The `atan` first-derivative bracket lies in `[0, 1]`** (raw). -/
theorem atanFirstRaw_bracket (V : QI) :
    0 ≤ (atanFirstRaw V).lo.toQ ∧ (atanFirstRaw V).hi.toQ ≤ 1 := by
  have hmax := atanSqMax_nonneg V
  rw [toQ_atanSqMax] at hmax
  have hmin := atanSqMin_nonneg V
  constructor
  · rw [atanFirstRaw_lo_toQ]
    exact inv_nonneg.mpr (by linarith)
  · rw [atanFirstRaw_hi_toQ, inv_eq_one_div, div_le_one (by linarith)]
    linarith

/-- **The `atan` second-derivative bracket lies in `[-1, 1]`** (raw). -/
theorem atanSecondRaw_bracket {V : QI} (hR : (atanR V).toQ ≤ 1) :
    -1 ≤ (atanSecondRaw V).lo.toQ ∧ (atanSecondRaw V).hi.toQ ≤ 1 := by
  have hsqmin : (0:ℚ) ≤ (atanSqMin V).toQ := atanSqMin_nonneg V
  have hR0 : 0 ≤ (atanR V).toQ := by
    by_contra hneg
    push_neg at hneg
    nlinarith [atanR_bound_lo V, atanR_bound_lo_neg V]
  have hden0 : (0:ℚ) < (1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ) := by
    have ha : (0:ℚ) < 1 + (atanR V).toQ * (atanR V).toQ := by
      nlinarith [mul_self_nonneg ((atanR V).toQ)]
    have hb : (0:ℚ) < 1 + (atanSqMin V).toQ := by linarith
    exact mul_pos ha hb
  have hb1 : 2 * (atanR V).toQ
      / ((1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ)) ≤ 1 := by
    have hden2 : (1:ℚ) ≤ 1 + (atanR V).toQ * (atanR V).toQ := by
      nlinarith [mul_self_nonneg ((atanR V).toQ)]
    have hden1 : (1:ℚ) ≤ 1 + (atanSqMin V).toQ := by linarith
    have hamgm : 2 * (atanR V).toQ ≤ 1 + (atanR V).toQ * (atanR V).toQ := by
      nlinarith [mul_self_nonneg ((atanR V).toQ - 1)]
    rw [div_le_one hden0]
    have hle : 1 + (atanR V).toQ * (atanR V).toQ
        ≤ (1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ) := by
      calc 1 + (atanR V).toQ * (atanR V).toQ
          = (1 + (atanR V).toQ * (atanR V).toQ) * 1 := by ring
        _ ≤ (1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ) :=
            mul_le_mul_of_nonneg_left hden1 (by linarith)
    linarith
  constructor
  · rw [atanSecondRaw_lo_toQ]
    linarith
  · rw [atanSecondRaw_hi_toQ]
    exact hb1

/-! ### The constant packed brackets -/

/-- `[-1, 1]` on the packed grid. -/
def pPM1 : PQI := ⟨⟨-(pS : Int)⟩, ⟨(pS : Int)⟩⟩

/-- `[0, 1]` on the packed grid. -/
def pUnit : PQI := ⟨⟨0⟩, ⟨(pS : Int)⟩⟩

theorem pPM1_lo : (pPM1.toQI).lo.toQ = -1 := by
  show ((PInt.toQR ⟨-(pS : Int)⟩).toQ) = -1
  rw [PInt.toQR_toQ]
  show (-(pS : Int) : ℚ) / (pS : ℚ) = -1
  push_cast
  rw [neg_div, div_self (ne_of_gt pS_pos)]

theorem pPM1_hi : (pPM1.toQI).hi.toQ = 1 := by
  show ((PInt.toQR ⟨(pS : Int)⟩).toQ) = 1
  rw [PInt.toQR_toQ]
  show ((pS : Int) : ℚ) / (pS : ℚ) = 1
  push_cast
  exact div_self (ne_of_gt pS_pos)

theorem pUnit_lo : (pUnit.toQI).lo.toQ = 0 := by
  show ((PInt.toQR ⟨0⟩).toQ) = 0
  rw [PInt.toQR_toQ]
  show (0 : ℚ) / (pS : ℚ) = 0
  exact zero_div _

theorem pUnit_hi : (pUnit.toQI).hi.toQ = 1 := by
  show ((PInt.toQR ⟨(pS : Int)⟩).toQ) = 1
  rw [PInt.toQR_toQ]
  show ((pS : Int) : ℚ) / (pS : ℚ) = 1
  push_cast
  exact div_self (ne_of_gt pS_pos)

/-- `packQI [-1,1]`'s rational image is `QI.const`-free: `covers` against it at
the `ℚ` level is just two endpoint inequalities. -/
theorem pPM1_covers_iff {A : QI} :
    covers pPM1.toQI A = true ↔ (-1 ≤ A.lo.toQ ∧ A.hi.toQ ≤ 1) := by
  rw [covers, Bool.and_eq_true]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨by rw [toQ_le, pPM1_lo] at h1; exact h1, by rw [toQ_le, pPM1_hi] at h2; exact h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨by rw [toQ_le, pPM1_lo]; exact h1, by rw [toQ_le, pPM1_hi]; exact h2⟩

theorem pUnit_covers_iff {A : QI} :
    covers pUnit.toQI A = true ↔ (0 ≤ A.lo.toQ ∧ A.hi.toQ ≤ 1) := by
  rw [covers, Bool.and_eq_true]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨by rw [toQ_le, pUnit_lo] at h1; exact h1, by rw [toQ_le, pUnit_hi] at h2; exact h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨by rw [toQ_le, pUnit_lo]; exact h1, by rw [toQ_le, pUnit_hi]; exact h2⟩

/-! ## Guard monotonicity (packed guard `⇒` exact guard) -/

/-- `dPos` from the rational value (converse of `dPos_sound`). -/
theorem dPos_of_toQ {x : QR} (h : 0 < x.toQ) : dPos x = true := by
  rw [dPos, decide_eq_true_eq]
  by_contra hc
  push_neg at hc
  have hd : (0:ℚ) < (x.d : ℚ) + 1 := by positivity
  rw [QR.toQ] at h
  have hle : (x.n : ℚ) / ((x.d : ℚ) + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc) (le_of_lt hd)
  linarith

/-- `dNeg` from the rational value (converse of `dNeg_sound`). -/
theorem dNeg_of_toQ {x : QR} (h : x.toQ < 0) : dNeg x = true := by
  rw [dNeg, decide_eq_true_eq]
  by_contra hc
  push_neg at hc
  have hd : (0:ℚ) < (x.d : ℚ) + 1 := by positivity
  rw [QR.toQ] at h
  have hle : 0 ≤ (x.n : ℚ) / ((x.d : ℚ) + 1) :=
    div_nonneg (by exact_mod_cast hc) (le_of_lt hd)
  linarith

/-- `dInvOK` is antitone in the interval: it passes on a covering interval's
sub-interval. -/
theorem dInvOK_mono {I J : QI} (h : covers I J = true) (hI : dInvOK I = true) :
    dInvOK J = true := by
  have hs : 0 < I.lo.toQ ∨ I.hi.toQ < 0 := dInvOK_sound hI
  simp only [covers, Bool.and_eq_true, toQ_le] at h
  rw [dInvOK, Bool.or_eq_true]
  rcases hs with hs | hs
  · exact Or.inl (dPos_of_toQ (lt_of_lt_of_le hs h.1))
  · exact Or.inr (dNeg_of_toQ (lt_of_le_of_lt h.2 hs))

/-- `dSqrtOK` is antitone in its first argument. -/
theorem dSqrtOK_mono {I J V : QI} (h : covers I J = true) (hJv : J.lo.toQ ≤ J.hi.toQ)
    (hI : dSqrtOK I V = true) : dSqrtOK J V = true := by
  simp only [dSqrtOK, Bool.and_eq_true] at hI ⊢
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hI
  simp only [covers, Bool.and_eq_true, toQ_le] at h
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩, h5⟩, ?_⟩, ?_⟩
  · exact dPos_of_toQ (lt_of_lt_of_le (dPos_sound h1) h.1)
  · exact (toQ_le _ _).mpr hJv
  · exact (toQ_le _ _).mpr (le_trans ((toQ_le _ _).mp h6) h.1)
  · exact (toQ_le _ _).mpr (le_trans h.2 ((toQ_le _ _).mp h7))

/-- `dAtanFOK`'s `atanR` test is antitone in the interval. -/
theorem dAtanFOK_R_mono {I J : QI} (h : covers I J = true) (hJv : J.lo.toQ ≤ J.hi.toQ)
    (hI : (atanR I).toQ ≤ 1) : (atanR J).toQ ≤ 1 := le_trans (atanR_mono h hJv) hI

/-! ### The `atan` bracket coverage (`covers_roundQI_p` absorbs the grid) -/

/-- The packed value bracket contains `roundQI (atanValue I)` under the node's
atan guard. -/
theorem covers_pPM1_atanValue {I : QI} (hsign : (dPos I.lo || dNeg I.hi) = true)
    (hIv : I.lo.toQ ≤ I.hi.toQ) (hR : (atanR I).toQ ≤ 1) :
    covers pPM1.toQI (roundQI (atanValue I)) = true :=
  covers_roundQI_p (pPM1_covers_iff.mpr (atanValue_bracket hsign hIv hR))

/-- The packed gradient bracket contains `atanFirst I` (unconditional). -/
theorem covers_pUnit_atanFirst (I : QI) : covers pUnit.toQI (atanFirst I) = true :=
  covers_roundQI_p (pUnit_covers_iff.mpr (atanFirstRaw_bracket I))

/-- The packed Hessian bracket contains `atanSecond V` under `atanR ≤ 1`. -/
theorem covers_pPM1_atanSecond {V : QI} (hR : (atanR V).toQ ≤ 1) :
    covers pPM1.toQI (atanSecond V) = true :=
  covers_roundQI_p (pPM1_covers_iff.mpr (atanSecondRaw_bracket hR))

/-! ## Validity of the `atan` brackets and `sqSecond` -/

theorem validQI_sqSecond (V W : QI) : (sqSecond V W).lo.toQ ≤ (sqSecond V W).hi.toQ := by
  unfold Kepler.Text.TaylorSecond.Wt0Jet.sqSecond
  exact validQI_neg (validQI_mul _ _)

/-- `atanSqMin ≤ atanSqMax`. -/
theorem atanSqMin_le_atanSqMax (V : QI) : (atanSqMin V).toQ ≤ (atanSqMax V).toQ := by
  have hR := atanR_bound_lo V
  have hR' := atanR_bound_lo_neg V
  have hRh := atanR_bound_hi V
  have hRh' := atanR_bound_hi_neg V
  have hR0 : 0 ≤ (atanR V).toQ := by
    by_contra hneg
    push_neg at hneg
    nlinarith [hR, hR']
  rw [toQ_atanSqMax]
  unfold atanSqMin
  by_cases h : (V.lo.le dZero && QR.le dZero V.hi) = true
  · rw [if_pos h, toQ_dZero]
    exact mul_self_nonneg _
  · rw [if_neg h, toQ_min, toQ_mul, toQ_mul, min_le_iff]
    exact Or.inl (by nlinarith [mul_self_nonneg ((atanR V).toQ - V.lo.toQ)])

theorem atanFirstRaw_valid (V : QI) : (atanFirstRaw V).lo.toQ ≤ (atanFirstRaw V).hi.toQ := by
  rw [atanFirstRaw_lo_toQ, atanFirstRaw_hi_toQ]
  have h := atanSqMin_le_atanSqMax V
  rw [toQ_atanSqMax] at h
  have h0 := atanSqMin_nonneg V
  exact inv_anti₀ (b := (1:ℚ) + (atanSqMin V).toQ)
    (a := 1 + (atanR V).toQ * (atanR V).toQ) (by linarith) (by linarith)

theorem validQI_atanFirst (V : QI) : (atanFirst V).lo.toQ ≤ (atanFirst V).hi.toQ :=
  validQI_roundQI (atanFirstRaw_valid V)

theorem atanSecondRaw_nonneg (V : QI) :
    0 ≤ 2 * (atanR V).toQ
      / ((1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ)) := by
  have hsqmin : (0:ℚ) ≤ (atanSqMin V).toQ := atanSqMin_nonneg V
  have hR := atanR_bound_lo V
  have hR' := atanR_bound_lo_neg V
  have hR0 : 0 ≤ (atanR V).toQ := by
    by_contra hneg
    push_neg at hneg
    nlinarith [hR, hR']
  apply div_nonneg
  · linarith
  · have ha : (0:ℚ) < 1 + (atanR V).toQ * (atanR V).toQ := by
      nlinarith [mul_self_nonneg ((atanR V).toQ)]
    have hb : (0:ℚ) < 1 + (atanSqMin V).toQ := by linarith
    exact le_of_lt (mul_pos ha hb)

theorem atanSecondRaw_valid (V : QI) : (atanSecondRaw V).lo.toQ ≤ (atanSecondRaw V).hi.toQ := by
  rw [atanSecondRaw_lo_toQ, atanSecondRaw_hi_toQ]
  have h := atanSecondRaw_nonneg V
  linarith

theorem validQI_atanSecond (V : QI) : (atanSecond V).lo.toQ ≤ (atanSecond V).hi.toQ :=
  validQI_roundQI (atanSecondRaw_valid V)

theorem pPM1_wf : wfI pPM1 := by
  refine (PInt.toQ_le_iff pPM1.lo pPM1.hi).mpr ?_
  show (-(pS : Int)) ≤ (pS : Int)
  have h : (0:Int) < (pS : Int) := by exact_mod_cast (by norm_num [pS] : (0:Nat) < pS)
  omega

theorem pUnit_wf : wfI pUnit := by
  refine (PInt.toQ_le_iff pUnit.lo pUnit.hi).mpr ?_
  show (0:Int) ≤ (pS : Int)
  have h : (0:Int) < (pS : Int) := by exact_mod_cast (by norm_num [pS] : (0:Nat) < pS)
  omega

#print axioms covers_trans
#print axioms covers_inv_hom
#print axioms covers_pInv
#print axioms covers_pInvFirst
#print axioms covers_pInvSecond
#print axioms covers_pSqFactor
#print axioms covers_pSqFactorP
#print axioms covers_pSqSecond
#print axioms atanValue_bracket
#print axioms atanFirstRaw_bracket
#print axioms atanSecondRaw_bracket
#print axioms covers_pPM1_atanValue
#print axioms covers_pUnit_atanFirst
#print axioms covers_mul_QI
#print axioms validQI_sqSecond
#print axioms validQI_atanFirst
#print axioms validQI_atanSecond
#print axioms pPM1_wf
#print axioms covers_pPM1_atanSecond
#print axioms dInvOK_mono
#print axioms dSqrtOK_mono
#print axioms atanR_mono

end Packed
end Kepler.Text.TaylorCert
