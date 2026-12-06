
/-
Kepler.Text.TaylorCert.PackedToNLI6Atan — lane `t11-222-land-w1` (2026-12-06).

**Value/gradient/Hessian monotonicity of `dAtanWide` under `coversJet`.**

Route C (packed walk => exact data fold) needs the *exact* `evalStep` to be
monotone in its operands under interval containment.  Tags `0`-`6` are
straightforward interval-arithmetic monotonicity; tag `11` (`dAtanWide`) is the
delicate one: its value channel is the four-branch pointwise envelope
`atanPtLoQR`/`atanPtHiQR`, which is **not** globally monotone (the branch
boundaries at `+-1` drop by up to ~0.79 because the order-19/17 Taylor windows
are worst-conditioned at `1`).

The fix is the packed checker's own guard: `pRuleSym`'s tag-`11` branch requires
`pAtanValOK A.v`, i.e. the *packed* child's value box lies in `(-1, 1)`.  On
that range only the two branches `0 <= q` (`atanNLoQR`) and `q < 0`
(`atanNHiQR`) occur, they meet continuously at `0`, and each is monotone -- so
containment transfers.  The exact child's box is a subset of the packed one
(`coversJet`), hence also inside `(-1, 1)`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; this file only adds
definitions and lemmas.
-/
import Kepler.Text.TaylorCert.PackedAtanTightNative
import Kepler.Text.TaylorCert.PackedToNLI6Guards

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI toQ_le toQ_lt toQ_neg toQ_add toQ_sub toQ_mul toQ_inv toQ_min toQ_max
   toQ_dZero toQ_dOne roundQI dZero dOne dInvOK dSqrtOK)
open Kepler.Text.TaylorCert.S1Trace (coversJet coversJet_fst coversJet_g coversJet_e)

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! ## The Taylor windows are monotone on their branch ranges -/

/-- `atanNLoQ'` is monotone on `[0, 1]`. -/
theorem atanNLoQ'_mono01 {q q' : ℚ} (h0 : 0 ≤ q) (hqq : q ≤ q') (h1 : q' ≤ 1) :
    atanNLoQ' q ≤ atanNLoQ' q' := by
  have hm : MonotoneOn atanNLo (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_atanNLo.continuousOn
      differentiable_atanNLo.differentiableOn
      (fun x hx => let h := interior_subset hx; deriv_atanNLo_nonneg h.1 h.2)
  have hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast h0, by exact_mod_cast le_trans hqq h1⟩
  have hq' : (q' : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast le_trans h0 hqq, by exact_mod_cast h1⟩
  have hR : atanNLo (q : ℝ) ≤ atanNLo (q' : ℝ) := hm hq hq' (by exact_mod_cast hqq)
  rw [← atanNLoQ'_cast q, ← atanNLoQ'_cast q'] at hR
  exact_mod_cast hR

/-- `atanNHiQ'` is monotone on `[0, 1]`. -/
theorem atanNHiQ'_mono01 {q q' : ℚ} (h0 : 0 ≤ q) (hqq : q ≤ q') (h1 : q' ≤ 1) :
    atanNHiQ' q ≤ atanNHiQ' q' := by
  have hm : MonotoneOn atanNHi (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_atanNHi.continuousOn
      differentiable_atanNHi.differentiableOn
      (fun x hx => let h := interior_subset hx; deriv_atanNHi_nonneg h.1 h.2)
  have hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast h0, by exact_mod_cast le_trans hqq h1⟩
  have hq' : (q' : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast le_trans h0 hqq, by exact_mod_cast h1⟩
  have hR : atanNHi (q : ℝ) ≤ atanNHi (q' : ℝ) := hm hq hq' (by exact_mod_cast hqq)
  rw [← atanNHiQ'_cast q, ← atanNHiQ'_cast q'] at hR
  exact_mod_cast hR

/-- `atanNLoQ'` is nonnegative on `[0, 1]`. -/
theorem atanNLoQ'_nonneg {s : ℚ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ atanNLoQ' s := by
  have hR : (0 : ℝ) ≤ atanNLo (s : ℝ) :=
    atanNLo_nonneg (by exact_mod_cast h0) (by exact_mod_cast h1)
  rw [← atanNLoQ'_cast s] at hR
  exact_mod_cast hR

/-- `atanNHiQ'` is nonnegative on `[0, 1]`. -/
theorem atanNHiQ'_nonneg {s : ℚ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ atanNHiQ' s := by
  have hle : Real.arctan (s : ℝ) ≤ atanNHi (s : ℝ) :=
    arctan_le_atanNHi (by exact_mod_cast h0)
  have hnn : (0 : ℝ) ≤ Real.arctan (s : ℝ) :=
    (Real.arctan_nonneg).mpr (by exact_mod_cast h0)
  have hR : (0 : ℝ) ≤ atanNHi (s : ℝ) := le_trans hnn hle
  rw [← atanNHiQ'_cast s] at hR
  exact_mod_cast hR

/-- `atanNHiQ'` is monotone on `[-1, 1]` (odd extension of the `[0,1]` case). -/
theorem atanNHiQ'_mono {q q' : ℚ} (h0 : -1 ≤ q) (hqq : q ≤ q') (h1 : q' ≤ 1) :
    atanNHiQ' q ≤ atanNHiQ' q' := by
  by_cases hq : 0 ≤ q
  · exact atanNHiQ'_mono01 hq hqq h1
  · push_neg at hq
    by_cases hq' : q' ≤ 0
    · have e1 : atanNHiQ' q = -atanNHiQ' (-q) := by
        rw [show atanNHiQ' q = atanNHiQ' (-(-q)) from by rw [neg_neg], atanNHiQ'_neg]
      have e2 : atanNHiQ' q' = -atanNHiQ' (-q') := by
        rw [show atanNHiQ' q' = atanNHiQ' (-(-q')) from by rw [neg_neg], atanNHiQ'_neg]
      rw [e1, e2, neg_le_neg_iff]
      exact atanNHiQ'_mono01 (by linarith) (by linarith) (by linarith)
    · push_neg at hq'
      have e1 : atanNHiQ' q = -atanNHiQ' (-q) := by
        rw [show atanNHiQ' q = atanNHiQ' (-(-q)) from by rw [neg_neg], atanNHiQ'_neg]
      have hlow : atanNHiQ' q ≤ 0 := by
        rw [e1]
        have := atanNHiQ'_nonneg (s := -q) (by linarith) (by linarith)
        linarith
      have hhigh : 0 ≤ atanNHiQ' q' := atanNHiQ'_nonneg (le_of_lt hq') h1
      linarith

/-! ## `QR`-level monotonicity -/

/-- `atanNLoQR` is monotone on `[0, 1]`. -/
theorem atanNLoQR_mono {q q' : QR} (h0 : 0 ≤ q.toQ) (hqq : q.toQ ≤ q'.toQ)
    (h1 : q'.toQ ≤ 1) : (atanNLoQR q).toQ ≤ (atanNLoQR q').toQ := by
  rw [toQ_atanNLoQR, toQ_atanNLoQR]
  exact atanNLoQ'_mono01 h0 hqq h1

/-- `atanNLoQR` is monotone on `[-1, 0]` (odd extension). -/
theorem atanNLoQR_mono_neg {q q' : QR} (h0 : -1 ≤ q.toQ) (hqq : q.toQ ≤ q'.toQ)
    (h1 : q'.toQ ≤ 0) : (atanNLoQR q).toQ ≤ (atanNLoQR q').toQ := by
  have e1 : (atanNLoQR q).toQ = -(atanNLoQR (QR.neg q)).toQ := by
    rw [toQ_atanNLoQR, toQ_atanNLoQR, toQ_neg, ← atanNLoQ'_neg (-q.toQ)]
    congr 1
    ring
  have e2 : (atanNLoQR q').toQ = -(atanNLoQR (QR.neg q')).toQ := by
    rw [toQ_atanNLoQR, toQ_atanNLoQR, toQ_neg, ← atanNLoQ'_neg (-q'.toQ)]
    congr 1
    ring
  rw [e1, e2, neg_le_neg_iff]
  exact atanNLoQR_mono (q := QR.neg q') (q' := QR.neg q)
    (by rw [toQ_neg]; linarith) (by rw [toQ_neg, toQ_neg]; linarith)
    (by rw [toQ_neg]; linarith)

/-- `atanNHiQR` is monotone on `[-1, 1]`. -/
theorem atanNHiQR_mono {q q' : QR} (h0 : -1 ≤ q.toQ) (hqq : q.toQ ≤ q'.toQ)
    (h1 : q'.toQ ≤ 1) : (atanNHiQR q).toQ ≤ (atanNHiQR q').toQ := by
  rw [toQ_atanNHiQR, toQ_atanNHiQR]
  exact atanNHiQ'_mono h0 hqq h1

/-- `atanNLoQR` is nonnegative on `[0, 1]`. -/
theorem atanNLoQR_nonneg {q : QR} (h0 : 0 ≤ q.toQ) (h1 : q.toQ ≤ 1) :
    0 ≤ (atanNLoQR q).toQ := by
  rw [toQ_atanNLoQR]
  exact atanNLoQ'_nonneg h0 h1

/-- `atanNHiQR` is nonnegative on `[0, 1]`. -/
theorem atanNHiQR_nonneg {q : QR} (h0 : 0 ≤ q.toQ) (h1 : q.toQ ≤ 1) :
    0 ≤ (atanNHiQR q).toQ := by
  rw [toQ_atanNHiQR]
  exact atanNHiQ'_nonneg h0 h1

/-- `atanNHiQR q ≤ 0` for `-1 ≤ q ≤ 0`. -/
theorem atanNHiQR_nonpos {q : QR} (h0 : -1 ≤ q.toQ) (h1 : q.toQ ≤ 0) :
    (atanNHiQR q).toQ ≤ 0 := by
  have e : (atanNHiQR q).toQ = -(atanNHiQR (QR.neg q)).toQ := by
    rw [toQ_atanNHiQR, toQ_atanNHiQR, toQ_neg, ← atanNHiQ'_neg (-q.toQ)]
    congr 1
    ring
  rw [e, neg_nonpos]
  exact atanNHiQR_nonneg (by rw [toQ_neg]; linarith) (by rw [toQ_neg]; linarith)

/-- `atanNLoQR q ≤ 0` for `-1 ≤ q ≤ 0`. -/
theorem atanNLoQR_nonpos {q : QR} (h0 : -1 ≤ q.toQ) (h1 : q.toQ ≤ 0) :
    (atanNLoQR q).toQ ≤ 0 := by
  have e : (atanNLoQR q).toQ = -(atanNLoQR (QR.neg q)).toQ := by
    rw [toQ_atanNLoQR, toQ_atanNLoQR, toQ_neg, ← atanNLoQ'_neg (-q.toQ)]
    congr 1
    ring
  rw [e, neg_nonpos]
  exact atanNLoQR_nonneg (by rw [toQ_neg]; linarith) (by rw [toQ_neg]; linarith)

/-! ## Branch-test helpers -/

theorem dZero_le_true {q : QR} (h : 0 ≤ q.toQ) : (dZero.le q) = true :=
  (toQ_le dZero q).mpr (by rw [toQ_dZero]; exact h)

theorem dZero_le_false {q : QR} (h : q.toQ < 0) : (dZero.le q) = false := by
  cases hh : dZero.le q with
  | false => rfl
  | true =>
    have hle : 0 ≤ q.toQ := by
      have := (toQ_le dZero q).mp hh
      rwa [toQ_dZero] at this
    linarith

theorem negOne_le_true {q : QR} (h : -1 ≤ q.toQ) : ((QR.neg dOne).le q) = true :=
  (toQ_le _ _).mpr (by rw [toQ_neg, toQ_dOne]; exact h)

theorem atanR_le_true {V : QI} (h : (atanR V).toQ ≤ 1) : (atanR V).le dOne = true :=
  (toQ_le _ _).mpr (by rw [toQ_dOne]; exact h)

theorem atanR_le_false {V : QI} (h : ¬ (atanR V).toQ ≤ 1) : (atanR V).le dOne = false := by
  cases hh : (atanR V).le dOne with
  | false => rfl
  | true =>
    have hle : (atanR V).toQ ≤ 1 := by
      have := (toQ_le _ _).mp hh
      rwa [toQ_dOne] at this
    exact absurd hle h

/-! ## Branch reduction of the wide envelope inside `(-1, 1)` -/

theorem atanPtLoQR_of_nonneg {q : QR} (h0 : 0 ≤ q.toQ) (h1 : q.toQ < 1) :
    atanPtLoQR q = atanNLoQR q := by
  rw [atanPtLoQR_of_lt_one h1,
    if_pos (dZero_le_true h0)]

theorem atanPtLoQR_of_neg {q : QR} (h0 : (-1 : ℚ) < q.toQ) (h1 : q.toQ < 0) :
    atanPtLoQR q = atanNHiQR q := by
  rw [atanPtLoQR_of_lt_one (lt_trans h1 zero_lt_one),
    if_neg (by rw [dZero_le_false h1]; decide),
    if_pos (negOne_le_true (le_of_lt h0))]

theorem atanPtHiQR_of_nonneg {q : QR} (h0 : 0 ≤ q.toQ) (h1 : q.toQ < 1) :
    atanPtHiQR q = atanNHiQR q := by
  rw [atanPtHiQR_of_lt_one h1,
    if_pos (dZero_le_true h0)]

theorem atanPtHiQR_of_neg {q : QR} (h0 : (-1 : ℚ) < q.toQ) (h1 : q.toQ < 0) :
    atanPtHiQR q = atanNLoQR q := by
  rw [atanPtHiQR_of_lt_one (lt_trans h1 zero_lt_one),
    if_neg (by rw [dZero_le_false h1]; decide),
    if_pos (negOne_le_true (le_of_lt h0))]

/-! ## The wide value envelope is monotone on `(-1, 1)` -/

/-- `atanPtLoQR` is monotone on `(-1, 1)`: on that range only the branches
`atanNLoQR` (`q >= 0`) and `atanNHiQR` (`q < 0`) occur, and they meet
continuously at `0`. -/
theorem atanPtLoQR_mono {q q' : QR} (h0 : (-1 : ℚ) < q.toQ) (hqq : q.toQ ≤ q'.toQ)
    (h1 : q'.toQ < 1) : (atanPtLoQR q).toQ ≤ (atanPtLoQR q').toQ := by
  have hq1 : q.toQ < 1 := lt_of_le_of_lt hqq h1
  by_cases hz : 0 ≤ q.toQ
  · rw [atanPtLoQR_of_nonneg hz hq1, atanPtLoQR_of_nonneg (le_trans hz hqq) h1]
    exact atanNLoQR_mono hz hqq (le_of_lt h1)
  · have hzn : q.toQ < 0 := lt_of_not_ge hz
    rw [atanPtLoQR_of_neg h0 hzn]
    by_cases hz2 : 0 ≤ q'.toQ
    · rw [atanPtLoQR_of_nonneg hz2 h1]
      have hlow := atanNHiQR_nonpos (le_of_lt h0) (le_of_lt hzn)
      have hhigh := atanNLoQR_nonneg hz2 (le_of_lt h1)
      linarith
    · have hzn2 : q'.toQ < 0 := lt_of_not_ge hz2
      rw [atanPtLoQR_of_neg (lt_of_lt_of_le h0 hqq) hzn2]
      exact atanNHiQR_mono (le_of_lt h0) hqq (le_of_lt h1)

/-- `atanPtHiQR` is monotone on `(-1, 1)`. -/
theorem atanPtHiQR_mono {q q' : QR} (h0 : (-1 : ℚ) < q.toQ) (hqq : q.toQ ≤ q'.toQ)
    (h1 : q'.toQ < 1) : (atanPtHiQR q).toQ ≤ (atanPtHiQR q').toQ := by
  have hq1 : q.toQ < 1 := lt_of_le_of_lt hqq h1
  by_cases hz : 0 ≤ q.toQ
  · rw [atanPtHiQR_of_nonneg hz hq1, atanPtHiQR_of_nonneg (le_trans hz hqq) h1]
    exact atanNHiQR_mono (le_of_lt h0) hqq (le_of_lt h1)
  · have hzn : q.toQ < 0 := lt_of_not_ge hz
    rw [atanPtHiQR_of_neg h0 hzn]
    by_cases hz2 : 0 ≤ q'.toQ
    · rw [atanPtHiQR_of_nonneg hz2 h1]
      have hlow := atanNLoQR_nonpos (le_of_lt h0) (le_of_lt hzn)
      have hhigh := atanNHiQR_nonneg hz2 (le_of_lt h1)
      linarith
    · have hzn2 : q'.toQ < 0 := lt_of_not_ge hz2
      rw [atanPtHiQR_of_neg (lt_of_lt_of_le h0 hqq) hzn2]
      exact atanNLoQR_mono_neg (le_of_lt h0) hqq (le_of_lt hzn2)

/-- **Value-channel containment on the packed guard range**: if the wider
interval lies in `(-1, 1)`, `atanValueWide` is monotone under containment. -/
theorem covers_atanValueWide {I J : QI} (h : covers I J = true)
    (hlo : (-1 : ℚ) < I.lo.toQ) (hhi : I.hi.toQ < 1) (hJv : J.lo.toQ ≤ J.hi.toQ) :
    covers (NLI6.atanValueWide I) (NLI6.atanValueWide J) = true := by
  have h1 : I.lo.toQ ≤ J.lo.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).1
  have h2 : J.hi.toQ ≤ I.hi.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).2
  have hlo' : (NLI6.atanValueWide I).lo.toQ ≤ (NLI6.atanValueWide J).lo.toQ := by
    show (atanPtLoQR I.lo).toQ ≤ (atanPtLoQR J.lo).toQ
    exact atanPtLoQR_mono hlo h1 (lt_of_le_of_lt hJv (lt_of_le_of_lt h2 hhi))
  have hhi' : (NLI6.atanValueWide J).hi.toQ ≤ (NLI6.atanValueWide I).hi.toQ := by
    show (atanPtHiQR J.hi).toQ ≤ (atanPtHiQR I.hi).toQ
    exact atanPtHiQR_mono (lt_of_lt_of_le hlo (le_trans h1 hJv)) h2 hhi
  rw [covers, Bool.and_eq_true]
  exact ⟨(toQ_le _ _).mpr hlo', (toQ_le _ _).mpr hhi'⟩

/-! ## The derivative channels are monotone unconditionally -/

/-- `atanR` is antitone under containment (the inner interval must be valid). -/
theorem atanR_covers_mono {I J : QI} (h : covers I J = true)
    (hJ : J.lo.toQ ≤ J.hi.toQ) :
    (atanR J).toQ ≤ (atanR I).toQ := by
  have h1 : I.lo.toQ ≤ J.lo.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).1
  have h2 : J.hi.toQ ≤ I.hi.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).2
  rw [toQ_atanR, toQ_atanR]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · exact le_trans hJ (le_trans h2 (le_trans (le_max_left _ _) (le_max_right _ _)))
  · exact le_trans (by linarith : -J.lo.toQ ≤ -I.lo.toQ)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans h2 (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (by linarith : -J.hi.toQ ≤ -I.lo.toQ)
      (le_trans (le_max_right _ _) (le_max_left _ _))

/-- `atanSqMax` is antitone under containment. -/
theorem atanSqMax_covers_mono {I J : QI} (h : covers I J = true)
    (hJ : J.lo.toQ ≤ J.hi.toQ) :
    (atanSqMax J).toQ ≤ (atanSqMax I).toQ := by
  have hR := atanR_covers_mono h hJ
  have h1 : 0 ≤ (atanR J).toQ := atanR_nonneg J
  rw [toQ_atanSqMax, toQ_atanSqMax]
  exact mul_self_le_mul_self h1 hR

/-- The unrounded first-derivative bracket is monotone under containment. -/
theorem covers_atanFirstRaw {I J : QI} (h : covers I J = true)
    (hI : I.lo.toQ ≤ I.hi.toQ) (hJ : J.lo.toQ ≤ J.hi.toQ) :
    covers (NLI6.atanFirstRaw I) (NLI6.atanFirstRaw J) = true := by
  have hmax := atanSqMax_covers_mono h hJ
  have hmin := atanSqMin_mono h hI hJ
  have h1 : ((QR.add dOne (atanSqMax I)).inv).toQ
      ≤ ((QR.add dOne (atanSqMax J)).inv).toQ := by
    rw [toQ_inv, toQ_inv, toQ_add, toQ_add]
    simp only [toQ_dOne]
    exact inv_one_add_mono hmax (atanSqMax_nonneg J)
  have h2 : ((QR.add dOne (atanSqMin J)).inv).toQ
      ≤ ((QR.add dOne (atanSqMin I)).inv).toQ := by
    rw [toQ_inv, toQ_inv, toQ_add, toQ_add]
    simp only [toQ_dOne]
    exact inv_one_add_mono hmin (atanSqMin_nonneg I)
  rw [covers, Bool.and_eq_true]
  exact ⟨(toQ_le _ _).mpr h1, (toQ_le _ _).mpr h2⟩

/-- `atanFirst` is monotone under containment. -/
theorem covers_atanFirst_mono {I J : QI} (h : covers I J = true)
    (hI : I.lo.toQ ≤ I.hi.toQ) (hJ : J.lo.toQ ≤ J.hi.toQ) :
    covers (NLI6.atanFirst I) (NLI6.atanFirst J) = true :=
  covers_roundQI_mono (covers_atanFirstRaw h hI hJ)

/-- **`atanWideBQR` is antitone under containment.** -/
theorem atanWideBQR_covers_mono {I J : QI} (h : covers I J = true)
    (hI : I.lo.toQ ≤ I.hi.toQ) (hJ : J.lo.toQ ≤ J.hi.toQ) :
    (atanWideBQR J).toQ ≤ (atanWideBQR I).toQ := by
  have hmin : (atanSqMin I).toQ ≤ (atanSqMin J).toQ := atanSqMin_mono h hI hJ
  have hRI : (atanR J).toQ ≤ (atanR I).toQ := atanR_covers_mono h hJ
  have hI0 : 0 ≤ (atanR I).toQ := atanR_nonneg I
  have hJ0 : 0 ≤ (atanR J).toQ := atanR_nonneg J
  have hcap : (atanWideBQR J).toQ ≤ 13 / 20 := by
    have := atanWideBQR_le_cap J
    rwa [toQ_dCap] at this
  by_cases hRIle : (atanR I).toQ ≤ 1
  · have hRJle : (atanR J).toQ ≤ 1 := le_trans hRI hRIle
    rw [toQ_atanWideBQR_of_le (atanR_le_true hRJle),
      toQ_atanWideBQR_of_le (atanR_le_true hRIle)]
    exact min_le_min (tight_mono hJ0 hRI hRIle hmin (atanSqMin_nonneg I)) le_rfl
  · rw [toQ_atanWideBQR_of_gt (atanR_le_false hRIle)]
    by_cases hRJle : (atanR J).toQ ≤ 1
    · rw [toQ_atanWideBQR_of_le (atanR_le_true hRJle)]
      refine min_le_min ?_ le_rfl
      exact le_trans (tight_le_inv hJ0 (atanSqMin_nonneg J))
        (inv_one_add_mono hmin (atanSqMin_nonneg I))
    · rw [toQ_atanWideBQR_of_gt (atanR_le_false hRJle)]
      exact min_le_min (inv_one_add_mono hmin (atanSqMin_nonneg I)) le_rfl

/-- **`atanSecondWide` is monotone under containment.** -/
theorem covers_atanSecondWide_mono {I J : QI} (h : covers I J = true)
    (hI : I.lo.toQ ≤ I.hi.toQ) (hJ : J.lo.toQ ≤ J.hi.toQ) :
    covers (NLI6.atanSecondWide I) (NLI6.atanSecondWide J) = true := by
  have hB := atanWideBQR_covers_mono h hI hJ
  have hraw : covers (NLI6.atanSecondWideRaw I) (NLI6.atanSecondWideRaw J) = true := by
    have hlo : (NLI6.atanSecondWideRaw I).lo.toQ
        ≤ (NLI6.atanSecondWideRaw J).lo.toQ := by
      show (QR.neg (atanWideBQR I)).toQ ≤ (QR.neg (atanWideBQR J)).toQ
      rw [toQ_neg, toQ_neg]; linarith
    have hhi : (NLI6.atanSecondWideRaw J).hi.toQ
        ≤ (NLI6.atanSecondWideRaw I).hi.toQ := by
      show (atanWideBQR J).toQ ≤ (atanWideBQR I).toQ
      exact hB
    rw [covers, Bool.and_eq_true]
    exact ⟨(toQ_le _ _).mpr hlo, (toQ_le _ _).mpr hhi⟩
  exact covers_roundQI_mono hraw

/-! ## `dAtanWide` is monotone under `coversJet` (given the packed guard) -/

/-- The `dAtanWide` Hessian channel in explicit form. -/
theorem covers_atanHess {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') (hwfA : wfJet A) (hwfA' : wfJet A')
    (i j : Fin n) (hij : j ≤ i) :
    covers (roundQI (QI.add
        (QI.mul (QI.mul (NLI6.atanSecondWide (NLI6.dVB w A)) (NLI6.dPB w A j))
          (NLI6.dPB w A i))
        (QI.mul (NLI6.atanFirst (NLI6.dVB w A)) (A.e i j))))
      (roundQI (QI.add
        (QI.mul (QI.mul (NLI6.atanSecondWide (NLI6.dVB w A')) (NLI6.dPB w A' j))
          (NLI6.dPB w A' i))
        (QI.mul (NLI6.atanFirst (NLI6.dVB w A')) (A'.e i j)))) = true := by
  have hVB : covers (NLI6.dVB w A) (NLI6.dVB w A') = true := covers_dVB w hw hA
  have hVBv : (NLI6.dVB w A).lo.toQ ≤ (NLI6.dVB w A).hi.toQ := dVB_valid w A hw hwfA
  have hVB'v : (NLI6.dVB w A').lo.toQ ≤ (NLI6.dVB w A').hi.toQ := dVB_valid w A' hw hwfA'
  have hUS := covers_atanSecondWide_mono hVB hVBv hVB'v
  have hUF := covers_atanFirst_mono hVB hVBv hVB'v
  have hPBv : QV (NLI6.dPB w A j) := dPB_valid w A hw hwfA j
  have hPBv' : QV (NLI6.dPB w A' j) := dPB_valid w A' hw hwfA' j
  have hPBiv : QV (NLI6.dPB w A i) := dPB_valid w A hw hwfA i
  have hPBiv' : QV (NLI6.dPB w A' i) := dPB_valid w A' hw hwfA' i
  have hinner : covers (QI.mul (NLI6.atanSecondWide (NLI6.dVB w A)) (NLI6.dPB w A j))
      (QI.mul (NLI6.atanSecondWide (NLI6.dVB w A')) (NLI6.dPB w A' j)) = true :=
    covers_mul_QI hUS (covers_dPB w hw hA j) (QV.atanSecondWide _) hPBv'
  have hinnerV : QV (QI.mul (NLI6.atanSecondWide (NLI6.dVB w A')) (NLI6.dPB w A' j)) :=
    QV.mul _ _
  have hleft : covers (QI.mul (QI.mul (NLI6.atanSecondWide (NLI6.dVB w A)) (NLI6.dPB w A j))
        (NLI6.dPB w A i))
      (QI.mul (QI.mul (NLI6.atanSecondWide (NLI6.dVB w A')) (NLI6.dPB w A' j))
        (NLI6.dPB w A' i)) = true :=
    covers_mul_QI hinner (covers_dPB w hw hA i) hinnerV hPBiv'
  have hright : covers (QI.mul (NLI6.atanFirst (NLI6.dVB w A)) (A.e i j))
      (QI.mul (NLI6.atanFirst (NLI6.dVB w A')) (A'.e i j)) = true :=
    covers_mul_QI hUF (coversJet_e hA i j hij) (QV.atanFirst _) (hwfA'.e i j hij)
  exact covers_roundQI_mono (covers_add_QI hleft hright)

set_option maxHeartbeats 2000000 in
/-- **C1-e**: `dAtanWide` output containment.  The value channel needs the
packed checker's own range guard `-1 < A.v.lo`, `A.v.hi < 1` (which
`pAtanValOK` supplies and which the exact child inherits by containment); the
gradient/Hessian channels are the unconditional monotonicity above. -/
theorem coversJet_dAtanWide {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') (hwfA : wfJet A) (hwfA' : wfJet A')
    (hlo : (-1 : ℚ) < A.v.lo.toQ) (hhi : A.v.hi.toQ < 1) :
    coversJet (NLI6.dAtanWide w A) (NLI6.dAtanWide w A') = true := by
  have hVB : covers (NLI6.dVB w A) (NLI6.dVB w A') = true := covers_dVB w hw hA
  have hVBv : (NLI6.dVB w A).lo.toQ ≤ (NLI6.dVB w A).hi.toQ := dVB_valid w A hw hwfA
  have hVB'v : (NLI6.dVB w A').lo.toQ ≤ (NLI6.dVB w A').hi.toQ := dVB_valid w A' hw hwfA'
  have hPB : ∀ i : Fin n, covers (NLI6.dPB w A i) (NLI6.dPB w A' i) = true :=
    fun i => covers_dPB w hw hA i
  have hPBv : ∀ i : Fin n, (NLI6.dPB w A i).lo.toQ ≤ (NLI6.dPB w A i).hi.toQ :=
    fun i => dPB_valid w A hw hwfA i
  have hPB'v : ∀ i : Fin n, (NLI6.dPB w A' i).lo.toQ ≤ (NLI6.dPB w A' i).hi.toQ :=
    fun i => dPB_valid w A' hw hwfA' i
  unfold coversJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_mono (covers_atanValueWide (coversJet_fst hA) hlo hhi hwfA'.v)
  · exact List.all_eq_true.mpr fun i _ => covers_roundQI_mono
      (covers_mul_QI (covers_atanFirst_mono (coversJet_fst hA) hwfA.v hwfA'.v)
        (coversJet_g hA i) (QV.atanFirst A'.v) (hwfA'.g i))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        show covers (roundQI (QI.add
            (QI.mul (QI.mul (NLI6.atanSecondWide (NLI6.dVB w A)) (NLI6.dPB w A j))
              (NLI6.dPB w A i))
            (QI.mul (NLI6.atanFirst (NLI6.dVB w A)) (A.e i j))))
          (roundQI (QI.add
            (QI.mul (QI.mul (NLI6.atanSecondWide (NLI6.dVB w A')) (NLI6.dPB w A' j))
              (NLI6.dPB w A' i))
            (QI.mul (NLI6.atanFirst (NLI6.dVB w A')) (A'.e i j)))) = true
        exact covers_atanHess w hw hA hwfA hwfA' i j hij
      · rw [if_neg hij]

end Packed
end Kepler.Text.TaylorCert
