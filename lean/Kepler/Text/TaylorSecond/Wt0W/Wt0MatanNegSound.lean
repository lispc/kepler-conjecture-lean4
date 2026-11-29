/-
Soundness of the negative/cross-zero `matan` brackets, lane
`wt0-matan-neg-w1` (charter `docs/def-fix-charters/matan-neg-branch/CHARTER.md`).

What is new here (everything else is re-used landed material):

* `dNegP_mem` — the **sqrt-free order-9 artanh value bracket**
  `[1 + s/3 + s²/5 + s³/7 + s⁴/9, … + s⁵/(1−s)]`, `s = -t`, for
  `-1 < t ≤ 0`.  Lower: `lkB5_le_artanh`; upper: `artanh_le_lkB5_add`
  (`artanh u ≤ lkB5 u + u·(u^10/(1−u²))`, divided by `u`); identity:
  `lkB_matan_neg_eq`.
* `dVPt_mem` — the three-branch point bracket (`lk_matan_direct` for `t > 0`).
* `dValue_hull` — branch-agnostic slot transport `lkB_matan_transport`.
* `dPointMD_mem` / `dPointDD_mem` — the `lkBMDpt` / `lkBDDpt` point shapes
  via the landed `lkB_matanD_pt` / `lkBDDpt_mem`, with the **value-zero**
  (`t.n = 0`) special cases `matanD 0 = -1/3`, `matanDD 0 = 2/5`.
* `dFBr_mem` / `dSBr_mem` — `matanD` strictly increasing / `matanDD` antitone
  on `(-1, ∞)`: endpoint hulls via `lkB_matanD_transport` /
  `lkB_matanDD_slot`; the `0 ≤ lo` branches are the shipped constants.
* `contDiffOn_matan_gt2` / `matanUnaryBoxG` — the missing `C²` fact for
  `-1 < t` (only `C¹` was landed) and the general-domain `UnaryBox matan I`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; audited at the tail.
-/
import Kepler.Text.TaylorSecond.Wt0W.Wt0MatanData
import Kepler.Text.TaylorSecond.MatanNegKit
import Kepler.Text.TaylorSecond.MatanDMonoNegKit
import Kepler.Text.TaylorSecond.MatanDDNegTransport
import Kepler.Text.TaylorSecond.MatanC1
import Kepler.Text.Wt1TowerKit
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Kepler.Text.TaylorSecond
namespace Wt0Jet

open Kepler.Text
open Filter
open scoped Topology ContDiff

/-! ## §1 The negative-branch order-9 value bracket -/

/-- Real form of the order-9 artanh bracket: for `0 < s < 1`,
`1 + s/3 + s²/5 + s³/7 + s⁴/9 ≤ artanh(√s)/√s ≤ … + s⁵/(1−s)`. -/
theorem lkM_artanh_quot_bracket {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    1 + s / 3 + s ^ 2 / 5 + s ^ 3 / 7 + s ^ 4 / 9
      ≤ Real.artanh (Real.sqrt s) / Real.sqrt s
    ∧ Real.artanh (Real.sqrt s) / Real.sqrt s
      ≤ 1 + s / 3 + s ^ 2 / 5 + s ^ 3 / 7 + s ^ 4 / 9 + s ^ 5 / (1 - s) := by
  have hu0 : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr h0
  have hu1 : Real.sqrt s < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
    nlinarith
  have hu2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt h0.le
  have hbase : lkB5 (Real.sqrt s) / Real.sqrt s
      = 1 + s / 3 + s ^ 2 / 5 + s ^ 3 / 7 + s ^ 4 / 9 := by
    unfold lkB5
    rw [show Real.sqrt s ^ 3 = Real.sqrt s * s from by
        rw [show (3:ℕ) = 2 + 1 from rfl, pow_succ, hu2]; ring,
      show Real.sqrt s ^ 5 = Real.sqrt s * s ^ 2 from by
        rw [show (5:ℕ) = 2 * 2 + 1 from rfl, pow_succ, pow_mul, hu2]; ring,
      show Real.sqrt s ^ 7 = Real.sqrt s * s ^ 3 from by
        rw [show (7:ℕ) = 2 * 3 + 1 from rfl, pow_succ, pow_mul, hu2]; ring,
      show Real.sqrt s ^ 9 = Real.sqrt s * s ^ 4 from by
        rw [show (9:ℕ) = 2 * 4 + 1 from rfl, pow_succ, pow_mul, hu2]; ring]
    rw [show Real.sqrt s * s / 3 = Real.sqrt s * (s / 3) from by ring,
      show Real.sqrt s * s ^ 2 / 5 = Real.sqrt s * (s ^ 2 / 5) from by ring,
      show Real.sqrt s * s ^ 3 / 7 = Real.sqrt s * (s ^ 3 / 7) from by ring,
      show Real.sqrt s * s ^ 4 / 9 = Real.sqrt s * (s ^ 4 / 9) from by ring]
    field_simp
  constructor
  · rw [← hbase]
    exact div_le_div₀ (Real.artanh_nonneg hu0.le) (lkB5_le_artanh hu0.le hu1) hu0
      (le_refl _)
  · have hupp := artanh_le_lkB5_add hu0.le (le_refl (Real.sqrt s)) hu1
    have h10 : Real.sqrt s ^ 10 = s ^ 5 := by
      rw [show (10:ℕ) = 2 * 5 from rfl, pow_mul, hu2]
    have hkey : lkB5 (Real.sqrt s)
        + Real.sqrt s * (Real.sqrt s ^ 10 / (1 - Real.sqrt s ^ 2))
        = (1 + s / 3 + s ^ 2 / 5 + s ^ 3 / 7 + s ^ 4 / 9 + s ^ 5 / (1 - s))
          * Real.sqrt s := by
      have hb := hbase
      rw [div_eq_iff (ne_of_gt hu0)] at hb
      rw [h10, hu2, hb]
      ring
    rw [div_le_iff₀ hu0]
    calc Real.artanh (Real.sqrt s)
        ≤ lkB5 (Real.sqrt s)
          + Real.sqrt s * (Real.sqrt s ^ 10 / (1 - Real.sqrt s ^ 2)) := hupp
      _ = (1 + s / 3 + s ^ 2 / 5 + s ^ 3 / 7 + s ^ 4 / 9 + s ^ 5 / (1 - s))
            * Real.sqrt s := hkey

/-- **Sqrt-free order-9 artanh value bracket** on `(-1, 0]`:
`matan t ∈ [1 + s/3 + s²/5 + s³/7 + s⁴/9, … + s⁵/(1−s)]`, `s = -t`. -/
theorem dNegP_mem (t : QR) (hm : (-1 : ℚ) < t.toQ) (h0 : t.toQ ≤ 0) :
    (dNegP t).toQI.mem (matan ((t.toQ : ℚ) : ℝ)) := by
  rw [toQI_dNegP, QInterval.mem]
  have htr : ((t.toQ : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h0
  rcases eq_or_lt_of_le h0 with hzero | hneg
  · rw [hzero]
    norm_num [lkB_matan_zero]
  · have htneg : ((t.toQ : ℚ) : ℝ) < 0 := by exact_mod_cast hneg
    have hmr : (-1 : ℝ) < ((t.toQ : ℚ) : ℝ) := by exact_mod_cast hm
    have hs0 : 0 < -((t.toQ : ℚ) : ℝ) := by linarith
    have hs1 : -((t.toQ : ℚ) : ℝ) < 1 := by linarith
    obtain ⟨u, hu⟩ : ∃ z : ℝ, z = Real.sqrt (-((t.toQ : ℚ) : ℝ)) := ⟨_, rfl⟩
    have hu0 : 0 < u := by rw [hu]; exact Real.sqrt_pos.mpr hs0
    have hu1 : u < 1 := by
      rw [hu, Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
      nlinarith
    have hsu : u ^ 2 = -((t.toQ : ℚ) : ℝ) := by rw [hu]; exact Real.sq_sqrt hs0.le
    have harg : ((t.toQ : ℚ) : ℝ) = -(u ^ 2) := by rw [hsu]; ring
    have hmeq : matan ((t.toQ : ℚ) : ℝ) = Real.artanh u / u := by
      rw [harg]
      exact lkB_matan_neg_eq hu0 hu1
    have hbr := lkM_artanh_quot_bracket (s := -((t.toQ : ℚ) : ℝ)) hs0 hs1
    rw [hmeq]
    constructor
    · push_cast
      simpa [hu] using hbr.1
    · push_cast
      simpa [hu] using hbr.2

/-! ## §2 The w-form point bracket (`t > 1`) -/

/-- The eight facts decided by `dWOK`, at `ℚ`: `1 < t`, `0 < ql`, `1 ≤ ql`,
`ql ≤ qh`, `1 ≤ qh`, `qh < 1 + ql`, `ql² ≤ t`, `t ≤ qh²`. -/
theorem dWOK_facts {t ql qh : QR} (h : dWOK t ql qh = true) :
    (1 : ℚ) < t.toQ ∧ 0 < ql.toQ ∧ (1 : ℚ) ≤ ql.toQ ∧ ql.toQ ≤ qh.toQ ∧
      (1 : ℚ) ≤ qh.toQ ∧ qh.toQ < 1 + ql.toQ ∧ ql.toQ ^ 2 ≤ t.toQ ∧
      t.toQ ≤ qh.toQ ^ 2 := by
  unfold dWOK at h
  obtain ⟨h, h8⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h7⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h6⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h1' : (1 : ℚ) < t.toQ := by
    have := (toQ_lt dOne t).mp h1
    rwa [toQ_dOne] at this
  have h2' : (0 : ℚ) < ql.toQ := by
    have := (toQ_lt dZero ql).mp h2
    rwa [toQ_dZero] at this
  have h3' : (1 : ℚ) ≤ ql.toQ := by
    have := (toQ_le dOne ql).mp h3
    rwa [toQ_dOne] at this
  have h4' : ql.toQ ≤ qh.toQ := (toQ_le ql qh).mp h4
  have h5' : (1 : ℚ) ≤ qh.toQ := by
    have := (toQ_le dOne qh).mp h5
    rwa [toQ_dOne] at this
  have h6' : qh.toQ < 1 + ql.toQ := by
    have := (toQ_lt qh (QR.add dOne ql)).mp h6
    rwa [toQ_add, toQ_dOne] at this
  have h7' : ql.toQ ^ 2 ≤ t.toQ := by
    have := (toQ_le (QR.mul ql ql) t).mp h7
    rw [toQ_mul] at this
    simpa only [sq] using this
  have h8' : t.toQ ≤ qh.toQ ^ 2 := by
    have := (toQ_le t (QR.mul qh qh)).mp h8
    rw [toQ_mul] at this
    simpa only [sq] using this
  exact ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩

/-- **w-form point bracket soundness** for `1 < t` with rational sqrt brackets
`ql² ≤ t ≤ qh²`: the landed `lk_matan_wplus`, whose hypotheses are exactly the
`dWOK` facts. -/
theorem dWp_mem (t ql qh : QR) (h : dWOK t ql qh = true) :
    (dWp ql qh).toQI.mem (matan ((t.toQ : ℚ) : ℝ)) := by
  obtain ⟨ht, hq0, hq1, hqle, hqh1, hqhlt, hql2, hqh2⟩ := dWOK_facts h
  have hql2R : ((ql.toQ : ℚ) : ℝ) ^ 2 ≤ ((t.toQ : ℚ) : ℝ) := by exact_mod_cast hql2
  have hqh2R : ((t.toQ : ℚ) : ℝ) ≤ ((qh.toQ : ℚ) : ℝ) ^ 2 := by exact_mod_cast hqh2
  exact lk_matan_wplus _ t.toQ ql.toQ qh.toQ ht hql2R hqh2R hq0 hqle hqh1 hqhlt hq1
    (toQI_dWp ql qh)

/-! ## §3 The point bracket (all four branches) -/

/-- `matan` point bracket, all branches: `dWp` when `dWOK` holds (`lk_matan_wplus`
shape), `lk_matan_direct` for the other `t > 0`, `dNegP` otherwise. -/
theorem dVPt_mem (t ql qh : QR) (hm : (-1 : ℚ) < t.toQ) :
    (dVPt t ql qh).toQI.mem (matan ((t.toQ : ℚ) : ℝ)) := by
  by_cases hW : dWOK t ql qh = true
  · rw [dVPt_eq_dWp hW]
    exact dWp_mem t ql qh hW
  · rw [dVPt_eq_old hW]
    by_cases h : (0 : ℚ) < t.toQ
    · have hb : dZero.lt t = true := (toQ_lt dZero t).mpr (by rw [toQ_dZero]; exact h)
      rw [if_pos hb,
        show (dP3 t).toQI
          = QInterval.mk (1 - t.toQ / 3 + t.toQ ^ 2 / 5 - t.toQ ^ 3 / 7)
            (1 - t.toQ / 3 + t.toQ ^ 2 / 5) from toQI_dP3 t]
      exact lk_matan_direct _ t.toQ h rfl
    · have hb : ¬ dZero.lt t = true := fun hh => h (by
        have h' := (toQ_lt dZero t).mp hh
        rw [toQ_dZero] at h'
        exact h')
      rw [if_neg hb]
      exact dNegP_mem t hm (le_of_not_gt h)

/-! ## §4 The value hull over a slot -/

/-- Value hull over a rational slot inside `(-1, ∞)` (landed branch-agnostic
`lkB_matan_transport`), with the slot's rational sqrt bracket `(ql,qh)`. -/
theorem dValue_hull (TI : QI) (ql qh : QR) (hm : (-1 : ℚ) < TI.lo.toQ)
    (hord : TI.lo.toQ ≤ TI.hi.toQ) :
    ∀ t : ℝ, ((TI.lo.toQ : ℚ) : ℝ) ≤ t → t ≤ ((TI.hi.toQ : ℚ) : ℝ) →
      (dGM (dVPt TI.lo ql qh) (dVPt TI.hi ql qh)).toQI.mem (matan t) := by
  intro t h1 h2
  rw [toQI_dGM]
  exact lkB_matan_transport _ _ t (by exact_mod_cast hm) h1 h2 _ _
    (dVPt_mem TI.lo ql qh hm) (dVPt_mem TI.hi ql qh (lt_of_lt_of_le hm hord))

/-! ## §5 Point brackets for `matanD` and `matanDD` -/

theorem dPointMD_eq (t : QR) (V : QI) (ht0 : t.toQ ≠ 0) :
    (dPointMD t V).toQI = lkBMDpt V.toQI t.toQ := by
  rw [toQI_dPointMD, if_neg ht0]
  rfl

/-- Point `matanD` bracket: `matanD 0 = -1/3` at value zero, else the landed
branch-agnostic `lkB_matanD_pt`. -/
theorem dPointMD_mem (t : QR) (V : QI) (hm : (-1 : ℚ) < t.toQ)
    (hV : V.toQI.mem (matan ((t.toQ : ℚ) : ℝ))) :
    (dPointMD t V).toQI.mem (matanD ((t.toQ : ℚ) : ℝ)) := by
  by_cases h0 : t.toQ = 0
  · rw [toQI_dPointMD, if_pos h0, h0]
    simp only [Rat.cast_zero, matanD_zero, QInterval.const, QInterval.lo,
      QInterval.hi, QInterval.mem]
    constructor <;> norm_num
  · rw [dPointMD_eq t V h0]
    exact lkB_matanD_pt t.toQ V.toQI _ hm h0 hV rfl

theorem dPointDD_eq (t : QR) (V : QI) (ht0 : t.toQ ≠ 0) :
    (dPointDD t V).toQI = lkBDDpt V.toQI t.toQ := by
  rw [toQI_dPointDD, if_neg ht0]
  unfold lkBDDpt
  simp only [one_div, one_mul]

/-- Point `matanDD` bracket: `matanDD 0 = 2/5` at value zero, else the landed
`lkBDDpt_mem`. -/
theorem dPointDD_mem (t : QR) (V : QI) (hm : (-1 : ℚ) < t.toQ)
    (hV : V.toQI.mem (matan ((t.toQ : ℚ) : ℝ))) :
    (dPointDD t V).toQI.mem (matanDD ((t.toQ : ℚ) : ℝ)) := by
  by_cases h0 : t.toQ = 0
  · rw [toQI_dPointDD, if_pos h0, h0]
    simp only [Rat.cast_zero, matanDD_zero, QInterval.const, QInterval.lo,
      QInterval.hi, QInterval.mem]
    constructor <;> norm_num
  · rw [dPointDD_eq t V h0]
    exact lkBDDpt_mem V.toQI t.toQ h0 hV

/-! ## §6 The slot channels -/

/-- First channel over a slot: shipped `dB13` for `0 ≤ lo`, else the
`matanD`-increasing endpoint hull. -/
theorem dFBr_mem (TI Plo Phi : QI) (hm : (-1 : ℚ) < TI.lo.toQ)
    (hord : TI.lo.toQ ≤ TI.hi.toQ)
    (hVl : Plo.toQI.mem (matan ((TI.lo.toQ : ℚ) : ℝ)))
    (hVh : Phi.toQI.mem (matan ((TI.hi.toQ : ℚ) : ℝ))) :
    ∀ t : ℝ, ((TI.lo.toQ : ℚ) : ℝ) ≤ t → t ≤ ((TI.hi.toQ : ℚ) : ℝ) →
      (dFBr TI Plo Phi).toQI.mem (matanD t) := by
  intro t h1 h2
  by_cases hp : (0 : ℚ) ≤ TI.lo.toQ
  · rw [toQI_dFBr, if_pos hp]
    have htl : (0 : ℝ) ≤ ((TI.lo.toQ : ℚ) : ℝ) := by exact_mod_cast hp
    have ht0 : (0 : ℝ) ≤ t := le_trans htl h1
    rw [QInterval.mem]
    push_cast
    constructor
    · rcases eq_or_lt_of_le ht0 with hz | hpos
      · rw [← hz, matanD_zero]
      · exact le_of_lt (lkB_matanD_gt_zero_pos hpos)
    · rcases eq_or_lt_of_le ht0 with hz | hpos
      · rw [← hz, matanD_zero]; norm_num
      · exact le_of_lt (matanD_neg (by linarith))
  · rw [toQI_dFBr, if_neg hp]
    have hneg : TI.lo.toQ < 0 := lt_of_not_ge hp
    have hlr : ((TI.lo.toQ : ℚ) : ℝ) < 0 := by exact_mod_cast hneg
    have hne : TI.lo.toQ ≠ 0 := ne_of_lt hneg
    have hMDl : (dPointMD TI.lo Plo).toQI.mem (matanD ((TI.lo.toQ : ℚ) : ℝ)) :=
      dPointMD_mem TI.lo Plo hm hVl
    have hMDh : (dPointMD TI.hi Phi).toQI.mem (matanD ((TI.hi.toQ : ℚ) : ℝ)) := by
      by_cases hh0 : TI.hi.toQ = 0
      · rw [toQI_dPointMD, if_pos hh0, hh0]
        simpa using lkB_matanD_zero_mem
      · rw [dPointMD_eq TI.hi Phi hh0]
        exact lkB_matanD_pt TI.hi.toQ Phi.toQI _ (lt_of_lt_of_le hm hord) hh0 hVh rfl
    exact lkB_matanD_transport _ _ t (by exact_mod_cast hm) h1 h2 _ _ hMDl hMDh

/-- Second channel over a slot: shipped `dB2` for `0 ≤ lo`, else the
`matanDD`-antitone endpoint hull. -/
theorem dSBr_mem (TI Plo Phi : QI) (hm : (-1 : ℚ) < TI.lo.toQ)
    (hord : TI.lo.toQ ≤ TI.hi.toQ)
    (hVl : Plo.toQI.mem (matan ((TI.lo.toQ : ℚ) : ℝ)))
    (hVh : Phi.toQI.mem (matan ((TI.hi.toQ : ℚ) : ℝ))) :
    ∀ t : ℝ, ((TI.lo.toQ : ℚ) : ℝ) ≤ t → t ≤ ((TI.hi.toQ : ℚ) : ℝ) →
      (dSBr TI Plo Phi).toQI.mem (matanDD t) := by
  intro t h1 h2
  by_cases hp : (0 : ℚ) ≤ TI.lo.toQ
  · rw [toQI_dSBr, if_pos hp]
    have htl : (0 : ℝ) ≤ ((TI.lo.toQ : ℚ) : ℝ) := by exact_mod_cast hp
    have ht0 : (0 : ℝ) ≤ t := le_trans htl h1
    rw [QInterval.mem]
    push_cast
    constructor
    · rcases eq_or_lt_of_le ht0 with hz | hpos
      · rw [← hz, matanDD_zero]; norm_num
      · exact le_of_lt (lkB_matanDD_pos (by linarith))
    · rcases eq_or_lt_of_le ht0 with hz | hpos
      · rw [← hz, matanDD_zero]
      · simpa [matanDD_zero] using lkB_matanDD_le_zero_of_pos hpos
  · rw [toQI_dSBr, if_neg hp]
    have hneg : TI.lo.toQ < 0 := lt_of_not_ge hp
    have hDl : (dPointDD TI.lo Plo).toQI.mem (matanDD ((TI.lo.toQ : ℚ) : ℝ)) :=
      dPointDD_mem TI.lo Plo hm hVl
    have hDh : (dPointDD TI.hi Phi).toQI.mem (matanDD ((TI.hi.toQ : ℚ) : ℝ)) := by
      by_cases hh0 : TI.hi.toQ = 0
      · rw [toQI_dPointDD, if_pos hh0, hh0]
        simp only [Rat.cast_zero, matanDD_zero, QInterval.const, QInterval.lo,
          QInterval.hi, QInterval.mem]
        constructor <;> norm_num
      · rw [dPointDD_eq TI.hi Phi hh0]
        exact lkBDDpt_mem Phi.toQI TI.hi.toQ hh0 hVh
    exact lkB_matanDD_slot TI.toQI hm hord _ _ hDl hDh t h1 h2

/-! ## §7 `C²` of `matan` on `(-1, ∞)` -/

/-- `matanDD` is continuous at every `t ≠ 0` in the domain (closed form). -/
theorem continuousAt_matanDD_of_ne {t : ℝ} (ht1 : -1 < t) (ht0 : t ≠ 0) :
    ContinuousAt matanDD t := by
  have h1t : (1 : ℝ) + t ≠ 0 := by intro hc; linarith
  have hmat : ContinuousAt matan t := (matan_hasDerivAt ht1).continuousAt
  have hnum : ContinuousAt (fun y : ℝ => 1 / (1 + y) - matan y) t := by
    have h1 : ContinuousAt (fun y : ℝ => (1 + y)⁻¹) t :=
      (by fun_prop : ContinuousAt (fun y : ℝ => 1 + y) t).inv₀ (by simpa using h1t)
    have h2 : ContinuousAt (fun y : ℝ => 1 / (1 + y)) t := by simpa [one_div] using h1
    exact h2.sub hmat
  have hA : ContinuousAt (fun y : ℝ => -((3 : ℝ) / (4 * y ^ 2))) t := by
    have h2 : ContinuousAt (fun y : ℝ => 4 * (y ^ 2)) t := by fun_prop
    have hne : 4 * t ^ 2 ≠ 0 := by
      have hsq : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      positivity
    have h3 : ContinuousAt (fun y : ℝ => (4 * (y ^ 2))⁻¹) t := h2.inv₀ hne
    have h4 : ContinuousAt (fun y : ℝ => -((3 : ℝ) / (4 * y ^ 2))) t := by
      have he : (fun y : ℝ => -((3 : ℝ) / (4 * y ^ 2)))
          = fun y : ℝ => -((3 : ℝ) * (4 * (y ^ 2))⁻¹) := by
        funext y; rw [mul_inv]; ring
      rw [he]
      exact (continuousAt_const.mul h3).neg
    exact h4
  have hC : ContinuousAt (fun y : ℝ => (2 * y * (1 + y) ^ 2)⁻¹) t := by
    have h2 : ContinuousAt (fun y : ℝ => 2 * y * (1 + y) ^ 2) t := by fun_prop
    have hne : 2 * t * (1 + t) ^ 2 ≠ 0 := by
      have hsq : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 h1t
      have : 2 * t ≠ 0 := by
        intro hc
        exact ht0 (by linarith [hc])
      positivity
    exact h2.inv₀ hne
  have hcont : ContinuousAt (fun y : ℝ => -((3 : ℝ) / (4 * y ^ 2))
      * (1 / (1 + y) - matan y) - (2 * y * (1 + y) ^ 2)⁻¹) t :=
    (hA.mul hnum).sub hC
  refine ContinuousAt.congr hcont ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using ht0)] with y hy
  rw [matanDD_of_ne hy]
  simp only [one_div]

/-- `matanDD` is continuous on the whole domain `(-1, ∞)`. -/
theorem continuousOn_matanDD : ContinuousOn matanDD (Set.Ioi (-1)) := by
  intro t ht
  by_cases h0 : t = 0
  · subst h0
    exact lkB_matanDD_continuousAt_zero.continuousWithinAt
  · exact (continuousAt_matanDD_of_ne ht h0).continuousWithinAt

/-- `matanD` is `C¹` on `(-1, ∞)`. -/
theorem contDiffOn_matanD_gt : ContDiffOn ℝ 1 matanD (Set.Ioi (-1)) := by
  have hderiv : ContDiffOn ℝ 0 (deriv matanD) (Set.Ioi (-1)) := by
    rw [contDiffOn_zero]
    exact continuousOn_matanDD.congr (fun t ht => (matanD_hasDerivAt ht).deriv)
  rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨?_, by norm_num, hderiv⟩
  intro t ht
  exact (matanD_hasDerivAt ht).differentiableAt.differentiableWithinAt

/-- **`matan` is `C²` on `(-1, ∞)`** (only `C¹` was landed). -/
theorem contDiffOn_matan_gt2 : ContDiffOn ℝ 2 matan (Set.Ioi (-1)) := by
  have hderiv : ContDiffOn ℝ 1 (deriv matan) (Set.Ioi (-1)) :=
    contDiffOn_matanD_gt.congr (fun t ht => (matan_hasDerivAt ht).deriv)
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨?_, by norm_num, hderiv⟩
  intro t ht
  exact (matan_hasDerivAt ht).differentiableAt.differentiableWithinAt

theorem contDiffAt_matan_gt2 {t : ℝ} (ht : -1 < t) : ContDiffAt ℝ 2 matan t :=
  (contDiffOn_matan_gt2 t (Set.mem_Ioi.mpr ht)).contDiffAt (isOpen_Ioi.mem_nhds ht)

/-- `deriv (deriv matan) t = matanDD t` on the whole domain. -/
theorem deriv_deriv_matan_eq {t : ℝ} (ht : -1 < t) : deriv (deriv matan) t = matanDD t := by
  have he : deriv matan =ᶠ[𝓝 t] matanD := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact (matan_hasDerivAt hy).deriv
  rw [he.deriv_eq]
  exact (matanD_hasDerivAt ht).deriv

/-! ## §8 The general-domain unary box -/

/-- **Unary C² certificate for `matan` on any slot inside `(-1, ∞)`** — the
general-domain replacement for the positive-only `matanUnaryBox`. -/
noncomputable def matanUnaryBoxG (I V F S : QInterval) (hlo : (-1 : ℚ) < I.lo)
    (hV : ∀ t, I.mem t → V.mem (matan t))
    (hF : ∀ t, I.mem t → F.mem (matanD t))
    (hS : ∀ t, I.mem t → S.mem (matanDD t)) : UnaryBox matan I where
  firstFun := matanD
  secondFun := matanDD
  value := V
  first := F
  second := S
  smooth := by
    intro t ht
    have h1 : (-1 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
    exact contDiffAt_matan_gt2 (lt_of_lt_of_le h1 ht.1)
  first_eq := by
    intro t ht
    have h1 : (-1 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
    exact (matan_hasDerivAt (lt_of_lt_of_le h1 ht.1)).deriv
  second_eq := by
    intro t ht
    have h1 : (-1 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
    exact deriv_deriv_matan_eq (lt_of_lt_of_le h1 ht.1)
  value_mem := hV
  first_mem := hF
  second_mem := hS

/-! ## Axiom audit (standard three only) -/

#print axioms dNegP_mem
#print axioms dWp_mem
#print axioms dVPt_mem
#print axioms dValue_hull
#print axioms dPointMD_mem
#print axioms dPointDD_mem
#print axioms dFBr_mem
#print axioms dSBr_mem
#print axioms contDiffOn_matan_gt2
#print axioms matanUnaryBoxG

end Wt0Jet
end Kepler.Text.TaylorSecond
