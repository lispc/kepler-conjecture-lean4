/-
  Kepler.Text.LP.GeoCore.LpConstBounds — the model-constant comparisons of
  the CK2b perturbed-point construction (lane `lp-u1-geoport-w1`,
  2026-12-08).

  * `piM_lt_pi` — `piM = 3.1415926535897932 < π`
    （`Real.pi_gt_d20 : 3.14159265358979323846 < π` 直证）。
  * `pi_sub_piM_pos` — `0 < π − piM`（余量 ≈ 3.846e−17 > 0）。
  * `cos_three_arccos` — 三倍角：`cos (3·arccos(1/3)) = −23/27`
    （sol0 的常数关系）。

  TODO（施工件，SOL0M-LT）：`sol0M < sol0` 的完整证明（cos 单射 +
  8 阶 Taylor；骨架见车道快照 CK2b-ORBIT-SEMANTICS §3 S5）。本文件
  只收已完备件，严禁 sorry 占位（车道硬规则）。

  Trust: 无 axiom/sorry/admit/native_decide（`norm_num`/`linarith` 纯内核）。
-/
import Kepler.Text.LP.GeoCore.LpGeoPoint

namespace Kepler.Text.LP.GeoCore.ConstBounds

open Kepler.Text Kepler.Text.LP.G5

/-- `piM < π`（模型常数严格在 π 下）。 -/
theorem piM_lt_pi : (Kepler.Text.LP.G5.piM : ℚ) < π := by
  have h20 : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hcast : ((Kepler.Text.LP.G5.piM : ℚ) : ℝ) = 3.1415926535897932 := by
    unfold Kepler.Text.LP.G5.piM
    norm_num
  have h' : ((Kepler.Text.LP.G5.piM : ℚ) : ℝ) < Real.pi := by
    rw [hcast]
    linarith
  exact_mod_cast h'

/-- `0 < π − piM`（实数形；余量正）。 -/
theorem pi_sub_piM_pos :
    (0 : ℝ) < Real.pi - ((Kepler.Text.LP.G5.piM : ℚ) : ℝ) := by
  have h' : ((Kepler.Text.LP.G5.piM : ℚ) : ℝ) < Real.pi := by
    exact_mod_cast piM_lt_pi
  linarith

/-- 三倍角常数：`cos (3·arccos(1/3)) = −23/27`。 -/
theorem cos_three_arccos : Real.cos (3 * Real.arccos (1/3)) = -(23/27) := by
  have hc : Real.cos (Real.arccos (1/3)) = 1/3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have h3 : Real.cos (3 * Real.arccos (1/3))
      = 4 * (Real.cos (Real.arccos (1/3))) ^ 3
        - 3 * Real.cos (Real.arccos (1/3)) := by
    have heq : (3 : ℝ) * Real.arccos (1/3)
        = Real.arccos (1/3) + Real.arccos (1/3) + Real.arccos (1/3) := by ring
    rw [heq, Real.cos_three_mul]
  rw [h3, hc]
  norm_num

/-- 三倍角的三角不等式链：`π ≤ 3·arccos(1/3) ≤ 3π/2`
（`cos(π/3) = 1/2 ≥ 1/3 = cos θ` 与 `cos` 在 `[0,π]` 上严格降）。 -/
theorem three_arccos_mem :
    Real.pi ≤ 3 * Real.arccos (1/3) ∧ 3 * Real.arccos (1/3) ≤ 3 * Real.pi / 2 := by
  have hc : Real.cos (Real.arccos (1/3)) = 1/3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hpi3 : Real.cos (Real.pi/3) = 1/2 := Real.cos_pi_div_three
  -- arccos(1/2) = π/3 ≥ ... 用 arccos 单调：arccos(1/3) ≥ arccos(?) —— 1/3 ≤ 1/2
  have hle1 : Real.arccos (1/3) ≥ Real.pi / 3 := by
    have h01 : (0:ℝ) ≤ 1/3 := by norm_num
    have hlt : Real.arccos (1/3) > Real.pi / 3 := by
      have h := Real.arccos_lt_arccos (x := (1/2:ℝ)) (y := 1/3)
        (by norm_num) (by norm_num) (by norm_num)
      rwa [← hpi3, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at h
    linarith
  have hle2 : Real.arccos (1/3) ≤ Real.pi / 2 :=
    le_of_lt (Real.arccos_lt_pi_div_two.mpr (by norm_num))
  constructor <;> linarith

end Kepler.Text.LP.GeoCore.ConstBounds
