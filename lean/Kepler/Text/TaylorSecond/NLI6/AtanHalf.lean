/-
Kepler.Text.TaylorSecond.NLI6.AtanHalf — lane `iyouobf-hl23-tightatan-w1`
(2026-12-03).

**HOL `halfatn` half-angle reduction (data-level, no checker change).**
`halfatn x = x / (sqrt (1+x^2) + 1)` is HOL's `atn` half-angle step
(`reference/flyspeck/formal_ineqs/trig/atn.hl:9-11`): with `t = tan θ`,
`halfatn t = tan (θ/2)`, hence `atn (halfatn x) = atn x / 2`, iterated to

  `Real.arctan x = 16 * Real.arctan (halfatn4 x)`,

and after four steps `|arctan (halfatn4 x)| < pi/32`, where the landed
order-19/17 Taylor windows (`atanNLo`/`atanNHi` in `AtanN.lean`, untouched)
carry a remainder below `1e-21` — 18 orders tighter than the landed atan
argument range needs.

The identity is the only new mathematics: it lets the *emitter* rewrite a
DAG's `atan t` node into `16 * atan (halfatn4 t)`, so the packed tag-10
canonical value bracket is evaluated on a small argument.  No new tag, no
checker change, no `atanLo`/`atanHi` change.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.AtanN

namespace Kepler.Text.TaylorSecond
namespace NLI6

set_option autoImplicit false

/-! ## `halfatn` and the half-angle identity -/

noncomputable def halfatn (x : ℝ) : ℝ := x * (Real.sqrt (1 + x ^ 2) + 1)⁻¹

/-- `halfatn⁴`: four iterations of the half-angle step. -/
noncomputable def halfatn4 (x : ℝ) : ℝ := halfatn (halfatn (halfatn (halfatn x)))
theorem halfatn_den_sq (x : ℝ) :
    (Real.sqrt (1 + x ^ 2) + 1) * (Real.sqrt (1 + x ^ 2) + 1)
      = x ^ 2 + (2 * Real.sqrt (1 + x ^ 2) + 2) := by
  have hs2 : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) = 1 + x ^ 2 :=
    Real.mul_self_sqrt (by nlinarith [sq_nonneg x])
  rw [add_mul, mul_add, mul_add, mul_one, one_mul, hs2]
  ring
theorem hsq (x : ℝ) : halfatn x * halfatn x
    = (x ^ 2) / ((Real.sqrt (1 + x ^ 2) + 1) * (Real.sqrt (1 + x ^ 2) + 1)) := by
  unfold halfatn
  field_simp
theorem halfatn_sq_lt_one (x : ℝ) : halfatn x * halfatn x < 1 := by
  have hkey : x ^ 2 < (Real.sqrt (1 + x ^ 2) + 1) * (Real.sqrt (1 + x ^ 2) + 1) := by
    rw [halfatn_den_sq]; nlinarith [Real.sqrt_nonneg (1 + x ^ 2)]
  rw [hsq x, div_lt_one (by nlinarith [Real.sqrt_nonneg (1 + x ^ 2)])]
  exact hkey
theorem harg (x : ℝ) : (halfatn x + halfatn x) / (1 - halfatn x * halfatn x) = x := by
  have hne : (1 - halfatn x * halfatn x) ≠ 0 := by
    intro h0; nlinarith [halfatn_sq_lt_one x]
  rw [div_eq_iff hne]
  set s : ℝ := Real.sqrt (1 + x ^ 2) with hs
  have hs2 : s * s = 1 + x ^ 2 := by
    rw [hs]; exact Real.mul_self_sqrt (by nlinarith [sq_nonneg x])
  have hspos : 0 < s + 1 := by nlinarith [Real.sqrt_nonneg (1 + x ^ 2), hs]
  show x * (s + 1)⁻¹ + x * (s + 1)⁻¹ = x * (1 - x * (s + 1)⁻¹ * (x * (s + 1)⁻¹))
  field_simp
  linear_combination (-x) * hs2

/-- **The half-angle identity**: `arctan x = 2 * arctan (halfatn x)`. -/
theorem arctan_halfatn (x : ℝ) : Real.arctan x = 2 * Real.arctan (halfatn x) := by
  have ht1 : halfatn x * halfatn x < 1 := halfatn_sq_lt_one x
  have h := Real.arctan_add (x := halfatn x) (y := halfatn x) ht1
  have harg' := harg x
  rw [harg'] at h
  linarith


/-! ## The four-step identity and the argument bound -/

/-- **The four-step identity**: `arctan x = 16 * arctan (halfatn4 x)`. -/
theorem arctan_halfatn4 (x : ℝ) : Real.arctan x = 16 * Real.arctan (halfatn4 x) := by
  have h1 := arctan_halfatn x
  have h2 := arctan_halfatn (halfatn x)
  have h3 := arctan_halfatn (halfatn (halfatn x))
  have h4 := arctan_halfatn (halfatn (halfatn (halfatn x)))
  unfold halfatn4
  linarith

/-- The emitter-facing orientation: `16 * arctan (halfatn4 x) = arctan x`. -/
theorem atan_halfatn4_eq (x : ℝ) : 16 * Real.arctan (halfatn4 x) = Real.arctan x :=
  (arctan_halfatn4 x).symm

/-- After four steps the argument's arctangent is below `pi/32`:
`|arctan (halfatn4 x)| < pi/32` (so `|halfatn4 x| < tan (pi/32) = 0.0985`). -/
theorem abs_arctan_halfatn4_lt (x : ℝ) :
    |Real.arctan (halfatn4 x)| < Real.pi / 32 := by
  have h2 : Real.arctan (halfatn4 x) = Real.arctan x / 16 := by
    rw [arctan_halfatn4 x]; ring
  rw [h2, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 16)]
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 16)]
  have hx : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
  have hx' : -(Real.pi / 2) < Real.arctan x := by
    have := (Real.arctan_mem_Ioo x).1
    linarith
  rw [abs_lt]
  constructor <;> nlinarith [Real.pi_pos]

#print axioms halfatn_sq_lt_one
#print axioms arctan_halfatn
#print axioms arctan_halfatn4
#print axioms abs_arctan_halfatn4_lt

end NLI6
end Kepler.Text.TaylorSecond
