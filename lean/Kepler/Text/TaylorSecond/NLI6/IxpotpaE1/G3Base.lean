/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Base — lane `ixpotpa-e1-close-w1` (2026-12-08).

Exact 6D→3D additive reduction of `gamma23Full8X` for `bank_IXPOTPA` (E1 route):
* `g3Fun m y1 a b`: 1-`sqrt` 6-`atan` smooth 3D function (zero `ite`, zero `abs`);
* `gamma23Full8X_eq_split`: verbatim decomposition into two 3D terms + `0.008 * dihXf`;
* `g3Fun_symm`: exact `a ↔ b` symmetry;
* `gamma3_sub_dih_eq_g3Fun`: exact equality between `gamma3X m 0 0 0 (y1²) (a²) (b²) - 0.008 * dihXf ...`
  and `g3Fun m y1 a b` on the positive-triangle / positive-`D` domain;
* `g3_domain_pos`: the slab `[2.4635, 2.6508] × [2, 2.46352]²` with `etaY² ≤ 1.34²` satisfies
  all positivity hypotheses;
* `dihY_ge_of_not_b234`: decoupled lower bound `0.008 * dihY ≥ 1554 / 100000` from
  `¬b2 ∧ ¬b3 ∧ ¬b4` + `0 < ups1 * ups2`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.IneqClosureDefs
import Kepler.Text.TaylorSecond.NLI6.IxpotpaEtaMono
import Kepler.Text.TaylorSecond.NLI6.AtanN
import Kepler.Text.TaylorCert.JetTrace

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace IxpotpaE1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ toQ_le)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. The 1-`sqrt` 6-`atan` 3D function `g3Fun` -/

/-- The Möbius-shifted smooth 3D summand of `gamma23Full8X`:
`G_m(y1, a, b) = gamma3X m 0 0 0 (y1²) (a²) (b²) - 0.008 * dihXf (y1²) (a²) 2 2 2 (b²)`.
Applying `arctan t = π/4 + arctan ((t - 1) / (t + 1))` to `dx, dy, dz, alx` keeps every
`arctan` argument inside `[-0.33, +0.64]`, eliminating all `±1` boundary crossings. -/
noncomputable def g3Fun (m y1 a b : ℝ) : ℝ :=
  let x := y1 * y1
  let y := a * a
  let z := b * b
  let ups := 2 * (x * y + x * z + y * z) - (x * x + y * y + z * z)
  let s := Real.sqrt (2 * ups - x * y * z)
  let yzx := y + z - x
  let zxy := z + x - y
  let xyz := x + y - z
  let dx' := Real.arctan ((2 * s - y1 * yzx) * (2 * s + y1 * yzx)⁻¹)
  let dy' := Real.arctan ((2 * s - a * zxy) * (2 * s + a * zxy)⁻¹)
  let dz' := Real.arctan ((2 * s - b * xyz) * (2 * s + b * xyz)⁻¹)
  let numAlx := y * z - 4 * yzx
  let s8s := Real.sqrt 8 * s
  let alx' := Real.arctan ((numAlx - s8s) * (numAlx + s8s)⁻¹)
  let invS8s := (Real.sqrt 8)⁻¹ * s⁻¹
  let aly := Real.arctan ((x * z - 4 * zxy) * invS8s)
  let alz := Real.arctan ((x * y - 4 * xyz) * invS8s)
  let vol := (1 / 12 : ℝ) * s
  let shiftC := -(mm1 / 2) - Real.pi / 500
  let solPart := shiftC - (2 * mm1 / Real.pi) * (2 * (dx' + dy' + dz') + (alx' + aly + alz))
  let lfa := (63 / 13 : ℝ) - (25 / 13 : ℝ) * a
  let lfb := (63 / 13 : ℝ) - (25 / 13 : ℝ) * b
  let lf1 := (63 / 13 : ℝ) - (25 / 13 : ℝ) * y1
  let lfAll := m * (lf1 * dx') + (lfa * dy' + lfb * dz')
  let lfSum := m * lf1 + (lfa + lfb)
  let lfPart := (8 * mm2 / Real.pi) * lfAll + (2 * mm2) * lfSum
  vol + solPart + lfPart - (1 / 125 : ℝ) * dx'

/-- Exact `a ↔ b` symmetry of `g3Fun`. -/
theorem g3Fun_symm (m y1 a b : ℝ) : g3Fun m y1 a b = g3Fun m y1 b a := by
  unfold g3Fun
  dsimp only
  have h1 : 2 * (y1 * y1 * (a * a) + y1 * y1 * (b * b) + a * a * (b * b)) -
      (y1 * y1 * (y1 * y1) + a * a * (a * a) + b * b * (b * b)) =
      2 * (y1 * y1 * (b * b) + y1 * y1 * (a * a) + b * b * (a * a)) -
      (y1 * y1 * (y1 * y1) + b * b * (b * b) + a * a * (a * a)) := by ring
  have h2 : y1 * y1 * (a * a) * (b * b) = y1 * y1 * (b * b) * (a * a) := by ring
  have h3 : a * a + b * b - y1 * y1 = b * b + a * a - y1 * y1 := by ring
  have h4 : b * b + y1 * y1 - a * a = y1 * y1 + b * b - a * a := by ring
  have h5 : y1 * y1 + a * a - b * b = a * a + y1 * y1 - b * b := by ring
  have h6 : a * a * (b * b) = b * b * (a * a) := by ring
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- Möbius `π/4` shift for `arctan`: for `p > 0` and `q > 0`,
`arctan (p * q⁻¹) = π/4 + arctan ((p - q) * (p + q)⁻¹)`. -/
theorem arctan_mobius_shift {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.arctan (p * q⁻¹) = Real.pi / 4 + Real.arctan ((p - q) * (p + q)⁻¹) := by
  set u := (p - q) * (p + q)⁻¹
  have hpq : 0 < p + q := by linarith
  have hu_lt : u < 1 := by
    show (p - q) * (p + q)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one hpq]; linarith
  have hu_gt : -1 < u := by
    show -1 < (p - q) * (p + q)⁻¹
    rw [← div_eq_mul_inv, lt_div_iff₀ hpq]; linarith
  have ha_lt : Real.arctan u < Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono hu_lt
  have ha_gt : -(Real.pi / 4) < Real.arctan u := by
    rw [← Real.arctan_one, ← Real.arctan_neg]; exact Real.arctan_strictMono hu_gt
  have hθ_lo : -(Real.pi / 2) < Real.pi / 4 + Real.arctan u := by linarith [Real.pi_pos]
  have hθ_hi : Real.pi / 4 + Real.arctan u < Real.pi / 2 := by linarith
  have hcos2 : Real.cos (Real.arctan u) ≠ 0 := ne_of_gt (Real.cos_arctan_pos u)
  have hsin2 : Real.sin (Real.arctan u) = u * Real.cos (Real.arctan u) := by
    have ht := Real.tan_arctan u; rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos2] at ht; exact ht
  have htan : Real.tan (Real.pi / 4 + Real.arctan u) = p * q⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.sin_pi_div_four,
      Real.cos_pi_div_four, hsin2]
    have hs2 : Real.sqrt 2 / 2 ≠ 0 := by positivity
    have h1mu : 1 - u ≠ 0 := by linarith
    have hcancel : (Real.sqrt 2 / 2 * Real.cos (Real.arctan u) +
        Real.sqrt 2 / 2 * (u * Real.cos (Real.arctan u))) /
        (Real.sqrt 2 / 2 * Real.cos (Real.arctan u) -
        Real.sqrt 2 / 2 * (u * Real.cos (Real.arctan u))) = (1 + u) / (1 - u) := by
      field_simp [hs2, hcos2, h1mu]
    rw [hcancel]
    show (1 + (p - q) * (p + q)⁻¹) / (1 - (p - q) * (p + q)⁻¹) = p * q⁻¹
    field_simp [ne_of_gt hpq, ne_of_gt hq]; ring
  rw [← htan, Real.arctan_tan hθ_lo hθ_hi]

/-! ## 2. Local right-half-plane `atn2` reduction -/

/-- Right-half-plane reduction: for `A > 0`, `atn2 A B = Real.arctan (B / A)`. -/
theorem atn2_eq_arctan {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  split_ifs with hb hb2 hb3
  · rfl
  · have hBA : 0 < B / A := div_pos hb2 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_pos hBA]; ring
  · have hBA : B / A < 0 := div_neg_of_neg_of_pos hb3 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_neg hBA]; ring
  · have hB : B = 0 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb3)
    have hle : A ≤ |B| := le_of_not_gt hb
    rw [hB, abs_zero] at hle
    linarith

/-! ## 3. Exact 6D→3D additive decomposition of `gamma23Full8X` -/

private theorem dihXf_mk135_eq (x1 x3 x5 : ℝ) :
    dihXf x1 2 x3 2 x5 2 = dihXf x1 x3 2 2 2 x5 := by
  unfold dihXf
  have hd : deltaX x1 2 x3 2 x5 2 = deltaX x1 x3 2 2 2 x5 := by unfold deltaX; ring
  have hd4 : deltaX4 x1 2 x3 2 x5 2 = deltaX4 x1 x3 2 2 2 x5 := by unfold deltaX4; ring
  rw [hd, hd4]

/-- Exact 6D→3D additive split of `gamma23Full8X` (pure `rfl` + 2 `ring`s). -/
theorem gamma23Full8X_eq_split (m x1 x2 x3 x4 x5 x6 : ℝ) :
    gamma23Full8X m x1 x2 x3 x4 x5 x6 =
      (gamma3X m 0 0 0 x1 x2 x6 - 0.008 * dihXf x1 x2 2 2 2 x6) +
      (gamma3X m 0 0 0 x1 x3 x5 - 0.008 * dihXf x1 x3 2 2 2 x5) +
      0.008 * dihXf x1 x2 x3 x4 x5 x6 := by
  change gamma3X m 0 0 0 x1 x2 x6 + gamma3X m 0 0 0 x1 x3 x5 +
      (dihXf x1 x2 x3 x4 x5 x6 - (dihXf x1 x2 2 2 2 x6 + dihXf x1 2 x3 2 x5 2)) * 0.008 = _
  rw [dihXf_mk135_eq]
  ring

/-! ## 4. Exact 1-`sqrt` 6-`atan` simplification of `gamma3X - 0.008 * dihXf` -/

/-- Base-edge dihedral simplification: for `u > 0`, `v + w - u² > 0`, `D > 0`,
`dihXf (u²) 2 w 2 v 2 = Real.arctan (2 * √D * (u * (v + w - u²))⁻¹)`. -/
private theorem dihXf_base_eq (u v w : ℝ) (hu : 0 < u)
    (hvw : 0 < v + w - u * u)
    (hD : 0 < 2 * upsX (u * u) v w - u * u * v * w) :
    dihXf (u * u) 2 w 2 v 2 =
      Real.arctan (2 * Real.sqrt (2 * upsX (u * u) v w - u * u * v * w) *
        (u * (v + w - u * u))⁻¹) := by
  unfold dihXf
  have hd : deltaX (u * u) 2 w 2 v 2 = 2 * upsX (u * u) v w - u * u * v * w := by
    unfold deltaX upsX; ring
  have hd4 : deltaX4 (u * u) 2 w 2 v 2 = u * u * (v + w - u * u) := by
    unfold deltaX4; ring
  rw [hd, hd4]
  set D := 2 * upsX (u * u) v w - u * u * v * w
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsq : Real.sqrt (4 * (u * u) * D) = 2 * u * Real.sqrt D := by
    rw [show 4 * (u * u) * D = (2 * u) ^ 2 * D by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hA : 0 < 2 * u * Real.sqrt D := mul_pos (by linarith) hs
  rw [hsq, atn2_eq_arctan hA]
  have hneg : -(u * u * (v + w - u * u)) / (2 * u * Real.sqrt D) =
      -((u * (v + w - u * u)) / (2 * Real.sqrt D)) := by
    field_simp [ne_of_gt hu, ne_of_gt hs]
  rw [hneg, Real.arctan_neg]
  have ht : 0 < u * (v + w - u * u) / (2 * Real.sqrt D) :=
    div_pos (mul_pos hu hvw) (by linarith)
  have hinv := Real.arctan_inv_of_pos ht
  have hrec : (u * (v + w - u * u) / (2 * Real.sqrt D))⁻¹ =
      2 * Real.sqrt D * (u * (v + w - u * u))⁻¹ := by
    field_simp [ne_of_gt hu, ne_of_gt hs, ne_of_gt hvw]
  rw [hrec] at hinv
  linarith

/-- Symmetric base-edge form: `dihXf (u²) v 2 2 2 w = dihXf (u²) 2 w 2 v 2`. -/
private theorem dihXf_base_sym (u v w : ℝ) :
    dihXf (u * u) v 2 2 2 w = dihXf (u * u) 2 w 2 v 2 := by
  unfold dihXf
  have hd : deltaX (u * u) v 2 2 2 w = deltaX (u * u) 2 w 2 v 2 := by unfold deltaX; ring
  have hd4 : deltaX4 (u * u) v 2 2 2 w = deltaX4 (u * u) 2 w 2 v 2 := by unfold deltaX4; ring
  rw [hd, hd4]

/-- Lateral-edge dihedral simplification: for `D > 0`,
`dihXf 2 y z x 2 2 = π/2 + arctan((y*z - 4*(y+z-x)) * ((√8)⁻¹ * (√D)⁻¹))`. -/
private theorem dihXf_lat_eq (x y z : ℝ)
    (hD : 0 < 2 * upsX x y z - x * y * z) :
    dihXf 2 y z x 2 2 =
      Real.pi / 2 + Real.arctan ((y * z - 4 * (y + z - x)) *
        ((Real.sqrt 8)⁻¹ * (Real.sqrt (2 * upsX x y z - x * y * z))⁻¹)) := by
  unfold dihXf
  have hd : deltaX 2 y z x 2 2 = 2 * upsX x y z - x * y * z := by
    unfold deltaX upsX; ring
  have hd4 : deltaX4 2 y z x 2 2 = 4 * (y + z - x) - y * z := by
    unfold deltaX4; ring
  rw [hd, hd4]
  set D := 2 * upsX x y z - x * y * z
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (4 * 2 * D) = Real.sqrt 8 * Real.sqrt D := by
    rw [show (4 : ℝ) * 2 * D = 8 * D by ring, Real.sqrt_mul (by norm_num)]
  rw [hsq, atn2_eq_arctan (mul_pos hs8 hs)]
  congr 2
  field_simp [ne_of_gt hs8, ne_of_gt hs]
  ring

/-- `lfun (√(u²) * 0.5) = 63/13 - (25/13) * u` for `0 ≤ u`. -/
private theorem lfun_half_sqrt_sq (u : ℝ) (hu : 0 ≤ u) :
    lfun (Real.sqrt (u * u) * 0.5) = (63 / 13 : ℝ) - (25 / 13 : ℝ) * u := by
  rw [Real.sqrt_mul_self hu]
  unfold lfun h0
  ring

/-- **Core 3D identity**: `gamma3X m 0 0 0 (y1²) (a²) (b²) - 0.008 * dihXf (y1²) (a²) 2 2 2 (b²) = g3Fun m y1 a b`. -/
theorem gamma3_sub_dih_eq_g3Fun (m y1 a b : ℝ)
    (hy1 : 0 < y1) (ha : 0 < a) (hb : 0 < b)
    (hyzx : 0 < a * a + b * b - y1 * y1)
    (hzxy : 0 < b * b + y1 * y1 - a * a)
    (hxyz : 0 < y1 * y1 + a * a - b * b)
    (hD : 0 < 2 * upsX (y1 * y1) (a * a) (b * b) - y1 * y1 * (a * a) * (b * b))
    (halx_pos : 0 < a * a * (b * b) - 4 * (a * a + b * b - y1 * y1)) :
    gamma3X m 0 0 0 (y1 * y1) (a * a) (b * b) -
      0.008 * dihXf (y1 * y1) (a * a) 2 2 2 (b * b) = g3Fun m y1 a b := by
  set x := y1 * y1
  set y := a * a
  set z := b * b
  set D := 2 * upsX x y z - x * y * z
  set s := Real.sqrt D
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD
  have hs8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hups_eq : upsX x y z = 2 * (x * y + x * z + y * z) - (x * x + y * y + z * z) := by
    unfold upsX; ring
  have hD_vol : deltaX 2 2 2 x y z = D := by dsimp only [D]; unfold deltaX upsX; ring
  have hD_yxz : 2 * upsX y z x - y * z * x = D := by dsimp only [D]; unfold upsX; ring
  have hD_zxy : 2 * upsX z x y - z * x * y = D := by dsimp only [D]; unfold upsX; ring
  -- Base dihedral angles with Möbius shift
  have hdx1 : dihXf x 2 z 2 y 2 =
      Real.pi / 4 + Real.arctan ((2 * s - y1 * (y + z - x)) * (2 * s + y1 * (y + z - x))⁻¹) := by
    rw [dihXf_base_eq y1 y z hy1 hyzx hD]
    exact arctan_mobius_shift (by linarith) (mul_pos hy1 hyzx)
  have hdx2 : dihXf x y 2 2 2 z = dihXf x 2 z 2 y 2 := dihXf_base_sym y1 y z
  have hdy1 : dihXf y 2 x 2 z 2 =
      Real.pi / 4 + Real.arctan ((2 * s - a * (z + x - y)) * (2 * s + a * (z + x - y))⁻¹) := by
    have h := dihXf_base_eq a z x ha hzxy (by rw [hD_yxz]; exact hD)
    rw [hD_yxz] at h
    rw [h]
    exact arctan_mobius_shift (by linarith) (mul_pos ha hzxy)
  have hdy2 : dihXf y z 2 2 2 x = dihXf y 2 x 2 z 2 := dihXf_base_sym a z x
  have hdz1 : dihXf z 2 y 2 x 2 =
      Real.pi / 4 + Real.arctan ((2 * s - b * (x + y - z)) * (2 * s + b * (x + y - z))⁻¹) := by
    have h := dihXf_base_eq b x y hb hxyz (by rw [hD_zxy]; exact hD)
    rw [hD_zxy] at h
    rw [h]
    exact arctan_mobius_shift (by linarith) (mul_pos hb hxyz)
  have hdz2 : dihXf z x 2 2 2 y = dihXf z 2 y 2 x 2 := dihXf_base_sym b x y
  -- Lateral dihedral angles (`alx` Möbius-shifted, `aly`/`alz` direct)
  have halx : dihXf 2 y z x 2 2 = Real.pi / 2 + (Real.pi / 4 +
      Real.arctan ((y * z - 4 * (y + z - x) - Real.sqrt 8 * s) *
        (y * z - 4 * (y + z - x) + Real.sqrt 8 * s)⁻¹)) := by
    rw [dihXf_lat_eq x y z hD]
    congr 1
    rw [show (y * z - 4 * (y + z - x)) * ((Real.sqrt 8)⁻¹ * s⁻¹) =
        (y * z - 4 * (y + z - x)) * (Real.sqrt 8 * s)⁻¹ by rw [mul_inv]]
    exact arctan_mobius_shift halx_pos (mul_pos hs8_pos hs_pos)
  have haly : dihXf 2 z x y 2 2 = Real.pi / 2 +
      Real.arctan ((x * z - 4 * (z + x - y)) * ((Real.sqrt 8)⁻¹ * s⁻¹)) := by
    have h := dihXf_lat_eq y z x (by rw [hD_yxz]; exact hD)
    rw [hD_yxz] at h; rw [mul_comm z x] at h; exact h
  have halz : dihXf 2 x y z 2 2 = Real.pi / 2 +
      Real.arctan ((x * y - 4 * (x + y - z)) * ((Real.sqrt 8)⁻¹ * s⁻¹)) := by
    have h := dihXf_lat_eq z x y (by rw [hD_zxy]; exact hD)
    rw [hD_zxy] at h; exact h
  have hrhs : g3Fun m y1 a b =
      (1 / 12 : ℝ) * s +
      ((-(mm1 / 2) - Real.pi / 500) - (2 * mm1 / Real.pi) *
        (2 * (Real.arctan ((2 * s - y1 * (y + z - x)) * (2 * s + y1 * (y + z - x))⁻¹) +
              Real.arctan ((2 * s - a * (z + x - y)) * (2 * s + a * (z + x - y))⁻¹) +
              Real.arctan ((2 * s - b * (x + y - z)) * (2 * s + b * (x + y - z))⁻¹)) +
         (Real.arctan ((y * z - 4 * (y + z - x) - Real.sqrt 8 * s) *
            (y * z - 4 * (y + z - x) + Real.sqrt 8 * s)⁻¹) +
          Real.arctan ((x * z - 4 * (z + x - y)) * ((Real.sqrt 8)⁻¹ * s⁻¹)) +
          Real.arctan ((x * y - 4 * (x + y - z)) * ((Real.sqrt 8)⁻¹ * s⁻¹))))) +
      ((8 * mm2 / Real.pi) *
        (m * (((63 / 13 : ℝ) - (25 / 13 : ℝ) * y1) *
              Real.arctan ((2 * s - y1 * (y + z - x)) * (2 * s + y1 * (y + z - x))⁻¹)) +
         (((63 / 13 : ℝ) - (25 / 13 : ℝ) * a) *
              Real.arctan ((2 * s - a * (z + x - y)) * (2 * s + a * (z + x - y))⁻¹) +
          ((63 / 13 : ℝ) - (25 / 13 : ℝ) * b) *
              Real.arctan ((2 * s - b * (x + y - z)) * (2 * s + b * (x + y - z))⁻¹))) +
       (2 * mm2) * (m * ((63 / 13 : ℝ) - (25 / 13 : ℝ) * y1) +
         (((63 / 13 : ℝ) - (25 / 13 : ℝ) * a) + ((63 / 13 : ℝ) - (25 / 13 : ℝ) * b)))) -
      (1 / 125 : ℝ) * Real.arctan ((2 * s - y1 * (y + z - x)) * (2 * s + y1 * (y + z - x))⁻¹) := by
    unfold g3Fun; dsimp only; rw [← hups_eq]
  rw [hrhs]
  change volX 2 2 2 x y z -
      ((solX y 2 x 2 z 2 + solX z 2 y 2 x 2 + solX x 2 z 2 y 2) * (2 * mm1 / Real.pi) -
        ((lfun (Real.sqrt x * 0.5) * m) * dihXf x 2 z 2 y 2 +
          lfun (Real.sqrt y * 0.5) * dihXf y 2 x 2 z 2 +
          lfun (Real.sqrt z * 0.5) * dihXf z 2 y 2 x 2) * (8 * mm2 / Real.pi)) -
      0.008 * dihXf x y 2 2 2 z = _
  unfold volX solX
  rw [hD_vol, hdx2, hdy2, hdz2, hdx1, hdy1, hdz1, halx, haly, halz,
    lfun_half_sqrt_sq y1 (le_of_lt hy1),
    lfun_half_sqrt_sq a (le_of_lt ha),
    lfun_half_sqrt_sq b (le_of_lt hb)]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

/-! ## 5. Domain positivity on the IXPOTPA slab when `etaY² ≤ 1.34²` -/

theorem g3_domain_pos (y1 a b : ℝ)
    (hy1l : (2.4635 : ℝ) ≤ y1) (hy1h : y1 ≤ 2.6508)
    (hal : (2 : ℝ) ≤ a) (hah : a ≤ 2.46352)
    (hbl : (2 : ℝ) ≤ b) (hbh : b ≤ 2.46352)
    (heta : ¬ (etaY y1 a b ^ 2 > 1.34 ^ 2)) :
    0 < a * a + b * b - y1 * y1 ∧
    0 < b * b + y1 * y1 - a * a ∧
    0 < y1 * y1 + a * a - b * b ∧
    0 < 2 * upsX (y1 * y1) (a * a) (b * b) - y1 * y1 * (a * a) * (b * b) ∧
    0 < a * a * (b * b) - 4 * (a * a + b * b - y1 * y1) := by
  have hy1_sq_lo : (6.0688 : ℝ) ≤ y1 * y1 := by nlinarith
  have hy1_sq_hi : y1 * y1 ≤ (7.0268 : ℝ) := by nlinarith
  have ha_sq_lo : (4 : ℝ) ≤ a * a := by nlinarith
  have ha_sq_hi : a * a ≤ (6.069 : ℝ) := by nlinarith
  have hb_sq_lo : (4 : ℝ) ≤ b * b := by nlinarith
  have hb_sq_hi : b * b ≤ (6.069 : ℝ) := by nlinarith
  have hups : 0 < upsX (y1 * y1) (a * a) (b * b) :=
    upsX_pos_slab y1 a b hy1l hy1h hal hah hbl hbh
  have heta_le : etaY y1 a b ^ 2 ≤ (1.34 : ℝ) ^ 2 := le_of_not_gt heta
  rw [etaY_sq_eq_div y1 a b hups, div_le_iff₀ hups] at heta_le
  have halx : 0 < a * a * (b * b) - 4 * (a * a + b * b - y1 * y1) := by
    have hfac : a * a * (b * b) - 4 * (a * a + b * b - y1 * y1) =
        (a * a - 4) * (b * b - 4) + 4 * (y1 * y1 - 4) := by ring
    rw [hfac]
    nlinarith
  refine ⟨by linarith, by linarith, by linarith, by nlinarith, halx⟩

/-! ## 6. Decoupled `dihY` lower bound from `¬b2 ∧ ¬b3 ∧ ¬b4` -/

/-- Discriminant identity `4 * x1 * Δ + δ4² = ups(x1,x2,x6) * ups(x1,x3,x5)`. -/
theorem four_x1_delta_add_d4_sq (x1 x2 x3 x4 x5 x6 : ℝ) :
    4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 =
      upsX x1 x2 x6 * upsX x1 x3 x5 := by
  unfold deltaX deltaX4 upsX; ring

private def qDihArg : QR := ⟨39, 99⟩

private theorem dih_rat_bound :
    ((1554 : ℚ) / 100000 : ℚ) ≤
      (1 / 125 : ℚ) * (Kepler.Text.TaylorCert.JetTrace.jpiV.lo.toQ / 2 + (atanPtLoQR qDihArg).toQ) := by
  have hb : (⟨1554, 99999⟩ : QR).le
      (QR.mul ⟨1, 124⟩ (QR.add (QR.mul ⟨1, 1⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.lo) (atanPtLoQR qDihArg))) = true := by
    decide +kernel
  have hq := (toQ_le _ _).mp hb
  have h1 : (⟨1554, 99999⟩ : QR).toQ = (1554 : ℚ) / 100000 := by norm_num [QR.toQ]
  have h2 : (⟨1, 124⟩ : QR).toQ = (1 : ℚ) / 125 := by norm_num [QR.toQ]
  have h3 : (⟨1, 1⟩ : QR).toQ = (1 : ℚ) / 2 := by norm_num [QR.toQ]
  rw [Wt0Jet.toQ_mul, Wt0Jet.toQ_add, Wt0Jet.toQ_mul, h1, h2, h3] at hq
  linarith

/-- From `¬b2` (`δ4 ≤ 0`), `¬b3` (`4 x1 Δ ≥ 3.07 δ4²`), `¬b4` (`4 x1 Δ ≤ 6.45 δ4²`),
and `ups1 * ups2 > 0`, we get `0.008 * dihY ≥ 1554 / 100000`. -/
theorem dihY_ge_of_not_b234 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hups : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) * upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hnb2 : ¬ (delta4Y y1 y2 y3 y4 y5 y6 > 0))
    (hnb3 : ¬ (4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 <
      3.07 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))
    (hnb4 : ¬ (4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 >
      6.45 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6)) :
    (1554 / 100000 : ℝ) ≤ 0.008 * dihY y1 y2 y3 y4 y5 y6 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  set Δ := deltaX x1 x2 x3 x4 x5 x6
  set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  have hd4_le : d4 ≤ 0 := le_of_not_gt hnb2
  have hb3' : 3.07 * d4 ^ 2 ≤ 4 * x1 * Δ := by
    have h := le_of_not_gt hnb3
    simp only [yOfX, x1DeltaX, delta4SquaredX] at h
    linarith
  have hb4' : 4 * x1 * Δ ≤ 6.45 * d4 ^ 2 := by
    have h := le_of_not_gt hnb4
    simp only [yOfX, x1DeltaX, delta4SquaredX] at h
    linarith
  have hid : 4 * x1 * Δ + d4 ^ 2 = upsX x1 x2 x6 * upsX x1 x3 x5 :=
    four_x1_delta_add_d4_sq x1 x2 x3 x4 x5 x6
  have hd4_ne : d4 ≠ 0 := by
    intro h0; rw [h0] at hb4' hid; nlinarith
  have hY_pos : 0 < -d4 := by
    have : d4 < 0 := lt_of_le_of_ne hd4_le hd4_ne
    linarith
  have h4pos : 0 < 4 * x1 * Δ := by nlinarith [sq_pos_of_ne_zero hd4_ne]
  have hX_pos : 0 < Real.sqrt (4 * x1 * Δ) := Real.sqrt_pos.mpr h4pos
  have hdih : dihY y1 y2 y3 y4 y5 y6 =
      Real.pi / 2 + Real.arctan ((-d4) / Real.sqrt (4 * x1 * Δ)) := by
    unfold dihY dihXf
    rw [atn2_eq_arctan hX_pos]
  have hratio : ((qDihArg.toQ : ℚ) : ℝ) ≤ (-d4) / Real.sqrt (4 * x1 * Δ) := by
    rw [le_div_iff₀ hX_pos]
    have hq_val : ((qDihArg.toQ : ℚ) : ℝ) = 39 / 100 := by
      norm_num [qDihArg, QR.toQ]
    rw [hq_val]
    have hsq : (39 / 100 * Real.sqrt (4 * x1 * Δ)) ^ 2 ≤ (-d4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt h4pos)]
      nlinarith
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 39 / 100 by norm_num) (le_of_lt hX_pos)]
  have hatan_mono : Real.arctan ((qDihArg.toQ : ℚ) : ℝ) ≤
      Real.arctan ((-d4) / Real.sqrt (4 * x1 * Δ)) :=
    Real.arctan_strictMono.monotone hratio
  have hatan_lo : ((atanPtLoQR qDihArg).toQ : ℝ) ≤
      Real.arctan ((qDihArg.toQ : ℚ) : ℝ) :=
    atanPtLoQR_le_arctan qDihArg
  have hpi_lo : ((Kepler.Text.TaylorCert.JetTrace.jpiV.lo.toQ : ℚ) : ℝ) ≤ Real.pi :=
    Kepler.Text.TaylorCert.JetTrace.jpiV_mem.1
  have hratR : (1554 / 100000 : ℝ) ≤
      (1 / 125 : ℝ) * (((Kepler.Text.TaylorCert.JetTrace.jpiV.lo.toQ : ℚ) : ℝ) / 2 +
        ((atanPtLoQR qDihArg).toQ : ℝ)) := by
    have h := (Rat.cast_le (K := ℝ)).mpr dih_rat_bound
    push_cast at h
    exact h
  rw [hdih]
  linarith

#print axioms g3Fun_symm
#print axioms gamma23Full8X_eq_split
#print axioms gamma3_sub_dih_eq_g3Fun
#print axioms g3_domain_pos
#print axioms dihY_ge_of_not_b234

end IxpotpaE1
end NLI6
end Kepler.Text.TaylorSecond
