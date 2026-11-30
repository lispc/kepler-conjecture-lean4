/-
Kepler.Nli.Gamma23.CurveKit — the **(V,W) = (4,4) curve of the 3-cell**
(lane `gamma23-quartic-w1`).

Phase 0 of the lane measured that on the eta-feasible pocket the 3-cell
function `gamma3X m 0 0 0 U V W` is increasing in `V` and `W`, so its minimum
sits on the edge `V = W = 4` — the *curve*

  `curveG3 m U = gamma3X m 0 0 0 U 4 4`                     (`curveG3_eq`)

— and along that curve the minimum sits at the `h0cut` transition
`U = 4·h0²` (antitone below it, monotone above it).  This module is the
univariate half of that statement, in the exact shape a certificate generator
consumes:

* `curveG3_eq` — the curve **is** the 3-cell on `(U,4,4)` (kernel-checked);
* `deriv_curveG3` — the **derivative formula**, a linear combination of six
  atoms `dAdih, dBdih, da2dih, dLUf·Adih, lUf·dAdih` plus the algebraic
  term `ddC U / (2·√(dC U)) / 12`;
* `curve_antitone` / `curve_mono` — the bridges "sign of `deriv` on an
  interval ⇒ monotone", with continuity and differentiability discharged from
  the single interval hypothesis `∀ U ∈ Icc a b, 0 < U ∧ 0 < dC U`;
* `le_of_curve_antitone` / `le_of_curve_mono` — the per-point lower bounds.

## Technique note (for whoever extends this)

Every `HasDerivAt` step is restated with a **clean explicit type** (`have h :
HasDerivAt (fun x => …) (… value) U := term`), so `id`, beta-redexes and the
Pi-operations (`c * d`, `-f`, …) that Mathlib's `HasDerivAt.{mul,div,neg,…}`
produce never leak into the closing `ring`.  The value shapes are Mathlib's:
`mul ↦ c' * d x + c x * d'`, `div ↦ (c' * d x - c x * d') / d x ^ 2`,
`const_mul c ↦ c * d'`, `sub ↦ c' - d'`, `sqrt ↦ f' / (2 * √(f x))`,
`arctan ↦ 1 / (1 + f x ^ 2) * f'`.  An earlier attempt parameterized `curveG3`
by `mm1 mm2` and compared it against `gamma3X` (which uses the constants
`Kepler.Text.mm1/mm2`): a variable-shadowing bug that no tactic can close —
`curveG3` therefore takes only `(m U)`.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Gamma23.Cell3
import Mathlib


namespace Kepler.Nli.Gamma23

open Kepler.Text Set

/-! ## 1. The curve and its atoms -/

/-- `D6 U 4 4`. -/
noncomputable def dC (U : ℝ) : ℝ := -2 * (U * U) + 16 * U

lemma dC_eq (U : ℝ) : dC U = D6 U 4 4 := by
  unfold dC D6
  ring

/-- `Δ4` of slot A on the curve: `U(8−U)`. -/
noncomputable def pA (U : ℝ) : ℝ := U * (8 - U)
/-- `Δ4` of slots B and C on the curve. -/
noncomputable def pB (U : ℝ) : ℝ := 4 * U
/-- `Δ4` of slot a2 on the curve. -/
noncomputable def p2 (U : ℝ) : ℝ := 16 - 4 * U

/-- `√(4·U·D6)`: the radicand square root of slot A. -/
noncomputable def sA (U : ℝ) : ℝ := Real.sqrt (4 * U * dC U)
/-- `√(4·4·D6)`: the radicand square root of slots B and C. -/
noncomputable def sB (U : ℝ) : ℝ := Real.sqrt (16 * dC U)
/-- `√(4·2·D6)`: the radicand square root of slot a2. -/
noncomputable def s2 (U : ℝ) : ℝ := Real.sqrt (8 * dC U)

/-- Tangent `−Δ4/√(4·x1·D6)` of slot A. -/
noncomputable def tA (U : ℝ) : ℝ := -pA U / sA U
/-- Tangent of slots B and C. -/
noncomputable def tB (U : ℝ) : ℝ := -pB U / sB U
/-- Tangent of slot a2. -/
noncomputable def t2 (U : ℝ) : ℝ := -p2 U / s2 U

/-- Slot-A dihedral on the curve. -/
noncomputable def Adih (U : ℝ) : ℝ := Real.pi / 2 + Real.arctan (tA U)
/-- Slot-B (and slot-C) dihedral on the curve. -/
noncomputable def Bdih (U : ℝ) : ℝ := Real.pi / 2 + Real.arctan (tB U)
/-- Slot-a2 dihedral on the curve (slots a1 and a3 are exactly `π/2`). -/
noncomputable def a2dih (U : ℝ) : ℝ := Real.pi / 2 + Real.arctan (t2 U)

/-- `lfun (√U / 2)`. -/
noncomputable def lUf (U : ℝ) : ℝ := lfun (Real.sqrt U / 2)

/-- **The `(4,4)`-curve of the 3-cell**: `gamma3X m 0 0 0 U 4 4` in terms of
the four non-constant dihedrals (`Cell3.gamma3X_000_eq` at `(U,V,W) = (U,4,4)`;
`a1 = a3 = π/2`, `lfun (√4/2) = lfun 1 = 1`). -/
noncomputable def curveG3 (m U : ℝ) : ℝ :=
  Real.sqrt (dC U) / 12 + 6 * mm1
    - (4 * mm1 / Real.pi) * (Adih U + 2 * Bdih U)
    - (2 * mm1 / Real.pi) * (Real.pi / 2 + a2dih U + Real.pi / 2)
    + (8 * mm2 / Real.pi) * (m * (lUf U * Adih U) + Bdih U + Bdih U)

/-! ## 2. Derivative atoms -/

/-- `dC' = 16 − 4U`. -/
noncomputable def ddC (U : ℝ) : ℝ := 16 - 4 * U
/-- `sA'`. -/
noncomputable def dsA (U : ℝ) : ℝ := (4 * dC U + 4 * U * ddC U) / (2 * sA U)
/-- `sB'`. -/
noncomputable def dsB (U : ℝ) : ℝ := (16 * ddC U) / (2 * sB U)
/-- `s2'`. -/
noncomputable def ds2 (U : ℝ) : ℝ := (8 * ddC U) / (2 * s2 U)
/-- `pA' = 8 − 2U`. -/
noncomputable def dpA (U : ℝ) : ℝ := 8 - U - U
/-- `tA' = (−pA'·sA + pA·sA')/sA²`. -/
noncomputable def dtA (U : ℝ) : ℝ :=
  (-dpA U * sA U + pA U * dsA U) / (sA U ^ 2)
/-- `tB' = (−4·sB + 4U·sB')/sB²`. -/
noncomputable def dtB (U : ℝ) : ℝ :=
  (-4 * sB U + 4 * U * dsB U) / (sB U ^ 2)
/-- `t2' = (4·s2 − (4U−16)·s2')/s2²`. -/
noncomputable def dt2 (U : ℝ) : ℝ :=
  (4 * s2 U - (4 * U - 16) * ds2 U) / (s2 U ^ 2)
/-- `Adih' = arctan'(tA)·tA'`. -/
noncomputable def dAdih (U : ℝ) : ℝ := (1 / (1 + tA U ^ 2)) * dtA U
/-- `Bdih'`. -/
noncomputable def dBdih (U : ℝ) : ℝ := (1 / (1 + tB U ^ 2)) * dtB U
/-- `a2dih'`. -/
noncomputable def da2dih (U : ℝ) : ℝ := (1 / (1 + t2 U ^ 2)) * dt2 U
/-- `lUf'`. -/
noncomputable def dLUf (U : ℝ) : ℝ := (0 - (1 / (2 * Real.sqrt U)) / 2) / (1.26 - 1)

/-! ## 3. The derivative chain -/

lemma hasDerivAt_x (U : ℝ) : HasDerivAt (fun x : ℝ => x) 1 U := hasDerivAt_id U

lemma hasDerivAt_dC (U : ℝ) : HasDerivAt dC (ddC U) U := by
  have h1 : HasDerivAt (fun x : ℝ => -2 * (x * x)) (-2 * (1 * U + U * 1)) U :=
    HasDerivAt.const_mul (-2) ((hasDerivAt_x U).mul (hasDerivAt_x U))
  have h2 : HasDerivAt (fun x : ℝ => 16 * x) (16 * 1) U :=
    HasDerivAt.const_mul 16 (hasDerivAt_x U)
  unfold dC ddC
  exact HasDerivAt.congr_deriv (h1.add h2) (by ring)

lemma hasDerivAt_pA (U : ℝ) : HasDerivAt pA (dpA U) U := by
  have h8 : HasDerivAt (fun x : ℝ => 8 - x) (0 - 1) U :=
    (hasDerivAt_const U 8).sub (hasDerivAt_x U)
  have hp : HasDerivAt (fun x : ℝ => x * (8 - x)) (1 * (8 - U) + U * (0 - 1)) U :=
    (hasDerivAt_x U).mul h8
  unfold pA dpA
  exact HasDerivAt.congr_deriv hp (by ring)

lemma sA_pos {U : ℝ} (hU : 0 < U) (h : 0 < dC U) : 0 < sA U :=
  Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hU) h)

lemma sB_pos {U : ℝ} (h : 0 < dC U) : 0 < sB U :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num : (0:ℝ) < 16) h)

lemma s2_pos {U : ℝ} (h : 0 < dC U) : 0 < s2 U :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num : (0:ℝ) < 8) h)

lemma hasDerivAt_sA {U : ℝ} (hU : 0 < U) (h : 0 < dC U) : HasDerivAt sA (dsA U) U := by
  have h4 : HasDerivAt (fun x : ℝ => 4 * x) (4 * 1) U :=
    HasDerivAt.const_mul 4 (hasDerivAt_x U)
  have hq : HasDerivAt (fun x : ℝ => 4 * x * dC x) ((4 * 1) * dC U + 4 * U * ddC U) U :=
    h4.mul (hasDerivAt_dC U)
  have hs : HasDerivAt (fun x : ℝ => Real.sqrt (4 * x * dC x))
      (((4 * 1) * dC U + 4 * U * ddC U) / (2 * Real.sqrt (4 * U * dC U))) U :=
    hq.sqrt (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hU) h).ne'
  unfold dsA
  unfold sA
  exact HasDerivAt.congr_deriv hs (by ring)

lemma hasDerivAt_sB {U : ℝ} (h : 0 < dC U) : HasDerivAt sB (dsB U) U := by
  have hq : HasDerivAt (fun x : ℝ => 16 * dC x) (16 * ddC U) U :=
    HasDerivAt.const_mul 16 (hasDerivAt_dC U)
  have hs : HasDerivAt (fun x : ℝ => Real.sqrt (16 * dC x))
      (16 * ddC U / (2 * Real.sqrt (16 * dC U))) U :=
    hq.sqrt (mul_pos (by norm_num : (0:ℝ) < 16) h).ne'
  unfold dsB
  unfold sB
  exact HasDerivAt.congr_deriv hs (by ring)

lemma hasDerivAt_s2 {U : ℝ} (h : 0 < dC U) : HasDerivAt s2 (ds2 U) U := by
  have hq : HasDerivAt (fun x : ℝ => 8 * dC x) (8 * ddC U) U :=
    HasDerivAt.const_mul 8 (hasDerivAt_dC U)
  have hs : HasDerivAt (fun x : ℝ => Real.sqrt (8 * dC x))
      (8 * ddC U / (2 * Real.sqrt (8 * dC U))) U :=
    hq.sqrt (mul_pos (by norm_num : (0:ℝ) < 8) h).ne'
  unfold ds2
  unfold s2
  exact HasDerivAt.congr_deriv hs (by ring)

lemma hasDerivAt_tA {U : ℝ} (hU : 0 < U) (h : 0 < dC U) : HasDerivAt tA (dtA U) U := by
  have hn : HasDerivAt (fun x : ℝ => -pA x) (-dpA U) U := (hasDerivAt_pA U).neg
  have ht : HasDerivAt (fun x : ℝ => -pA x / sA x)
      ((-dpA U * sA U - (-pA U) * dsA U) / (sA U ^ 2)) U :=
    hn.div (hasDerivAt_sA hU h) (sA_pos hU h).ne'
  unfold tA dtA
  exact HasDerivAt.congr_deriv ht (by ring)

lemma hasDerivAt_tB {U : ℝ} (h : 0 < dC U) : HasDerivAt tB (dtB U) U := by
  have h4 : HasDerivAt (fun x : ℝ => 4 * x) (4 * 1) U :=
    HasDerivAt.const_mul 4 (hasDerivAt_x U)
  have hn : HasDerivAt (fun x : ℝ => -(4 * x)) (-(4 * 1)) U := h4.neg
  have ht : HasDerivAt (fun x : ℝ => -(4 * x) / sB x)
      ((-(4 * 1) * sB U - (-(4 * U)) * dsB U) / (sB U ^ 2)) U :=
    hn.div (hasDerivAt_sB h) (sB_pos h).ne'
  unfold tB dtB pB
  exact HasDerivAt.congr_deriv ht (by ring)

lemma hasDerivAt_t2 {U : ℝ} (h : 0 < dC U) : HasDerivAt t2 (dt2 U) U := by
  have h4 : HasDerivAt (fun x : ℝ => 4 * x) (4 * 1) U :=
    HasDerivAt.const_mul 4 (hasDerivAt_x U)
  have hp : HasDerivAt (fun x : ℝ => 16 - 4 * x) (0 - 4 * 1) U :=
    (hasDerivAt_const U 16).sub h4
  have hn : HasDerivAt (fun x : ℝ => -(16 - 4 * x)) (-(0 - 4 * 1)) U := hp.neg
  have ht : HasDerivAt (fun x : ℝ => -(16 - 4 * x) / s2 x)
      ((-(0 - 4 * 1) * s2 U - (-(16 - 4 * U)) * ds2 U) / (s2 U ^ 2)) U :=
    hn.div (hasDerivAt_s2 h) (s2_pos h).ne'
  unfold t2 dt2 p2
  exact HasDerivAt.congr_deriv ht (by ring)

lemma hasDerivAt_Adih {U : ℝ} (hU : 0 < U) (h : 0 < dC U) : HasDerivAt Adih (dAdih U) U := by
  have ha : HasDerivAt (fun x : ℝ => Real.arctan (tA x)) (1 / (1 + tA U ^ 2) * dtA U) U :=
    (hasDerivAt_tA hU h).arctan
  have hs : HasDerivAt (fun x : ℝ => Real.pi / 2 + Real.arctan (tA x))
      (0 + 1 / (1 + tA U ^ 2) * dtA U) U :=
    (hasDerivAt_const U (Real.pi / 2)).add ha
  unfold Adih dAdih
  exact HasDerivAt.congr_deriv hs (by ring)

lemma hasDerivAt_Bdih {U : ℝ} (h : 0 < dC U) : HasDerivAt Bdih (dBdih U) U := by
  have ha : HasDerivAt (fun x : ℝ => Real.arctan (tB x)) (1 / (1 + tB U ^ 2) * dtB U) U :=
    (hasDerivAt_tB h).arctan
  have hs : HasDerivAt (fun x : ℝ => Real.pi / 2 + Real.arctan (tB x))
      (0 + 1 / (1 + tB U ^ 2) * dtB U) U :=
    (hasDerivAt_const U (Real.pi / 2)).add ha
  unfold Bdih dBdih
  exact HasDerivAt.congr_deriv hs (by ring)

lemma hasDerivAt_a2dih {U : ℝ} (h : 0 < dC U) : HasDerivAt a2dih (da2dih U) U := by
  have ha : HasDerivAt (fun x : ℝ => Real.arctan (t2 x)) (1 / (1 + t2 U ^ 2) * dt2 U) U :=
    (hasDerivAt_t2 h).arctan
  have hs : HasDerivAt (fun x : ℝ => Real.pi / 2 + Real.arctan (t2 x))
      (0 + 1 / (1 + t2 U ^ 2) * dt2 U) U :=
    (hasDerivAt_const U (Real.pi / 2)).add ha
  unfold a2dih da2dih
  exact HasDerivAt.congr_deriv hs (by ring)

lemma hasDerivAt_lUf {U : ℝ} (hU : 0 < U) : HasDerivAt lUf (dLUf U) U := by
  have h1 : HasDerivAt (fun x : ℝ => Real.sqrt x / 2) ((1 / (2 * Real.sqrt U)) / 2) U :=
    (Real.hasDerivAt_sqrt (ne_of_gt hU)).div_const 2
  have h2 : HasDerivAt (fun x : ℝ => 1.26 - Real.sqrt x / 2)
      (0 - (1 / (2 * Real.sqrt U)) / 2) U :=
    (hasDerivAt_const U 1.26).sub h1
  have h3 : HasDerivAt (fun x : ℝ => (1.26 - Real.sqrt x / 2) / (1.26 - 1))
      ((0 - (1 / (2 * Real.sqrt U)) / 2) / (1.26 - 1)) U :=
    h2.div_const (1.26 - 1)
  unfold lUf lfun Kepler.Text.h0 dLUf
  exact HasDerivAt.congr_deriv h3 (by ring)

/-- **The derivative formula for the curve**: `HasDerivAt` form. -/
theorem hasDerivAt_curveG3 (m U : ℝ) (hU : 0 < U) (h : 0 < dC U) :
    HasDerivAt (curveG3 m)
      ((ddC U / (2 * Real.sqrt (dC U))) / 12
        - (4 * mm1 / Real.pi) * (dAdih U + 2 * dBdih U)
        - (2 * mm1 / Real.pi) * da2dih U
        + (8 * mm2 / Real.pi) *
            (m * (dLUf U * Adih U + lUf U * dAdih U) + 2 * dBdih U)) U := by
  have hA := hasDerivAt_Adih hU h
  have hB := hasDerivAt_Bdih h
  have h2 := hasDerivAt_a2dih h
  have hL := hasDerivAt_lUf hU
  have hT : HasDerivAt (fun x : ℝ => Real.sqrt (dC x))
      (ddC U / (2 * Real.sqrt (dC U))) U :=
    (hasDerivAt_dC U).sqrt (ne_of_gt h)
  have hQ : HasDerivAt (fun x : ℝ => Real.sqrt (dC x) / 12 + 6 * mm1)
      (ddC U / (2 * Real.sqrt (dC U)) / 12 + 0) U :=
    hT.div_const 12 |>.add (hasDerivAt_const U (6 * mm1))
  have hE : HasDerivAt (fun x : ℝ => Adih x + 2 * Bdih x) (dAdih U + 2 * dBdih U) U :=
    hA.add (HasDerivAt.const_mul 2 hB)
  have hS : HasDerivAt (fun x : ℝ => Real.pi / 2 + a2dih x + Real.pi / 2)
      (0 + da2dih U + 0) U :=
    ((hasDerivAt_const U (Real.pi / 2)).add h2).add (hasDerivAt_const U (Real.pi / 2))
  have hP : HasDerivAt (fun x : ℝ => m * (lUf x * Adih x) + Bdih x + Bdih x)
      (m * (dLUf U * Adih U + lUf U * dAdih U) + dBdih U + dBdih U) U :=
    (HasDerivAt.const_mul m (hL.mul hA)).add hB |>.add hB
  have h1 : HasDerivAt (fun x : ℝ => Real.sqrt (dC x) / 12 + 6 * mm1
        - (4 * mm1 / Real.pi) * (Adih x + 2 * Bdih x))
      (ddC U / (2 * Real.sqrt (dC U)) / 12 + 0
        - (4 * mm1 / Real.pi) * (dAdih U + 2 * dBdih U)) U :=
    hQ.sub (HasDerivAt.const_mul (4 * mm1 / Real.pi) hE)
  have h2' : HasDerivAt (fun x : ℝ => Real.sqrt (dC x) / 12 + 6 * mm1
        - (4 * mm1 / Real.pi) * (Adih x + 2 * Bdih x)
        - (2 * mm1 / Real.pi) * (Real.pi / 2 + a2dih x + Real.pi / 2))
      (ddC U / (2 * Real.sqrt (dC U)) / 12 + 0
        - (4 * mm1 / Real.pi) * (dAdih U + 2 * dBdih U)
        - (2 * mm1 / Real.pi) * (0 + da2dih U + 0)) U :=
    h1.sub (HasDerivAt.const_mul (2 * mm1 / Real.pi) hS)
  have h3 : HasDerivAt (fun x : ℝ => Real.sqrt (dC x) / 12 + 6 * mm1
        - (4 * mm1 / Real.pi) * (Adih x + 2 * Bdih x)
        - (2 * mm1 / Real.pi) * (Real.pi / 2 + a2dih x + Real.pi / 2)
        + (8 * mm2 / Real.pi) * (m * (lUf x * Adih x) + Bdih x + Bdih x))
      (ddC U / (2 * Real.sqrt (dC U)) / 12 + 0
        - (4 * mm1 / Real.pi) * (dAdih U + 2 * dBdih U)
        - (2 * mm1 / Real.pi) * (0 + da2dih U + 0)
        + (8 * mm2 / Real.pi) *
            (m * (dLUf U * Adih U + lUf U * dAdih U) + dBdih U + dBdih U)) U :=
    h2'.add (HasDerivAt.const_mul (8 * mm2 / Real.pi) hP)
  unfold curveG3
  exact HasDerivAt.congr_deriv h3 (by ring)

/-- **The derivative formula for the curve**: `deriv` form. -/
theorem deriv_curveG3 (m U : ℝ) (hU : 0 < U) (h : 0 < dC U) :
    deriv (curveG3 m) U =
      (ddC U / (2 * Real.sqrt (dC U))) / 12
        - (4 * mm1 / Real.pi) * (dAdih U + 2 * dBdih U)
        - (2 * mm1 / Real.pi) * da2dih U
        + (8 * mm2 / Real.pi) *
            (m * (dLUf U * Adih U + lUf U * dAdih U) + 2 * dBdih U) :=
  (hasDerivAt_curveG3 m U hU h).deriv

/-! ## 4. The curve **is** the 3-cell -/

lemma deltaX4_curveA (U : ℝ) : deltaX4 U 2 4 2 4 2 = pA U := by
  unfold deltaX4 pA; ring

lemma deltaX4_curveB (U : ℝ) : deltaX4 4 2 U 2 4 2 = pB U := by
  unfold deltaX4 pB; ring

lemma deltaX4_curveC (U : ℝ) : deltaX4 4 2 4 2 U 2 = pB U := by
  unfold deltaX4 pB; ring

lemma deltaX4_curvea2 (U : ℝ) : deltaX4 2 4 4 U 2 2 = p2 U := by
  unfold deltaX4 p2; ring

lemma deltaX_curveA (U : ℝ) : deltaX U 2 4 2 4 2 = D6 U 4 4 := by
  rw [deltaX_U2W2V2]

lemma deltaX_curveB (U : ℝ) : deltaX 4 2 U 2 4 2 = D6 U 4 4 := by
  rw [deltaX_V2U2W2]

lemma deltaX_curveC (U : ℝ) : deltaX 4 2 4 2 U 2 = D6 U 4 4 := by
  rw [deltaX_W2V2U2]

lemma deltaX_curvea2 (U : ℝ) : deltaX 2 4 4 U 2 2 = D6 U 4 4 := by
  rw [deltaX_2UVW22 4 4 U]
  unfold D6
  ring

lemma dihXf_curveA (U : ℝ) (hU : 0 < U) (hdc : 0 < dC U) :
    dihXf U 2 4 2 4 2 = Adih U := by
  unfold dihXf Adih tA sA
  rw [deltaX_curveA, deltaX4_curveA, ← dC_eq]
  have hs : 0 < Real.sqrt (4 * U * dC U) := sA_pos hU hdc
  rw [atn2_eq_arctan hs]

lemma dihXf_curveB (U : ℝ) (hdc : 0 < dC U) : dihXf 4 2 U 2 4 2 = Bdih U := by
  unfold dihXf Bdih tB sB
  rw [deltaX_curveB, deltaX4_curveB, ← dC_eq, show (4:ℝ) * 4 = 16 from by norm_num]
  have hs : 0 < Real.sqrt (16 * dC U) := sB_pos hdc
  rw [atn2_eq_arctan hs]

lemma dihXf_curveC (U : ℝ) (hdc : 0 < dC U) : dihXf 4 2 4 2 U 2 = Bdih U := by
  unfold dihXf Bdih tB sB
  rw [deltaX_curveC, deltaX4_curveC, ← dC_eq, show (4:ℝ) * 4 = 16 from by norm_num]
  have hs : 0 < Real.sqrt (16 * dC U) := sB_pos hdc
  rw [atn2_eq_arctan hs]

/-- On the curve the `a1` slot has `Δ4 = 0`, hence the dihedral is `π/2`. -/
lemma dihXf_curvea1 (U : ℝ) (hdc : 0 < dC U) : dihXf 2 U 4 4 2 2 = Real.pi / 2 := by
  unfold dihXf
  rw [deltaX_2UVW22 U 4 4]
  rw [show deltaX4 2 U 4 4 2 2 = 0 from by unfold deltaX4; ring]
  have hs : 0 < Real.sqrt (4 * 2 * D6 U 4 4) := by
    apply Real.sqrt_pos.mpr
    rw [← dC_eq]
    nlinarith
  rw [atn2_eq_arctan hs, neg_zero, zero_div, Real.arctan_zero]
  norm_num

/-- On the curve the `a3` slot has `Δ4 = 0`, hence the dihedral is `π/2`. -/
lemma dihXf_curvea3 (U : ℝ) (hdc : 0 < dC U) : dihXf 2 4 U 4 2 2 = Real.pi / 2 := by
  unfold dihXf
  rw [deltaX_2WUV22 U 4 4]
  rw [show deltaX4 2 4 U 4 2 2 = 0 from by unfold deltaX4; ring]
  have hs : 0 < Real.sqrt (4 * 2 * D6 U 4 4) := by
    apply Real.sqrt_pos.mpr
    rw [← dC_eq]
    nlinarith
  rw [atn2_eq_arctan hs, neg_zero, zero_div, Real.arctan_zero]
  norm_num

lemma dihXf_curvea2 (U : ℝ) (hdc : 0 < dC U) : dihXf 2 4 4 U 2 2 = a2dih U := by
  unfold dihXf a2dih t2 s2
  rw [deltaX_curvea2, deltaX4_curvea2, ← dC_eq, show (4:ℝ) * 2 = 8 from by norm_num]
  have hs : 0 < Real.sqrt (8 * dC U) := s2_pos hdc
  rw [atn2_eq_arctan hs]

lemma lfun_one : lfun 1 = 1 := by
  unfold lfun Kepler.Text.h0
  norm_num

lemma sqrt4 : Real.sqrt 4 = 2 := by norm_num

/-- **The curve is the 3-cell**: `curveG3 m U = gamma3X m 0 0 0 U 4 4`. -/
theorem curveG3_eq (m U : ℝ) (hU : 0 < U) (hdc : 0 < dC U) :
    curveG3 m U = gamma3X m 0 0 0 U 4 4 := by
  rw [gamma3X_000_eq, dihXf_curveA U hU hdc, dihXf_curveB U hdc, dihXf_curveC U hdc,
    dihXf_curvea1 U hdc, dihXf_curvea3 U hdc, dihXf_curvea2 U hdc]
  unfold curveG3 lUf
  rw [sqrt4, show ((2:ℝ) / 2) = 1 from by norm_num, lfun_one, dC_eq]
  ring

/-! ## 5. Monotonicity bridges -/

theorem curve_differentiableAt (m U : ℝ) (hU : 0 < U) (h : 0 < dC U) :
    DifferentiableAt ℝ (curveG3 m) U :=
  (hasDerivAt_curveG3 m U hU h).differentiableAt

/-- **Deriv ≤ 0 on `Ioo a b` ⇒ antitone on `Icc a b`.**  The only side
condition is the interval regularity `0 < U ∧ 0 < dC U`.  On the curve
(`V = W = 4`) it holds on the whole pocket `y1`-range: `dC` is concave in `U`
with endpoint values `dC (2.4635²) ≈ 23.44`, `dC (2.6508²) ≈ 13.68`, so
`dC U ≥ 13.68 > 0`.  (Off the curve the pocket box is **not** inside
`D6 > 0`: `D6 (2.6508², 5.76, 5.76) ≈ −8.09`; see `DELIVERY.md`.) -/
theorem curve_antitone (m a b : ℝ)
    (hbox : ∀ U ∈ Icc a b, 0 < U ∧ 0 < dC U)
    (hd : ∀ U ∈ Ioo a b, deriv (curveG3 m) U ≤ 0) :
    AntitoneOn (curveG3 m) (Icc a b) := by
  have hdiff : ∀ U ∈ Icc a b, DifferentiableAt ℝ (curveG3 m) U := fun U hU =>
    curve_differentiableAt m U (hbox U hU).1 (hbox U hU).2
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun U hU => (hdiff U hU).continuousAt.continuousWithinAt)
    (fun U hU => (hdiff U (mem_Icc_of_Ioo (by rw [interior_Icc] at hU; exact hU))).differentiableWithinAt) ?_
  intro U hU
  rw [interior_Icc] at hU
  exact hd U hU

/-- **Deriv ≥ 0 on `Ioo a b` ⇒ monotone on `Icc a b`.** -/
theorem curve_mono (m a b : ℝ)
    (hbox : ∀ U ∈ Icc a b, 0 < U ∧ 0 < dC U)
    (hd : ∀ U ∈ Ioo a b, deriv (curveG3 m) U ≥ 0) :
    MonotoneOn (curveG3 m) (Icc a b) := by
  have hdiff : ∀ U ∈ Icc a b, DifferentiableAt ℝ (curveG3 m) U := fun U hU =>
    curve_differentiableAt m U (hbox U hU).1 (hbox U hU).2
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun U hU => (hdiff U hU).continuousAt.continuousWithinAt)
    (fun U hU => (hdiff U (mem_Icc_of_Ioo (by rw [interior_Icc] at hU; exact hU))).differentiableWithinAt) ?_
  intro U hU
  rw [interior_Icc] at hU
  exact hd U hU

/-- Antitone on `[a,b]` ⇒ `curveG3 m b` is a lower bound on `[a,b]`. -/
theorem le_of_curve_antitone {m a b U : ℝ} (hU : U ∈ Icc a b)
    (h : AntitoneOn (curveG3 m) (Icc a b)) :
    curveG3 m b ≤ curveG3 m U :=
  h hU (right_mem_Icc.2 (le_trans hU.1 hU.2)) hU.2

/-- Monotone on `[a,b]` ⇒ `curveG3 m a` is a lower bound on `[a,b]`. -/
theorem le_of_curve_mono {m a b U : ℝ} (hU : U ∈ Icc a b)
    (h : MonotoneOn (curveG3 m) (Icc a b)) :
    curveG3 m a ≤ curveG3 m U :=
  h (left_mem_Icc.2 (le_trans hU.1 hU.2)) hU hU.1

/-! ## 6. Axiom audit -/

#print axioms Kepler.Nli.Gamma23.hasDerivAt_curveG3
#print axioms Kepler.Nli.Gamma23.deriv_curveG3
#print axioms Kepler.Nli.Gamma23.curveG3_eq
#print axioms Kepler.Nli.Gamma23.curve_antitone
#print axioms Kepler.Nli.Gamma23.curve_mono
#print axioms Kepler.Nli.Gamma23.le_of_curve_antitone
#print axioms Kepler.Nli.Gamma23.le_of_curve_mono

end Kepler.Nli.Gamma23
