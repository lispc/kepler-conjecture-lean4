/-
Kepler.Text.TaylorSecond.Hess829.GForms — lane `829-hessian-lean-w1` (2026-12-03).

The collapsed first-derivative forms (L-M4.3/L-M4.4/L-M4.5 gradient layer,
`DERIVATION.md` §4–5): with `S = √(x_{y1})`, `√Δ`, `Ua`, `Ub`, `Q2`, `Q3`,

  G_p  = S·(√Δ)⁻¹
  G_q1 = (−(S·Δ_,q2))·(Ua·√Δ)⁻¹      G_q2 = (−(S·Δ_,q1))·(Ub·√Δ)⁻¹
  G_y2 = (S·Q2·(1/2))·(Ub·√Δ)⁻¹      G_y3 = (S·Q3·(1/2))·(Ua·√Δ)⁻¹
  G_y1 = −(Σ_{j≠y1} x_j G_j)·(x_{y1})⁻¹          (Euler)

Each is an `HExpr` (the same object the checker evaluates); correctness is
L-M4.1 + the Stage-A identities + `√`-algebra.  The ups-uncertified fallback
is **rejection** (no N-form here): every lemma assumes `0 < Ua ∧ 0 < Ub`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.Dih

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## Slot maps of the three rotations (`ROTS` of the numeric lane) -/

def slotY2 : Fin 3 → Fin 6
  | 0 => 1
  | 1 => 2
  | 2 => 0

def slotY3 : Fin 3 → Fin 6
  | 0 => 2
  | 1 => 0
  | 2 => 1

def slotP : Fin 3 → Fin 6
  | 0 => 3
  | 1 => 4
  | 2 => 5

def slotQ1 : Fin 3 → Fin 6
  | 0 => 4
  | 1 => 5
  | 2 => 3

def slotQ2 : Fin 3 → Fin 6
  | 0 => 5
  | 1 => 3
  | 2 => 4

/-- Guard bundle for the collapsed forms: `Δ > 0`, axis coordinate positive,
both ups factors positive. -/
def GoodUps (i : Fin 3) (x : Fin 6 → ℝ) : Prop :=
  GoodAt i x ∧ 0 < uaf i x ∧ 0 < ubf i x

theorem GoodUps.delta_pos {i : Fin 3} {x : Fin 6 → ℝ} (h : GoodUps i x) :
    0 < Df x := h.1.1

theorem GoodUps.ax_pos {i : Fin 3} {x : Fin 6 → ℝ} (h : GoodUps i x) :
    0 < x (ax i) := h.1.2

/-! ## The gradient ASTs -/

/-- `S = √(x_{y1})`. -/
def sQ (i : Fin 3) : HExpr := .sqrt (.xvar (ax i))

/-- `√Δ`. -/
def sdQ : HExpr := .sqrt (.poly deltaT)

def gExprP (i : Fin 3) : HExpr :=
  .mul (sQ i) (.inv sdQ)

def gExprQ1 (i : Fin 3) : HExpr :=
  .mul (.neg (.mul (sQ i) (.poly (deltaT.pdiff (slotQ2 i)))))
    (.inv (.mul (.poly (uaT i)) sdQ))

def gExprQ2 (i : Fin 3) : HExpr :=
  .mul (.neg (.mul (sQ i) (.poly (deltaT.pdiff (slotQ1 i)))))
    (.inv (.mul (.poly (ubT i)) sdQ))

def gExprY2 (i : Fin 3) : HExpr :=
  .mul (.mul (.mul (sQ i) (.poly (q2T i))) (.const (1/2)))
    (.inv (.mul (.poly (ubT i)) sdQ))

def gExprY3 (i : Fin 3) : HExpr :=
  .mul (.mul (.mul (sQ i) (.poly (q3T i))) (.const (1/2)))
    (.inv (.mul (.poly (uaT i)) sdQ))

/-- Non-axis gradient AST by slot (last branch: `y3`, correct whenever the
argument is a slot of rotation `i` other than the first four). -/
def gExprNA (i : Fin 3) (a : Fin 6) : HExpr :=
  if a = slotP i then gExprP i
  else if a = slotQ1 i then gExprQ1 i
  else if a = slotQ2 i then gExprQ2 i
  else if a = slotY2 i then gExprY2 i
  else gExprY3 i

/-- The running sum `Σ_{j < n, j ≠ y1} x_j G_j` over the non-axis slots,
in ascending coordinate order with a zero start (mirrors the checker). -/
def gExprAxisSum : Fin 3 → List (Fin 6) → HExpr
  | _, [] => .const 0
  | i, j :: js =>
      if j = ax i then gExprAxisSum i js
      else .add (gExprAxisSum i js) (.mul (.xvar j) (gExprNA i j))

/-- Euler axis gradient AST: `(−Σ_{j≠y1} x_j G_j)·(x_{y1})⁻¹`. -/
def gExprAxis (i : Fin 3) : HExpr :=
  .mul (.neg (gExprAxisSum i [0, 1, 2, 3, 4, 5])) (.inv (.xvar (ax i)))

/-- Full gradient AST. -/
def gExpr (i : Fin 3) (a : Fin 6) : HExpr :=
  if a = ax i then gExprAxis i else gExprNA i a

/-! ## Denotation lemmas (all `rfl`) -/

theorem sQ_denote (i : Fin 3) (x : Fin 6 → ℝ) :
    (sQ i).denote x = Real.sqrt (x (ax i)) := rfl

theorem sdQ_denote (x : Fin 6 → ℝ) :
    sdQ.denote x = Real.sqrt (Df x) := rfl

theorem gExprP_denote (i : Fin 3) (x : Fin 6 → ℝ) :
    (gExprP i).denote x
      = Real.sqrt (x (ax i)) * (Real.sqrt (Df x))⁻¹ := rfl

theorem gExprQ1_denote (i : Fin 3) (x : Fin 6 → ℝ) :
    (gExprQ1 i).denote x
      = (-(Real.sqrt (x (ax i)) * dD (slotQ2 i) x))
        * (uaf i x * Real.sqrt (Df x))⁻¹ := rfl

theorem gExprQ2_denote (i : Fin 3) (x : Fin 6 → ℝ) :
    (gExprQ2 i).denote x
      = (-(Real.sqrt (x (ax i)) * dD (slotQ1 i) x))
        * (ubf i x * Real.sqrt (Df x))⁻¹ := rfl

theorem gExprY2_denote (i : Fin 3) (x : Fin 6 → ℝ) :
    (gExprY2 i).denote x
      = (Real.sqrt (x (ax i)) * q2f i x * ((1:ℚ) / 2 : ℚ))
        * (ubf i x * Real.sqrt (Df x))⁻¹ := rfl

theorem gExprY3_denote (i : Fin 3) (x : Fin 6 → ℝ) :
    (gExprY3 i).denote x
      = (Real.sqrt (x (ax i)) * q3f i x * ((1:ℚ) / 2 : ℚ))
        * (uaf i x * Real.sqrt (Df x))⁻¹ := rfl

/-! ## Symbolic-rotation wrappers of the generated identities -/

theorem ident_A' (i : Fin 3) (x : Fin 6 → ℝ) : Af i x = uaf i x * ubf i x := by
  fin_cases i
  · exact ident_A0 x
  · exact ident_A1 x
  · exact ident_A2 x

theorem ident_Ep' (i : Fin 3) (x : Fin 6 → ℝ) :
    Ef i (slotP i) x = 2 * x (ax i) * Af i x := by
  fin_cases i
  · exact ident_Ep0 x
  · exact ident_Ep1 x
  · exact ident_Ep2 x

theorem ident_Eq1' (i : Fin 3) (x : Fin 6 → ℝ) :
    Ef i (slotQ1 i) x = -2 * x (ax i) * dD (slotQ2 i) x * ubf i x := by
  fin_cases i
  · exact ident_Eq1_0 x
  · exact ident_Eq1_1 x
  · exact ident_Eq1_2 x

theorem ident_Eq2' (i : Fin 3) (x : Fin 6 → ℝ) :
    Ef i (slotQ2 i) x = -2 * x (ax i) * dD (slotQ1 i) x * uaf i x := by
  fin_cases i
  · exact ident_Eq2_0 x
  · exact ident_Eq2_1 x
  · exact ident_Eq2_2 x

theorem ident_Ey2' (i : Fin 3) (x : Fin 6 → ℝ) :
    Ef i (slotY2 i) x = x (ax i) * uaf i x * q2f i x := by
  fin_cases i
  · exact ident_Ey2_0 x
  · exact ident_Ey2_1 x
  · exact ident_Ey2_2 x

theorem ident_Ey3' (i : Fin 3) (x : Fin 6 → ℝ) :
    Ef i (slotY3 i) x = x (ax i) * ubf i x * q3f i x := by
  fin_cases i
  · exact ident_Ey3_0 x
  · exact ident_Ey3_1 x
  · exact ident_Ey3_2 x

theorem ident_Euler' (i : Fin 3) (x : Fin 6 → ℝ) :
    x 0 * Ef i 0 x + x 1 * Ef i 1 x + x 2 * Ef i 2 x
      + x 3 * Ef i 3 x + x 4 * Ef i 4 x + x 5 * Ef i 5 x = 0 := by
  fin_cases i
  · exact ident_Euler0 x
  · exact ident_Euler1 x
  · exact ident_Euler2 x

/-! ## √-algebra -/

theorem sqrt_Pf (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodAt i x) :
    Real.sqrt (Pf i x) = 2 * Real.sqrt (x (ax i)) * Real.sqrt (Df x) := by
  have h1 : (0:ℝ) ≤ 4 * x (ax i) := by
    have := h.2
    linarith
  have : Pf i x = (4 * x (ax i)) * Df x := rfl
  rw [this, Real.sqrt_mul h1]
  have h4 : Real.sqrt (4 * x (ax i)) = 2 * Real.sqrt (x (ax i)) := by
    rw [show (4:ℝ) = 2 ^ 2 from by norm_num,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [h4]

section Collapse

variable (i : Fin 3) (x : Fin 6 → ℝ)

private theorem sx_ne (h : GoodUps i x) : Real.sqrt (x (ax i)) ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr h.ax_pos)

private theorem sd_ne (h : GoodUps i x) : Real.sqrt (Df x) ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr h.delta_pos)

private theorem Af_ne (h : GoodUps i x) : Af i x ≠ 0 := ne_of_gt (Af_pos i x h.1)

/-- **Collapse, slot p** (L-M4.3 far form 1: `∂dih/∂x_p = √(y1)/√Δ`). -/
theorem partial1_slotP (h : GoodUps i x) : partial1 (slotP i) (dihF i) x = (gExprP i).denote x := by
  rw [gExprP_denote, partial1_dihF i x h.1, ident_Ep' i x, sqrt_Pf i x h.1]
  set sx := Real.sqrt (x (ax i)) with hsxdef
  set sD := Real.sqrt (Df x) with hsDdef
  have hsq : sx ^ 2 = x (ax i) := Real.sq_sqrt (le_of_lt h.ax_pos)
  rw [← hsq]
  have hsx0 : sx ≠ 0 := sx_ne i x h
  have hsD0 : sD ≠ 0 := sd_ne i x h
  have hA0 : Af i x ≠ 0 := Af_ne i x h
  field_simp <;> ring

/-- **Collapse, slot q1** (HOL `derived_form_dih_x_wrt_x5` shape). -/
theorem partial1_slotQ1 (h : GoodUps i x) : partial1 (slotQ1 i) (dihF i) x = (gExprQ1 i).denote x := by
  rw [gExprQ1_denote, partial1_dihF i x h.1, ident_Eq1' i x, ident_A' i x, sqrt_Pf i x h.1]
  set sx := Real.sqrt (x (ax i)) with hsxdef
  set sD := Real.sqrt (Df x) with hsDdef
  have hsq : sx ^ 2 = x (ax i) := Real.sq_sqrt (le_of_lt h.ax_pos)
  rw [← hsq]
  have hsx0 : sx ≠ 0 := sx_ne i x h
  have hsD0 : sD ≠ 0 := sd_ne i x h
  have hUa0 : uaf i x ≠ 0 := ne_of_gt h.2.1
  have hUb0 : ubf i x ≠ 0 := ne_of_gt h.2.2
  field_simp <;> ring

/-- **Collapse, slot q2** (HOL `derived_form_dih_x_wrt_x6` shape). -/
theorem partial1_slotQ2 (h : GoodUps i x) : partial1 (slotQ2 i) (dihF i) x = (gExprQ2 i).denote x := by
  rw [gExprQ2_denote, partial1_dihF i x h.1, ident_Eq2' i x, ident_A' i x, sqrt_Pf i x h.1]
  set sx := Real.sqrt (x (ax i)) with hsxdef
  set sD := Real.sqrt (Df x) with hsDdef
  have hsq : sx ^ 2 = x (ax i) := Real.sq_sqrt (le_of_lt h.ax_pos)
  rw [← hsq]
  have hsx0 : sx ≠ 0 := sx_ne i x h
  have hsD0 : sD ≠ 0 := sd_ne i x h
  have hUa0 : uaf i x ≠ 0 := ne_of_gt h.2.1
  have hUb0 : ubf i x ≠ 0 := ne_of_gt h.2.2
  field_simp <;> ring

/-- **Collapse, slot y2** (Q-cofactor form, L-M4.4). -/
theorem partial1_slotY2 (h : GoodUps i x) : partial1 (slotY2 i) (dihF i) x = (gExprY2 i).denote x := by
  rw [gExprY2_denote, partial1_dihF i x h.1, ident_Ey2' i x, ident_A' i x, sqrt_Pf i x h.1]
  set sx := Real.sqrt (x (ax i)) with hsxdef
  set sD := Real.sqrt (Df x) with hsDdef
  have hsq : sx ^ 2 = x (ax i) := Real.sq_sqrt (le_of_lt h.ax_pos)
  rw [← hsq]
  have hsx0 : sx ≠ 0 := sx_ne i x h
  have hsD0 : sD ≠ 0 := sd_ne i x h
  have hUa0 : uaf i x ≠ 0 := ne_of_gt h.2.1
  have hUb0 : ubf i x ≠ 0 := ne_of_gt h.2.2
  field_simp <;> ring

/-- **Collapse, slot y3** (Q-cofactor form, L-M4.4). -/
theorem partial1_slotY3 (h : GoodUps i x) : partial1 (slotY3 i) (dihF i) x = (gExprY3 i).denote x := by
  rw [gExprY3_denote, partial1_dihF i x h.1, ident_Ey3' i x, ident_A' i x, sqrt_Pf i x h.1]
  set sx := Real.sqrt (x (ax i)) with hsxdef
  set sD := Real.sqrt (Df x) with hsDdef
  have hsq : sx ^ 2 = x (ax i) := Real.sq_sqrt (le_of_lt h.ax_pos)
  rw [← hsq]
  have hsx0 : sx ≠ 0 := sx_ne i x h
  have hsD0 : sD ≠ 0 := sd_ne i x h
  have hUa0 : uaf i x ≠ 0 := ne_of_gt h.2.1
  have hUb0 : ubf i x ≠ 0 := ne_of_gt h.2.2
  field_simp <;> ring

/-- Every non-axis slot is one of the five named slots. -/
theorem slot_cases (a : Fin 6) (hne : a ≠ ax i) :
    a = slotP i ∨ a = slotQ1 i ∨ a = slotQ2 i ∨ a = slotY2 i ∨ a = slotY3 i := by
  fin_cases i <;> fin_cases a <;> simp_all [ax, slotP, slotQ1, slotQ2, slotY2, slotY3]

/-- **Collapsed gradient, any non-axis slot.** -/
theorem partial1_gExprNA (h : GoodUps i x) (a : Fin 6) (hne : a ≠ ax i) :
    partial1 a (dihF i) x = (gExprNA i a).denote x := by
  rcases slot_cases i a hne with h1 | h1 | h1 | h1 | h1
  · subst h1
    rw [show gExprNA i (slotP i) = gExprP i by simp [gExprNA]]
    exact partial1_slotP i x h
  · subst h1
    rw [show gExprNA i (slotQ1 i) = gExprQ1 i by
      simp [gExprNA, show slotQ1 i ≠ slotP i by
        fin_cases i <;> simp [slotQ1, slotP]]]
    exact partial1_slotQ1 i x h
  · subst h1
    rw [show gExprNA i (slotQ2 i) = gExprQ2 i by
      simp [gExprNA, show slotQ2 i ≠ slotP i by
          fin_cases i <;> simp [slotQ2, slotP],
        show slotQ2 i ≠ slotQ1 i by
          fin_cases i <;> simp [slotQ2, slotQ1]]]
    exact partial1_slotQ2 i x h
  · subst h1
    rw [show gExprNA i (slotY2 i) = gExprY2 i by
      simp [gExprNA, show slotY2 i ≠ slotP i by
          fin_cases i <;> simp [slotY2, slotP],
        show slotY2 i ≠ slotQ1 i by
          fin_cases i <;> simp [slotY2, slotQ1],
        show slotY2 i ≠ slotQ2 i by
          fin_cases i <;> simp [slotY2, slotQ2]]]
    exact partial1_slotY2 i x h
  · subst h1
    rw [show gExprNA i (slotY3 i) = gExprY3 i by
      simp [gExprNA, show slotY3 i ≠ slotP i by
          fin_cases i <;> simp [slotY3, slotP],
        show slotY3 i ≠ slotQ1 i by
          fin_cases i <;> simp [slotY3, slotQ1],
        show slotY3 i ≠ slotQ2 i by
          fin_cases i <;> simp [slotY3, slotQ2],
        show slotY3 i ≠ slotY2 i by
          fin_cases i <;> simp [slotY3, slotY2]]]
    exact partial1_slotY3 i x h

end Collapse

#print axioms partial1_slotP
#print axioms partial1_slotQ1
#print axioms partial1_slotQ2
#print axioms partial1_slotY2
#print axioms partial1_slotY3
#print axioms partial1_gExprNA

end Hess829
end Kepler.Text.TaylorSecond
