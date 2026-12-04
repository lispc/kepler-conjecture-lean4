/-
Kepler.Text.TaylorSecond.Hess829.Hess2Slot — lane `829-hessian-lean-w1` (2026-12-03).

The slot Hessian ASTs (L-M4.7, `DERIVATION.md` §4) and their correctness:
`partial2 b a (dihF i) = (hExpr·).denote x` for every non-axis slot `a`.

Each correctness proof unfolds both ASTs to raw atoms and closes by field
algebra over `√Δ ^ 2 = Δ` and `√(x_{y1}) ^ 2 = x_{y1}`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.Hess2

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## Shared sub-ASTs (mirror `dg_form` of the numeric lane) -/

/-- `(2S)⁻¹`. -/
def dSQ (i : Fin 3) : HExpr := .inv (.mul (.const 2) (sQ i))

/-- `(√Δ)⁻¹`. -/
def iSD : HExpr := .inv sdQ

/-- `(Δ·√Δ)⁻¹`. -/
def iD32 : HExpr := .inv (.mul (.poly deltaT) sdQ)

/-- `(2Δ)⁻¹`. -/
def iD2 : HExpr := .inv (.mul (.const 2) (.poly deltaT))

/-- `Δ_,j` atom. -/
def dDQ (j : Fin 6) : HExpr := .poly (deltaT.pdiff j)

/-- `Δ_,jk` atom (pdiff order: first `o`, then `b`). -/
def dDjkQ (o b : Fin 6) : HExpr := .poly ((deltaT.pdiff o).pdiff b)

/-! ## The slot Hessian ASTs -/

/-- Slot `p`: `H = −S·δ_b/(2Δ^{3/2})` (`b = y1`: `+Δ^{−1/2}/(2S)` first). -/
def hExprP (i : Fin 3) (b : Fin 6) : HExpr :=
  if b = ax i then
    .add (.mul (dSQ i) iSD)
      (.mul (.const (-1/2)) (.mul (.mul (sQ i) (dDQ b)) iD32))
  else
    .mul (.const (-1/2)) (.mul (.mul (sQ i) (dDQ b)) iD32)

/-- Slots `q1`/`q2` (apex): bracket form with `U ∈ {Ua, Ub}`, `o` the
opposite apex slot. -/
def hExprApex (i : Fin 3) (U : Poly6) (o : Fin 6) (b : Fin 6) : HExpr :=
  let iU : HExpr := .inv (.poly U)
  let do' : HExpr := dDQ o
  if b = ax i then
    let t1 : HExpr := .mul (.mul (dSQ i) do') (.mul iU iSD)
    let t2 : HExpr := .mul (.mul (sQ i) (dDjkQ o b)) (.mul iU iSD)
    let t3 : HExpr := .neg (.mul (.mul (sQ i) do')
      (.mul (.inv (.mul (.poly U) (.poly U))) (.mul (.poly (U.pdiff b)) iSD)))
    let t4 : HExpr := .mul (.const (-1/2)) (.mul (.mul (sQ i) do')
      (.mul iU (.mul (dDQ b) iD32)))
    .neg (.add (.add t1 t2) (.add t3 t4))
  else
    let br : HExpr := .sub (.sub (dDjkQ o b)
        (.mul (.mul do' (.poly (U.pdiff b))) iU))
      (.mul (.mul do' (dDQ b)) iD2)
    .neg (.mul (.mul (sQ i) br) (.mul iU iSD))

/-- Slots `y2`/`y3` (base): bracket form with `Q ∈ {Q2, Q3}`, `U` the
opposite ups factor. -/
def hExprBase (i : Fin 3) (Q U : Poly6) (b : Fin 6) : HExpr :=
  let iU : HExpr := .inv (.poly U)
  let q' : HExpr := .poly Q
  if b = ax i then
    let t1 : HExpr := .mul (.mul (dSQ i) q') (.mul iU iSD)
    let t2 : HExpr := .mul (.mul (sQ i) (.poly (Q.pdiff b))) (.mul iU iSD)
    let t3 : HExpr := .neg (.mul (.mul (sQ i) q')
      (.mul (.inv (.mul (.poly U) (.poly U))) (.mul (.poly (U.pdiff b)) iSD)))
    let t4 : HExpr := .mul (.const (-1/2)) (.mul (.mul (sQ i) q')
      (.mul iU (.mul (dDQ b) iD32)))
    .mul (.const (1/2)) (.add (.add t1 t2) (.add t3 t4))
  else
    let br : HExpr := .sub (.sub (.poly (Q.pdiff b))
        (.mul (.mul q' (.poly (U.pdiff b))) iU))
      (.mul (.mul q' (dDQ b)) iD2)
    .mul (.const (1/2)) (.mul (.mul (sQ i) br) (.mul iU iSD))

def hExprQ1 (i : Fin 3) (b : Fin 6) : HExpr := hExprApex i (uaT i) (slotQ2 i) b

def hExprQ2 (i : Fin 3) (b : Fin 6) : HExpr := hExprApex i (ubT i) (slotQ1 i) b

def hExprY2 (i : Fin 3) (b : Fin 6) : HExpr := hExprBase i (q2T i) (ubT i) b

def hExprY3 (i : Fin 3) (b : Fin 6) : HExpr := hExprBase i (q3T i) (uaT i) b

/-- Non-axis Hessian AST by slot. -/
def hExprNA (i : Fin 3) (a b : Fin 6) : HExpr :=
  if a = slotP i then hExprP i b
  else if a = slotQ1 i then hExprQ1 i b
  else if a = slotQ2 i then hExprQ2 i b
  else if a = slotY2 i then hExprY2 i b
  else hExprY3 i b

/-- Euler axis-axis AST: `H_{y1,y1} = −(G_{y1} + Σ_{j≠y1} x_j H_{j,y1})·x_{y1}⁻¹`. -/
def hExprAxisSum (i : Fin 3) (k : Fin 6) : List (Fin 6) → HExpr
  | [] => .const 0
  | j :: js =>
      if j = ax i then hExprAxisSum i k js
      else .add (hExprAxisSum i k js) (.mul (.xvar j) (hExprNA i j k))

def hExprAxisY1 (i : Fin 3) : HExpr :=
  .mul (.neg (.add (gExprAxis i) (hExprAxisSum i (ax i) [0, 1, 2, 3, 4, 5])))
    (.inv (.xvar (ax i)))

/-- Full Hessian AST, mirroring `dih_hess` of the numeric lane: the axis row
with non-axis column reuses the transposed slot form; only the axis-axis
entry uses Euler-H. -/
def hExpr (i : Fin 3) (a b : Fin 6) : HExpr :=
  if a = ax i then
    (if b = ax i then hExprAxisY1 i else hExprNA i b a)
  else hExprNA i a b

/-! ## Correctness, slot `p` -/

section Massage

variable (i : Fin 3) (x : Fin 6 → ℝ)

private theorem hsD2 (h : GoodUps i x) :
    Poly6.eval deltaT x = Real.sqrt (Poly6.eval deltaT x) ^ 2 :=
  (Real.sq_sqrt (le_of_lt h.delta_pos)).symm

private theorem hsx2 (h : GoodUps i x) :
    x (ax i) = Real.sqrt (x (ax i)) ^ 2 :=
  (Real.sq_sqrt (le_of_lt h.ax_pos)).symm

/-- The `gExpr`-selection at the slot `p`. -/
private theorem selP : gExpr i (slotP i) = gExprP i := by
  have h1 : slotP i ≠ ax i := by fin_cases i <;> decide
  simp [gExpr, gExprNA, h1]

/-- **Second derivative, slot `p`.** -/
theorem partial2_slotP (h : GoodUps i x) (b : Fin 6) :
    partial2 b (slotP i) (dihF i) x = (hExprP i b).denote x := by
  rw [partial2_gExprDeriv' i x h (slotP i) b, selP]
  have hsd := hsD2 i x h
  by_cases hb : b = ax i
  · rw [show hExprP i b
        = .add (.mul (dSQ i) iSD)
            (.mul (.const (-1/2)) (.mul (.mul (sQ i) (dDQ b)) iD32)) from if_pos hb]
    simp only [gExprP, sQ, sdQ, dSQ, iSD, iD32, dDQ, HExpr.deriv, HExpr.denote,
      if_pos hb]
    set sx := Real.sqrt (x (ax i)) with hsxdef
    set sD := Real.sqrt (Poly6.eval deltaT x) with hsDdef
    rw [hsd]
    have hsx0 : sx ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.ax_pos)
    have hsD0 : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.delta_pos)
    field_simp
    ring
  · rw [show hExprP i b
        = .mul (.const (-1/2)) (.mul (.mul (sQ i) (dDQ b)) iD32) from if_neg hb]
    simp only [gExprP, sQ, sdQ, dSQ, iSD, iD32, dDQ, HExpr.deriv, HExpr.denote,
      if_neg hb]
    set sx := Real.sqrt (x (ax i)) with hsxdef
    set sD := Real.sqrt (Poly6.eval deltaT x) with hsDdef
    rw [hsd]
    have hsx0 : sx ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.ax_pos)
    have hsD0 : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.delta_pos)
    field_simp
    ring

/-- The `gExpr`-selection at the slot `q1`. -/
private theorem selQ1 : gExpr i (slotQ1 i) = gExprQ1 i := by
  have h1 : slotQ1 i ≠ ax i := by fin_cases i <;> decide
  have h2 : slotQ1 i ≠ slotP i := by fin_cases i <;> decide
  simp [gExpr, gExprNA, h1, h2]

/-- **Second derivative, slot `q1`** (HOL `derived_form_dih_x_wrt_x5` second
derivative, bracket form). -/
theorem partial2_slotQ1 (h : GoodUps i x) (b : Fin 6) :
    partial2 b (slotQ1 i) (dihF i) x = (hExprQ1 i b).denote x := by
  rw [partial2_gExprDeriv' i x h (slotQ1 i) b, selQ1]
  have hsd := hsD2 i x h
  have hUa : (0:ℝ) < uaf i x := h.2.1
  by_cases hb : b = ax i
  · simp only [hExprQ1, hExprApex, gExprQ1, sQ, sdQ, dSQ, iSD, iD2, iD32, dDQ,
      dDjkQ, HExpr.deriv, HExpr.denote, hb, eq_self_iff_true, if_true]
    set sx := Real.sqrt (x (ax i)) with hsxdef
    set sD := Real.sqrt (Poly6.eval deltaT x) with hsDdef
    rw [hsd]
    have hsx0 : sx ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.ax_pos)
    have hsD0 : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.delta_pos)
    have hUa0 : (uaT i).eval x ≠ 0 := ne_of_gt hUa
    field_simp [hsx0, hsD0, hUa0]
    ring
  · simp only [hExprQ1, hExprApex, gExprQ1, sQ, sdQ, dSQ, iSD, iD2, iD32, dDQ,
      dDjkQ, HExpr.deriv, HExpr.denote, if_neg hb]
    set sx := Real.sqrt (x (ax i)) with hsxdef
    set sD := Real.sqrt (Poly6.eval deltaT x) with hsDdef
    rw [hsd]
    have hsx0 : sx ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.ax_pos)
    have hsD0 : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.delta_pos)
    have hUa0 : (uaT i).eval x ≠ 0 := ne_of_gt hUa
    field_simp [hsx0, hsD0, hUa0]
    ring

/-- The `gExpr`-selection at the slot `q2`. -/
private theorem selQ2 : gExpr i (slotQ2 i) = gExprQ2 i := by
  have h1 : slotQ2 i ≠ ax i := by fin_cases i <;> decide
  have h2 : slotQ2 i ≠ slotP i := by fin_cases i <;> decide
  have h3 : slotQ2 i ≠ slotQ1 i := by fin_cases i <;> decide
  simp [gExpr, gExprNA, h1, h2, h3]

/-- **Second derivative, slot `q2`.** -/
theorem partial2_slotQ2 (h : GoodUps i x) (b : Fin 6) :
    partial2 b (slotQ2 i) (dihF i) x = (hExprQ2 i b).denote x := by
  rw [partial2_gExprDeriv' i x h (slotQ2 i) b, selQ2]
  have hsd := hsD2 i x h
  have hUb : (0:ℝ) < ubf i x := h.2.2
  by_cases hb : b = ax i
  · simp only [hExprQ2, hExprApex, gExprQ2, sQ, sdQ, dSQ, iSD, iD2, iD32, dDQ,
      dDjkQ, HExpr.deriv, HExpr.denote, hb, if_true]
    set sx := Real.sqrt (x (ax i)) with hsxdef
    set sD := Real.sqrt (Poly6.eval deltaT x) with hsDdef
    rw [hsd]
    have hsx0 : sx ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.ax_pos)
    have hsD0 : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.delta_pos)
    have hUb0 : (ubT i).eval x ≠ 0 := ne_of_gt hUb
    field_simp [hsx0, hsD0, hUb0]
    ring
  · simp only [hExprQ2, hExprApex, gExprQ2, sQ, sdQ, dSQ, iSD, iD2, iD32, dDQ,
      dDjkQ, HExpr.deriv, HExpr.denote, if_neg hb]
    set sx := Real.sqrt (x (ax i)) with hsxdef
    set sD := Real.sqrt (Poly6.eval deltaT x) with hsDdef
    rw [hsd]
    have hsx0 : sx ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.ax_pos)
    have hsD0 : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.delta_pos)
    have hUb0 : (ubT i).eval x ≠ 0 := ne_of_gt hUb
    field_simp [hsx0, hsD0, hUb0]
    ring

/-- The `gExpr`-selection at the slot `y2`. -/
private theorem selY2 : gExpr i (slotY2 i) = gExprY2 i := by
  have h1 : slotY2 i ≠ ax i := by fin_cases i <;> decide
  have h2 : slotY2 i ≠ slotP i := by fin_cases i <;> decide
  have h3 : slotY2 i ≠ slotQ1 i := by fin_cases i <;> decide
  have h4 : slotY2 i ≠ slotQ2 i := by fin_cases i <;> decide
  simp [gExpr, gExprNA, h1, h2, h3, h4]

/-- **Second derivative, slot `y2`** (Q-cofactor form). -/
theorem partial2_slotY2 (h : GoodUps i x) (b : Fin 6) :
    partial2 b (slotY2 i) (dihF i) x = (hExprY2 i b).denote x := by
  rw [partial2_gExprDeriv' i x h (slotY2 i) b, selY2]
  have hsd := hsD2 i x h
  have hUb : (0:ℝ) < ubf i x := h.2.2
  by_cases hb : b = ax i
  · simp only [hExprY2, hExprBase, gExprY2, sQ, sdQ, dSQ, iSD, iD2, iD32, dDQ,
      dDjkQ, HExpr.deriv, HExpr.denote, hb, if_true]
    set sx := Real.sqrt (x (ax i)) with hsxdef
    set sD := Real.sqrt (Poly6.eval deltaT x) with hsDdef
    rw [hsd]
    have hsx0 : sx ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.ax_pos)
    have hsD0 : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.delta_pos)
    have hUb0 : (ubT i).eval x ≠ 0 := ne_of_gt hUb
    field_simp [hsx0, hsD0, hUb0]
    ring
  · simp only [hExprY2, hExprBase, gExprY2, sQ, sdQ, dSQ, iSD, iD2, iD32, dDQ,
      dDjkQ, HExpr.deriv, HExpr.denote, if_neg hb]
    set sx := Real.sqrt (x (ax i)) with hsxdef
    set sD := Real.sqrt (Poly6.eval deltaT x) with hsDdef
    rw [hsd]
    have hsx0 : sx ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.ax_pos)
    have hsD0 : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.delta_pos)
    have hUb0 : (ubT i).eval x ≠ 0 := ne_of_gt hUb
    field_simp [hsx0, hsD0, hUb0]
    ring

/-- The `gExpr`-selection at the slot `y3`. -/
private theorem selY3 : gExpr i (slotY3 i) = gExprY3 i := by
  have h1 : slotY3 i ≠ ax i := by fin_cases i <;> decide
  have h2 : slotY3 i ≠ slotP i := by fin_cases i <;> decide
  have h3 : slotY3 i ≠ slotQ1 i := by fin_cases i <;> decide
  have h4 : slotY3 i ≠ slotQ2 i := by fin_cases i <;> decide
  have h5 : slotY3 i ≠ slotY2 i := by fin_cases i <;> decide
  simp [gExpr, gExprNA, h1, h2, h3, h4, h5]

/-- **Second derivative, slot `y3`** (Q-cofactor form). -/
theorem partial2_slotY3 (h : GoodUps i x) (b : Fin 6) :
    partial2 b (slotY3 i) (dihF i) x = (hExprY3 i b).denote x := by
  rw [partial2_gExprDeriv' i x h (slotY3 i) b, selY3]
  have hsd := hsD2 i x h
  have hUa : (0:ℝ) < uaf i x := h.2.1
  by_cases hb : b = ax i
  · simp only [hExprY3, hExprBase, gExprY3, sQ, sdQ, dSQ, iSD, iD2, iD32, dDQ,
      dDjkQ, HExpr.deriv, HExpr.denote, hb, if_true]
    set sx := Real.sqrt (x (ax i)) with hsxdef
    set sD := Real.sqrt (Poly6.eval deltaT x) with hsDdef
    rw [hsd]
    have hsx0 : sx ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.ax_pos)
    have hsD0 : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.delta_pos)
    have hUa0 : (uaT i).eval x ≠ 0 := ne_of_gt hUa
    field_simp [hsx0, hsD0, hUa0]
    ring
  · simp only [hExprY3, hExprBase, gExprY3, sQ, sdQ, dSQ, iSD, iD2, iD32, dDQ,
      dDjkQ, HExpr.deriv, HExpr.denote, if_neg hb]
    set sx := Real.sqrt (x (ax i)) with hsxdef
    set sD := Real.sqrt (Poly6.eval deltaT x) with hsDdef
    rw [hsd]
    have hsx0 : sx ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.ax_pos)
    have hsD0 : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h.delta_pos)
    have hUa0 : (uaT i).eval x ≠ 0 := ne_of_gt hUa
    field_simp [hsx0, hsD0, hUa0]
    ring

/-- **Non-axis Hessian, any slot**: dispatch on the slot. -/
theorem partial2_hExprNA (h : GoodUps i x) (a b : Fin 6) (hne : a ≠ ax i) :
    partial2 b a (dihF i) x = (hExprNA i a b).denote x := by
  rcases slot_cases i a hne with h1 | h1 | h1 | h1 | h1
  · subst h1
    rw [show hExprNA i (slotP i) b = hExprP i b by simp [hExprNA]]
    exact partial2_slotP i x h b
  · subst h1
    rw [show hExprNA i (slotQ1 i) b = hExprQ1 i b by
      simp [hExprNA, show slotQ1 i ≠ slotP i by fin_cases i <;> decide]]
    exact partial2_slotQ1 i x h b
  · subst h1
    rw [show hExprNA i (slotQ2 i) b = hExprQ2 i b by
      simp [hExprNA, show slotQ2 i ≠ slotP i by fin_cases i <;> decide,
        show slotQ2 i ≠ slotQ1 i by fin_cases i <;> decide]]
    exact partial2_slotQ2 i x h b
  · subst h1
    rw [show hExprNA i (slotY2 i) b = hExprY2 i b by
      simp [hExprNA, show slotY2 i ≠ slotP i by fin_cases i <;> decide,
        show slotY2 i ≠ slotQ1 i by fin_cases i <;> decide,
        show slotY2 i ≠ slotQ2 i by fin_cases i <;> decide]]
    exact partial2_slotY2 i x h b
  · subst h1
    rw [show hExprNA i (slotY3 i) b = hExprY3 i b by
      simp [hExprNA, show slotY3 i ≠ slotP i by fin_cases i <;> decide,
        show slotY3 i ≠ slotQ1 i by fin_cases i <;> decide,
        show slotY3 i ≠ slotQ2 i by fin_cases i <;> decide,
        show slotY3 i ≠ slotY2 i by fin_cases i <;> decide]]
    exact partial2_slotY3 i x h b

end Massage

#print axioms partial2_slotP

end Hess829
end Kepler.Text.TaylorSecond
