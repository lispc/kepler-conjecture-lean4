/-
Kepler.Text.TaylorSecond.Hess829.AsmG — lane `829-hessian-lean-w1` (2026-12-03).

The f2 gradient assembly (L-M4.9 first order at a point): the rho ASTs and
the enclosure of `∂_j f2` from the piece enclosures (`hEval` of the rho/g
ASTs plus a dih enclosure), mirroring the `g` loop of `m4b_f2_upper` /
`check_leaf` in `scripts/export_leaf.py`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.HEval

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## The rho ASTs -/

/-- `ρ(x_{y1})` AST. -/
def rhoQ (i : Fin 3) : HExpr :=
  .add (.const 1) (.mul (.mul .c1 (.sub (sQ i) (.const 2))) (.const (25/13)))

/-- `ρ'(x_{y1})` AST. -/
def drhoQ (i : Fin 3) : HExpr :=
  .mul (.mul .c1 (.const (25/13))) (.inv (.mul (.const 2) (sQ i)))

/-- `ρ''(x_{y1})` AST. -/
def drho2Q (i : Fin 3) : HExpr :=
  .mul (.neg (.mul .c1 (.const (25/13))))
    (.inv (.mul (.const 4) (.mul (.xvar (ax i)) (sQ i))))

theorem rhoQ_denote (i : Fin 3) (x : Fin 6 → ℝ) :
    (rhoQ i).denote x = rhoF (x (ax i)) := by
  simp only [rhoQ, HExpr.denote, sQ, HExpr.denote, rhoF]
  push_cast
  ring

theorem drhoQ_denote (i : Fin 3) (x : Fin 6 → ℝ) :
    (drhoQ i).denote x = drhoF (x (ax i)) := by
  simp only [drhoQ, HExpr.denote, sQ]
  simp only [drhoF, mul_inv]
  push_cast
  ring

theorem drho2Q_denote (i : Fin 3) (x : Fin 6 → ℝ) :
    (drho2Q i).denote x = drho2F (x (ax i)) := by
  simp only [drho2Q, HExpr.denote, sQ]
  simp only [drho2F, mul_inv]
  push_cast
  ring

/-! ## The g2 assembly -/

/-- The per-rotation summand enclosure: `ρ_i·G_ij + [j = y1_i]·ρ'_i·dih_i`. -/
def g2Term (bx : QBox) (i : Fin 3) (j : Fin 6) (dihv : QI) (brs : List QI) :
    Option QI :=
  match hEval bx (rhoQ i) brs with
  | none => none
  | some R =>
    match hEval bx (gExpr i j) brs with
    | none => none
    | some G =>
      if j = ax i then
        match hEval bx (drhoQ i) brs with
        | none => none
        | some DR => some (qadd (qmul R G) (qmul DR dihv))
      else some (qmul R G)

/-- The g2 enclosure: `−Σ_i g2Term_i` (mirror of the `g` loop). -/
def g2Encl (bx : QBox) (j : Fin 6) (dihv : Fin 3 → QI) (brs : List QI) :
    Option QI :=
  match g2Term bx 0 j (dihv 0) brs with
  | none => none
  | some T0 =>
    match g2Term bx 1 j (dihv 1) brs with
    | none => none
    | some T1 =>
      match g2Term bx 2 j (dihv 2) brs with
      | none => none
      | some T2 => some (qneg (qadd (qadd T0 T1) T2))

theorem g2Term_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    {x : Fin 6 → ℝ} (i : Fin 3) (j : Fin 6) (dihv V : QI) (brs : List QI)
    (hdih : dihv.toQI.mem (dihF i x))
    (h : g2Term bx i j dihv brs = some V)
    (hx : x ∈ bx.set) (hgu : GoodUps i x) :
    V.toQI.mem (rhoF (x (ax i)) * partial1 j (dihF i) x
      + (if j = ax i then drhoF (x (ax i)) * dihF i x else 0)) := by
  simp only [g2Term] at h
  split at h
  · exact absurd h (by simp)
  · rename_i R hR
    split at h
    · exact absurd h (by simp)
    · rename_i G hG
      have hRm : R.toQI.mem (rhoF (x (ax i))) := by
        have h := hEval_sound bx hpos hne (rhoQ i) brs R hR hx
        rwa [rhoQ_denote] at h
      have hGm : G.toQI.mem (partial1 j (dihF i) x) := by
        have h := hEval_sound bx hpos hne (gExpr i j) brs G hG hx
        rwa [← partial1_gExpr x i hgu j] at h
      by_cases hji : j = ax i
      · rw [if_pos hji] at h
        split at h
        · exact absurd h (by simp)
        · rename_i DR hDR
          obtain rfl := Option.some_injective _ h
          have hDRm : DR.toQI.mem (drhoF (x (ax i))) := by
            have h := hEval_sound bx hpos hne (drhoQ i) brs DR hDR hx
            rwa [drhoQ_denote] at h
          rw [if_pos hji]
          exact mem_qadd (mem_qmul hRm hGm) (mem_qmul hDRm hdih)
      · rw [if_neg hji] at h
        obtain rfl := Option.some_injective _ h
        rw [if_neg hji]
        have hgoal : rhoF (x (ax i)) * partial1 j (dihF i) x + 0
            = rhoF (x (ax i)) * partial1 j (dihF i) x := by ring
        rw [hgoal]
        exact mem_qmul hRm hGm

theorem g2Encl_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    {x : Fin 6 → ℝ} (j : Fin 6) (dihv : Fin 3 → QI) (V : QI) (brs : List QI)
    (hdih : ∀ i, (dihv i).toQI.mem (dihF i x))
    (h : g2Encl bx j dihv brs = some V)
    (hx : x ∈ bx.set) (hAll : GoodAll x) :
    V.toQI.mem (partial1 j f2F x) := by
  simp only [g2Encl] at h
  split at h
  · exact absurd h (by simp)
  · rename_i T0 h0
    split at h
    · exact absurd h (by simp)
    · rename_i T1 h1
      split at h
      · exact absurd h (by simp)
      · rename_i T2 h2
        obtain rfl := Option.some_injective _ h
        have hT0 := g2Term_sound bx hpos hne 0 j (dihv 0) T0 brs (hdih 0) h0 hx hAll.1
        have hT1 := g2Term_sound bx hpos hne 1 j (dihv 1) T1 brs (hdih 1) h1 hx hAll.2.1
        have hT2 := g2Term_sound bx hpos hne 2 j (dihv 2) T2 brs (hdih 2) h2 hx hAll.2.2
        have hm := mem_qneg (mem_qadd (mem_qadd hT0 hT1) hT2)
        rw [partial1_f2F x hAll j]
        exact hm

#print axioms g2Encl_sound

end Hess829
end Kepler.Text.TaylorSecond
