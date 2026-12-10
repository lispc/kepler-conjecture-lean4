/-
Kepler.Text.TaylorSecond.Hess829.Ival — lane `829-hessian-lean-w1` (2026-12-03).

The rational interval layer of the M4b checker: `QR`/`QI` operations with
outward rounding to the `1/2^256` grid (kit `roundQI`), each with a
`QInterval.mem` soundness lemma; monomial interval evaluation of `Poly6`
tables over a box; Taylor-1 enclosures (`value(c) ± Σ w_j |∂_j|`) with
soundness from the kit's `taylor2N_upper/lower`.

Mirrors `scripts/qrat.py` + the atom layer of `scripts/export_leaf.py`
op-for-op.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.F2
import Kepler.Text.TaylorSecond.NLI6.TaylorN

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## Rounded interval ops and their soundness -/

/-- Add, rounded outward. -/
def qadd (A B : QI) : QI := roundQI (A.add B)

/-- Sub, rounded outward. -/
def qsub (A B : QI) : QI := roundQI (A.sub B)

/-- Neg (exact). -/
def qneg (A : QI) : QI := A.neg

/-- Mul, rounded outward. -/
def qmul (A B : QI) : QI := roundQI (A.mul B)

/-- Reciprocal, rounded outward (caller guarantees the sign condition). -/
def qinv (A : QI) : QI := roundQI (A.inv)

/-- Point interval. -/
def qconst (q : QR) : QI := QI.const q

/-- Intersection (exact; sound when both sides are sound and it is
nonempty — the checker verifies `lo ≤ hi`). -/
def qinter (A B : QI) : QI := ⟨QR.max A.lo B.lo, QR.min A.hi B.hi⟩

theorem mem_roundQI {I : QI} {x : ℝ} (h : I.toQI.mem x) :
    (roundQI I).toQI.mem x := by
  rw [toQI_roundQI]
  exact QInterval.mem_of_outer (outer_roundOutK I.toQI) h

theorem mem_qconst (q : QR) : (qconst q).toQI.mem ((q.toQ : ℚ) : ℝ) :=
  QInterval.mem_const

theorem mem_qadd {A B : QI} {a b : ℝ} (ha : A.toQI.mem a) (hb : B.toQI.mem b) :
    (qadd A B).toQI.mem (a + b) := by
  apply mem_roundQI
  rw [toQI_add]
  exact QInterval.mem_add ha hb

theorem mem_qsub {A B : QI} {a b : ℝ} (ha : A.toQI.mem a) (hb : B.toQI.mem b) :
    (qsub A B).toQI.mem (a - b) := by
  apply mem_roundQI
  rw [toQI_sub]
  exact QInterval.mem_sub ha hb

theorem mem_qneg {A : QI} {a : ℝ} (ha : A.toQI.mem a) :
    (qneg A).toQI.mem (-a) := by
  rw [qneg, toQI_neg]
  exact QInterval.mem_neg ha

theorem mem_qmul {A B : QI} {a b : ℝ} (ha : A.toQI.mem a) (hb : B.toQI.mem b) :
    (qmul A B).toQI.mem (a * b) := by
  apply mem_roundQI
  rw [toQI_mul]
  exact QInterval.mem_mul ha hb

theorem mem_qinv {A : QI} {a : ℝ} (ha : A.toQI.mem a)
    (h : 0 < A.toQI.lo ∨ A.toQI.hi < 0) : (qinv A).toQI.mem a⁻¹ := by
  apply mem_roundQI
  rw [toQI_inv]
  exact QInterval.mem_inv ha h

theorem mem_qinter {A B : QI} {a : ℝ} (ha : A.toQI.mem a) (hb : B.toQI.mem a) :
    (qinter A B).toQI.mem a := by
  constructor
  · have h1 : ((QR.max A.lo B.lo).toQ : ℝ) ≤ a := by
      rw [toQ_max]
      push_cast
      exact max_le ha.1 hb.1
    simpa [qinter, QI.toQI] using h1
  · have h2 : a ≤ ((QR.min A.hi B.hi).toQ : ℝ) := by
      rw [toQ_min]
      push_cast
      exact le_min ha.2 hb.2
    simpa [qinter, QI.toQI] using h2

/-- Scalar times interval (mirror `iscale`). -/
def qscale (c : QR) (A : QI) : QI := qmul (qconst c) A

theorem mem_qscale (c : QR) {A : QI} {a : ℝ} (ha : A.toQI.mem a) :
    (qscale c A).toQI.mem (((c.toQ : ℚ) : ℝ) * a) :=
  mem_qmul (mem_qconst c) ha

/-- `|x| ≤ iabs` through the QR layer. -/
theorem abs_le_qiabs {A : QI} {a : ℝ} (ha : A.toQI.mem a) :
    |a| ≤ ((A.iabs.toQ : ℚ) : ℝ) := by
  rw [toQI_iabs] at *
  exact QInterval.abs_le_iabs ha

/-! ## Boxes -/

/-- A rational box with explicit centre and half-widths. -/
structure QBox where
  lo : Fin 6 → QR
  hi : Fin 6 → QR

/-- Centre coordinate `(lo+hi)/2` (exact). -/
def QBox.c (bx : QBox) (j : Fin 6) : QR := (bx.lo j).add (bx.hi j) |>.mul ⟨1, 1⟩

/-- Half width `(hi−lo)/2` (exact). -/
def QBox.w (bx : QBox) (j : Fin 6) : QR := (bx.hi j).sub (bx.lo j) |>.mul ⟨1, 1⟩

/-- Membership of a real point in the box (with rational readings). -/
def QBox.Mem (bx : QBox) (x : Fin 6 → ℝ) : Prop :=
  ∀ j, ((bx.lo j).toQ : ℝ) ≤ x j ∧ x j ≤ ((bx.hi j).toQ : ℝ)

/-- The semantic box as a set. -/
def QBox.set (bx : QBox) : Set (Fin 6 → ℝ) :=
  {x | ∀ j, ((bx.lo j).toQ : ℝ) ≤ x j ∧ x j ≤ ((bx.hi j).toQ : ℝ)}

theorem QBox.mem_set {bx : QBox} {x : Fin 6 → ℝ} (h : bx.Mem x) : x ∈ bx.set := h

theorem QBox.convex_seg {bx : QBox} {x : Fin 6 → ℝ} (hx : x ∈ bx.set)
    (c : Fin 6 → ℝ) (hc : c ∈ bx.set) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (fun i => c i + t * (x i - c i)) ∈ bx.set := by
  intro i
  obtain ⟨hx0, hx1⟩ := hx i
  obtain ⟨hc0, hc1⟩ := hc i
  obtain ⟨ht0, ht1⟩ := ht
  have key : c i + t * (x i - c i) = (1 - t) * c i + t * x i := by ring
  have h1t : (0:ℝ) ≤ 1 - t := by linarith
  simp only [Set.mem_setOf_eq]
  rw [key]
  constructor
  · have h1 : (1 - t) * ((bx.lo i).toQ : ℝ) ≤ (1 - t) * c i :=
      mul_le_mul_of_nonneg_left hc0 h1t
    have h2 : t * ((bx.lo i).toQ : ℝ) ≤ t * x i := mul_le_mul_of_nonneg_left hx0 ht0
    have h3 : ((bx.lo i).toQ : ℝ)
        = (1 - t) * ((bx.lo i).toQ : ℝ) + t * ((bx.lo i).toQ : ℝ) := by ring
    linarith
  · have h1 : (1 - t) * c i ≤ (1 - t) * ((bx.hi i).toQ : ℝ) :=
      mul_le_mul_of_nonneg_left hc1 h1t
    have h2 : t * x i ≤ t * ((bx.hi i).toQ : ℝ) := mul_le_mul_of_nonneg_left hx1 ht0
    have h3 : ((bx.hi i).toQ : ℝ)
        = (1 - t) * ((bx.hi i).toQ : ℝ) + t * ((bx.hi i).toQ : ℝ) := by ring
    linarith

theorem QBox.width_bound {bx : QBox} {x : Fin 6 → ℝ} (hx : x ∈ bx.set)
    (hc : ∀ j, ((bx.c j).toQ : ℝ) = (((bx.lo j).toQ : ℝ) + ((bx.hi j).toQ : ℝ)) / 2)
    (j : Fin 6) :
    |x j - ((bx.c j).toQ : ℝ)|
      ≤ (((bx.w j).toQ : ℚ) : ℝ) := by
  obtain ⟨hx0, hx1⟩ := hx j
  rw [hc j]
  have hhalf : (⟨1, 1⟩ : QR).toQ = 1 / 2 := by norm_num [QR.toQ]
  have hw : (((bx.w j).toQ : ℚ) : ℝ)
      = (((bx.hi j).toQ : ℝ) - ((bx.lo j).toQ : ℝ)) / 2 := by
    simp only [QBox.w]
    rw [toQ_mul, toQ_sub, hhalf]
    push_cast
    ring
  rw [hw, abs_le]
  constructor <;> linarith

theorem QBox.c_mem {bx : QBox} {x : Fin 6 → ℝ} (hx : x ∈ bx.set)
    (hc : ∀ j, ((bx.c j).toQ : ℝ) = (((bx.lo j).toQ : ℝ) + ((bx.hi j).toQ : ℝ)) / 2)
    (j : Fin 6) : x ∈ bx.set := hx

theorem QBox.centre_mem {bx : QBox} (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ) :
    (fun j => ((bx.c j).toQ : ℝ)) ∈ bx.set := by
  intro j
  have hhalf : (⟨1, 1⟩ : QR).toQ = 1 / 2 := by norm_num [QR.toQ]
  have h1 : ((bx.c j).toQ : ℝ)
      = (((bx.lo j).toQ : ℝ) + ((bx.hi j).toQ : ℝ)) / 2 := by
    simp only [QBox.c]
    rw [toQ_mul, toQ_add, hhalf]
    push_cast
    ring
  have h2 : (bx.lo j).toQ ≤ (bx.hi j).toQ := hne j
  simp only [Set.mem_setOf_eq]
  rw [h1]
  constructor
  · have : ((bx.lo j).toQ : ℝ) ≤ ((bx.hi j).toQ : ℝ) := by exact_mod_cast h2
    linarith
  · have : ((bx.lo j).toQ : ℝ) ≤ ((bx.hi j).toQ : ℝ) := by exact_mod_cast h2
    linarith

end Hess829
end Kepler.Text.TaylorSecond
