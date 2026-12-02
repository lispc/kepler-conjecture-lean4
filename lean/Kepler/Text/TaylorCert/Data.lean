/-
Kepler.Text.TaylorCert.Data — lane `taylor-cert-checker-w1` (2026-12-02).

**Order-2 point-centre Taylor data and its expression form.**

* `Atom n` is the leaf vocabulary of the certificate: the centre value `v`, the
  centre gradient `g i`, the box coordinate `coord i`, the centre Hessian
  `h i j`, and the remainder `rem`.
* `TaylorData n` is the generator's data: centre `c` (exact rational), point
  enclosures `v / g / h`, and the remainder interval `rem`.
* `taylorExpr` is the polynomial part of the certificate as an `Expr`: the
  order-2 point-centre Taylor polynomial
  `v + Σ gᵢ (xᵢ-cᵢ) + ½ Σ Σ hᵢⱼ (xᵢ-cᵢ)(xⱼ-cⱼ)`.
* `taylor2` is the real-valued Taylor polynomial with the *true* derivatives;
  `Valid` is the semantic bridge between the two (a hypothesis, never built by
  the checker).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.Box
import Mathlib.Data.List.Basic

namespace Kepler.Text.TaylorCert

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dHalf toQ_dHalf)

set_option autoImplicit false

/-- Leaf vocabulary of an order-2 Taylor certificate. -/
inductive Atom (n : Nat) where
  | val : Atom n
  | grad (i : Fin n) : Atom n
  | coord (i : Fin n) : Atom n
  | hess (i j : Fin n) : Atom n
  | rem : Atom n
  deriving Repr, DecidableEq

/-- The generator's leaf data: centre, centre value enclosure, centre gradient
enclosures, centre Hessian enclosures, remainder interval. -/
structure TaylorData (n : Nat) where
  c : Fin n → QR
  v : QI
  g : Fin n → QI
  h : Fin n → Fin n → QI
  rem : QI
  deriving Repr

namespace TaylorData

variable {n : Nat}

/-- The centre as a real point. -/
def cR (d : TaylorData n) : Fin n → ℝ := fun i => (d.c i).toQ

/-- The real order-2 Taylor polynomial at the centre with the true derivatives
(all sums are `List` folds, mirroring `taylorExpr` exactly). -/
noncomputable def taylor2 (d : TaylorData n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  f d.cR
  + ((List.finRange n).map (fun i => partial1 i f d.cR * (x i - d.cR i))).sum
  + (1 / 2) * ((List.finRange n).flatMap (fun i =>
      (List.finRange n).map (fun j =>
        partial2 j i f d.cR * ((x i - d.cR i) * (x j - d.cR j))))).sum

/-- The centred coordinate `xᵢ - cᵢ` as an expression. -/
def hDelta (d : TaylorData n) (i : Fin n) : Expr (Atom n) :=
  Expr.sub (Expr.atom (.coord i)) (Expr.const (d.c i))

/-- One linear term `gᵢ (xᵢ - cᵢ)`. -/
def linTerm (d : TaylorData n) (i : Fin n) : Expr (Atom n) :=
  Expr.mul (Expr.atom (.grad i)) (d.hDelta i)

/-- One Hessian term `hᵢⱼ (xᵢ - cᵢ)(xⱼ - cⱼ)`. -/
def hessTerm (d : TaylorData n) (i j : Fin n) : Expr (Atom n) :=
  Expr.mul (Expr.atom (.hess i j)) (Expr.mul (d.hDelta i) (d.hDelta j))

/-- The order-2 point-centre Taylor polynomial as the certificate's expression
chain.  The list order matches `taylor2`. -/
def taylorExpr (d : TaylorData n) : Expr (Atom n) :=
  Expr.add (Expr.atom .val)
    (Expr.add
      (Expr.sumE ((List.finRange n).map (fun i => d.linTerm i)))
      (Expr.scale dHalf
        (Expr.sumE ((List.finRange n).flatMap (fun i =>
          (List.finRange n).map (fun j => d.hessTerm i j))))))

/-- Atom enclosure assignment for a box: coordinates get the box interval,
everything else gets the certificate's interval. -/
def env (d : TaylorData n) (B : Box n) : Atom n → QI
  | .val => d.v
  | .grad i => d.g i
  | .coord i => ⟨B.lo i, B.hi i⟩
  | .hess i j => d.h i j
  | .rem => d.rem

section Semantics

variable (d : TaylorData n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
  (σ : Atom n → ℝ)

/-- `hDelta` semantics. -/
theorem Sem_hDelta (hx : ∀ i, σ (.coord i) = x i) (i : Fin n) :
    (d.hDelta i).Sem σ = x i - d.cR i := by
  simp only [hDelta, Expr.Sem, hx i, cR]

/-- `linTerm` semantics. -/
theorem Sem_linTerm (hx : ∀ i, σ (.coord i) = x i) (i : Fin n) :
    (d.linTerm i).Sem σ = σ (.grad i) * (x i - d.cR i) := by
  simp only [linTerm, Expr.Sem, Sem_hDelta d x σ hx i]

/-- `hessTerm` semantics. -/
theorem Sem_hessTerm (hx : ∀ i, σ (.coord i) = x i) (i j : Fin n) :
    (d.hessTerm i j).Sem σ
      = σ (.hess i j) * ((x i - d.cR i) * (x j - d.cR j)) := by
  simp only [hessTerm, Expr.Sem, Sem_hDelta d x σ hx i, Sem_hDelta d x σ hx j]

/-- **The expression chain denotes the Taylor polynomial.** -/
theorem Sem_taylorExpr
    (hv : σ .val = f d.cR)
    (hg : ∀ i, σ (.grad i) = partial1 i f d.cR)
    (hx : ∀ i, σ (.coord i) = x i)
    (hh : ∀ i j, σ (.hess i j) = partial2 j i f d.cR) :
    (d.taylorExpr).Sem σ = d.taylor2 f x := by
  simp only [taylorExpr, taylor2, Expr.Sem, Expr.Sem_sumE, hv, hg, toQ_dHalf]
  have hlin : (List.map (Expr.Sem σ) (List.map (fun i => d.linTerm i) (List.finRange n))).sum
      = (List.map (fun i => partial1 i f d.cR * (x i - d.cR i)) (List.finRange n)).sum := by
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Sem_linTerm d x σ hx i, hg i]
  have hhess : (List.map (Expr.Sem σ)
        (List.flatMap (fun i => List.map (fun j => d.hessTerm i j) (List.finRange n))
          (List.finRange n))).sum
      = (List.flatMap (fun i =>
          List.map (fun j => partial2 j i f d.cR * ((x i - d.cR i) * (x j - d.cR j)))
            (List.finRange n)) (List.finRange n)).sum := by
    congr 1
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Sem_hessTerm d x σ hx i j, hh i j]
  rw [hlin, hhess]
  push_cast
  ring

end Semantics

/-- **Semantic bridge (generator declaration, not checked).**  `f` has the
centre data the certificate claims and, on the whole box, the order-2 Taylor
polynomial differs from `f` by a value inside the remainder interval.

Every field is an obligation of the Phase 1 pilot / generator, never of
`tmCheck`: the checker only sees `TaylorData`. -/
structure Valid (f : (Fin n → ℝ) → ℝ) (B : Box n) (d : TaylorData n) : Prop where
  /-- The Taylor centre lies in the box. -/
  center_mem : ∀ i, (B.lo i).toQ ≤ (d.c i).toQ ∧ (d.c i).toQ ≤ (B.hi i).toQ
  /-- The value enclosure contains `f c`. -/
  val_mem : d.v.toQI.mem (f d.cR)
  /-- The gradient enclosures contain the true centre partials. -/
  grad_mem : ∀ i, (d.g i).toQI.mem (partial1 i f d.cR)
  /-- The Hessian enclosures contain the true centre second partials. -/
  hess_mem : ∀ i j, (d.h i j).toQI.mem (partial2 j i f d.cR)
  /-- The remainder interval contains `f x - T₂(x)` on the box. -/
  rem_mem : ∀ x ∈ B.toSet, d.rem.toQI.mem (f x - d.taylor2 f x)

end TaylorData

end Kepler.Text.TaylorCert
