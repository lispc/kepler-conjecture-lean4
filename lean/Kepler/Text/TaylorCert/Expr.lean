/-
Kepler.Text.TaylorCert.Expr — lane `taylor-cert-checker-w1` (2026-12-02).

**Minimal polynomial-expression language for TaylorCert.**

The checker must not depend on the concrete function `f`: a certificate carries
a polynomial part as an `Expr` over abstract atoms, an interval enclosure for
each atom, and the checker only replays exact interval arithmetic on that tree.
`Expr.Sem` is the real-valued semantics of the same tree; `Expr.eval_sound` is
the one semantic lemma that connects the two.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Wt0W.Wt0JetKit

namespace Kepler.Text.TaylorCert

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_dZero toQI_add toQI_sub
  toQI_mul toQI_neg toQI_const)

set_option autoImplicit false

/-- A polynomial expression over an abstract atom type `α`:
atoms (leaves), exact rational constants, and the ring operations.
`scale q a` is `q * a` with an exact rational coefficient (a point interval in
the data layer, exact multiplication in the semantics). -/
inductive Expr (α : Type) where
  | atom (a : α)
  | const (q : QR)
  | add (a b : Expr α)
  | sub (a b : Expr α)
  | mul (a b : Expr α)
  | neg (a : Expr α)
  | scale (q : QR) (a : Expr α)
  deriving Repr, DecidableEq

namespace Expr

variable {α : Type}

/-- Interval evaluation: exact `QI` arithmetic, no rounding.  The result is
the per-node "bound" of the local arithmetic chain: the root's lower endpoint
is the certificate's conclusion. -/
def eval (env : α → QI) : Expr α → QI
  | atom a => env a
  | const q => QI.const q
  | add a b => (eval env a).add (eval env b)
  | sub a b => (eval env a).sub (eval env b)
  | mul a b => (eval env a).mul (eval env b)
  | neg a => (eval env a).neg
  | scale q a => (QI.const q).mul (eval env a)

/-- Real semantics: atoms take real values (a generator never supplies these;
they exist only in the soundness proof). -/
def Sem (σ : α → ℝ) : Expr α → ℝ
  | atom a => σ a
  | const q => (q.toQ : ℝ)
  | add a b => Sem σ a + Sem σ b
  | sub a b => Sem σ a - Sem σ b
  | mul a b => Sem σ a * Sem σ b
  | neg a => -(Sem σ a)
  | scale q a => (q.toQ : ℝ) * Sem σ a

/-- **Interval-evaluation soundness.**  If every atom's real value lies in its
enclosure, the exact interval evaluation contains the real semantics. -/
theorem eval_sound {env : α → QI} {σ : α → ℝ}
    (h : ∀ a, (env a).toQI.mem (σ a)) :
    ∀ e : Expr α, (eval env e).toQI.mem (Sem σ e)
  | atom a => h a
  | const q => QInterval.mem_const
  | add a b => by
      show ((eval env a).add (eval env b)).toQI.mem _
      rw [toQI_add]
      exact QInterval.mem_add (eval_sound h a) (eval_sound h b)
  | sub a b => by
      show ((eval env a).sub (eval env b)).toQI.mem _
      rw [toQI_sub]
      exact QInterval.mem_sub (eval_sound h a) (eval_sound h b)
  | mul a b => by
      show ((eval env a).mul (eval env b)).toQI.mem _
      rw [toQI_mul]
      exact QInterval.mem_mul (eval_sound h a) (eval_sound h b)
  | neg a => by
      show ((eval env a).neg).toQI.mem _
      rw [toQI_neg]
      exact QInterval.mem_neg (eval_sound h a)
  | scale q a => by
      show ((QI.const q).mul (eval env a)).toQI.mem _
      rw [toQI_mul, toQI_const]
      exact QInterval.mem_mul QInterval.mem_const (eval_sound h a)

/-- Right fold of a list of expressions into an `add` chain ending at `0`.
This is the list form of the certificate's scalar chain. -/
def sumE : List (Expr α) → Expr α
  | [] => const dZero
  | a :: l => add a (sumE l)

/-- The semantics of `sumE` is the real sum. -/
theorem Sem_sumE (σ : α → ℝ) :
    ∀ l : List (Expr α), (sumE l).Sem σ = (l.map (Sem σ)).sum
  | [] => by
      show ((const dZero).Sem σ) = ([] : List ℝ).sum
      rw [List.sum_nil]
      show (dZero.toQ : ℝ) = 0
      rw [toQ_dZero]
      norm_num
  | a :: l => by
      show a.Sem σ + (sumE l).Sem σ = (a.Sem σ :: l.map (Sem σ)).sum
      rw [Sem_sumE σ l]
      rfl

end Expr

end Kepler.Text.TaylorCert
