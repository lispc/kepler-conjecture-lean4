/-
Kepler.Text.TaylorCert.Check — lane `taylor-cert-checker-w1` (2026-12-02).

**`tmCheck` (data-level local arithmetic) and `tmCheck_sound` (semantics).**

`tmCheck` replays the certificate's expression chain in exact `QR`/`QI`
arithmetic and checks four data facts:

1. the box is valid (`lo ≤ hi` in every coordinate);
2. the remainder interval is non-empty;
3. the declared lower bound `lb` is at most the chain's computed lower
   endpoint;
4. `0 < lb`.

`tmCheck_sound` is the semantic theorem: if the generator's `Valid` statement
holds (centre derivatives enclosed, Taylor remainder inside `rem`), a passing
`tmCheck` proves `0 < f x` on the whole box.  `Valid` is a hypothesis; the
checker never sees `f`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.Data

namespace Kepler.Text.TaylorCert

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_le toQ_lt toQ_dZero)

set_option autoImplicit false

/-- A leaf certificate: box, Taylor data, and the declared lower bound. -/
structure Cert (n : Nat) where
  box : Box n
  data : TaylorData n
  /-- The generator's declared lower bound for `f` on the box (the chain's
  conclusion). -/
  lb : QR
  deriving Repr

/-- The certificate's final interval: the Taylor expression plus the remainder
interval, evaluated exactly. -/
def finalI {n : Nat} (cert : Cert n) : QI :=
  Expr.eval (cert.data.env cert.box)
    (Expr.add cert.data.taylorExpr (Expr.atom .rem))

/-- **The local arithmetic checker.**  Exact, kernel-reducible, no `f`. -/
def tmCheck {n : Nat} (cert : Cert n) : Bool :=
  cert.box.check &&
  (cert.data.rem.lo).le (cert.data.rem.hi) &&
  (cert.lb).le (finalI cert).lo &&
  dZero.lt cert.lb

/-- **`tmCheck_sound`.**  A passing certificate plus the generator's semantic
`Valid` statement proves `f > 0` on the box. -/
theorem tmCheck_sound {n : Nat} {f : (Fin n → ℝ) → ℝ} {cert : Cert n}
    (hV : TaylorData.Valid f cert.box cert.data)
    (hck : tmCheck cert = true) :
    ∀ x ∈ cert.box.toSet, 0 < f x := by
  -- Decode the data check.
  unfold tmCheck at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨⟨hbox, hrem⟩, hlb⟩, hpos⟩ := hck
  have hremQ : (cert.data.rem.lo).toQ ≤ (cert.data.rem.hi).toQ :=
    (toQ_le _ _).mp hrem
  have hlbQ : cert.lb.toQ ≤ (finalI cert).lo.toQ :=
    (toQ_le _ _).mp hlb
  have hposQ : 0 < cert.lb.toQ := by
    have h := (toQ_lt dZero cert.lb).mp hpos
    rwa [toQ_dZero] at h
  -- Pointwise semantic assignment for the certificate atoms.
  intro x hx
  let σ : Atom n → ℝ := fun a =>
    match a with
    | .val => f cert.data.cR
    | .grad i => partial1 i f cert.data.cR
    | .coord i => x i
    | .hess i j => partial2 j i f cert.data.cR
    | .rem => f x - cert.data.taylor2 f x
  have hσ : ∀ a, ((cert.data.env cert.box) a).toQI.mem (σ a) := by
    intro a
    match a with
    | .val => exact hV.val_mem
    | .grad i => exact hV.grad_mem i
    | .coord i => exact hx i
    | .hess i j => exact hV.hess_mem i j
    | .rem => exact hV.rem_mem x hx
  have hE := Expr.eval_sound (env := cert.data.env cert.box) (σ := σ) hσ
    (Expr.add cert.data.taylorExpr (Expr.atom .rem))
  have hsem : (Expr.Sem σ (Expr.add cert.data.taylorExpr (Expr.atom .rem))) = f x := by
    simp only [Expr.Sem]
    rw [TaylorData.Sem_taylorExpr cert.data f x σ rfl (fun i => rfl) (fun i => rfl)
      (fun i j => rfl)]
    show cert.data.taylor2 f x + (f x - cert.data.taylor2 f x) = f x
    ring
  rw [hsem] at hE
  -- `hE : (finalI cert).toQI.mem (f x)`, hence `lb ≤ final.lo ≤ f x`.
  have h1 : (0 : ℝ) < (cert.lb.toQ : ℝ) := by exact_mod_cast hposQ
  have h2 : (cert.lb.toQ : ℝ) ≤ ((finalI cert).lo.toQ : ℝ) := by exact_mod_cast hlbQ
  have h3 : (((finalI cert).lo.toQ : ℚ) : ℝ) ≤ f x := hE.1
  linarith

/-- The data-level part of a passing check, exported for generators and toys. -/
theorem tmCheck_holds {n : Nat} {cert : Cert n} (hck : tmCheck cert = true) :
    cert.box.valid ∧ 0 < cert.lb.toQ ∧
      cert.lb.toQ ≤ (finalI cert).lo.toQ := by
  unfold tmCheck at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨⟨hbox, _hrem⟩, hlb⟩, hpos⟩ := hck
  refine ⟨(Box.check_eq_true).mp hbox, ?_, (toQ_le _ _).mp hlb⟩
  have h := (toQ_lt dZero cert.lb).mp hpos
  rwa [toQ_dZero] at h

/-! ## Axiom audit -/

#print axioms tmCheck_sound
#print axioms tmCheck_holds

end Kepler.Text.TaylorCert
