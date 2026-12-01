/-
Kepler.Nli.Core.SignCert — the minimal interval/sign certificate interface
(lane `nli-signcert-smoke-w1`).

## Why

The twelve V4 concavity pieces of the QITNPEA first wave
(`Kepler/Nli/Kernels/Gamma4/Gamma4ConcavePieces.lean`, theorems
`g4cp_piece_*`) each carry one residual hypothesis

  `hcurv : ∀ t ∈ Ioo lo hi, g4cpCurv_k … t L ≤ 0`,

a *sign* obligation on a closed-form expression over a box.  This module is
the smallest interface that such an obligation (and any other `f ≤ 0` on an
open interval) can be handed to, so that numeric certificates — kernel
`decide` over `Kepler.Interval.IExpr`, `nlinarith`, or a hand computation —
all produce the *same* object and compose.

## Contents

* `IntervalCert f lo hi`: an enclosure `f '' (lo,hi) ⊆ [lo', hi']` whose upper
  end is `≤ 0`.
* `SignCert f lo hi`: the conclusion `∀ x ∈ (lo,hi), f x ≤ 0`.
* `SignCert.ofInterval` — the derived sign certificate;
* `SignCert.weaken` / `SignCert.mono` — interval widening and pointwise
  domination (both directions of reuse);
* `SignCert.glue` — two overlapping certificates cover the union (this is how
  a subdivided numeric certificate is reassembled; the overlap is what makes
  the shared endpoint need no continuity hypothesis);
* `SignCert.const_nonpos`, `SignCert.add` — the two algebraic closure steps
  used by the smoke instance;
* a toy instance on `fun t => -(t-3)^2` over `(2,4)`.

No `axiom` / `sorry` / `admit` / `native_decide`; audited at the tail.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

set_option autoImplicit false

namespace Kepler.Nli.Core

/-- **Interval certificate.**  `f` maps the open interval `(lo, hi)` into the
closed interval `[lo', hi']`, and `hi' ≤ 0`. -/
structure IntervalCert (f : ℝ → ℝ) (lo hi : ℝ) where
  /-- Lower end of the enclosing interval. -/
  lo' : ℝ
  /-- Upper end of the enclosing interval. -/
  hi' : ℝ
  /-- The enclosure: every value of `f` on `(lo,hi)` lies in `[lo',hi']`. -/
  mem : ∀ x ∈ Set.Ioo lo hi, f x ∈ Set.Icc lo' hi'
  /-- The sign: the enclosure ends at or below zero. -/
  nonpos : hi' ≤ 0

/-- **Sign certificate.**  `f ≤ 0` on the open interval `(lo, hi)`. -/
structure SignCert (f : ℝ → ℝ) (lo hi : ℝ) : Prop where
  /-- The pointwise sign. -/
  nonpos : ∀ x ∈ Set.Ioo lo hi, f x ≤ 0

namespace SignCert

variable {f g : ℝ → ℝ} {a b c lo hi lo' hi' b' : ℝ}

/-- An interval certificate yields a sign certificate. -/
theorem ofInterval (h : IntervalCert f lo hi) : SignCert f lo hi :=
  ⟨fun x hx => (h.mem x hx).2.trans h.nonpos⟩

/-- Widening the interval keeps the sign (`lo' ≤ lo`, `hi ≤ hi'`). -/
theorem weaken (h : SignCert f lo' hi') (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    SignCert f lo hi :=
  ⟨fun x hx => h.nonpos x ⟨hl.trans_lt hx.1, hx.2.trans_le hh⟩⟩

/-- Pointwise domination: a nonpositive majorant transfers the sign. -/
theorem mono (h : SignCert f lo hi) (hle : ∀ x, g x ≤ f x) : SignCert g lo hi :=
  ⟨fun x hx => (hle x).trans (h.nonpos x hx)⟩

/-- A nonpositive constant is a sign certificate on every interval. -/
theorem const_nonpos (k : ℝ) (hk : k ≤ 0) : SignCert (fun _ => k) lo hi :=
  ⟨fun _ _ => hk⟩

/-- Sums of sign certificates are sign certificates. -/
theorem add (h₁ : SignCert f lo hi) (h₂ : SignCert g lo hi) :
    SignCert (fun x => f x + g x) lo hi :=
  ⟨fun x hx => add_nonpos (h₁.nonpos x hx) (h₂.nonpos x hx)⟩

/-- **Gluing over an overlap.**  If `f ≤ 0` on `(a, b₁)` and on `(b₀, c)` with
`b₀ < b₁`, then `f ≤ 0` on `(a, c)`.

The strict overlap `b₀ < b₁` is exactly what removes the shared-endpoint
obligation: every `x ∈ (a,c)` is either `< b₁` (first certificate) or `≥ b₁`
whence `> b₀` (second certificate). -/
theorem glue (h₁ : SignCert f a b) (h₂ : SignCert f b' c) (hbb : b' < b) :
    SignCert f a c where
  nonpos x hx := by
    rcases lt_or_ge x b with h | h
    · exact h₁.nonpos x ⟨hx.1, h⟩
    · exact h₂.nonpos x ⟨hbb.trans_le h, hx.2⟩

end SignCert

/-! ## Toy instance

`f t = -(t - 3)^2` on `(2, 5)`: the enclosure is `[-4, 0]`, so the sign
certificate is immediate from the interval certificate.  This exercises
`IntervalCert`/`SignCert.ofInterval`/`SignCert.weaken`/`SignCert.glue`
without any numeric work. -/

/-- Toy interval certificate: `-(t-3)^2 ∈ [-4, 0]` on `(2,5)`. -/
def toy_intervalCert : IntervalCert (fun t : ℝ => -(t - 3) ^ 2) 2 5 where
  lo' := -4
  hi' := 0
  mem := by
    intro x hx
    have h1 : (0 : ℝ) ≤ (x - 3) ^ 2 := sq_nonneg _
    have h2 : (x - 3) ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    constructor <;> nlinarith
  nonpos := by norm_num

/-- Toy sign certificate (via the interval certificate). -/
theorem toy_signCert : SignCert (fun t : ℝ => -(t - 3) ^ 2) 2 5 :=
  SignCert.ofInterval toy_intervalCert

/-- Toy sign certificate on a subinterval, weakened to the larger one. -/
theorem toy_signCert_weaken : SignCert (fun t : ℝ => -(t - 3) ^ 2) 2 5 :=
  (SignCert.ofInterval toy_intervalCert : SignCert _ 2 5).weaken le_rfl le_rfl

/-- Toy glue: the interval certificate on `(2,5)` glued with itself narrowed
onto `(3.5,5)` (overlap `3.5 < 5`). -/
theorem toy_signCert_glue :
    SignCert (fun t : ℝ => -(t - 3) ^ 2) 2 5 :=
  SignCert.glue toy_signCert
    (toy_signCert.weaken (lo := 3.5) (hi := 5) (by norm_num) le_rfl)
    (by norm_num)

/-- Toy sum: two nonpositive functions add up. -/
theorem toy_signCert_add :
    SignCert (fun t : ℝ => -(t - 3) ^ 2 + (-(t - 3) ^ 2)) 2 5 :=
  SignCert.add toy_signCert toy_signCert

/-- The toy claim itself, stated without the certificate layer. -/
theorem toy_nonpos {t : ℝ} (ht : t ∈ Set.Ioo (2 : ℝ) 5) : -(t - 3) ^ 2 ≤ 0 :=
  toy_signCert.nonpos t ht

/-! ## Audit -/

#print axioms Kepler.Nli.Core.SignCert.ofInterval
#print axioms Kepler.Nli.Core.SignCert.glue
#print axioms Kepler.Nli.Core.toy_signCert
#print axioms Kepler.Nli.Core.toy_nonpos

end Kepler.Nli.Core
