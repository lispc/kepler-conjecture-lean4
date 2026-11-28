/-
Kepler.Nli.Kernels.Gamma4.Gamma4SignAtomEval — lane `nli-signcert-gapA-w1`:
the **C.2 real-valued identities for the `dih` atom chain** of the V4 `y6`
curvature closed form, plus the full `g4cpCurv6` shadow.

## Why this file exists

`Gamma4SignSmoke` closed the `g4cpV2_6` (`√Δ`) leg: its `IExpr` shadow has a
*single* division, so `ring` sees the same terms on both sides and closes.
The remaining legs `g4cpS2_6` / `g4cpD2_6` are built from the `dih` atoms

  `ztgDihY2_y*` (12 in `g4cpS2_6`, 6 + `L·g4dDDihY1` in `g4cpD2_6`),

whose shadows carry **composite denominators** `√(4x₁Δ)·u₁₂₆` and nested
quotients `2x₁Δ₆/√(4x₁Δ)`.  A direct `ring` on those goals does *not* close:
`ring` normalises `(a*b)⁻¹` to `a⁻¹*b⁻¹` and then needs `s⁻¹·s = 1`, and —
more importantly — it treats `√(…)` as an opaque atom, so any mismatch in the
*shape* of the radicand (`↑4` from the dyadic constant vs `4`, different
association) splits one atom into two and leaves a huge residual
(`nli-signcert-smoke-w1` measured 467 KB).

## The fix used here

1. **Do not fight the field structure.**  Unfold *both* sides completely
   (`simp only [shadow, …, real definition]`), normalise the numerals with
   `push_cast` so the radicands become syntactically identical, and let
   `ring` close the identity with the `√`-atoms and `u`-atoms shared.  No
   `div_eq_div_iff` and **no nonzero hypotheses** are needed: `ring` cancels
   `(√X)⁻¹` symbolically when both sides carry the same atom multiset.
2. **Abstract the atoms before unfolding** when the identity is a *composition*
   (the `y`-space atoms, `g4cpS2_6`, `g4cpD2_6`, `g4cpCurv6`) — the `lm` node
   carries an `ite`, and `evalReal` would otherwise distribute into it.
   `set` the atom sub-expressions, unfold only the structural nodes, then
   rewrite with the atom identities and `ring`.

## Provenance

Shadow shapes follow `qitnpea-wave1-y6-w1` (`QITNPEAY6Pilot.lean`, not in the
main repo) and the `Gamma4SignSmoke` DSL; the identities and the layering are
new.  No `axiom` / `sorry` / `admit` / `native_decide`; audited at the tail.
-/
import Kepler.Nli.Kernels.Gamma4.Gamma4SignSmoke
import Kepler.Interval.Expr
import Kepler.Text.Gamma4EnvNum

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

namespace Kepler.Text

open Kepler.Interval

/-! ## 0. Shadow atoms (x-space: the arguments are the *squared* lengths)

`Gamma4SignSmoke` already provides `C V A2 S2 M2 N2 D2 P2 R2` and the
`deltaX`/`g4dDX6` shadows `D`/`DX6`.  The partials `g4dDX1..3`, `deltaX4`,
`deltaX5`, `upsX`, `√(4x₁Δ)` and the `(2x)/√(4x₁Δ)` quotient live here. -/

/-- `∂deltaX/∂x1` shadow. -/
abbrev DX1 (a b c d e f : IExpr 9) : IExpr 9 :=
  N2 (C 2 *ₓ a) *ₓ d +ₓ b *ₓ d +ₓ b *ₓ e -ₓ b *ₓ f +ₓ c *ₓ d -ₓ c *ₓ e +ₓ c *ₓ f -ₓ
    P2 d +ₓ d *ₓ e +ₓ d *ₓ f

/-- `∂deltaX/∂x2` shadow. -/
abbrev DX2 (a b c d e f : IExpr 9) : IExpr 9 :=
  a *ₓ d +ₓ a *ₓ e -ₓ a *ₓ f -ₓ C 2 *ₓ b *ₓ e -ₓ c *ₓ d +ₓ c *ₓ e +ₓ c *ₓ f +ₓ
    d *ₓ e -ₓ P2 e +ₓ e *ₓ f

/-- `∂deltaX/∂x3` shadow. -/
abbrev DX3 (a b c d e f : IExpr 9) : IExpr 9 :=
  a *ₓ d -ₓ a *ₓ e +ₓ a *ₓ f -ₓ b *ₓ d +ₓ b *ₓ e +ₓ b *ₓ f -ₓ C 2 *ₓ c *ₓ f +ₓ
    d *ₓ f +ₓ e *ₓ f -ₓ P2 f

/-- `∂deltaX/∂x4` shadow (`deltaX4`). -/
abbrev D4 (a b c d e f : IExpr 9) : IExpr 9 :=
  N2 (b *ₓ c) -ₓ a *ₓ d +ₓ b *ₓ e +ₓ c *ₓ f -ₓ e *ₓ f +ₓ
    a *ₓ (N2 a +ₓ b +ₓ c -ₓ d +ₓ e +ₓ f)

/-- `∂deltaX/∂x5` shadow (`deltaX5`; the 6-term CORRECTED body of SphereKit). -/
abbrev D5x (a b c d e f : IExpr 9) : IExpr 9 :=
  N2 (a *ₓ c) +ₓ a *ₓ d -ₓ b *ₓ e +ₓ c *ₓ f -ₓ d *ₓ f +ₓ
    b *ₓ (a -ₓ b +ₓ c +ₓ d -ₓ e +ₓ f)

/-- `upsX` shadow (the Gram minor `u`). -/
abbrev U (a b c : IExpr 9) : IExpr 9 :=
  N2 (P2 a) -ₓ P2 b -ₓ P2 c +ₓ C 2 *ₓ a *ₓ c +ₓ C 2 *ₓ a *ₓ b +ₓ C 2 *ₓ b *ₓ c

/-- `√(4·x₁·Δ)` shadow (the `A` of the `dih` chain). -/
abbrev SA (a b c d e f : IExpr 9) : IExpr 9 := R2 (C 4 *ₓ a *ₓ D a b c d e f)

/-- `(2·x)/y` shadow (`divC2`). -/
abbrev divC2 (a b : IExpr 9) : IExpr 9 := D2 (C 2 *ₓ a) b

/-- `q₁ = −2x₁+x₂+x₃−2x₄+x₅+x₆` shadow (`dihXf_hasDerivAt2_x1_x1`'s `Q`). -/
abbrev Q1 (a b c d e f : IExpr 9) : IExpr 9 :=
  N2 (C 2 *ₓ a) +ₓ b +ₓ c -ₓ C 2 *ₓ d +ₓ e +ₓ f

/-- `g4sP44` shadow (`∂²dihXf/∂x4²` numerator). -/
abbrev SP44 (a b c d e f : IExpr 9) : IExpr 9 :=
  C 2 *ₓ a *ₓ d +ₓ P2 a +ₓ b *ₓ c +ₓ e *ₓ f -ₓ a *ₓ b -ₓ a *ₓ c -ₓ
    a *ₓ e -ₓ a *ₓ f -ₓ b *ₓ e -ₓ c *ₓ f

/-! ### The `dih` atom shadows (x-space) -/

/-- `g4dDihX1` shadow (`∂dihXf/∂x1`, rationalised against `u₁₂₆·u₁₃₅`). -/
abbrev dihX1 (a b c d e f : IExpr 9) : IExpr 9 :=
  divC2 (D4 a b c d e f *ₓ D a b c d e f +ₓ
    a *ₓ D4 a b c d e f *ₓ DX1 a b c d e f -ₓ
    C 2 *ₓ a *ₓ D a b c d e f *ₓ Q1 a b c d e f)
    (SA a b c d e f *ₓ (U a b f *ₓ U a c e))

/-- `g4dDihX2` shadow. -/
abbrev dihX2 (a b c d e f : IExpr 9) : IExpr 9 :=
  D2 (N2 (C 2 *ₓ a) *ₓ DX3 a b c d e f) (SA a b c d e f *ₓ U a b f)

/-- `g4dDihX3` shadow. -/
abbrev dihX3 (a b c d e f : IExpr 9) : IExpr 9 :=
  D2 (N2 (C 2 *ₓ a) *ₓ DX2 a b c d e f) (SA a b c d e f *ₓ U a c e)

/-- `g4dDihX4` shadow. -/
abbrev dihX4 (a b c d e f : IExpr 9) : IExpr 9 := D2 (C 2 *ₓ a) (SA a b c d e f)

/-- `g4dDihX5` shadow. -/
abbrev dihX5 (a b c d e f : IExpr 9) : IExpr 9 :=
  D2 (N2 (C 2 *ₓ a) *ₓ DX6 a b c d e f) (SA a b c d e f *ₓ U a c e)

/-- `g4dDihX6` shadow. -/
abbrev dihX6 (a b c d e f : IExpr 9) : IExpr 9 :=
  D2 (N2 (C 2 *ₓ a) *ₓ D5x a b c d e f) (SA a b c d e f *ₓ U a b f)

/-- `ztgDihX2_x1` shadow (`∂²dihXf/∂x1²`). -/
abbrev dih2x1 (a b c d e f : IExpr 9) : IExpr 9 :=
  let num := (C 2 *ₓ (N2 (Q1 a b c d e f *ₓ D a b c d e f) +ₓ
      C 2 *ₓ D4 a b c d e f *ₓ DX1 a b c d e f -ₓ
      a *ₓ Q1 a b c d e f *ₓ DX1 a b c d e f -ₓ
      C 2 *ₓ a *ₓ d *ₓ D4 a b c d e f +ₓ C 4 *ₓ a *ₓ D a b c d e f) *ₓ
    (SA a b c d e f *ₓ (U a b f *ₓ U a c e)) -ₓ
    C 2 *ₓ (D4 a b c d e f *ₓ D a b c d e f +ₓ
      a *ₓ D4 a b c d e f *ₓ DX1 a b c d e f -ₓ
      C 2 *ₓ a *ₓ D a b c d e f *ₓ Q1 a b c d e f) *ₓ
    (divC2 (D a b c d e f +ₓ a *ₓ DX1 a b c d e f) (SA a b c d e f) *ₓ
        (U a b f *ₓ U a c e) +ₓ
      SA a b c d e f *ₓ (C 2 *ₓ (b +ₓ f -ₓ a) *ₓ U a c e +ₓ
        U a b f *ₓ C 2 *ₓ (c +ₓ e -ₓ a))))
  D2 num (P2 (SA a b c d e f *ₓ (U a b f *ₓ U a c e)))

/-- `ztgDihX2_x2` shadow. -/
abbrev dih2x2 (a b c d e f : IExpr 9) : IExpr 9 :=
  let num := (N2 (C 2 *ₓ a) *ₓ (N2 d +ₓ e +ₓ f) *ₓ (SA a b c d e f *ₓ U a b f) -ₓ
    N2 (C 2 *ₓ a) *ₓ DX3 a b c d e f *ₓ
      (divC2 (a *ₓ DX2 a b c d e f) (SA a b c d e f) *ₓ U a b f +ₓ
        SA a b c d e f *ₓ C 2 *ₓ (a +ₓ f -ₓ b)))
  D2 num (P2 (SA a b c d e f *ₓ U a b f))

/-- `ztgDihX2_x3` shadow. -/
abbrev dih2x3 (a b c d e f : IExpr 9) : IExpr 9 :=
  let num := (N2 (C 2 *ₓ a) *ₓ (N2 d +ₓ e +ₓ f) *ₓ (SA a b c d e f *ₓ U a c e) -ₓ
    N2 (C 2 *ₓ a) *ₓ DX2 a b c d e f *ₓ
      (divC2 (a *ₓ DX3 a b c d e f) (SA a b c d e f) *ₓ U a c e +ₓ
        SA a b c d e f *ₓ C 2 *ₓ (a +ₓ e -ₓ c)))
  D2 num (P2 (SA a b c d e f *ₓ U a c e))

/-- `ztgDihX2_x4` shadow (`√(4x₁Δ)·g4sP44/(4Δ²)`). -/
abbrev dih2x4 (a b c d e f : IExpr 9) : IExpr 9 :=
  D2 (SA a b c d e f *ₓ SP44 a b c d e f) (C 4 *ₓ P2 (D a b c d e f))

/-- `ztgDihX2_x5` shadow. -/
abbrev dih2x5 (a b c d e f : IExpr 9) : IExpr 9 :=
  let num := (N2 (C 2 *ₓ a) *ₓ (b +ₓ c -ₓ d) *ₓ (SA a b c d e f *ₓ U a c e) -ₓ
    N2 (C 2 *ₓ a) *ₓ DX6 a b c d e f *ₓ
      (divC2 (a *ₓ D5x a b c d e f) (SA a b c d e f) *ₓ U a c e +ₓ
        SA a b c d e f *ₓ C 2 *ₓ (a +ₓ c -ₓ e)))
  D2 num (P2 (SA a b c d e f *ₓ U a c e))

/-- `ztgDihX2_x6` shadow. -/
abbrev dih2x6 (a b c d e f : IExpr 9) : IExpr 9 :=
  let num := (N2 (C 2 *ₓ a) *ₓ (b +ₓ c -ₓ d) *ₓ (SA a b c d e f *ₓ U a b f) -ₓ
    N2 (C 2 *ₓ a) *ₓ D5x a b c d e f *ₓ
      (divC2 (a *ₓ DX6 a b c d e f) (SA a b c d e f) *ₓ U a b f +ₓ
        SA a b c d e f *ₓ C 2 *ₓ (a +ₓ b -ₓ f)))
  D2 num (P2 (SA a b c d e f *ₓ U a b f))

/-! ### The `dih` atom shadows (y-space: the six `ztgDihY2_y*`) -/

abbrev dih2y1 (a b c d e f : IExpr 9) : IExpr 9 :=
  C 2 *ₓ dihX1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) +ₓ
    C 4 *ₓ P2 a *ₓ dih2x1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)

abbrev dih2y2 (a b c d e f : IExpr 9) : IExpr 9 :=
  C 2 *ₓ dihX2 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) +ₓ
    C 4 *ₓ P2 b *ₓ dih2x2 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)

abbrev dih2y3 (a b c d e f : IExpr 9) : IExpr 9 :=
  C 2 *ₓ dihX3 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) +ₓ
    C 4 *ₓ P2 c *ₓ dih2x3 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)

abbrev dih2y4 (a b c d e f : IExpr 9) : IExpr 9 :=
  C 2 *ₓ dihX4 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) +ₓ
    C 4 *ₓ P2 d *ₓ dih2x4 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)

abbrev dih2y5 (a b c d e f : IExpr 9) : IExpr 9 :=
  C 2 *ₓ dihX5 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) +ₓ
    C 4 *ₓ P2 e *ₓ dih2x5 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)

abbrev dih2y6 (a b c d e f : IExpr 9) : IExpr 9 :=
  C 2 *ₓ dihX6 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) +ₓ
    C 4 *ₓ P2 f *ₓ dih2x6 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)


/-! ## 1. Leaf identities (pure polynomial, no division) -/

/-- `deltaX` shadow evaluates to `deltaX`. -/
theorem D_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (D (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ
      = deltaX (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
          (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ) := by
  simp only [D, A2, S2, M2, N2, P2, IExpr.evalReal, Dyadic.toReal_int, deltaX]

/-- `g4dDX1` shadow. -/
theorem DX1_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (DX1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ
      = g4dDX1 (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
          (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ) := by
  simp only [DX1, A2, S2, M2, N2, P2, IExpr.evalReal, Dyadic.toReal_int, g4dDX1]
  push_cast
  ring

/-- `g4dDX2` shadow. -/
theorem DX2_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (DX2 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ
      = g4dDX2 (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
          (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ) := by
  simp only [DX2, A2, S2, M2, N2, P2, IExpr.evalReal, Dyadic.toReal_int, g4dDX2]
  push_cast
  ring

/-- `g4dDX3` shadow. -/
theorem DX3_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (DX3 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ
      = g4dDX3 (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
          (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ) := by
  simp only [DX3, A2, S2, M2, N2, P2, IExpr.evalReal, Dyadic.toReal_int, g4dDX3]
  push_cast
  ring

/-- `deltaX4` shadow. -/
theorem D4_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (D4 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ
      = deltaX4 (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
          (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ) := by
  simp only [D4, A2, S2, M2, N2, P2, IExpr.evalReal, Dyadic.toReal_int, deltaX4]
  push_cast
  ring

/-- `deltaX5` shadow. -/
theorem D5x_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (D5x (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ
      = deltaX5 (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
          (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ) := by
  simp only [D5x, A2, S2, M2, N2, P2, IExpr.evalReal, Dyadic.toReal_int, deltaX5]
  push_cast
  ring

/-- `g4dDX6` shadow (the `DX6` of `Gamma4SignSmoke`). -/
theorem DX6_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (DX6 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ
      = g4dDX6 (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
          (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ) := by
  simp only [DX6, A2, S2, M2, N2, P2, IExpr.evalReal, Dyadic.toReal_int, g4dDX6]
  push_cast
  ring

/-- `upsX` shadow. -/
theorem U_eval (a b c : IExpr 9) (ρ : Fin 9 → ℝ) :
    (U (P2 a) (P2 b) (P2 c)).evalReal ρ
      = upsX (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (c.evalReal ρ * c.evalReal ρ) := by
  simp only [U, A2, S2, M2, N2, P2, IExpr.evalReal, Dyadic.toReal_int, upsX]
  push_cast
  ring

/-- `q₁` shadow (no named real function: the polynomial itself). -/
theorem Q1_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (Q1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ
      = -2 * (a.evalReal ρ * a.evalReal ρ) + b.evalReal ρ * b.evalReal ρ
          + c.evalReal ρ * c.evalReal ρ - 2 * (d.evalReal ρ * d.evalReal ρ)
          + e.evalReal ρ * e.evalReal ρ + f.evalReal ρ * f.evalReal ρ := by
  simp only [Q1, A2, S2, M2, N2, P2, IExpr.evalReal, Dyadic.toReal_int]
  push_cast
  ring

/-- `g4sP44` shadow. -/
theorem SP44_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (SP44 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ
      = g4sP44 (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
          (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ) := by
  simp only [SP44, A2, S2, M2, N2, P2, IExpr.evalReal, Dyadic.toReal_int, g4sP44]
  push_cast
  ring

/-- `√(4x₁Δ)` shadow: the radicand is `4·x₁·deltaX`, i.e. `D_eval`'s output. -/
theorem SA_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (SA (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ
      = Real.sqrt (4 * (a.evalReal ρ * a.evalReal ρ) *
          deltaX (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
            (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
            (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ)) := by
  simp only [SA, R2, A2, S2, M2, N2, P2, C, IExpr.evalReal, Dyadic.toReal_int,
    deltaX]
  push_cast
  ring

/-! ## 2. Structural `evalReal` congruence (keeps the atoms opaque)

Each lemma takes the atom values as hypotheses, so `simp` never needs to unfold
the atom expressions themselves. -/

theorem evalR_add {e₁ e₂ : IExpr 9} {ρ : Fin 9 → ℝ} {x y : ℝ}
    (h₁ : e₁.evalReal ρ = x) (h₂ : e₂.evalReal ρ = y) :
    (A2 e₁ e₂).evalReal ρ = x + y := by
  simp only [A2, IExpr.evalReal, h₁, h₂]

theorem evalR_sub {e₁ e₂ : IExpr 9} {ρ : Fin 9 → ℝ} {x y : ℝ}
    (h₁ : e₁.evalReal ρ = x) (h₂ : e₂.evalReal ρ = y) :
    (S2 e₁ e₂).evalReal ρ = x - y := by
  simp only [S2, IExpr.evalReal, h₁, h₂]

theorem evalR_mul {e₁ e₂ : IExpr 9} {ρ : Fin 9 → ℝ} {x y : ℝ}
    (h₁ : e₁.evalReal ρ = x) (h₂ : e₂.evalReal ρ = y) :
    (M2 e₁ e₂).evalReal ρ = x * y := by
  simp only [M2, IExpr.evalReal, h₁, h₂]

theorem evalR_neg {e : IExpr 9} {ρ : Fin 9 → ℝ} {x : ℝ}
    (h : e.evalReal ρ = x) : (N2 e).evalReal ρ = -x := by
  simp only [N2, IExpr.evalReal, h]

theorem evalR_div {e₁ e₂ : IExpr 9} {ρ : Fin 9 → ℝ} {x y : ℝ}
    (h₁ : e₁.evalReal ρ = x) (h₂ : e₂.evalReal ρ = y) :
    (D2 e₁ e₂).evalReal ρ = x / y := by
  simp only [D2, IExpr.evalReal, h₁, h₂]

theorem evalR_sqrt {e : IExpr 9} {ρ : Fin 9 → ℝ} {x : ℝ}
    (h : e.evalReal ρ = x) : (R2 e).evalReal ρ = Real.sqrt x := by
  simp only [R2, IExpr.evalReal, h]

theorem evalR_const (n : ℤ) (ρ : Fin 9 → ℝ) : (C n).evalReal ρ = (n : ℝ) := by
  simp only [C, IExpr.evalReal, Dyadic.toReal_int]

theorem evalR_c2 (ρ : Fin 9 → ℝ) : (C 2).evalReal ρ = 2 := by
  rw [evalR_const]; norm_num

theorem evalR_c4 (ρ : Fin 9 → ℝ) : (C 4).evalReal ρ = 4 := by
  rw [evalR_const]; norm_num

theorem evalR_var (i : Fin 9) (ρ : Fin 9 → ℝ) : (V i).evalReal ρ = ρ i := rfl

theorem evalR_p2 {e : IExpr 9} {ρ : Fin 9 → ℝ} {x : ℝ}
    (h : e.evalReal ρ = x) : (P2 e).evalReal ρ = x * x :=
  evalR_mul h h

/-! ## 3. First-derivative atom identities (six `g4dDihX*`)

Each is a *single* quotient with composite denominator `√(4x₁Δ)·u`; the
identity is proved by full unfolding + `push_cast` (which turns the dyadic
constant `↑4` into `4` inside the radicand) + `ring`.  No nonzero hypotheses:
`ring` normalises `(s·u)⁻¹` to `s⁻¹·u⁻¹` on both sides and cancels. -/

theorem dihX1_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dihX1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      g4dDihX1 ((a.evalReal ρ) * (a.evalReal ρ)) ((b.evalReal ρ) * (b.evalReal ρ))
        ((c.evalReal ρ) * (c.evalReal ρ)) ((d.evalReal ρ) * (d.evalReal ρ))
        ((e.evalReal ρ) * (e.evalReal ρ)) ((f.evalReal ρ) * (f.evalReal ρ)) := by
  simp only [dihX1, D2, N2, M2, P2, SA, R2, U, D4, D, DX1, Q1, divC2, A2, S2, C,
    IExpr.evalReal, Dyadic.toReal_int, g4dDihX1, g4dDX1, deltaX4, deltaX, upsX]
  push_cast
  ring

theorem dihX2_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dihX2 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      g4dDihX2 ((a.evalReal ρ) * (a.evalReal ρ)) ((b.evalReal ρ) * (b.evalReal ρ))
        ((c.evalReal ρ) * (c.evalReal ρ)) ((d.evalReal ρ) * (d.evalReal ρ))
        ((e.evalReal ρ) * (e.evalReal ρ)) ((f.evalReal ρ) * (f.evalReal ρ)) := by
  simp only [dihX2, D2, N2, M2, P2, SA, R2, U, D, DX3, A2, S2, C,
    IExpr.evalReal, Dyadic.toReal_int, g4dDihX2, g4dDX3, deltaX, upsX]
  push_cast
  ring

theorem dihX3_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dihX3 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      g4dDihX3 ((a.evalReal ρ) * (a.evalReal ρ)) ((b.evalReal ρ) * (b.evalReal ρ))
        ((c.evalReal ρ) * (c.evalReal ρ)) ((d.evalReal ρ) * (d.evalReal ρ))
        ((e.evalReal ρ) * (e.evalReal ρ)) ((f.evalReal ρ) * (f.evalReal ρ)) := by
  simp only [dihX3, D2, N2, M2, P2, SA, R2, U, D, DX2, A2, S2, C,
    IExpr.evalReal, Dyadic.toReal_int, g4dDihX3, g4dDX2, deltaX, upsX]
  push_cast
  ring

theorem dihX4_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dihX4 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      g4dDihX4 ((a.evalReal ρ) * (a.evalReal ρ)) ((b.evalReal ρ) * (b.evalReal ρ))
        ((c.evalReal ρ) * (c.evalReal ρ)) ((d.evalReal ρ) * (d.evalReal ρ))
        ((e.evalReal ρ) * (e.evalReal ρ)) ((f.evalReal ρ) * (f.evalReal ρ)) := by
  simp only [dihX4, D2, M2, P2, SA, R2, U, D, A2, S2, C,
    IExpr.evalReal, Dyadic.toReal_int, g4dDihX4, deltaX]
  push_cast
  ring

theorem dihX5_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dihX5 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      g4dDihX5 ((a.evalReal ρ) * (a.evalReal ρ)) ((b.evalReal ρ) * (b.evalReal ρ))
        ((c.evalReal ρ) * (c.evalReal ρ)) ((d.evalReal ρ) * (d.evalReal ρ))
        ((e.evalReal ρ) * (e.evalReal ρ)) ((f.evalReal ρ) * (f.evalReal ρ)) := by
  simp only [dihX5, D2, N2, M2, P2, SA, R2, U, D, DX6, A2, S2, C,
    IExpr.evalReal, Dyadic.toReal_int, g4dDihX5, g4dDX6, deltaX, upsX]
  push_cast
  ring

theorem dihX6_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dihX6 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      g4dDihX6 ((a.evalReal ρ) * (a.evalReal ρ)) ((b.evalReal ρ) * (b.evalReal ρ))
        ((c.evalReal ρ) * (c.evalReal ρ)) ((d.evalReal ρ) * (d.evalReal ρ))
        ((e.evalReal ρ) * (e.evalReal ρ)) ((f.evalReal ρ) * (f.evalReal ρ)) := by
  simp only [dihX6, D2, N2, M2, P2, SA, R2, U, D, D5x, A2, S2, C,
    IExpr.evalReal, Dyadic.toReal_int, g4dDihX6, deltaX5, deltaX, upsX]
  push_cast
  ring

/-! ## 4. Second-derivative atom identities (six `ztgDihX2_x*`)

These carry the *nested* quotient `2x₁Δ₆/√(4x₁Δ)` inside the numerator and the
squared composite denominator `(√(4x₁Δ)·u)²`.  The same recipe closes them:
full unfolding + `push_cast` + `ring` (the `√`-atoms and `u`-atoms appear with
the same radicand/argument on both sides, so `ring` sees a polynomial identity
in `√X⁻¹`, `u⁻¹`). -/

/-- The nested quotient `2(Δ + x₁Δ₁)/√(4x₁Δ)` of `ztgDihX2_x1`. -/
theorem QD1_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (divC2 (D (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) +ₓ
        P2 a *ₓ DX1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f))
        (SA (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f))).evalReal ρ
      = 2 * (deltaX (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
            (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
            (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ)
          + (a.evalReal ρ * a.evalReal ρ) *
            g4dDX1 (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
              (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
              (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ))
        / Real.sqrt (4 * (a.evalReal ρ * a.evalReal ρ) *
            deltaX (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
              (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
              (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ)) := by
  refine evalR_div ?_ ?_
  · refine evalR_mul (evalR_c2 ρ) ?_
    exact evalR_add (D_eval a b c d e f ρ)
      (evalR_mul (evalR_p2 (e := a) (x := a.evalReal ρ) rfl) (DX1_eval a b c d e f ρ))
  · exact SA_eval a b c d e f ρ

theorem dih2x1_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dih2x1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      ztgDihX2_x1 ((a.evalReal ρ) * (a.evalReal ρ)) ((b.evalReal ρ) * (b.evalReal ρ))
        ((c.evalReal ρ) * (c.evalReal ρ)) ((d.evalReal ρ) * (d.evalReal ρ))
        ((e.evalReal ρ) * (e.evalReal ρ)) ((f.evalReal ρ) * (f.evalReal ρ)) := by
  rw [ztgDihX2_x1, dih2x1]
  set Dv := D (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) with hDv
  set D4v := D4 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) with hD4v
  set DX1v := DX1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) with hDX1v
  set Qv := Q1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) with hQv
  set Sv := SA (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) with hSv
  set Uv := U (P2 a) (P2 b) (P2 f) with hUv
  set Uv' := U (P2 a) (P2 c) (P2 e) with hUv'
  set QDv := divC2 (Dv +ₓ P2 a *ₓ DX1v) Sv with hQDv
  simp only [A2, M2, S2, N2, P2, C, IExpr.evalReal, Dyadic.toReal_int]
  rw [show Dv.evalReal ρ = deltaX (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
          (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ) from by
        rw [hDv]; exact D_eval a b c d e f ρ,
      show D4v.evalReal ρ = deltaX4 (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
          (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ) from by
        rw [hD4v]; exact D4_eval a b c d e f ρ,
      show DX1v.evalReal ρ = g4dDX1 (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
          (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ) from by
        rw [hDX1v]; exact DX1_eval a b c d e f ρ,
      show Qv.evalReal ρ = -2 * (a.evalReal ρ * a.evalReal ρ) + b.evalReal ρ * b.evalReal ρ
          + c.evalReal ρ * c.evalReal ρ - 2 * (d.evalReal ρ * d.evalReal ρ)
          + e.evalReal ρ * e.evalReal ρ + f.evalReal ρ * f.evalReal ρ from by
        rw [hQv]; exact Q1_eval a b c d e f ρ,
      show Sv.evalReal ρ = Real.sqrt (4 * (a.evalReal ρ * a.evalReal ρ) *
          deltaX (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
            (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
            (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ)) from by
        rw [hSv]; exact SA_eval a b c d e f ρ,
      show Uv.evalReal ρ = upsX (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [hUv]; exact U_eval a b f ρ,
      show Uv'.evalReal ρ = upsX (a.evalReal ρ * a.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (e.evalReal ρ * e.evalReal ρ) from by
        rw [hUv']; exact U_eval a c e ρ,
      show QDv.evalReal ρ = 2 * (deltaX (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
            (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
            (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ)
          + (a.evalReal ρ * a.evalReal ρ) *
            g4dDX1 (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
              (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
              (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ))
        / Real.sqrt (4 * (a.evalReal ρ * a.evalReal ρ) *
            deltaX (a.evalReal ρ * a.evalReal ρ) (b.evalReal ρ * b.evalReal ρ)
              (c.evalReal ρ * c.evalReal ρ) (d.evalReal ρ * d.evalReal ρ)
              (e.evalReal ρ * e.evalReal ρ) (f.evalReal ρ * f.evalReal ρ)) from by
        rw [hQDv]; exact QD1_eval a b c d e f ρ]
  ring

theorem dih2x2_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dih2x2 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      ztgDihX2_x2 ((a.evalReal ρ) * (a.evalReal ρ)) ((b.evalReal ρ) * (b.evalReal ρ))
        ((c.evalReal ρ) * (c.evalReal ρ)) ((d.evalReal ρ) * (d.evalReal ρ))
        ((e.evalReal ρ) * (e.evalReal ρ)) ((f.evalReal ρ) * (f.evalReal ρ)) := by
  simp only [dih2x2, D2, N2, M2, P2, SA, R2, U, D, DX2, DX3, divC2, A2, S2, C,
    IExpr.evalReal, Dyadic.toReal_int, ztgDihX2_x2, g4dDX2, g4dDX3, deltaX, upsX]
  push_cast
  ring

theorem dih2x3_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dih2x3 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      ztgDihX2_x3 ((a.evalReal ρ) * (a.evalReal ρ)) ((b.evalReal ρ) * (b.evalReal ρ))
        ((c.evalReal ρ) * (c.evalReal ρ)) ((d.evalReal ρ) * (d.evalReal ρ))
        ((e.evalReal ρ) * (e.evalReal ρ)) ((f.evalReal ρ) * (f.evalReal ρ)) := by
  simp only [dih2x3, D2, N2, M2, P2, SA, R2, U, D, DX2, DX3, divC2, A2, S2, C,
    IExpr.evalReal, Dyadic.toReal_int, ztgDihX2_x3, g4dDX2, g4dDX3, deltaX, upsX]
  push_cast
  ring

theorem dih2x4_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dih2x4 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      ztgDihX2_x4 ((a.evalReal ρ) * (a.evalReal ρ)) ((b.evalReal ρ) * (b.evalReal ρ))
        ((c.evalReal ρ) * (c.evalReal ρ)) ((d.evalReal ρ) * (d.evalReal ρ))
        ((e.evalReal ρ) * (e.evalReal ρ)) ((f.evalReal ρ) * (f.evalReal ρ)) := by
  simp only [dih2x4, D2, M2, P2, SA, R2, U, SP44, D, A2, S2, C,
    IExpr.evalReal, Dyadic.toReal_int, ztgDihX2_x4, g4sP44, deltaX]
  push_cast
  ring

theorem dih2x5_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dih2x5 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      ztgDihX2_x5 ((a.evalReal ρ) * (a.evalReal ρ)) ((b.evalReal ρ) * (b.evalReal ρ))
        ((c.evalReal ρ) * (c.evalReal ρ)) ((d.evalReal ρ) * (d.evalReal ρ))
        ((e.evalReal ρ) * (e.evalReal ρ)) ((f.evalReal ρ) * (f.evalReal ρ)) := by
  simp only [dih2x5, D2, N2, M2, P2, SA, R2, U, D5x, D, DX6, divC2, A2, S2, C,
    IExpr.evalReal, Dyadic.toReal_int, ztgDihX2_x5, deltaX5, g4dDX6, deltaX, upsX]
  push_cast
  ring

theorem dih2x6_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dih2x6 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      ztgDihX2_x6 ((a.evalReal ρ) * (a.evalReal ρ)) ((b.evalReal ρ) * (b.evalReal ρ))
        ((c.evalReal ρ) * (c.evalReal ρ)) ((d.evalReal ρ) * (d.evalReal ρ))
        ((e.evalReal ρ) * (e.evalReal ρ)) ((f.evalReal ρ) * (f.evalReal ρ)) := by
  simp only [dih2x6, D2, N2, M2, P2, SA, R2, U, D5x, D, DX6, divC2, A2, S2, C,
    IExpr.evalReal, Dyadic.toReal_int, ztgDihX2_x6, deltaX5, g4dDX6, deltaX, upsX]
  push_cast
  ring

/-! ## 5. y-space atom identities (the six `ztgDihY2_y*`)

`ztgDihY2_yK a = 2·g4dDihXK (a²) + 4·aK²·ztgDihX2_xK (a²)`: the identity is a
*composition*, so the two atom sub-expressions are abstracted (`generalize`)
before `evalReal` is unfolded.  That keeps the goal tiny (no `ite`, no
re-expansion of the `x`-space closed forms) and avoids the 13.7 GB blowup of
the direct `ring` on the composed 6-variable polynomial. -/
theorem dih2y1_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dih2y1 a b c d e f).evalReal ρ =
      ztgDihY2_y1 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
        (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) := by
  simp only [ztgDihY2_y1, dih2y1]
  generalize hXv : dihX1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Xv
  generalize hYv : dih2x1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Yv
  simp only [A2, M2, P2, C, IExpr.evalReal, Dyadic.toReal_int]
  rw [show Xv.evalReal ρ = g4dDihX1 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hXv]; exact dihX1_eval a b c d e f ρ,
      show Yv.evalReal ρ = ztgDihX2_x1 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hYv]; exact dih2x1_eval a b c d e f ρ]
  ring

theorem dih2y2_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dih2y2 a b c d e f).evalReal ρ =
      ztgDihY2_y2 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
        (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) := by
  simp only [ztgDihY2_y2, dih2y2]
  generalize hXv : dihX2 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Xv
  generalize hYv : dih2x2 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Yv
  simp only [A2, M2, P2, C, IExpr.evalReal, Dyadic.toReal_int]
  rw [show Xv.evalReal ρ = g4dDihX2 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hXv]; exact dihX2_eval a b c d e f ρ,
      show Yv.evalReal ρ = ztgDihX2_x2 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hYv]; exact dih2x2_eval a b c d e f ρ]
  ring

theorem dih2y3_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dih2y3 a b c d e f).evalReal ρ =
      ztgDihY2_y3 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
        (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) := by
  simp only [ztgDihY2_y3, dih2y3]
  generalize hXv : dihX3 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Xv
  generalize hYv : dih2x3 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Yv
  simp only [A2, M2, P2, C, IExpr.evalReal, Dyadic.toReal_int]
  rw [show Xv.evalReal ρ = g4dDihX3 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hXv]; exact dihX3_eval a b c d e f ρ,
      show Yv.evalReal ρ = ztgDihX2_x3 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hYv]; exact dih2x3_eval a b c d e f ρ]
  ring

theorem dih2y4_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dih2y4 a b c d e f).evalReal ρ =
      ztgDihY2_y4 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
        (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) := by
  simp only [ztgDihY2_y4, dih2y4]
  generalize hXv : dihX4 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Xv
  generalize hYv : dih2x4 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Yv
  simp only [A2, M2, P2, C, IExpr.evalReal, Dyadic.toReal_int]
  rw [show Xv.evalReal ρ = g4dDihX4 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hXv]; exact dihX4_eval a b c d e f ρ,
      show Yv.evalReal ρ = ztgDihX2_x4 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hYv]; exact dih2x4_eval a b c d e f ρ]
  ring

theorem dih2y5_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dih2y5 a b c d e f).evalReal ρ =
      ztgDihY2_y5 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
        (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) := by
  simp only [ztgDihY2_y5, dih2y5]
  generalize hXv : dihX5 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Xv
  generalize hYv : dih2x5 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Yv
  simp only [A2, M2, P2, C, IExpr.evalReal, Dyadic.toReal_int]
  rw [show Xv.evalReal ρ = g4dDihX5 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hXv]; exact dihX5_eval a b c d e f ρ,
      show Yv.evalReal ρ = ztgDihX2_x5 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hYv]; exact dih2x5_eval a b c d e f ρ]
  ring

theorem dih2y6_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dih2y6 a b c d e f).evalReal ρ =
      ztgDihY2_y6 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
        (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) := by
  simp only [ztgDihY2_y6, dih2y6]
  generalize hXv : dihX6 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Xv
  generalize hYv : dih2x6 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Yv
  simp only [A2, M2, P2, C, IExpr.evalReal, Dyadic.toReal_int]
  rw [show Xv.evalReal ρ = g4dDihX6 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hXv]; exact dihX6_eval a b c d e f ρ,
      show Yv.evalReal ρ = ztgDihX2_x6 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hYv]; exact dih2x6_eval a b c d e f ρ]
  ring

/-! ## 6. Gap B: the `lmfun` legs and `L·g4dDDihY1`

`g4cpD2_6` is the `lmfun`-weighted sum of six `ztgDihY2_y*` atoms plus the
`L`-slope term `L·g4dDDihY1`.  The `lm` node is the pilot's `ite` shadow of
`lmfun(h) = if h ≤ h0 then (h0−h)/(h0−1) else 0` with `h0 = 63/50`; its
`evalReal` is the only place `IExpr` mentions a case split, so `lm_eval` is
proved once (`split_ifs` + `norm_num` + `linarith`) and then consumed
opaquely. -/

/-- `lmfun(y/2)` shadow (`ite` node; `h0 = 63/50 = 1.26`). -/
abbrev lm (y : IExpr 9) : IExpr 9 :=
  let h0s := D2 (C 63) (C 50)
  let z := D2 y (C 2)
  .ite (S2 h0s z) (C 0) (M2 (S2 h0s z) (D2 (C 50) (C 13)))

/-- **`lmfun` shadow identity** (reused from `qitnpea-wave1-y6-w1`). -/
theorem lm_eval (y : IExpr 9) (ρ : Fin 9 → ℝ) :
    (lm y).evalReal ρ = lmfun (y.evalReal ρ / 2) := by
  simp [lm, C, D2, A2, S2, M2, N2, P2, R2, IExpr.evalReal, Dyadic.toReal_int,
    lmfun, h0]
  split_ifs <;> norm_num at * <;> linarith

/-- `g4dDDihY1` shadow (`2·a₁·g4dDihX1 (a₁²…)`). -/
abbrev dihY1 (a b c d e f : IExpr 9) : IExpr 9 :=
  C 2 *ₓ a *ₓ dihX1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)

/-- **C.2 identity, `g4dDDihY1`.** -/
theorem dihY1_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (dihY1 a b c d e f).evalReal ρ =
      g4dDDihY1 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
        (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) := by
  simp only [dihY1, g4dDDihY1]
  generalize hXv : dihX1 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Xv
  simp only [A2, M2, P2, C, IExpr.evalReal, Dyadic.toReal_int]
  rw [show Xv.evalReal ρ = g4dDihX1 (a.evalReal ρ * a.evalReal ρ)
          (b.evalReal ρ * b.evalReal ρ) (c.evalReal ρ * c.evalReal ρ)
          (d.evalReal ρ * d.evalReal ρ) (e.evalReal ρ * e.evalReal ρ)
          (f.evalReal ρ * f.evalReal ρ) from by
        rw [← hXv]; exact dihX1_eval a b c d e f ρ]
  ring

/-- `L = −50/13` shadow (`lmfun`'s slope on the left kink branch). -/
abbrev LC : IExpr 9 := D2 (C (-50)) (C 13)

/-- **`L` shadow identity**: `−50/13`. -/
theorem LC_eval (ρ : Fin 9 → ℝ) : LC.evalReal ρ = -50 / 13 := by
  rw [LC, evalR_div (evalR_const (-50) ρ) (evalR_const 13 ρ)]
  push_cast
  norm_num

/-- The `g4cpD2_6` shadow: six `lmfun`-weighted atoms + the `L`-slope term. -/
abbrev D2v6 (a b c d e f : IExpr 9) : IExpr 9 :=
  lm a *ₓ dih2y6 a b c d e f +ₓ
  lm b *ₓ dih2y5 b c a e f d +ₓ
  lm c *ₓ dih2y4 c a b f d e +ₓ
  lm d *ₓ dih2y5 d c e a f b +ₓ
  lm e *ₓ dih2y3 e a f b d c +ₓ
  lm f *ₓ dih2y1 f a e c d b +ₓ
  LC *ₓ dihY1 f a e c d b

/-- **C.2 identity, `g4cpD2_6`** (`L = −50/13`). -/
theorem g4cpD2_6_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (D2v6 a b c d e f).evalReal ρ =
      g4cpD2_6 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
        (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) (-50 / 13) := by
  simp only [g4cpD2_6, D2v6]
  generalize hLm1 : lm a = Lm1
  generalize hLm2 : lm b = Lm2
  generalize hLm3 : lm c = Lm3
  generalize hLm4 : lm d = Lm4
  generalize hLm5 : lm e = Lm5
  generalize hLm6 : lm f = Lm6
  generalize hY1 : dih2y6 a b c d e f = Y1
  generalize hY2 : dih2y5 b c a e f d = Y2
  generalize hY3 : dih2y4 c a b f d e = Y3
  generalize hY4 : dih2y5 d c e a f b = Y4
  generalize hY5 : dih2y3 e a f b d c = Y5
  generalize hY6 : dih2y1 f a e c d b = Y6
  generalize hY7 : dihY1 f a e c d b = Y7
  simp only [A2, M2, C, IExpr.evalReal, Dyadic.toReal_int]
  rw [show Lm1.evalReal ρ = lmfun (a.evalReal ρ / 2) from by rw [← hLm1]; exact lm_eval a ρ,
      show Lm2.evalReal ρ = lmfun (b.evalReal ρ / 2) from by rw [← hLm2]; exact lm_eval b ρ,
      show Lm3.evalReal ρ = lmfun (c.evalReal ρ / 2) from by rw [← hLm3]; exact lm_eval c ρ,
      show Lm4.evalReal ρ = lmfun (d.evalReal ρ / 2) from by rw [← hLm4]; exact lm_eval d ρ,
      show Lm5.evalReal ρ = lmfun (e.evalReal ρ / 2) from by rw [← hLm5]; exact lm_eval e ρ,
      show Lm6.evalReal ρ = lmfun (f.evalReal ρ / 2) from by rw [← hLm6]; exact lm_eval f ρ]
  rw [show Y1.evalReal ρ = ztgDihY2_y6 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
          (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) from by
        rw [← hY1]; exact dih2y6_eval a b c d e f ρ,
      show Y2.evalReal ρ = ztgDihY2_y5 (b.evalReal ρ) (c.evalReal ρ) (a.evalReal ρ)
          (e.evalReal ρ) (f.evalReal ρ) (d.evalReal ρ) from by
        rw [← hY2]; exact dih2y5_eval b c a e f d ρ,
      show Y3.evalReal ρ = ztgDihY2_y4 (c.evalReal ρ) (a.evalReal ρ) (b.evalReal ρ)
          (f.evalReal ρ) (d.evalReal ρ) (e.evalReal ρ) from by
        rw [← hY3]; exact dih2y4_eval c a b f d e ρ,
      show Y4.evalReal ρ = ztgDihY2_y5 (d.evalReal ρ) (c.evalReal ρ) (e.evalReal ρ)
          (a.evalReal ρ) (f.evalReal ρ) (b.evalReal ρ) from by
        rw [← hY4]; exact dih2y5_eval d c e a f b ρ,
      show Y5.evalReal ρ = ztgDihY2_y3 (e.evalReal ρ) (a.evalReal ρ) (f.evalReal ρ)
          (b.evalReal ρ) (d.evalReal ρ) (c.evalReal ρ) from by
        rw [← hY5]; exact dih2y3_eval e a f b d c ρ,
      show Y6.evalReal ρ = ztgDihY2_y1 (f.evalReal ρ) (a.evalReal ρ) (e.evalReal ρ)
          (c.evalReal ρ) (d.evalReal ρ) (b.evalReal ρ) from by
        rw [← hY6]; exact dih2y1_eval f a e c d b ρ,
      show Y7.evalReal ρ = g4dDDihY1 (f.evalReal ρ) (a.evalReal ρ) (e.evalReal ρ)
          (c.evalReal ρ) (d.evalReal ρ) (b.evalReal ρ) from by
        rw [← hY7]; exact dihY1_eval f a e c d b ρ,
      show ((↑(-50 : ℤ) : ℝ) / (↑13 : ℤ)) = -50 / 13 from by norm_num]

/-! ## 7. `g4cpS2_6` and the full `g4cpCurv6`

`g4cpS2_6` is the twelve-term `dih2y` sum of `solY` under the four tetrahedral
permutations of the `y6` slice; its shadow is the same twelve `dih2y*` nodes.
`g4cpCurv6 = g4cpV2_6 − (2mm1/π)·g4cpS2_6 + (8mm2/π)·g4cpD2_6`, and the three
legs are consumed through their own identities, so the last `*_eval` is a
three-term composition (slots 6/7/8 of `ρ` carry `mm1`, `π`, `mm2`). -/

/-- The `g4cpS2_6` shadow (twelve `dih2y*` atoms, `solY` permutations). -/
abbrev S2v6 (a b c d e f : IExpr 9) : IExpr 9 :=
  dih2y6 a b c d e f +ₓ
  dih2y5 b c a e f d +ₓ
  dih2y4 c a b f d e +ₓ
  dih2y3 a e f d b c +ₓ
  dih2y2 e f a b c d +ₓ
  dih2y1 f a e c d b +ₓ
  dih2y6 d e c a b f +ₓ
  dih2y5 e c d b f a +ₓ
  dih2y4 c d e f a b +ₓ
  dih2y3 d b f a e c +ₓ
  dih2y2 b f d e c a +ₓ
  dih2y1 f d b c a e

/-- **C.2 identity, `g4cpS2_6`.** -/
theorem g4cpS2_6_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (S2v6 a b c d e f).evalReal ρ =
      g4cpS2_6 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
        (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) := by
  simp only [g4cpS2_6, S2v6]
  generalize hW1 : dih2y6 a b c d e f = W1
  generalize hW2 : dih2y5 b c a e f d = W2
  generalize hW3 : dih2y4 c a b f d e = W3
  generalize hW4 : dih2y3 a e f d b c = W4
  generalize hW5 : dih2y2 e f a b c d = W5
  generalize hW6 : dih2y1 f a e c d b = W6
  generalize hW7 : dih2y6 d e c a b f = W7
  generalize hW8 : dih2y5 e c d b f a = W8
  generalize hW9 : dih2y4 c d e f a b = W9
  generalize hW10 : dih2y3 d b f a e c = W10
  generalize hW11 : dih2y2 b f d e c a = W11
  generalize hW12 : dih2y1 f d b c a e = W12
  simp only [A2, C, IExpr.evalReal, Dyadic.toReal_int]
  rw [      show W1.evalReal ρ = ztgDihY2_y6 (a.evalReal ρ) (b.evalReal ρ)
          (c.evalReal ρ) (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) from by
        rw [← hW1]; exact dih2y6_eval a b c d e f ρ,
      show W2.evalReal ρ = ztgDihY2_y5 (b.evalReal ρ) (c.evalReal ρ)
          (a.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) (d.evalReal ρ) from by
        rw [← hW2]; exact dih2y5_eval b c a e f d ρ,
      show W3.evalReal ρ = ztgDihY2_y4 (c.evalReal ρ) (a.evalReal ρ)
          (b.evalReal ρ) (f.evalReal ρ) (d.evalReal ρ) (e.evalReal ρ) from by
        rw [← hW3]; exact dih2y4_eval c a b f d e ρ,
      show W4.evalReal ρ = ztgDihY2_y3 (a.evalReal ρ) (e.evalReal ρ)
          (f.evalReal ρ) (d.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ) from by
        rw [← hW4]; exact dih2y3_eval a e f d b c ρ,
      show W5.evalReal ρ = ztgDihY2_y2 (e.evalReal ρ) (f.evalReal ρ)
          (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ) (d.evalReal ρ) from by
        rw [← hW5]; exact dih2y2_eval e f a b c d ρ,
      show W6.evalReal ρ = ztgDihY2_y1 (f.evalReal ρ) (a.evalReal ρ)
          (e.evalReal ρ) (c.evalReal ρ) (d.evalReal ρ) (b.evalReal ρ) from by
        rw [← hW6]; exact dih2y1_eval f a e c d b ρ,
      show W7.evalReal ρ = ztgDihY2_y6 (d.evalReal ρ) (e.evalReal ρ)
          (c.evalReal ρ) (a.evalReal ρ) (b.evalReal ρ) (f.evalReal ρ) from by
        rw [← hW7]; exact dih2y6_eval d e c a b f ρ,
      show W8.evalReal ρ = ztgDihY2_y5 (e.evalReal ρ) (c.evalReal ρ)
          (d.evalReal ρ) (b.evalReal ρ) (f.evalReal ρ) (a.evalReal ρ) from by
        rw [← hW8]; exact dih2y5_eval e c d b f a ρ,
      show W9.evalReal ρ = ztgDihY2_y4 (c.evalReal ρ) (d.evalReal ρ)
          (e.evalReal ρ) (f.evalReal ρ) (a.evalReal ρ) (b.evalReal ρ) from by
        rw [← hW9]; exact dih2y4_eval c d e f a b ρ,
      show W10.evalReal ρ = ztgDihY2_y3 (d.evalReal ρ) (b.evalReal ρ)
          (f.evalReal ρ) (a.evalReal ρ) (e.evalReal ρ) (c.evalReal ρ) from by
        rw [← hW10]; exact dih2y3_eval d b f a e c ρ,
      show W11.evalReal ρ = ztgDihY2_y2 (b.evalReal ρ) (f.evalReal ρ)
          (d.evalReal ρ) (e.evalReal ρ) (c.evalReal ρ) (a.evalReal ρ) from by
        rw [← hW11]; exact dih2y2_eval b f d e c a ρ,
      show W12.evalReal ρ = ztgDihY2_y1 (f.evalReal ρ) (d.evalReal ρ)
          (b.evalReal ρ) (c.evalReal ρ) (a.evalReal ρ) (e.evalReal ρ) from by
        rw [← hW12]; exact dih2y1_eval f d b c a e ρ]


/-- The full `g4cpCurv6` shadow: `V2 − (2mm1/π)·S2 + (8mm2/π)·D2`. -/
abbrev curv6 (a b c d e f : IExpr 9) : IExpr 9 :=
  volY2 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)
    -ₓ D2 (C 2 *ₓ V 6) (V 7) *ₓ S2v6 a b c d e f
    +ₓ D2 (C 8 *ₓ V 8) (V 7) *ₓ D2v6 a b c d e f

/-- **C.2 identity, `g4cpCurv6`** (`L = −50/13`, `ρ 6 = mm1`, `ρ 7 = π`,
`ρ 8 = mm2`).  This is the single `*_eval` the certificate layer consumes. -/
theorem g4cpCurv6_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ)
    (h6 : ρ 6 = mm1) (h7 : ρ 7 = Real.pi) (h8 : ρ 8 = mm2) :
    (curv6 a b c d e f).evalReal ρ =
      g4cpCurv6 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
        (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) (-50 / 13) := by
  simp only [g4cpCurv6, curv6]
  generalize hVv : volY2 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f) = Vv
  generalize hSv : S2v6 a b c d e f = Sv
  generalize hDv : D2v6 a b c d e f = Dv
  simp only [A2, S2, M2, C, IExpr.evalReal, Dyadic.toReal_int]
  rw [show Vv.evalReal ρ = g4cpV2_6 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
          (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) from by
        rw [← hVv]; exact volY2_eval a b c d e f ρ,
      show Sv.evalReal ρ = g4cpS2_6 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
          (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) from by
        rw [← hSv]; exact g4cpS2_6_eval a b c d e f ρ,
      show Dv.evalReal ρ = g4cpD2_6 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
          (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) (-50 / 13) from by
        rw [← hDv]; exact g4cpD2_6_eval a b c d e f ρ,
      h6, h7, h8]
  push_cast
  ring

/-! ## 8. Audit -/

#print axioms Kepler.Text.D_eval
#print axioms Kepler.Text.DX1_eval
#print axioms Kepler.Text.DX2_eval
#print axioms Kepler.Text.DX3_eval
#print axioms Kepler.Text.D4_eval
#print axioms Kepler.Text.D5x_eval
#print axioms Kepler.Text.DX6_eval
#print axioms Kepler.Text.U_eval
#print axioms Kepler.Text.SP44_eval
#print axioms Kepler.Text.SA_eval
#print axioms Kepler.Text.Q1_eval
#print axioms Kepler.Text.dihX1_eval
#print axioms Kepler.Text.dihX2_eval
#print axioms Kepler.Text.dihX3_eval
#print axioms Kepler.Text.dihX4_eval
#print axioms Kepler.Text.dihX5_eval
#print axioms Kepler.Text.dihX6_eval
#print axioms Kepler.Text.dih2x1_eval
#print axioms Kepler.Text.dih2x2_eval
#print axioms Kepler.Text.dih2x3_eval
#print axioms Kepler.Text.dih2x4_eval
#print axioms Kepler.Text.dih2x5_eval
#print axioms Kepler.Text.dih2x6_eval
#print axioms Kepler.Text.dih2y1_eval
#print axioms Kepler.Text.dih2y2_eval
#print axioms Kepler.Text.dih2y3_eval
#print axioms Kepler.Text.dih2y4_eval
#print axioms Kepler.Text.dih2y5_eval
#print axioms Kepler.Text.dih2y6_eval
#print axioms Kepler.Text.lm_eval
#print axioms Kepler.Text.LC_eval
#print axioms Kepler.Text.dihY1_eval
#print axioms Kepler.Text.g4cpD2_6_eval
#print axioms Kepler.Text.g4cpS2_6_eval
#print axioms Kepler.Text.g4cpCurv6_eval

/-! ## 9. Sample `hcurv`, mechanism: eight kernel sub-boxes glued by `SignCert.glue`

The V4 `y6` sample `(y1,y2,y3,y4,y5) = (5/2, 9/4, 5/2, 11/4, 2)` on
`t = y6 ∈ (2, 2.4635)`.  `curv6S` is the joint shadow (all three legs), so the
certificate below is *joint evaluation*, not the (dead) per-leg assembly of
`Gamma4SignSmoke.curv6_le_of_legs`.

**Box count calibration (measured, `DELIVERY.md` §5).**  The natural interval
extension of this joint expression is `O(w)` in the box width (`Σ|f'| ≈ 90`),
not `O(w²)`:

| width `w` | interval of `0 − curv6` on the first box `[2, 2+w]` |
|---|---|
| 1/64   | `[−0.3954, +1.0107]` |
| 1/128  | `[−0.0319, +0.6755]` |
| 1/256  | `[+0.1467, +0.5044]` |
| 1/512  | `[+0.2354, +0.4176]` |
| 1/1024 | `[+0.2796, +0.3738]` |
| 1/2048 | `[+0.3016, +0.3519]` |

(the interval *width* halves when `w` halves: `O(w)`, coefficient `≈ 90`).
So a *passing* box needs `w ≤ 1/256`: **119 sub-boxes** cover the whole window
`[2, 631/256]` (verified by `#eval`: all 119 pass, min lower end `+0.146737`);
at `1/128` the first box fails.  The eight boxes below are
the mechanism (real kernel `checkPos` + `SignCert.glue` with strict overlaps);
closing the full window is a separate 119-box commit (≈23 min kernel), and an
`O(w²)` centered form would cut it to ≈11 boxes (engine work, not this lane).
-/

/-- Dyadic constructor. -/
abbrev cvDy (m e : ℤ) : Kepler.Interval.Dyadic := ⟨m, e⟩

/-- Joint `g4cpCurv6` shadow at the sample (`y6 = t` in slot 0). -/
abbrev curv6S : IExpr 9 :=
  curv6 (CY 5 (-1)) (CY 9 (-2)) (CY 5 (-1)) (CY 11 (-2)) (C 2) (V 0)

/-- The certificate goal `0 − g4cpCurv6`. -/
abbrev curv6SGoal : IExpr 9 := S2 (C 0) curv6S

/-- The real assignment: `t` in slot 0, `mm1/π/mm2` in slots 6/7/8
(`mm1`/`mm2` are `noncomputable`, hence the marker). -/
noncomputable abbrev curvRho (t : ℝ) : Fin 9 → ℝ := ![t, 0, 0, 0, 0, 0, mm1, Real.pi, mm2]

/-- Sub-box `k`: `t ∈ [2 + k/512, 2 + (k+2)/512]` (width `1/256`), with
`mm1 ∈ [1.0045996, 1.0140009]`, `π ∈ [3.1415911, 3.1416006]`,
`mm2 ∈ [0.0247993, 0.0255709]` (enclosing `g4d_mm1_bounds` /
`g4d_pi_bounds` / `g4d_mm2_bounds`). -/
abbrev sBox (k : ℕ) : Fin 9 → DInterval :=
  ![⟨cvDy (1024 + (k : ℤ)) (-9), cvDy (1026 + (k : ℤ)) (-9)⟩,
    ⟨cvDy 0 0, cvDy 0 0⟩, ⟨cvDy 0 0, cvDy 0 0⟩, ⟨cvDy 0 0, cvDy 0 0⟩,
    ⟨cvDy 0 0, cvDy 0 0⟩, ⟨cvDy 0 0, cvDy 0 0⟩,
    ⟨cvDy 1053399 (-20), cvDy 1063257 (-20)⟩,
    ⟨cvDy 3294197 (-20), cvDy 3294207 (-20)⟩,
    ⟨cvDy 26004 (-20), cvDy 26813 (-20)⟩]

/-- Membership of the real assignment in the box. -/
theorem sBox_mem (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (2 + (k : ℝ) / 512) (2 + ((k : ℝ) + 2) / 512)) :
    ∀ i, (sBox k i).mem (curvRho t i) := by
  intro i
  obtain ⟨ht1, ht2⟩ := ht
  fin_cases i
  · -- slot 0: `t`
    constructor
    · show (cvDy (1024 + (k : ℤ)) (-9)).toReal ≤ t
      rw [cvDy, Dyadic.toReal_def]
      have h2 : ((1024 + (k : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ ((-9 : ℤ)) = 2 + (k : ℝ) / 512 := by
        push_cast; ring
      rw [h2]; exact ht1
    · show t ≤ (cvDy (1026 + (k : ℤ)) (-9)).toReal
      rw [cvDy, Dyadic.toReal_def]
      have h2 : ((1026 + (k : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ ((-9 : ℤ)) = 2 + ((k : ℝ) + 2) / 512 := by
        push_cast; ring
      rw [h2]; exact ht2
  · constructor <;> simp [curvRho, sBox, cvDy, Kepler.Interval.Dyadic.toReal_def]
  · constructor <;> simp [curvRho, sBox, cvDy, Kepler.Interval.Dyadic.toReal_def]
  · constructor <;> simp [curvRho, sBox, cvDy, Kepler.Interval.Dyadic.toReal_def]
  · constructor <;> simp [curvRho, sBox, cvDy, Kepler.Interval.Dyadic.toReal_def]
  · constructor <;> simp [curvRho, sBox, cvDy, Kepler.Interval.Dyadic.toReal_def]
  · -- slot 6: `mm1`
    obtain ⟨h1, h2⟩ := g4d_mm1_bounds
    constructor
    · show (cvDy 1053399 (-20)).toReal ≤ mm1
      rw [cvDy, Dyadic.toReal_def]
      have h3 : ((1053399 : ℤ) : ℝ) * (2 : ℝ) ^ ((-20 : ℤ)) = 1053399 / 1048576 := by norm_num
      rw [h3]
      have h4 : ((1053399 : ℝ) / 1048576) ≤ 5023 / 5000 := by norm_num
      linarith
    · show mm1 ≤ (cvDy 1063257 (-20)).toReal
      rw [cvDy, Dyadic.toReal_def]
      have h3 : ((1063257 : ℤ) : ℝ) * (2 : ℝ) ^ ((-20 : ℤ)) = 1063257 / 1048576 := by norm_num
      rw [h3]
      have h4 : (507 / 500 : ℝ) ≤ 1063257 / 1048576 := by norm_num
      linarith
  · -- slot 7: `π`
    obtain ⟨h1, h2⟩ := g4d_pi_bounds
    constructor
    · show (cvDy 3294197 (-20)).toReal ≤ Real.pi
      rw [cvDy, Dyadic.toReal_def]
      have h3 : ((3294197 : ℤ) : ℝ) * (2 : ℝ) ^ ((-20 : ℤ)) = 3294197 / 1048576 := by norm_num
      rw [h3]
      have h4 : ((3294197 : ℝ) / 1048576) ≤ 3.141592 := by norm_num
      linarith
    · show Real.pi ≤ (cvDy 3294207 (-20)).toReal
      rw [cvDy, Dyadic.toReal_def]
      have h3 : ((3294207 : ℤ) : ℝ) * (2 : ℝ) ^ ((-20 : ℤ)) = 3294207 / 1048576 := by norm_num
      rw [h3]
      have h4 : (3.1416 : ℝ) ≤ 3294207 / 1048576 := by norm_num
      linarith
  · -- slot 8: `mm2`
    obtain ⟨h1, h2⟩ := g4d_mm2_bounds
    constructor
    · show (cvDy 26004 (-20)).toReal ≤ mm2
      rw [cvDy, Dyadic.toReal_def]
      have h3 : ((26004 : ℤ) : ℝ) * (2 : ℝ) ^ ((-20 : ℤ)) = 26004 / 1048576 := by norm_num
      rw [h3]
      have h4 : ((26004 : ℝ) / 1048576) ≤ 0.0248 := by norm_num
      linarith
    · show mm2 ≤ (cvDy 26813 (-20)).toReal
      rw [cvDy, Dyadic.toReal_def]
      have h3 : ((26813 : ℤ) : ℝ) * (2 : ℝ) ^ ((-20 : ℤ)) = 26813 / 1048576 := by norm_num
      rw [h3]
      have h4 : (0.02557 : ℝ) ≤ 26813 / 1048576 := by norm_num
      linarith

/-- **C.2 at the sample**: the joint shadow evaluates to `g4cpCurv6 (−50/13)`. -/
theorem curv6S_eval_sample (t : ℝ) :
    curv6S.evalReal (curvRho t) =
      g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13) := by
  have h := g4cpCurv6_eval (CY 5 (-1)) (CY 9 (-2)) (CY 5 (-1)) (CY 11 (-2))
    (C 2) (V 0) (curvRho t) (by simp [curvRho]) (by simp [curvRho])
    (by simp [curvRho])
  have e1 : (CY 5 (-1) : IExpr 9).evalReal (curvRho t) = 5 / 2 := by
    simp only [CY, IExpr.evalReal, Dyadic.toReal_def]; norm_num
  have e2 : (CY 9 (-2) : IExpr 9).evalReal (curvRho t) = 9 / 4 := by
    simp only [CY, IExpr.evalReal, Dyadic.toReal_def]; norm_num
  have e4 : (CY 11 (-2) : IExpr 9).evalReal (curvRho t) = 11 / 4 := by
    simp only [CY, IExpr.evalReal, Dyadic.toReal_def]; norm_num
  have e5 : (C 2 : IExpr 9).evalReal (curvRho t) = 2 := by
    simp only [C, IExpr.evalReal, Dyadic.toReal_def]; norm_num
  have e6 : (V 0 : IExpr 9).evalReal (curvRho t) = t := rfl
  rw [e1, e2, e4, e5, e6] at h
  simpa [curv6S] using h

/-- The certificate goal is `0 − curv6` (`evalReal` of the `.sub` node). -/
theorem curv6SGoal_eval (ρ : Fin 9 → ℝ) :
    curv6SGoal.evalReal ρ = -curv6S.evalReal ρ := by
  show (C 0).evalReal ρ - curv6S.evalReal ρ = -curv6S.evalReal ρ
  simp only [C, IExpr.evalReal, Dyadic.toReal_def]
  norm_num

/-- Kernel certificate, sub-box `0` (`t ∈ [2+0/512, 2+(0+2)/512]`). -/
theorem curv6_check_b0 : checkPos (fillSqrt (sBox 0) curv6SGoal) (sBox 0) = true := by
  decide

/-- Kernel certificate, sub-box `1` (`t ∈ [2+1/512, 2+(1+2)/512]`). -/
theorem curv6_check_b1 : checkPos (fillSqrt (sBox 1) curv6SGoal) (sBox 1) = true := by
  decide

/-- Kernel certificate, sub-box `2` (`t ∈ [2+2/512, 2+(2+2)/512]`). -/
theorem curv6_check_b2 : checkPos (fillSqrt (sBox 2) curv6SGoal) (sBox 2) = true := by
  decide

/-- Kernel certificate, sub-box `3` (`t ∈ [2+3/512, 2+(3+2)/512]`). -/
theorem curv6_check_b3 : checkPos (fillSqrt (sBox 3) curv6SGoal) (sBox 3) = true := by
  decide

/-- Kernel certificate, sub-box `4` (`t ∈ [2+4/512, 2+(4+2)/512]`). -/
theorem curv6_check_b4 : checkPos (fillSqrt (sBox 4) curv6SGoal) (sBox 4) = true := by
  decide

/-- Kernel certificate, sub-box `5` (`t ∈ [2+5/512, 2+(5+2)/512]`). -/
theorem curv6_check_b5 : checkPos (fillSqrt (sBox 5) curv6SGoal) (sBox 5) = true := by
  decide

/-- Kernel certificate, sub-box `6` (`t ∈ [2+6/512, 2+(6+2)/512]`). -/
theorem curv6_check_b6 : checkPos (fillSqrt (sBox 6) curv6SGoal) (sBox 6) = true := by
  decide

/-- Kernel certificate, sub-box `7` (`t ∈ [2+7/512, 2+(7+2)/512]`). -/
theorem curv6_check_b7 : checkPos (fillSqrt (sBox 7) curv6SGoal) (sBox 7) = true := by
  decide

/-- Sign on sub-box `0` (closed box). -/
theorem curv6_nonpos_b0 {t : ℝ}
    (ht : t ∈ Set.Icc (2 + (0 : ℝ) / 512) (2 + (2 : ℝ) / 512)) :
    g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13) ≤ 0 := by
  have ht' : t ∈ Set.Icc (2 + ((0 : ℕ) : ℝ) / 512) (2 + (((0 : ℕ) : ℝ) + 2) / 512) := by
    constructor
    · have h := ht.1; norm_num at h ⊢; linarith
    · have h := ht.2; norm_num at h ⊢; linarith
  have hmem := sBox_mem 0 ht'
  have hpos := checkPos_sound (fillSqrt (sBox 0) curv6SGoal) (sBox 0)
    (curv6_check_b0) (curvRho t) hmem
  rw [evalReal_fillSqrt] at hpos
  have hgoal : curv6SGoal.evalReal (curvRho t) =
      -(g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13)) := by
    rw [curv6SGoal_eval, curv6S_eval_sample t]
  rw [hgoal] at hpos
  linarith

/-- `SignCert` on sub-box `0` (open interval). -/
theorem curv6_sign_b0 :
    Kepler.Nli.Core.SignCert
      (fun t => g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13))
      (2 + (0 : ℝ) / 512) (2 + (2 : ℝ) / 512) :=
  ⟨fun t ht => curv6_nonpos_b0 ⟨ht.1.le, ht.2.le⟩⟩

/-- Sign on sub-box `1` (closed box). -/
theorem curv6_nonpos_b1 {t : ℝ}
    (ht : t ∈ Set.Icc (2 + (1 : ℝ) / 512) (2 + (3 : ℝ) / 512)) :
    g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13) ≤ 0 := by
  have ht' : t ∈ Set.Icc (2 + ((1 : ℕ) : ℝ) / 512) (2 + (((1 : ℕ) : ℝ) + 2) / 512) := by
    constructor
    · have h := ht.1; norm_num at h ⊢; linarith
    · have h := ht.2; norm_num at h ⊢; linarith
  have hmem := sBox_mem 1 ht'
  have hpos := checkPos_sound (fillSqrt (sBox 1) curv6SGoal) (sBox 1)
    (curv6_check_b1) (curvRho t) hmem
  rw [evalReal_fillSqrt] at hpos
  have hgoal : curv6SGoal.evalReal (curvRho t) =
      -(g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13)) := by
    rw [curv6SGoal_eval, curv6S_eval_sample t]
  rw [hgoal] at hpos
  linarith

/-- `SignCert` on sub-box `1` (open interval). -/
theorem curv6_sign_b1 :
    Kepler.Nli.Core.SignCert
      (fun t => g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13))
      (2 + (1 : ℝ) / 512) (2 + (3 : ℝ) / 512) :=
  ⟨fun t ht => curv6_nonpos_b1 ⟨ht.1.le, ht.2.le⟩⟩

/-- Sign on sub-box `2` (closed box). -/
theorem curv6_nonpos_b2 {t : ℝ}
    (ht : t ∈ Set.Icc (2 + (2 : ℝ) / 512) (2 + (4 : ℝ) / 512)) :
    g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13) ≤ 0 := by
  have ht' : t ∈ Set.Icc (2 + ((2 : ℕ) : ℝ) / 512) (2 + (((2 : ℕ) : ℝ) + 2) / 512) := by
    constructor
    · have h := ht.1; norm_num at h ⊢; linarith
    · have h := ht.2; norm_num at h ⊢; linarith
  have hmem := sBox_mem 2 ht'
  have hpos := checkPos_sound (fillSqrt (sBox 2) curv6SGoal) (sBox 2)
    (curv6_check_b2) (curvRho t) hmem
  rw [evalReal_fillSqrt] at hpos
  have hgoal : curv6SGoal.evalReal (curvRho t) =
      -(g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13)) := by
    rw [curv6SGoal_eval, curv6S_eval_sample t]
  rw [hgoal] at hpos
  linarith

/-- `SignCert` on sub-box `2` (open interval). -/
theorem curv6_sign_b2 :
    Kepler.Nli.Core.SignCert
      (fun t => g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13))
      (2 + (2 : ℝ) / 512) (2 + (4 : ℝ) / 512) :=
  ⟨fun t ht => curv6_nonpos_b2 ⟨ht.1.le, ht.2.le⟩⟩

/-- Sign on sub-box `3` (closed box). -/
theorem curv6_nonpos_b3 {t : ℝ}
    (ht : t ∈ Set.Icc (2 + (3 : ℝ) / 512) (2 + (5 : ℝ) / 512)) :
    g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13) ≤ 0 := by
  have ht' : t ∈ Set.Icc (2 + ((3 : ℕ) : ℝ) / 512) (2 + (((3 : ℕ) : ℝ) + 2) / 512) := by
    constructor
    · have h := ht.1; norm_num at h ⊢; linarith
    · have h := ht.2; norm_num at h ⊢; linarith
  have hmem := sBox_mem 3 ht'
  have hpos := checkPos_sound (fillSqrt (sBox 3) curv6SGoal) (sBox 3)
    (curv6_check_b3) (curvRho t) hmem
  rw [evalReal_fillSqrt] at hpos
  have hgoal : curv6SGoal.evalReal (curvRho t) =
      -(g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13)) := by
    rw [curv6SGoal_eval, curv6S_eval_sample t]
  rw [hgoal] at hpos
  linarith

/-- `SignCert` on sub-box `3` (open interval). -/
theorem curv6_sign_b3 :
    Kepler.Nli.Core.SignCert
      (fun t => g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13))
      (2 + (3 : ℝ) / 512) (2 + (5 : ℝ) / 512) :=
  ⟨fun t ht => curv6_nonpos_b3 ⟨ht.1.le, ht.2.le⟩⟩

/-- Sign on sub-box `4` (closed box). -/
theorem curv6_nonpos_b4 {t : ℝ}
    (ht : t ∈ Set.Icc (2 + (4 : ℝ) / 512) (2 + (6 : ℝ) / 512)) :
    g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13) ≤ 0 := by
  have ht' : t ∈ Set.Icc (2 + ((4 : ℕ) : ℝ) / 512) (2 + (((4 : ℕ) : ℝ) + 2) / 512) := by
    constructor
    · have h := ht.1; norm_num at h ⊢; linarith
    · have h := ht.2; norm_num at h ⊢; linarith
  have hmem := sBox_mem 4 ht'
  have hpos := checkPos_sound (fillSqrt (sBox 4) curv6SGoal) (sBox 4)
    (curv6_check_b4) (curvRho t) hmem
  rw [evalReal_fillSqrt] at hpos
  have hgoal : curv6SGoal.evalReal (curvRho t) =
      -(g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13)) := by
    rw [curv6SGoal_eval, curv6S_eval_sample t]
  rw [hgoal] at hpos
  linarith

/-- `SignCert` on sub-box `4` (open interval). -/
theorem curv6_sign_b4 :
    Kepler.Nli.Core.SignCert
      (fun t => g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13))
      (2 + (4 : ℝ) / 512) (2 + (6 : ℝ) / 512) :=
  ⟨fun t ht => curv6_nonpos_b4 ⟨ht.1.le, ht.2.le⟩⟩

/-- Sign on sub-box `5` (closed box). -/
theorem curv6_nonpos_b5 {t : ℝ}
    (ht : t ∈ Set.Icc (2 + (5 : ℝ) / 512) (2 + (7 : ℝ) / 512)) :
    g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13) ≤ 0 := by
  have ht' : t ∈ Set.Icc (2 + ((5 : ℕ) : ℝ) / 512) (2 + (((5 : ℕ) : ℝ) + 2) / 512) := by
    constructor
    · have h := ht.1; norm_num at h ⊢; linarith
    · have h := ht.2; norm_num at h ⊢; linarith
  have hmem := sBox_mem 5 ht'
  have hpos := checkPos_sound (fillSqrt (sBox 5) curv6SGoal) (sBox 5)
    (curv6_check_b5) (curvRho t) hmem
  rw [evalReal_fillSqrt] at hpos
  have hgoal : curv6SGoal.evalReal (curvRho t) =
      -(g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13)) := by
    rw [curv6SGoal_eval, curv6S_eval_sample t]
  rw [hgoal] at hpos
  linarith

/-- `SignCert` on sub-box `5` (open interval). -/
theorem curv6_sign_b5 :
    Kepler.Nli.Core.SignCert
      (fun t => g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13))
      (2 + (5 : ℝ) / 512) (2 + (7 : ℝ) / 512) :=
  ⟨fun t ht => curv6_nonpos_b5 ⟨ht.1.le, ht.2.le⟩⟩

/-- Sign on sub-box `6` (closed box). -/
theorem curv6_nonpos_b6 {t : ℝ}
    (ht : t ∈ Set.Icc (2 + (6 : ℝ) / 512) (2 + (8 : ℝ) / 512)) :
    g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13) ≤ 0 := by
  have ht' : t ∈ Set.Icc (2 + ((6 : ℕ) : ℝ) / 512) (2 + (((6 : ℕ) : ℝ) + 2) / 512) := by
    constructor
    · have h := ht.1; norm_num at h ⊢; linarith
    · have h := ht.2; norm_num at h ⊢; linarith
  have hmem := sBox_mem 6 ht'
  have hpos := checkPos_sound (fillSqrt (sBox 6) curv6SGoal) (sBox 6)
    (curv6_check_b6) (curvRho t) hmem
  rw [evalReal_fillSqrt] at hpos
  have hgoal : curv6SGoal.evalReal (curvRho t) =
      -(g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13)) := by
    rw [curv6SGoal_eval, curv6S_eval_sample t]
  rw [hgoal] at hpos
  linarith

/-- `SignCert` on sub-box `6` (open interval). -/
theorem curv6_sign_b6 :
    Kepler.Nli.Core.SignCert
      (fun t => g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13))
      (2 + (6 : ℝ) / 512) (2 + (8 : ℝ) / 512) :=
  ⟨fun t ht => curv6_nonpos_b6 ⟨ht.1.le, ht.2.le⟩⟩

/-- Sign on sub-box `7` (closed box). -/
theorem curv6_nonpos_b7 {t : ℝ}
    (ht : t ∈ Set.Icc (2 + (7 : ℝ) / 512) (2 + (9 : ℝ) / 512)) :
    g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13) ≤ 0 := by
  have ht' : t ∈ Set.Icc (2 + ((7 : ℕ) : ℝ) / 512) (2 + (((7 : ℕ) : ℝ) + 2) / 512) := by
    constructor
    · have h := ht.1; norm_num at h ⊢; linarith
    · have h := ht.2; norm_num at h ⊢; linarith
  have hmem := sBox_mem 7 ht'
  have hpos := checkPos_sound (fillSqrt (sBox 7) curv6SGoal) (sBox 7)
    (curv6_check_b7) (curvRho t) hmem
  rw [evalReal_fillSqrt] at hpos
  have hgoal : curv6SGoal.evalReal (curvRho t) =
      -(g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13)) := by
    rw [curv6SGoal_eval, curv6S_eval_sample t]
  rw [hgoal] at hpos
  linarith

/-- `SignCert` on sub-box `7` (open interval). -/
theorem curv6_sign_b7 :
    Kepler.Nli.Core.SignCert
      (fun t => g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13))
      (2 + (7 : ℝ) / 512) (2 + (9 : ℝ) / 512) :=
  ⟨fun t ht => curv6_nonpos_b7 ⟨ht.1.le, ht.2.le⟩⟩

/-- **Eight glued sub-boxes**: `g4cpCurv6 (sample) t (−50/13) ≤ 0` on
`t ∈ (2, 2 + 9/512) = (2, 2.017578)`, each box kernel-certified and glued with
strict overlaps (`2 + (k+1)/512 < 2 + (k+2)/512`). -/
theorem curv6_signCert_demo :
    Kepler.Nli.Core.SignCert
      (fun t => g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13))
      (2 + 0 / 512) (2 + 9 / 512) := by
  have h1 := Kepler.Nli.Core.SignCert.glue curv6_sign_b0 curv6_sign_b1 (by norm_num)
  have h2 := Kepler.Nli.Core.SignCert.glue h1 curv6_sign_b2 (by norm_num)
  have h3 := Kepler.Nli.Core.SignCert.glue h2 curv6_sign_b3 (by norm_num)
  have h4 := Kepler.Nli.Core.SignCert.glue h3 curv6_sign_b4 (by norm_num)
  have h5 := Kepler.Nli.Core.SignCert.glue h4 curv6_sign_b5 (by norm_num)
  have h6 := Kepler.Nli.Core.SignCert.glue h5 curv6_sign_b6 (by norm_num)
  exact Kepler.Nli.Core.SignCert.glue h6 curv6_sign_b7 (by norm_num)


/-! ### Closed-box sign certificates (for the zero-overlap 119-box chain)

`SignCert` is stated on *open* intervals, so gluing two adjacent boxes needs a
strict overlap (`SignCert.glue`).  A closed-box sign certificate glues at a
*shared* endpoint with no overlap at all, which is what the measured
119-box schedule (`w = 1/256`, no overlap) needs.  Every kernel certificate in
this file already gives the sign on the **closed** box (`checkPos_sound`), so
`ofClosed` is the only conversion. -/

/-- Sign on a *closed* interval. -/
def SignCertIcc (f : ℝ → ℝ) (a b : ℝ) : Prop := ∀ x ∈ Set.Icc a b, f x ≤ 0

/-- Closed-chain glue: `[a,b] ∪ [b,c] = [a,c]`, no overlap needed. -/
theorem SignCertIcc.glue {f : ℝ → ℝ} {a b c : ℝ}
    (h₁ : SignCertIcc f a b) (h₂ : SignCertIcc f b c) : SignCertIcc f a c :=
  fun x hx =>
    if hxb : x ≤ b then h₁ x ⟨hx.1, hxb⟩
    else h₂ x ⟨le_of_lt (lt_of_not_ge hxb), hx.2⟩

/-- Closed ⇒ open (`Ioo ⊆ Icc`). -/
theorem SignCertIcc.toSignCert {f : ℝ → ℝ} {a b : ℝ} (h : SignCertIcc f a b) :
    Kepler.Nli.Core.SignCert f a b :=
  ⟨fun x hx => h x ⟨hx.1.le, hx.2.le⟩⟩

/-! ## 10. Audit (sample certificate) -/

#print axioms Kepler.Text.curv6S_eval_sample
#print axioms Kepler.Text.curv6_check_b0
#print axioms Kepler.Text.curv6_check_b7
#print axioms Kepler.Text.curv6_nonpos_b0
#print axioms Kepler.Text.curv6_signCert_demo

/-! ### Structural helpers -/

#print axioms Kepler.Text.evalR_add
#print axioms Kepler.Text.evalR_sub
#print axioms Kepler.Text.evalR_mul
#print axioms Kepler.Text.evalR_neg
#print axioms Kepler.Text.evalR_div
#print axioms Kepler.Text.evalR_sqrt
#print axioms Kepler.Text.evalR_const
#print axioms Kepler.Text.evalR_var
#print axioms Kepler.Text.evalR_p2
#print axioms Kepler.Text.SignCertIcc.glue
#print axioms Kepler.Text.SignCertIcc.toSignCert


end Kepler.Text
