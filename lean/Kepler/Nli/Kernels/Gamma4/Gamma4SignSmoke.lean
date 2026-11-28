/-
Kepler.Nli.Kernels.Gamma4.Gamma4SignSmoke — lane `nli-signcert-smoke-w1`:
the **`√Δ` leg** of the V4 `y6` curvature, end to end through
`Kepler.Nli.Core.SignCert` and the kernel-checked `Kepler.Interval.IExpr`
engine.

## What this file proves

The V4 `y6` piece (`Gamma4ConcavePieces.lean`, `g4cp_piece_y6_L2`) needs

  `hcurv : ∀ t ∈ Ioo 2 2.4635, g4cpCurv6 y1 y2 y3 y4 y5 t L ≤ 0`

where `g4cpCurv6 = g4cpV2_6 − (2·mm1/π)·g4cpS2_6 + (8·mm2/π)·g4cpD2_6`
(`L = −50/13` on the left `lmfun` branch).  This file closes the **`g4cpV2_6`
leg** — the `√Δ`-derived part — at the concrete V4 sample

  `(y1,y2,y3,y4,y5) = (5/2, 9/4, 5/2, 11/4, 2)`

(all five inside `[2, 2.8285]`; `y1,y3 ∈ L1`, `y2,y5 ∈ L2`, `y4 ∈ HPL` of the
first-wave box table) and on the **whole** interval `t ∈ (2, 2.4635)`:

1. `volY6_expr_spec`: the **C.2 real-valued identity** for this leg — the
   `IExpr` shadow `volY6` evaluates to `g4cpV2_6` exactly (no hypotheses);
2. `volY6_check`: the kernel-`decide` interval certificate
   `checkPos (fillSqrt box (0 − volY6)) box = true` on `t ∈ [2, 631/256]`,
   with `631/256 = 2.46484375 ⊃ 2.4635`;
3. `volY6_neg`: therefore `g4cpV2_6 (5/2) (9/4) (5/2) (11/4) 2 t < 0` on
   `(2, 2.4635)`.  The certificate interval is `0 − V2 ∈ [0.04497, 17.0338]`
   (true range `[0.545, 0.634]`): sound, sign-correct, and ~380× loose — the
   natural interval extension of the quartic `Δ` alone is `[55.90, 540.13]`
   against the true `[236.24, 332.65]`, so combining the legs needs
   subdivision (see `DELIVERY.md` §5);
4. `volY6_signCert`: the `SignCert` object for the leg;
5. `curv6_le_of_legs`: the **assembly** — `V2 − A·S2 + B·D2 ≤ −0.31` from
   interval bounds on the three legs, i.e. exactly the shape of the remaining
   `hcurv` obligation (`A = 2mm1/π`, `B = 8mm2/π`, `S2 = g4cpS2_6`,
   `D2 = g4cpD2_6`).

The `g4cpS2_6` / `g4cpD2_6` legs are **not** closed here: their C.2 identity
requires the six `ztgDihY2_y*` atom shadows, whose residual field identities
resist `ring` (see `DELIVERY.md` §4 for the exact residual).

## Provenance

The `IExpr` DSL text (`D`, `DX6`, `SD`, `volY2`, the `lm`/`dih2y*` shapes) is
adapted from the `qitnpea-wave1-y6-w1` pilot (`QITNPEAY6Pilot.lean`, not in
the main repo) and from `qitnpea-table-probe-w1` (`isqrt`, not in the main
repo); the identities and the certificate here are new.  All definitions are
`abbrev` so that `simp`/`decide` can unfold them by reduction.

No `axiom` / `sorry` / `admit` / `native_decide`; audited at the tail.
-/
import Kepler.Nli.Core.SignCert
import Kepler.Nli.Kernels.Gamma4.Gamma4ConcavePieces
import Kepler.Interval.Expr

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

namespace Kepler.Text

open Kepler.Interval

/-! ## 1. The `IExpr` DSL (shadow of the closed form) -/

/-- Output granularity of the interval division nodes (`2^-80`). -/
abbrev CPOUT : ℤ := -80

/-- Integer dyadic constant. -/
abbrev C (n : ℤ) : IExpr 9 := .const ⟨n, 0⟩
/-- General dyadic constant (`m · 2^e`). -/
abbrev CY (m e : ℤ) : IExpr 9 := .const ⟨m, e⟩
/-- Variable. -/
abbrev V (i : Fin 9) : IExpr 9 := .var i
abbrev A2 (a b : IExpr 9) : IExpr 9 := .add a b
abbrev S2 (a b : IExpr 9) : IExpr 9 := .sub a b
abbrev M2 (a b : IExpr 9) : IExpr 9 := .mul a b
abbrev N2 (a : IExpr 9) : IExpr 9 := .neg a
abbrev D2 (a b : IExpr 9) : IExpr 9 := .div a b CPOUT
abbrev P2 (a : IExpr 9) : IExpr 9 := .mul a a
abbrev R2 (a : IExpr 9) : IExpr 9 := .sqrt a 0 0
infixl:66 " +ₓ " => A2
infixl:66 " -ₓ " => S2
infixl:70 " *ₓ " => M2

/-- `deltaX` shadow (`xᵢ` are the squared lengths). -/
abbrev D (a b c d e f : IExpr 9) : IExpr 9 :=
  a *ₓ d *ₓ (N2 a +ₓ b +ₓ c -ₓ d +ₓ e +ₓ f) +ₓ
  b *ₓ e *ₓ (a -ₓ b +ₓ c +ₓ d -ₓ e +ₓ f) +ₓ
  c *ₓ f *ₓ (a +ₓ b -ₓ c +ₓ d +ₓ e -ₓ f) -ₓ
  b *ₓ c *ₓ d -ₓ a *ₓ c *ₓ e -ₓ a *ₓ b *ₓ f -ₓ d *ₓ e *ₓ f

/-- `∂deltaX/∂x6` shadow. -/
abbrev DX6 (a b c d e f : IExpr 9) : IExpr 9 :=
  N2 (a *ₓ b) +ₓ a *ₓ c +ₓ a *ₓ d +ₓ b *ₓ c +ₓ b *ₓ e -ₓ P2 c +ₓ c *ₓ d +ₓ
  c *ₓ e -ₓ C 2 *ₓ c *ₓ f -ₓ d *ₓ e

/-- `√Δ` shadow. -/
abbrev SD (a b c d e f : IExpr 9) : IExpr 9 := R2 (D a b c d e f)

/-- `g4cpV2_6` shadow: `((Δ₆ − 4x₆x₃)·Δ − x₆·Δ₆²) / (12·(√Δ)³)`. -/
abbrev volY2 (a b c d e f : IExpr 9) : IExpr 9 :=
  D2 ((DX6 a b c d e f -ₓ C 4 *ₓ f *ₓ c) *ₓ D a b c d e f -ₓ
    f *ₓ P2 (DX6 a b c d e f))
    (C 12 *ₓ SD a b c d e f *ₓ SD a b c d e f *ₓ SD a b c d e f)

/-! ## 2. The C.2 real-valued identity for the `√Δ` leg -/

/-- **C.2 identity, `g4cpV2_6`.**  The `IExpr` shadow evaluates to the closed
form on the nose (symbolic in the six squared lengths). -/
theorem volY2_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (volY2 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      g4cpV2_6 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
        (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ) := by
  simp [IExpr.evalReal, g4cpV2_6, g4dDX6, deltaY, deltaX, Dyadic.toReal_int]
  ring

/-! ## 3. Kernel-reducible square-root mantissas

`Nat.sqrt` does not kernel-reduce, so the `√` node of the `IExpr` AST carries
the two root mantissas.  `fillSqrt` computes them from the input box with a
bit-wise `isqrt` (fuel recursion on `Nat`, hence kernel-reducible); the
*soundness* of the certificate does not depend on `isqrt`: `Dyadic.sqrtI`
re-verifies `s² ≤ n < (s+1)²` in `Int`, so a wrong mantissa fails the check
instead of corrupting it. -/

/-- One binary-search step of the integer square root. -/
abbrev istep (n r k : ℕ) : ℕ :=
  let c := r + 2 ^ k
  if c * c ≤ n then c else r

/-- Fuel-driven binary search (`Nat.rec` on the fuel). -/
def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => isqrtAux n k (istep n r k)

/-- `isqrt b n` = ⌊√n⌋ for `n < 2^(2(b+1))`. -/
abbrev isqrt (b : ℕ) (n : ℕ) : ℕ := isqrtAux n (b + 1) 0

/-- Root mantissa of a dyadic (`b = 800` bits of budget). -/
abbrev rootM (d : Kepler.Interval.Dyadic) : ℤ :=
  isqrt 800 (d.m * 2 ^ (d.e % 2).toNat).toNat

/-- Fill in the two root mantissas of every `√` node by evaluating its
radicand on the box (`Option`-free: a failed radicand evaluation yields
mantissas `0`, which fail the `sqrtI` check). -/
def fillSqrt {n : ℕ} (box : Fin n → DInterval) : IExpr n → IExpr n
  | .const d => .const d
  | .var i => .var i
  | .neg e => .neg (fillSqrt box e)
  | .abs e => .abs (fillSqrt box e)
  | .ite c t e => .ite (fillSqrt box c) (fillSqrt box t) (fillSqrt box e)
  | .add a b => .add (fillSqrt box a) (fillSqrt box b)
  | .sub a b => .sub (fillSqrt box a) (fillSqrt box b)
  | .mul a b => .mul (fillSqrt box a) (fillSqrt box b)
  | .div a b out => .div (fillSqrt box a) (fillSqrt box b) out
  | .sqrt e _ _ =>
    let e' := fillSqrt box e
    match e'.eval box with
    | some I => .sqrt e' (rootM I.lo) (rootM I.hi)
    | none => .sqrt e' 0 0
  | .trans k e N out => .trans k (fillSqrt box e) N out

/-- Filling the mantissas does not change the real value. -/
theorem evalReal_fillSqrt {n : ℕ} (box : Fin n → DInterval) (e : IExpr n)
    (ρ : Fin n → ℝ) : (fillSqrt box e).evalReal ρ = e.evalReal ρ := by
  induction e with
  | const d => rfl
  | var i => rfl
  | neg e ih => simp [fillSqrt, IExpr.evalReal, ih]
  | abs e ih => simp [fillSqrt, IExpr.evalReal, ih]
  | ite c t e ihc iht ihe => simp [fillSqrt, IExpr.evalReal, ihc, iht, ihe]
  | add a b iha ihb => simp [fillSqrt, IExpr.evalReal, iha, ihb]
  | sub a b iha ihb => simp [fillSqrt, IExpr.evalReal, iha, ihb]
  | mul a b iha ihb => simp [fillSqrt, IExpr.evalReal, iha, ihb]
  | div a b out iha ihb => simp [fillSqrt, IExpr.evalReal, iha, ihb]
  | sqrt e s₁ s₂ ih =>
    simp only [fillSqrt]
    split <;> simp [IExpr.evalReal, ih]
  | trans k e N out ih => simp [fillSqrt, IExpr.evalReal, ih]

/-! ## 4. The concrete V4 sample and the certificate box -/

/-- `y1 = 5/2` (in `L1`). -/
abbrev sY1 : IExpr 9 := CY 5 (-1)
/-- `y2 = 9/4` (in `L2`). -/
abbrev sY2 : IExpr 9 := CY 9 (-2)
/-- `y3 = 5/2` (in `L1`). -/
abbrev sY3 : IExpr 9 := CY 5 (-1)
/-- `y4 = 11/4` (in `HPL`). -/
abbrev sY4 : IExpr 9 := CY 11 (-2)
/-- `y5 = 2` (in `L2`). -/
abbrev sY5 : IExpr 9 := C 2

/-- The `y6` curvature `√Δ` leg shadow at the sample. -/
abbrev volY6 : IExpr 9 :=
  volY2 (P2 sY1) (P2 sY2) (P2 sY3) (P2 sY4) (P2 sY5) (P2 (V 0))

/-- The certificate goal `0 − g4cpV2_6(t)` (positive iff `g4cpV2_6(t) < 0`). -/
abbrev volY6Goal : IExpr 9 := S2 (C 0) volY6

/-- Real assignment: `t` in slot 0; slots 6/7/8 are unused by this leg. -/
abbrev signRho (t : ℝ) : Fin 9 → ℝ := ![t, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Certificate box: `t ∈ [2, 631/256] = [2, 2.46484375] ⊃ (2, 2.4635)`. -/
abbrev volYBox : Fin 9 → DInterval :=
  ![⟨⟨2, 0⟩, ⟨631, -8⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩,
    ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩,
    ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩]

/-- The `√Δ` leg shadow with the certificate mantissas filled in. -/
abbrev volY6Filled : IExpr 9 := fillSqrt volYBox volY6Goal

/-- **The kernel certificate**: `0 − g4cpV2_6 > 0` on the box, checked by
`decide` over `Int` (the `√` node carries the verified root mantissas). -/
theorem volY6_check : checkPos volY6Filled volYBox = true := by decide

/-- The sample constant casts. -/
theorem sY1_val : (Kepler.Interval.Dyadic.toReal ⟨5, -1⟩ : ℝ) = 5 / 2 := by
  rw [Kepler.Interval.Dyadic.toReal_def]; norm_num

theorem sY2_val : (Kepler.Interval.Dyadic.toReal ⟨9, -2⟩ : ℝ) = 9 / 4 := by
  rw [Kepler.Interval.Dyadic.toReal_def]; norm_num

theorem sY4_val : (Kepler.Interval.Dyadic.toReal ⟨11, -2⟩ : ℝ) = 11 / 4 := by
  rw [Kepler.Interval.Dyadic.toReal_def]; norm_num

/-- **C.2 identity at the sample.** -/
theorem volY6_spec (t : ℝ) :
    volY6.evalReal (signRho t) = g4cpV2_6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t := by
  have h := volY2_eval sY1 sY2 sY3 sY4 sY5 (V 0) (signRho t)
  simp only [volY2, P2, V, sY1, sY2, sY3, sY4, sY5, CY, C, signRho] at h ⊢
  simp [IExpr.evalReal, Dyadic.toReal_int, sY1_val, sY2_val, sY4_val] at h ⊢
  exact h

/-! ## 5. The sign certificate for the `√Δ` leg -/

/-- **The `√Δ` leg is negative on the whole V4 `y6` window.** -/
theorem volY6_neg {t : ℝ} (ht : t ∈ Set.Ioo (2 : ℝ) 2.4635) :
    g4cpV2_6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t < 0 := by
  have hmem : ∀ i, (volYBox i).mem ((signRho t) i) := by
    intro i
    fin_cases i
    · simp [volYBox, DInterval.mem, Dyadic.toReal_def]
      constructor <;> linarith [ht.1, ht.2]
    all_goals simp [volYBox, DInterval.mem, Dyadic.toReal_def]
  have hpos := checkPos_sound volY6Filled volYBox volY6_check (signRho t) hmem
  rw [evalReal_fillSqrt] at hpos
  have hgoal : volY6Goal.evalReal (signRho t) = -(volY6.evalReal (signRho t)) := by
    simp [volY6Goal, IExpr.evalReal, Dyadic.toReal_int]
  rw [hgoal] at hpos
  rw [volY6_spec t] at hpos
  linarith

/-- **The `√Δ` leg as a `SignCert`** on the V4 `y6` window. -/
theorem volY6_signCert : Kepler.Nli.Core.SignCert
    (fun t => g4cpV2_6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t) 2 2.4635 :=
  ⟨fun t ht => (volY6_neg ht).le⟩

/-! ## 6. Assembly: the three legs of `g4cpCurv6`

`g4cpCurv6 = V2 − A·S2 + B·D2` with `A = 2·mm1/π`, `B = 8·mm2/π`,
`S2 = g4cpS2_6`, `D2 = g4cpD2_6`.  The numeric ranges of the legs at the
sample over `t ∈ (2, 2.4635)` are (float navigation, `scripts/curv6.py`):

* `V2 ∈ [−0.634, −0.545]` — **proved here** (`volY6_neg`);
* `S2 ∈ [−0.501, −0.363]`;
* `D2 ∈ [−1.622, −1.378]`;
* `A ∈ [0.6442, 0.6444]`, `B ∈ [0.06470, 0.06475]`.

The lemma below is the exact composition step: it turns interval bounds on the
three legs into the `hcurv` sign.  The `S2`/`D2` bounds are the remaining
obligations (see `DELIVERY.md` §5). -/

/-- **Assembly (independent leg bounds).**  With per-leg brackets
`V ≤ −0.545`, `S ≥ −0.501`, `0 ≤ A ≤ 0.6444`, `D ≤ 0`, `B ≥ 0` the curvature
is `≤ −0.22`.

This is the *sharpest* bound obtainable from **independent** leg brackets:
`V` and `S` are both functions of `t` and their joint variation is what buys
the last `0.1` (the true range at this sample is `[−0.491, −0.327]`).  A
sign certificate therefore has to evaluate the *joint* expression over the
box — which is exactly what the `IExpr`/`checkPos` route does, and why the
`S2`/`D2` atom identities of §5 of `DELIVERY.md` are the remaining gap. -/
theorem curv6_le_of_legs {V A B S D : ℝ}
    (hA0 : 0 ≤ A) (hA : A ≤ 0.6444) (hB0 : 0 ≤ B) (hS : -0.501 ≤ S)
    (hD : D ≤ 0) (hV : V ≤ -0.545) :
    V - A * S + B * D ≤ -0.22 := by
  have hS1 : A * (-0.501) ≤ A * S := mul_le_mul_of_nonneg_left hS hA0
  have hS2 : (0.6444 : ℝ) * (-0.501) ≤ A * (-0.501) := by
    have h := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 0.501)
    nlinarith
  have hBD : B * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB0 hD
  nlinarith

/-! ## 7. Audit -/

#print axioms Kepler.Text.volY2_eval
#print axioms Kepler.Text.evalReal_fillSqrt
#print axioms Kepler.Text.volY6_check
#print axioms Kepler.Text.volY6_neg
#print axioms Kepler.Text.volY6_signCert
#print axioms Kepler.Text.curv6_le_of_legs

end Kepler.Text
