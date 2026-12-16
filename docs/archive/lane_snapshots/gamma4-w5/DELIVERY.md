# DELIVERY — `gamma4-w5` (YOUOBF v2: parametric `D_s` envelopes → 4-var monotone slot)

Date 2026-11-05.  Work order `/tmp/gamma4-w5-workorder.md`.  Base HEAD at run
time `6e06e06d`; **no tracked file touched** (`git status` shows only the two
new untracked `.lean` files).  No commit, no `git add/stash/checkout`, no
`lake build`/`auto_gate.sh`.

## Status per work-order item

* **W5-a: GAP (quantified) + the base narrow envelope DONE.**
  Recommended Lipschitz route: the base half is built and machine-checked
  (`Gamma4Param.lean` + `Gamma4ParamD.lean`, 532 lines, 29 audited
  declarations, all standard three axioms).  The Lipschitz half is a GAP with
  a hard negative result: per-`D` interval arithmetic cannot reach the
  required piece width with any feasible grid.
* **W5-b: GAP.**  `nliTskIYOUOBFsharpv2` still has **two** slots (`hmono`,
  `h2d`).  The corner-slice reduction is numerically viable (bound `+0.053`
  with the existing `lmfun(y1/2)=0` / `dihY ≤ π/2` handling) but needs the
  36 (slot, position-of-8) envelope family; only the six "8 at position 1"
  envelopes are built.
* **W5-c: reconnaissance DONE** (no proof attempted, as instructed).  The
  concavity route is the structurally right one and is cheaper than feared;
  numbers in §W5-c below.

## W5-a: why the work-order target `8e−3` is not sufficient

The work-order estimate `0.13/17 ≈ 8e−3` uses the numerical slot margin
0.1314.  Re-deriving the exact W4-style interval feed (`g4dDDihY` slot
bounds, `4.002`/`4` endpoint factors, `lmfun ∈ [0.9979,1]`, `dihY ≤ π/2`,
`c1 ≤ 0.6456`, `c2 ≥ 0.0651`) gives:

| quantity | value |
|---|---|
| true `∂gamma4/∂y_i` range on the v2 box (`i=2,3,5,6`) | `[0.1316, 0.1910]` |
| lower bound of the W4-style feed at per-`D` width 0 | `+0.058` (base loss 0.074, mostly `dihY ≤ π/2`) |
| measured coefficient mass per unit `D` width | `16.1` (W4's "17" confirmed) |
| **max admissible uniform per-`D` width** (bisection, 4 slots) | **3.57e−3 … 3.61e−3** |
| W4-style lower bound at width 8e−3 | `−0.071` (shortfall 0.071) |

So `8e−3` only works if the *zero-width* base bound is sharpened from 0.058
to ≈0.13 (i.e. a certified `dihY` evaluation, the same ~1e−1 rad precision
that route ① of W5-c needs).  With the current W4-style feed the safe target
is **≤3.6e−3**.

Measured per-`D` Lipschitz constants over the wide box (finite differences,
30k samples): `max |∂D_s/∂x1| = 0.150`, `max |∂D_s/∂x4| = 0.135` (x-space;
`0.85`/`0.71` in y-space).  Grid needed for a 3.6e−3 per-`D` width:
`N ≥ 72` per axis (`≈5.2e3` pieces) — the work order's 8×8 fallback gives a
per-cell width `≈3.2e−2` and a measured lower bound `−0.59` (sampled cells,
N=8), so the fallback does **not** work either.  For reference, N=16 sampled
gives `−0.31`.

Root cause (the real structural finding): the derivative `G_i` varies by only
0.06 over the whole 2-D box, but the 12-term `solY` block has exact
cross-slot cancellation; per-`D` interval arithmetic loses `16.1 × (D width)`
and cannot see it.  A viable proof must bound the **combination** `G_i` (or
its `(y1,y4)` Lipschitz constant), not the individual `D_s`.

Structural facts found on the way (numerical, 20k–40k samples):

* `lmfun(y1/2) = 0` on the **whole** wide `y1` range (`y1/2 ≥ hplus = 1.3254 >
  h0 = 1.26`); one of the six weighted terms is identically absent on the v2
  box.  This is a real simplification but does not remove the `S`-block loss.
* `G_i` is **increasing in `y4`** everywhere: `∂G/∂y4 ∈ [0.018, 0.139] > 0`.
  In `y1` it is decreasing in the mean but not uniformly (`∂G/∂y1 ∈
  [−0.10, +0.017]`, also at `y4 = 2`), so the minimum sits at
  `(y1,y4) = (√8, 2)` (sampled min `G = 0.1316`).
* **Work-order errata**: `y1²` lower end is `(2·hplus)² = 7.02674064`, not
  `7.03`; a `[7.03,8]` box would not cover the bank's `y1` range.  All
  numerics here use `x1 ≥ 7.02`.  The `y4² ≤ 6.76` end is a sound superset
  (`2·hminus < 2.6`).

## W5-a artifacts (new, untracked, each compiled with `-o`)

| file | lines | content |
|---|---:|---|
| `Kepler/Text/Gamma4Param.lean` | 251 | corner-slice predicate `g4w5Corner` (`x1=8`, `x4=4`, `x2,x3,x5,x6 ∈ [4,4.004001]`); two-sided atom enclosures `Δ ∈ [127.99,128.53]`, `Δ4 ∈ [−1e−4,0.129]`, `Δ5 ∈ [31.96,32.04]`, `Δ1 ∈ [−16.001,−15.935]`, `Δ2,Δ3,Δ6 ∈ [31.96,32.04]`, `u126,u135 ∈ [63.999,64.129]`, `L ∈ [−8,−7.983]`, `A ∈ [63.99,64.133]` |
| `Kepler/Text/Gamma4ParamD.lean` | 281 | the six `D` envelopes on the corner slice (`D1 [0.1237,0.1258]` width 2.1e−3, `D2,D3,D5,D6 [−0.1252,−0.1243]` 9.0e−4, `D4 [0.2494,0.2501]` 7.0e−4), the exact corner values `D1=1/8`, `D2=D3=D5=D6=−1/8`, `D4=1/4`, and box-level restatements |

Both files are ≤450 lines, `#print axioms` for every declaration, no
`sorry`/`admit`/`axiom`/`native_decide`.  Reproduce:

```
cd <repo>/lean
nice -n 19 lake env lean Kepler/Text/Gamma4Param.lean  -o .lake/build/lib/lean/Kepler/Text/Gamma4Param.olean
nice -n 19 lake env lean Kepler/Text/Gamma4ParamD.lean -o .lake/build/lib/lean/Kepler/Text/Gamma4ParamD.olean
```

(The work order wrote `.lake/build/lib/kepler/…`; this repo's actual layout is
`.lake/build/lib/lean/Kepler/…`, which is what W4 used and what the smoke
test requires.)

## W5-b: corner-slice reduction (numbers, not proof)

On the corner slice `(y1,y4) = (√8,2)`, per-pattern sampled `D` widths are
`≤4.5e−4`; the W4-style feed gives `∂gamma4/∂y_i ≥ +0.053` (>0) with the
crude `dihY ≤ π/2` and the `lmfun(y1/2)=0` simplification.  True value
`0.1314`.  With the new Lean envelopes (≤2.1e−3) the bound should stay
positive (the envelope width costs `16 × 1.5e−3 ≈ 0.024`); the missing work
is the 36-member `(slot s, position of x1=8)` envelope family (only the six
"8 at position 1" envelopes are in `Gamma4ParamD`).

## W5-c: `h2d` reconnaissance (two routes, no proof)

**Route ② (concavity) — viable and structurally right.**  Numerically the
2-D function `F(y1,y4) = gamma4fgcy y1 2 2 y4 2 2 lmfun` is **jointly
concave** on `[2hplus,√8] × [2,2.6]`:

| quantity | measured range |
|---|---|
| `F_{y1y1}` | `[−0.519, −0.195]` |
| `F_{y4y4}` | `[−0.974, −0.494]` |
| `det Hess F` | `[+0.090, +0.349]` |

A concave function attains its minimum on a rectangle at a corner, so `h2d`
reduces to four corner values: `F(2hplus,2) ≈ 2.41e−6` (the binding corner,
this is the W3-e `< 2.4e−6`!), `F(√8,2) = 0` (already proved:
`Gamma4Sharp.gamma4_at_sqrt8`), `F(2hplus,2.6) ≈ 0.0251`,
`F(√8,2.6) ≈ 0.0258`.  **Caveat**: concavity in each variable *separately*
would NOT suffice (counterexample `−(x−y)²`); joint concavity is needed.
Pieces needed: the second `y1`/`y4` partial chain of `gamma4`
(`∂D_s/∂x_i` kit + `∂²dihY`/`∂²solY`/`∂²vol4f`), ~2,000–2,700 lines, plus
three corner evaluations at ~1e−6 (~600–800 lines, shared with route ①).

**Route ① (high-precision value chain) — ~600–900 lines, but not sufficient
alone.**  A certified evaluation of one value at ~1e−6 needs: `π` to ~1e−7
(Mathlib only gives `1e−6` via `pi_gt_d6`/`pi_lt_d6`); `arcsin(1/3)` to
1e−7 (PA19's private `p19_arcsin_bounds` + `p19_sin_le_taylor9`/
`p19_sin_ge_taylor7` already achieve 1e−7); `sol0/tau0/mm1/mm2` upgraded
from the 1e−3…1e−2 `Gamma4EnvNum` boxes to ~1e−7; `atan2` via
`EulerAtn2Kit.ea1_atn2_xpos/ypos` (public) plus the arctan Taylor bracket
(LocalAuto11's private `la11_arctan_le_taylor5`; a lower twin is needed);
`√Δ`, `Δ4` at rational points by rational sqrt brackets.  At the binding
corner `(2hplus,2,2,2,2,2)` all coordinates are rational, so every `Δ/Δ4`
is rational and only `√`/`arctan` need bracketing.  But a point value alone
does not prove `h2d`: it must be combined with a 2-D min argument (route ②
concavity, or a partition).

## Axioms / totals

* 29 audited declarations, every one `[propext, Classical.choice, Quot.sound]`
  (logs in `logs/`).  Attached lemmas (`g4w5_pack`, `g4w5_negD`) are
  `private`, no axioms.
* New Lean lines: **532** (251 + 281).  Build wall time: 19 s + 12 s.
* Numeric evidence: `logs/w5_widths.log`, `logs/w5_report.log`,
  `scratch/*.py` (float64 replication of the Lean definitions, not proofs).

## Next-wave starting point

1. Build the shared **`∂D_s/∂x_i` kit** (bounds on all six `D_s` and their
   `x1`/`x4` partials on the wide box).  It unlocks *both* remaining slots:
   W5-b (monotonicity of `G_i` in `y4`, then a coarse `y1` partition) and
   W5-c route ② (joint concavity of `F` + 4 corner values).
2. Finish the corner-slice `D` envelope family (36 `(slot, position-of-8)`
   lemmas, ~5–8 lines per atom × 6 atoms per pattern) on top of
   `Gamma4Param`; then the W4-style feed proves `∂gamma4/∂y_i > 0` on the
   corner slice.
3. Do **not** retry a per-`D` uniform/grid envelope on the wide box: it needs
   `N ≥ 72` per axis and the 8×8 fallback fails by 0.59.
