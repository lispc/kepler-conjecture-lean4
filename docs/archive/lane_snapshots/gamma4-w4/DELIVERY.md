# DELIVERY — `gamma4-w4` (two-sided boxes → the two bank reductions)

Date 2026-11-05.  Work order `/tmp/gamma4-w4-workorder.md`.  Base HEAD at
build time `b8186014` (the work order quoted `2cb00bb8`; the other lanes had
committed `T11Proofs` + the 501 certificate shards while this lane ran, so HEAD
had moved — **no tracked file was touched by this lane**, `git status` shows
only the eight new untracked `.lean` files).  No commit, no `git add/stash/
checkout`, no `lake build`.

## Files (all new, untracked; each compiled with `-o`, all RC=0)

| file | lines | content |
|---|---:|---|
| `Gamma4EnvAtoms.lean` | 296 | monomial-relaxation kit; two-sided atom enclosures `Δ₄,Δ₅,Δ₁,Δ₂,Δ₃,Δ₆ ∈ [15.965,16.07]`, `u₁₂₆,u₁₃₅ ∈ [47.999,48.1]`, `L ∈ [−0.017,0.017]`; radical `A = √(4x₁Δ) ∈ [45.22,45.38]` via `Δ₄²+4x₁Δ = u₁₂₆u₁₃₅`; `Δ ∈ [127.67,128.71]` |
| `Gamma4Env.lean` | 382 | **W4-a**: `D1 ∈ [0.0579,0.0599]` (width 2.0e−3), `D2/D3/D5/D6 ∈ [−0.0593,−0.0585]` (8.0e−4), `D4 ∈ [0.17625,0.17709]` (8.4e−4); **W4-d** `g4d_dihXf_x1_pos` |
| `Gamma4EnvNum.lean` | 182 | **W4-b**: `π ∈ (3.141592,3.1416)`, `sol0 ∈ [0.550796,0.551408]`, `tau0 ∈ [1.538208,1.55048]`, `mm1 ∈ [1.0046,1.014]`, `mm2 ∈ [0.0248,0.02557]` |
| `Gamma4Mono0.lean` | 293 | box predicate `g4dRInBox [2,2.001]⁶`, 14 permutation preservers, `g4dDDihY` slot bounds, `lmfun ∈ [0.9979,1]`, `dihY ∈ [0,π/2]`, scalar combination lemmas |
| `Gamma4Mono.lean` | 293 | `∂vol4f/∂yᵢ ≤ 0.2138` on the RIBCYXU box, slots 1–3 |
| `Gamma4Mono2.lean` | 293 | same, slots 4–6 |
| `Gamma4VolY.lean` | 180 | `∂volY/∂yᵢ ≥ 0.2345`; `∂gamma4fgcy/∂yᵢ ≥ 0.0207 > 0` for all six slots |
| `Gamma4Feed.lean` | 309 | six coordinatewise monotonicities + `g4d_bank_RIBCYXUsharp : bank_TSKAJXYRIBCYXUsharp` |

Total 2,228 lines; every file ≤ 450 lines.  Zero `sorry`/`admit`/`axiom`/
`native_decide` tokens.

## Status per work-order item

* **W4-a DONE.**  All six `D_s` two-sided on `[4,4.004001]⁶`, absolute widths
  `D1` 2.0e−3, `D4` 8.4e−4, `D2,D3,D5,D6` 8.0e−4 — the measured box deviations
  are `≤ 2.1e−4` (sampled max 2.91e−4), so ~7–10× slack.  `D1` is exactly at
  the 2e−3 target; the other five are 2.5× better.
* **W4-b DONE.**  `π`, `sol0`, `tau0`, `mm1`, `mm2` two-sided at 1e−5…8e−4
  absolute (`mm2` width 7.7e−4 < 1e−3).
* **W4-c RIBCYXU DONE — the bank is proved.**  `∂gamma4fgcy/∂yᵢ ≥ 0.0207` on
  `[2,2.001]⁶` for all six slots, hence coordinatewise monotonicity, hence
  `g4d_bank_RIBCYXUsharp : bank_TSKAJXYRIBCYXUsharp` (PackingAuto21:354), with
  no hypotheses and the standard three axioms.
* **W4-c YOUOBF GAP (negative result, quantified).**  The four monotone slots
  (`y2,y3,y5,y6`) live on the wider `x`-box `y1² ∈ [7.03,8]`,
  `y4² ∈ [4,6.76]`; there the sampled `D_s` ranges have width **0.18–0.47**
  (`D1 [0.052,0.290]`, `D3 [−0.290,0.177]`, …).  A single interval per `D`
  therefore gives derivative error ≈ `17·0.2 ≈ 3`, while the slot margin is
  only 0.13 — uniform box enclosures **cannot** feed this slot.  It needs
  ≈ 8e−3 `D`-accuracy on that box (partition/parametric family in `y1,y4`),
  which is a separate wave.  The 2-variable `h2d` slot is the W3-e gap below.
* **W3-e still GAP (negative result, quantified).**  Needs
  `gamma4fgcy (2hplus,2,2,2,2,2) ≥ 0` certified to `< 2.4e−6`.  This wave
  supplies only ~1e−3 `D` boxes, ~8e−4 `mm2`, ~6e−4 `sol0`, and **no**
  certified `arctan`/`dihY` evaluation (only the crude range `[0,π/2]`), so
  the value evaluation is ~1e−2 accurate — **3–4 orders of magnitude short**;
  the alternative `y4`-concavity route still needs the second `y4`-derivative
  chain.  W3-e remains untouched.
* **W4-d DONE.**  `g4d_dihXf_x1_pos : 0 < g4dDihX1` on the box (the wave-2
  `x1` sign GAP, now a corollary of the two-sided `D1` enclosure).

## Axioms

79 audited declarations (`#print axioms`, raw in `logs/`; 11+7+7+16+3+3+12+20 by
file), every one the standard three
`[propext, Classical.choice, Quot.sound]`.  Including the two bank theorems
`g4d_bank_RIBCYXU_mono` and `g4d_bank_RIBCYXUsharp`.

## Reproduce

```
cd <repo>/lean
lake env lean Kepler/Text/Gamma4EnvAtoms.lean -o .lake/build/lib/lean/Kepler/Text/Gamma4EnvAtoms.olean
lake env lean Kepler/Text/Gamma4Env.lean      -o .lake/build/lib/lean/Kepler/Text/Gamma4Env.olean
lake env lean Kepler/Text/Gamma4EnvNum.lean   -o .lake/build/lib/lean/Kepler/Text/Gamma4EnvNum.olean
lake env lean Kepler/Text/Gamma4Mono0.lean    -o .lake/build/lib/lean/Kepler/Text/Gamma4Mono0.olean
lake env lean Kepler/Text/Gamma4Mono.lean     -o .lake/build/lib/lean/Kepler/Text/Gamma4Mono.olean
lake env lean Kepler/Text/Gamma4Mono2.lean    -o .lake/build/lib/lean/Kepler/Text/Gamma4Mono2.olean
lake env lean Kepler/Text/Gamma4VolY.lean     -o .lake/build/lib/lean/Kepler/Text/Gamma4VolY.olean
lake env lean Kepler/Text/Gamma4Feed.lean     -o .lake/build/lib/lean/Kepler/Text/Gamma4Feed.olean
```

## Next-wave starting point

1. `bank_TSKAJXYIYOUOBFsharpv2_of_reduce`: the `hmono` slot needs a
   parametric `D_s` family over `(y1,y4) ∈ [2hplus,√8]×[2,2hminus]`
   (all other coordinates remain in `[4,4.004001]`), accuracy ~8e−3.  The
   `h2d` slot needs the W3-e work below.  The other lane's ERRATA confirms
   `y1,y4` are non-monotone, so do not attempt a 6-variable route.
2. W3-e: certify `gamma4fgcy (2hplus,2⁵)` to `<2.4e−6` (needs certified
   `arctan2`/`π`/`√Δ` at ~1e−6 — PA19's `p19_arcsin_bounds` is a starting
   point but the `atn2` evaluation still has to be built), or the full
   `∂²gamma4/∂y4² ≤ 0` chain (second `x`-partials of `dihXf`).
3. Optional polish: tighten `D1` from 2.0e−3 to the ~8e−4 of the other five
   by splitting its numerator into the two monotone pieces
   `Δ₄(Δ+x₁Δ₁)` and `x₁ΔL` (the current proof loses ~0.8% on each side).
