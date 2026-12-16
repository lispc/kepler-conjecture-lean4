# DELIVERY — `gamma4-w3` (y-space derivative chain: volY → dihY → solY → vol4f → gamma4fgcy)

Date 2026-11-05, base HEAD `4f6993d9`.  Lane scope: land the whole y-partial
chain with explicit derivative expressions; no bank assembly, no sign claim
for `gamma4fgcy` beyond what is documented below.  Snapshots:
`~/c17_backup/lane_snapshots/gamma4-w3/`.

## Files (all new, untracked; no tracked file touched, no commit)

| file | lines | content |
|---|---:|---|
| `Gamma4Deriv3.lean` | 370 | `g4dDihX1..6` (named `dihXf` partial values), 13 `deltaX` + 13 `deltaY` edge-permutation invariances (the 14 tuples used by `solY`/`vol4f`), and the six `volY` y-partials |
| `Gamma4Deriv4.lean` | 135 | `g4dDDihY1..6` and the six `dihY` slot y-partials (`2·yᵢ·Dᵢ(y²)`) |
| `Gamma4Deriv5.lean` | 156 | `g4dDSolY1..6` and the six `solY` y-partials (3-term `dihY` sums) |
| `Gamma4Deriv6.lean` | 194 | `lmfun` branch derivatives (`−1/(h0−1)` on `h<h0`, `0` on `h0<h`), `t↦lmfun(t/2)` chain rule, `g4dDVol4f1..3`, `vol4f_hasDerivAt_y1..y3` |
| `Gamma4Deriv7.lean` | 155 | `g4dDVol4f4..6`, `vol4f_hasDerivAt_y4..y6` |
| `Gamma4Deriv8.lean` | 127 | `g4dDVolY1..6` and the six `gamma4fgcy` y-partials (`∂volY − ∂vol4f`) |

Compiled standalone in sequence with

```
lake env lean Kepler/Text/<File>.lean -o .lake/build/lib/lean/Kepler/Text/<File>.olean
```

RC=0 for all six (4.17–5.45 s each, wall); six oleans produced.  Zero errors,
zero warnings, no `sorry`/`admit`/`axiom`/`native_decide`.  The other lane's
dirty surface (`M lean/Kepler/T11Proofs.lean`, the 501 staged
`Interval/Cases/C8405387449*` shards) was not touched.

## Status per work-order item

* **W3-a DONE.** `volY_hasDerivAt_y1..y6`:
  `∂volY/∂yᵢ = yᵢ·Δᵢ(x=y²) / (12·√Δ)`, with `Δ = deltaY y`.
* **W3-b DONE.** `dihY_hasDerivAt_y1..y6`: `2·yᵢ · g4dDihXᵢ(y₁²,…,y₆²)`;
  the permuted uses (solY/vol4f) are just re-instantiations at permuted
  argument tuples, with the 14 permutation invariances shipped in
  `Gamma4Deriv3`.
* **W3-c DONE.** `solY_hasDerivAt_y1..y6` (sums of three `g4dDDihY` values),
  `vol4f_hasDerivAt_y1..y6` (four `solY` derivatives + six weighted `dihY`
  derivatives + the single `lmfun'` term), and the `lmfun` branch lemmas
  `g4d_lmfun_hasDerivAt_of_lt` / `_of_gt`.
* **W3-d PARTIAL — expressions 6/6 DONE, sign 0/6 claimed.**
  `gamma4fgcy_hasDerivAt_y1..y6` give the fully explicit
  `∂gamma4fgcy/∂yᵢ = g4dDVolYᵢ y − g4dDVol4fᵢ y L`, with
  `L = lmfun'(yᵢ/2)` supplied by the branch lemma.  Sign verdicts still
  missing: **all six RIBCYXU slots** and **all four YOUOBF v2 slots**
  (`y2,y3,y5,y6`); the required obligations are quantified under “Sign GAP”.
* **W3-e STOP-LOSS.**  The 2-variable slot was not attempted: the `2hplus`
  endpoint margin is `2.41e−6`, so any proof needs `gamma4fgcy` evaluated at
  `(2hplus,2)` to absolute accuracy `< 2.4e−6` (and the `y4`-concavity route
  needs the second `y4`-derivative chain, not built).  No crude interval
  bound can be used; reported as not feasible in this wave.

## Axioms

32 audited declarations (`#print axioms`, raw in `logs/`), every one the
standard three: `[propext, Classical.choice, Quot.sound]` — 6 `volY`,
6 `dihY`, 6 `solY`, 6 `vol4f`, 6 `gamma4fgcy`, plus the permutation and
`deltaY` spot checks.

## Sign GAP — exact remaining obligation (RIBCYXU `[2,2.001]⁶`)

Numerically `∂gamma4fgcy/∂yᵢ` is `+0.08224 … +0.08299` on the box (all six
slots; finite differences agree to `1e−8`).  Structurally the partial is a
linear combination of the six `dihXf` partials `D1..D6` at permuted box
points; every permuted point is again in `[4,4.004001]⁶`, so a *single*
box-wide enclosure suffices.  At the all-2 corner every slot equals
`0.082501049` and `max|D_s − c_s| ≤ 2.1e−4` over the box, so two-sided
enclosures of `D1..D6` with absolute error `≤ ~2e−3` (plus `mm1, mm2, π`
enclosures) would close all six slots with ample slack.  This subsumes the
w2 `x1` positivity GAP (`D1`’s sign is needed through an *upper* bound, not
only positivity), and `signs alone are not enough`: the `D4` and `D1`
coefficients are negative.

## Next-wave starting point

1. Box-wide two-sided `D1..D6` enclosures on `[4,4.004001]⁶` (polynomial +
   `√`; w2’s `nlinarith` hint lists for `DX2/DX3/DX6/Δ5` are reusable).
2. `mm1`/`mm2`/`π` enclosures (PA21:1360-1420 has the private `sol0`/`tau0`/
   `mm1` proofs to re-derive; needed accuracy is only ~1e−3).
3. Then `∂gamma4fgcy > 0` 6/6 on RIBCYXU and 4/6 (`y2,y3,y5,y6`) on YOUOBF v2;
   feed `bank_TSKAJXYRIBCYXUsharp_of_mono` and
   `bank_TSKAJXYIYOUOBFsharpv2_of_reduce`.
4. W3-e: certify `h2d(2hplus,2) ≥ 0` to `2.4e−6` and the `y4`-concavity
   (`∂²h2d/∂y4² ≤ 0`) chain.

## Artifacts

* `logs/`: `Gamma4Deriv3..8.log` (compiles + `#print axioms` + wall times),
  `fdcheck.log` (finite-difference verification at four box points),
  `boxscan.log` (sign scan on both bank boxes), `atoms.log`
  (corner constants and atom deviations).
* `scratch/`: `model.py` (float64 replication of SphereKit/PackingAuto20 +
  the whole derivative chain), `fdcheck.py`, `boxscan.py`, `atoms.py`,
  `gen_vol4f_gamma4.py` (permutation-data generator for the vol4f/gamma4fgcy
  slot bodies).
