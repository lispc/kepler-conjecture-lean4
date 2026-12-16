# DELIVERY — `gamma4-w2` (`dihXf` derivative kit, wave 2)

Date 2026-11-05, base HEAD `eb9e0987`.  Lane scope: derivative kit only, no
bank assembly.  Snapshots: `~/c17_backup/lane_snapshots/gamma4-w2/`.

## Files

| file | lines | content |
|---|---:|---|
| `Gamma4Deriv.lean` | 450 | `deltaX` partials (6 slot `HasDerivAt` atoms), `Δ4` slot atoms, the five rationalisation identities, the `atn2` right-half-plane derivative kit (all branches), the `dihXf` slot lemma with `x1` fixed, and the **x1** partial derivative |
| `Gamma4Deriv2.lean` | 368 | **x2–x6** partial derivatives, sign verdicts for the `dihXf` partials on `[4,4.004001]⁶`, full axiom audit |

`Gamma4Deriv2` imports `Gamma4Deriv` (which imports `Kepler.Text.Gamma4SharpRoute`).
Both compile standalone with

```
lake env lean Kepler/Text/<File>.lean -o .lake/build/lib/lean/Kepler/Text/<File>.olean
```

RC=0 (6.97 s / 7.42 s); both oleans produced.  No tracked file touched,
no `lake build`, no `auto_gate.sh`, no `git commit`.

Existing machinery survey: the `p25w_*` `atn2`/`dihXf` lemmas are
`private` in `PackingAuto25.lean`; `LocalAuto22.derived_form_dih_x_wrt_x4/5/6_p22`
are `sorry` stubs.  The kit here is public and self-contained, matching the
real HOL `OCBICBY` statements.

## Derivative formulas — 6/6 DONE

`A = √(4·x1·Δ)`, `u₁₂₆ = upsX x1 x2 x6`, `u₁₃₅ = upsX x1 x3 x5`:

* x1: `2·(Δ·Δ4 + x1·Δ4·Δ1 − 2·x1·Δ·∂Δ4/∂x1) / (A·u₁₂₆·u₁₃₅)`
* x2: `−2·x1·Δ3/(A·u₁₂₆)`   (cross-pairing, cf. HOL x5 using `delta_x6`)
* x3: `−2·x1·Δ2/(A·u₁₃₅)`
* x4: `2·x1/A = √x1/√Δ`     (HOL `derived_form_dih_x_wrt_x4`)
* x5: `−2·x1·Δ6/(A·u₁₃₅)`   (HOL `derived_form_dih_x_wrt_x5`)
* x6: `−2·x1·Δ5/(A·u₁₂₆)`   (HOL `derived_form_dih_x_wrt_x6`)

Key invariant, HOL `OCBICBY.ups_x_delta_x`:
`Δ4² + 4·x1·Δ = u₁₃₅·u₁₂₆`; plus four slot identities (`g4d_delta_ident_x2/x3/x5/x6`)
proved by `ring`.  Hypotheses are only `0 < x1`, `0 < Δ`; the `atn2`
derivative is branch-independent, so no `|Δ4| < A` side condition.

## Axioms

Standard three only: `[propext, Classical.choice, Quot.sound]` on
`g4d_ups_delta`, all five slot identities, `dihXf_hasDerivAt_x1..x6`, and
all five sign theorems.  Raw output in `logs/deriv1.log` / `logs/deriv2.log`.

## Sign judgement — per-slot status

`dihXf` partials on the RIBCYXU x-box `[4,4.004001]⁶` (numeric `(+,-,-,+,-,-)`):

| slot | status |
|---|---|
| x2, x3, x4, x5, x6 | **DONE** (proved, `g4d_dihXf_x*_{neg,pos}`) |
| x1 | **GAP** — numeric min `+0.0588`, degree-five numerator; not claimed |

`gamma4fgcy` partials (the actual bank monotonicity slots): **GAP, not
attempted**.  The kit supplies the `dihXf` layer only; the `volY → dihY →
solY → vol4f → gamma4fgcy` derivative chain and its sign analysis remain
(W1 margins unchanged: RIBCYXU `0.08217`, v2 four slots `0.1314`; `y1/y4`
non-monotone per ERRATA and not attempted).  This is the documented
allowed-negative-result path of the work order §3, not a placeholder.

## 2-variable slot `0 ≤ gamma4fgcy y1 2 2 y4 2 2 lmfun`

Feasibility verdict: **TRUE, provable, but needs the volY/vol4f chain**.
Rectangle `y1 ∈ [2.6508, √8]`, `y4 ∈ [2, 2.4635088442]`; minimum is exactly
`0` at the already-proved `(√8,2)` corner (`gamma4_at_sqrt8`).  Fine grid
241×481 and 500k random points show no negative interior pocket (random min
`4.5e−5`).  On the whole rectangle `lmfun` has no branch switch
(`y1/2 > h0 ⇒ f(y1/2)=0`, `y4/2 < h0 ⇒ affine`).  `h2d` is concave in `y4`
(one sign change of `∂h2d/∂y4`, negative second difference), so its min over
`y4` is at an endpoint; both endpoint slices are `≥ 0` (`y4=2`: 0 only at
`√8`; `y4=2hmin`: `≥ 0.02365`).  Details and numbers in `Evidence.md` §4.

## Next-wave starting point

1. `HasDerivAt` for `volY` in `y_i`: value `y_i·Δ_i/(12·√Δ)`.
2. `HasDerivAt` for `dihY` slot-`i`: value `2·y_i·(dihXf partial at squared args)`,
   mapping each of the six `dihY` permutations to the corresponding
   `dihXf_hasDerivAt_*` slot.
3. `HasDerivAt` for `solY` (sum of three `dihY`) and `vol4f`/`gamma4fgcy`
   (four `solY`, six `lmfun(y_j/2)·dihY`; on the two bank boxes
   `lmfun' ∈ {−1/(h0−1), 0}` with the branch decided per coordinate).
4. Sign analysis of the resulting `∂gamma4fgcy/∂y_i`: RIBCYXU all six,
   YOUOBF v2 four (`y2,y3,y5,y6`) — then feed
   `bank_TSKAJXYRIBCYXUsharp_of_mono` and
   `bank_TSKAJXYIYOUOBFsharpv2_of_reduce`.
5. For the 2-var slot: concavity in `y4` + the two endpoint one-dimensional
   inequalities (see above).

## Artifacts

* `logs/`: `deriv1.log`, `deriv2.log` (compiles + axioms), `verify-formulas.log`
  (finite-difference check), `signs.log` (box sign scan), `h2d-feas.log`
  (2-variable feasibility scan).
* `scratch/`: sympy derivations (`deriv_formulas.py`, `identity.py`,
  `identities2.py`, `f1_form.py`), numeric replication/checks
  (`verify_formulas.py`, `signs.py`, `h2d_feas.py`).
