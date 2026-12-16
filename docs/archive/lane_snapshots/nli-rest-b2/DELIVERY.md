# DELIVERY — `nli-rest-b2` (宽盒包络批：窄盒 gamma4 族 ×14)

Date 2026-11-05.  Work order `/tmp/nli-rest-b2-workorder.md`; SCOUT
`docs/archive/lane-archives/nli-rest-scout/SCOUT.md` §3/§5, and
`~/c17_backup/lane_snapshots/gamma4-w5/DELIVERY.md` read first.

Base HEAD `0c8e766e`.  **No tracked file touched** (`git status` shows only the
four new untracked `.lean` files).  No commit, no `lake build`, no
`auto_gate.sh`, no `git add/stash/checkout`.  Every compile is an independent
`nice -n 19 lake env lean <file> -o <olean>`.

## TL;DR

* **`G4ENV-WIDE` is built** (4 modules, 1,124 lines, 40 audited declarations,
  all `[propext, Classical.choice, Quot.sound]`, zero `sorry`): wide-box
  two-sided envelopes for `Δ₄,Δ₅,Δ₁,Δ₂,Δ₃,Δ₆,u₁₂₆,u₁₃₅,L,Δ,A` and the six
  `D_s`, the `lmfun` fold lemmas, and a machine-checked **fold-plane minimum
  theorem** (the kink reduction the work order demands).
* **Two structural corrections to the work-order premise** (both quantified,
  both reproducible from `logs/`):
  1. The literal wide box `[2hmin,2hplus]×[2,√8]⁵` **contains degenerate
     tetrahedra**: `Δ = 0` at the corners `x=(4,4,8,4,4,8)` and
     `x=(4,8,4,4,8,4)`.  Hence `A = 0` and the `D_s = N/(A·U_s)` are
     *unbounded* there — a two-sided `D` envelope on that box does not exist.
     `Gamma4ParamD.g4w5_D*_bounds_box` is only a *corner-slice* envelope
     (`x1=8`, `x4=4`), not a wide-box one; the w5 DELIVERY already recorded
     the wide-box GAP.  So there was no "existing wide `D` envelope" to
     extend.
  2. The work order's thin-margin pair is misidentified: **2.41e−6 belongs to
     `nliRestGLFVCVK4`** (not in this batch, and not one of the 14);
     `nliRestGLFVCVK4y4crit`'s refined margin is **1.61e−2**.  The genuinely
     thin banks here are `QITNPEA3848804089` (7.97e−5),
     `BIXPCGW9455898160` (1.31e−4), `QITNPEA6206775865` / `QITNPEA9939613598`
     (2.0e−4) and `QITNPEA5814748276` (4.8e−4).
* **14/14 banks are GAP**, with the residual obligation stated exactly:
  - 11/14 have a **uniform positive main branch** at the 3⁶ refined corners
    (`G4ENV-WIDE`'s tables feed the fold reduction; the per-bank interface is
    machine-checked in `Gamma4WideBanks.lean`);
  - 3/14 (`QITNPEA5400790175a`, `FHBVYXZa`, `FHBVYXZv2a`) need
    **branch switching** between `rad2 > 2`, `η² < 1.34²` and the main branch.
  - Why no bank closed: see "The two blocking gaps" below — the wide `D`
    envelope is 1,600× too wide to recover any derivative sign
    (envelope-induced slack 53 vs a true derivative scale 0.5), and the
    corner route needs a certified corner value at ≤8e−5 while the in-tree
    numeric kit (`Gamma4EnvNum`) is only ~1e−3 accurate.

## `G4ENV-WIDE` width table (new)

Box: `[4, (2·hplus)²]⁶ = [4, 7.02674064]⁶` in squared coordinates.  `Δ ≥ 96`
on it, so `A ≥ 39.19` and all `D_s` are finite.

**Coverage: 7 of the 14 banks** — `QITNPEA3848804089`, `QITNPEA5814748276`,
`QITNPEA6206775865`, `QITNPEA5653753305`, `BIXPCGW9455898160`, `FHBVYXZb`,
`GLFVCVK4y4crit` — have every `y ≤ 2hplus`, so their boxes in **every argument
order used by `solY`/`vol4f`** are sub-boxes (`y ∈ [2,2hplus] ⇒ x ∈
[4,(2hplus)²]`).  The other 7 carry one `y4 ∈ [2hplus,√8]` (or `[2hmin,√8]`)
slot, i.e. an `x = 8` coordinate.  The uniform box cannot be enlarged to
`[4,8]⁶` (degenerate); the correct domain is the six one-wide-slot boxes
`B_k = [4,7.02674064]⁵×[4,8]`, on each of which `Δ ≥ 54.7107…` (transitivity
of `Δ` under the tetrahedral group).  Extending the atom/`D` envelopes to the
`B_k` family is remaining envelope work (6 slots × the present atom proofs),
**not done here**.

| quantity | wide envelope | width | narrow `Gamma4Env` width | ratio |
|---|---|---:|---:|---:|
| `Δ` | `[96, 1928]` | 1832 | ~1.0 | 1.8e3 |
| `Δ₄,Δ₅,Δ₁,Δ₂,Δ₃,Δ₆` | `[−54.02, 119.4]` | 173.4 | ~1e−3 | 1.7e5 |
| `u₁₂₆,u₁₃₅` | `[48, 175.61]` | 127.6 | 0.10 | 1.3e3 |
| `L` | `[−12.107, 12.107]` | 24.2 | 0.034 | 7e2 |
| `A` | `[39.19, 232.9]` | 193.7 | 0.16 | 1.2e3 |
| `D1` | `[−701, 701]` | 1402 | 2.0e−3 | 7e5 |
| `D2,D3,D5,D6` | `[−0.893, 0.404]` | 1.297 | 8e−4 | 1.6e3 |
| `D4` | `[0.0343, 0.3586]` | 0.324 | 8.4e−4 | 3.9e2 |

Note `D2`'s interval straddles zero, while the *true* `D2` is `< −0.015` on
every bank box.  The sign information the γ4 derivative chain needs is gone.

## The two blocking gaps (quantified)

**WBL-1 — envelope-induced derivative slack.**  Each `∂dihY/∂y = 2·y·D_s`
carries a per-term interval width `2·y_max·(D_hi−D_lo) = 2·2.6508·1.297 =
6.876`; the `12`-term `solY` block contributes `(2mm1/π)·12·6.876 = 53.2`.
The true `|∂γ4/∂y_i|` over the bank boxes is `≤ ~0.5`.  So the
envelope-derived derivative bound is ~**106×** the signal: no sign, no
monotonicity.  (This is the wide-box continuation of w5's `16.1 × D-width`
correlation-loss finding; the required per-`D` width for the w5 Lipschitz
route was 3.6e−3, here we reach 1.297.)

**WBL-2 — corner-value precision.**  For a corner certificate the thinnest
uniform branch (`QITNPEA3848804089`, refined margin **7.97e−5**) needs the
corner value certified to `< 8e−5`.  `Gamma4EnvNum` gives
`sol0/mm1/mm2` to ~1e−3, i.e. ~12× too coarse.  A ~1e−6 value chain
(`π` to 1e−6 via `pi_gt_d6`, `arccos(1/3)`/`arcsin(1/3)` to 1e−7, `mm1/mm2`
upgraded, `atan` Taylor brackets) is required — w5 route ① estimated
600–900 lines.  It was not built in this lane.

**The missing corner reduction.**  `g4w_gamma4_fold_min_y1` *proves* that the
`y₁` minimum sits on the fold plane `y₁ = 2·h0`.  The other five coordinates
are numerically **not monotone**: over `[2hmin,2.52]×[2,2hmin]⁵`,
`∂γ4/∂y₂ ∈ [−0.034, +0.378]`, `∂γ4/∂y₄ ∈ [−0.093, +0.428]` (log
`numeric-deriv-signs.log`); the negative parts are genuine (γ4 decreases in
`y₂` for `y₂ ≳ 2.35` at `y₁=2hmin`).  A rigorous "min at a refined corner"
therefore still needs either per-coordinate sub-box monotonicity (which needs
sign-definite derivative intervals — blocked by WBL-1) or a 5-D
branch-and-bound (blocked by WBL-2 and by the 6-D leaf count).

## Per-bank status (14/14)

Refined-corner margins reproduced from SCOUT (3⁶ corners, `y_i ∈ {lo,2.52,hi}`);
`main` = the first disjunct; "uniform" means that branch is positive at all
corners.

| # | bank | box | refined margin | status |
|--:|---|---|---:|---|
| 1 | `QITNPEA5400790175b` | `y4∈[2hmin,√8]` | 2.0937e−3 | GAP · main uniform |
| 2 | `QITNPEA5400790175a` | `y4∈[2hmin,√8]` | 1.2524e−2 | GAP · **branch switch** |
| 3 | `QITNPEA3848804089` | narrow | **7.9676e−5** | GAP · main uniform (thinnest) |
| 4 | `QITNPEA5814748276` | narrow | 4.8000e−4 | GAP · main uniform |
| 5 | `QITNPEA6206775865` | narrow | 2.0003e−4 | GAP · main uniform |
| 6 | `QITNPEA5653753305` | narrow | 1.5830e−3 | GAP · main uniform |
| 7 | `BIXPCGW9455898160` | narrow | 1.3106e−4 | GAP · main uniform |
| 8 | `FHBVYXZb` | narrow | 3.8041e−3 | GAP · main uniform |
| 9 | `FHBVYXZa` | narrow | — (main −5.559e−3) | GAP · **branch switch** |
| 10 | `FHBVYXZv2a` | narrow | — (main −1.126e−2) | GAP · **branch switch** |
| 11 | `QITNPEA2134082733` | `y4∈[2hmin,√8]` | 4.8996e−3 | GAP · main uniform |
| 12 | `QITNPEA9939613598` | `y4∈[2hplus,√8]` | 2.0000e−4 | GAP · main uniform |
| 13 | `BIXPCGW7274157868a` | `y4∈[2hplus,√8]` | 1.1537e−2 | GAP · main uniform |
| 14 | `GLFVCVK4y4crit` | `y1,y2,y4` critical | 1.6145e−2 | GAP · main uniform |

`Gamma4WideBanks.lean` machine-checks, for the 11 "main uniform" banks, the
reduction

```
(∀ y ∈ box, 0 < main-branch y)  ⇒  bank_<name>
```

so the remaining obligation is a single 6-variable inequality, not a case
split.  The 3 switching banks are deliberately **not** reduced (a false
uniform premise would hide the split).

## Kink split usage (which banks)

* `g4w_lmfun_div2_of_le / _of_ge`: the two branch values of `lmfun(y/2)` at
  the fold `y = 2·h0 = 2.52`, plus the branch derivatives
  (`−1/(2(h0−1))`, `0`) and the two-sided range on `[2, 2·h0]`.
* `g4w_fold_min`: the **fold-plane minimum theorem** (continuous, `deriv ≤ 0`
  left, `≥ 0` right ⇒ `f(2h0) ≤ f(x)` on the interval).
* `g4w_gamma4_fold_min_y1`: the `gamma4fgcy` `y₁`-slot instance, with the two
  derivative premises written as explicit `g4DVolY1 − g4DVol4f1` inequalities.
* Applies to **every bank whose `y₁` range straddles 2.52** — that is all 14
  (all have `y₁ ∈ [2hmin,2hplus] = [2.4635, 2.6508]`).
* `GLFVCVK4y4crit` additionally has `y₂,y₄` straddling the fold; the `y₂`/`y₄`
  analogues of the fold theorem are the same proof with the slot renamed but
  are **not** instantiated here (GAP item; the module's generic
  `g4w_fold_min` covers them once the derivative bounds exist).

## sorry net change / axioms / size

* **sorry net change: 0** (nothing added; the four files contain no
  `sorry`/`admit`/`axiom`/`native_decide`; no Assembly wiring, so the cone's
  SORRIED count is unchanged).
* **Axioms**: all 40 audited declarations are
  `[propext, Classical.choice, Quot.sound]` (logs in `logs/`).
* **New Lean lines**: 1,124 total — `Gamma4Wide.lean` 449,
  `Gamma4WideD.lean` 310, `Gamma4WideBanks.lean` 184,
  `Gamma4WideKink.lean` 181 (each ≤450).
* Compile wall times: 4.3 s / 24.5 s / 11.4 s / 4.1 s.

## Next-wave starting point

1. **Build the `~1e−6` value chain** (w5 route ①): `π`, `arccos(1/3)`,
   `arcsin(1/3)`, `mm1`, `mm2`, `atan` brackets, and a `dihY`-at-rational-point
   evaluator.  That is the only thing standing between WBL-2 and a corner
   certificate for the 11 uniform banks (margins 8e−5…1.6e−2).
2. **Prove the corner reduction for `y₂…y₆`**: split each axis at the
   numerically located sign-change (`y₂ ≈ 2.35`, `y₄ ≈ 2.31`) and prove the
   per-piece monotonicity with *narrower* `D` envelopes (the pieces are ≤0.31
   wide in `y`, i.e. ≤1.4 in `x`, so the envelope width shrinks by ~1.5×;
   still not sign-definite — a better route is to bound the derivative
   *combination* `G_i`, as w5 recommended, not the individual `D_s`).
3. **The 3 switching banks**: `rad2 > 2` is monotone in every `xᵢ` (reuse
   `Kepler.NliBanks5.HW_1..HW_6`); `η² < 1.34²` is monotone in the three
   arguments.  Both regions are explicit; the residual band is where the main
   branch must be proved by the fold/corner route.
4. **Extend `G4ENV-WIDE` to the six `B_k` one-wide-slot boxes** (`Δ ≥ 54.7107`),
   which unlocks the other 7 banks' envelopes.
5. **`GLFVCVK4y4crit`** is the cheapest main-uniform bank (margin 1.6e−2) and
   already inside the uniform envelope: once the `y₂`/`y₄` fold analogues
   exist it should close first.
