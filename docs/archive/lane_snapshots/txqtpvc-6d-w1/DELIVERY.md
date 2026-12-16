# DELIVERY — lane `txqtpvc-6d-w1` (debt `nliRestTXQTPVC`)

**Date:** 2026-11-30.  **Toolchain:** Lean 4.36.0 (`leanprover--lean4---v4.36.0`),
Mathlib `fc4f59e577fe`.  **Workdir:** `/tmp/txqtpvc-6d-w1`; **snapshot:**
`~/c17_backup/lane_snapshots/txqtpvc-6d-w1/`.  **Main repo tracked files: zero
changes** (`git status --porcelain` = 0 entries, HEAD `727eb9e7`).

## 1. Verdict

**BLOCKED for the debt** (`nliRestTXQTPVC`), **GO + delivered for the Phase-1
mirror kit.**  The six-way disjunction is *true* on its box, but there is a
non-empty **pocket** on which disjuncts 2–6 are all *false* and only
disjunct 1 (`gamma23Full8X (h0cut y1) > 3·0.0057`) holds.  Any proof of the
bank must therefore discharge the `gamma23` disjunct there; that needs a
solid-angle / 9-`dih` / `solX` lower-bound terminal that does not exist in the
tree (T5/G1-G2 class).  This is the "specific missing piece" the workorder's
Phase-2 stop clause asks to report.  See §2 for the machine evidence.

The workorder's assumed route ("mirror + 2-cell split on y4 + Or cover") is
**falsified** in two independent ways: (a) no cover can avoid disjunct 1
(§2), and (b) the dih window's failure region is a curved 5-D band, not a
`y4` slab (§3).

## 2. The pocket — disjunct 1 is unavoidable (blocker)

Refined pocket point (`gen/scan8.py`, coordinate descent on
`max(margin₂…margin₆)`):

```
y = (2.52468, 2.02282, 2.00878, 2.82843, 2.18522, 2.18497)      (in the bank box)
  dih   = 2.010484      ∈ (1.946, 2.089)      → disjuncts 3, 4 false
  rad2  = 2.064483 > 2                        → disjunct 2 false
  eta126² = 1.73107, eta135² = 1.72647 < 1.7956 → disjuncts 5, 6 false
  γ23 (h0cut = 1) = 0.058842 > 0.0171          → disjunct 1 TRUE   (margin +0.042)
```

Pocket extent (6 000 random points + refinement): `y1 ∈ [2.477, 2.544]`,
`y4 ∈ [2.80, 2.828]`, `y2,y3,y5,y6 ∈ [2, ~2.33]`; γ23 margin over the pocket
`+0.052 … +0.067`; γ23 over the whole box has grid minimum `0.0249`
(margin `+0.0078`).  γ23 decomposes there as two small solid-angle defects
(`γ3 = 0.02974`, `γ3 = 0.02831`) plus `0.008·(dih − dih126 − dih135) = 0.00079`,
so a proof must bound 9 `dih` values / 2 `√Δ` / `lfun` / `mm1,mm2`
(`arccos(1/3)`) to ≈0.01 absolute on a 6-D box.

Machine-checked statement truth: 20 000 random points + all 65 536 grid points
(depth-5 grid) + all 64 corners have at least one disjunct true; zero
all-six failures (`gen/scan0.py`, `gen/scan1.py`, `gen/scan5.py`).  The
`ψ := (−Δ4)/√(4·x1·Δ)` band criterion reproduces `dih`'s band on 2 000 random
points with 0 mismatches (`gen/scan1.py`).

## 3. Delivered (verified; standard three, zero `sorryAx`)

| module | lines | contents | axioms |
|---|---:|---|---|
| `Kepler/Nli/Txqtpvc/Mirror.lean` | 331 | `tan_5183_lt`, `tan_3752_gt`, `two089_lt_pi_div_two_add`, `pi_div_two_add_lt_1946`, `atn2_nonneg_of_nonneg`, `atn2_nonpos_of_nonpos`, `dihXf_eq_of_neg_of_le`, `dihXf_eq_of_neg_of_lt`, `dihXf_gt_of_mirror`, `dihXf_lt_of_mirror`, `dihXf_gt_2089_of_mirror`, `dihXf_lt_1946_of_mirror` | standard three |
| `Kepler/Nli/Txqtpvc/Eta134.lean` | 198 | `etaSq`, `etaSq_succ_{1,2,6}` (difference identities), `upsX_succ_{1,2,6}`, `upsX_pos_cell`, `etaY_sq_gt_134_of_cell` | standard three |
| `Kepler/Nli/Txqtpvc/Demo.lean` | 52 | `demo_gt` (`2.089 < dihY 2.6508 2 2 √8 2 2`), `demo_lt` (`dihY 2.4635 2 2 2 2 2 < 1.946`), `demo_eta` (`1.34² < etaY 2.4635 2 2.45 ^ 2`) | standard three |
| `Kepler/Nli/Txqtpvc/Gate.lean` | 57 | `txqtpvcPocket` — the **unclosed leaf** as an explicit `Prop` (bank-shaped, `3*0.0057 < yOfX (gamma23Full8X (h0cut y1)) …` on the pocket box) + `pocket_disjunct` | standard three |

Terminal shapes (all hypotheses *usable*, i.e. not vacuous — see the `demo_*`):

* `dihXf_gt_of_mirror (hc0) (hcp) (hT0 : tan c < T0) (h1 : 0 < x1)
  (h4 : Δ4 < 0) (hP : T0²·4·x1·Δ − Δ4² < 0) : π/2 + c < dihXf`
  — instantiated at `c = 0.5183`, `T0 = 0.58` (⇒ `2.089 < dih`).
* `dihXf_lt_of_mirror (hc0) (hcp) (hS0 : 0 ≤ S) (hS : S < tan c) (h1)
  (hP : 0 < S²·4·x1·Δ − (max (−Δ4) 0)²) : dihXf < π/2 + c`
  — instantiated at `c = 0.3752`, `S = 0.393` (⇒ `dih < 1.946`; the clip also
  disposes of `Δ4 ≥ 0`).
* `etaY_sq_gt_134_of_cell (2.4635 ≤ y1) (y1 ≤ 2.6508) (2 ≤ ya) (ya ≤ 2.4635)
  (2.45 ≤ yb) (yb ≤ 2.4635) : 1.34² < etaY y1 ya yb ^ 2`.

An intermediate bug worth recording: the first `gt` certificate shape
`0 < T0²·Δ4² − 4x1Δ` (with `T0 ≤ 1`) is *sound* but requires `R < 1/T0²` to be
read with the wrong constant — numerically it rejects the bank's own `dih`
maximum (`X = 39.2 > T0·D = 28.6` at the corner while the true criterion
`X·tan c' < D` holds).  It was replaced by `T0²·4x1Δ − Δ4² < 0` (⇔ `R < 1/T0² =
2.973` vs the true band edge `3.076`), which the `demo_gt` corner check
exercises.

## 4. Account — D1 / D5

* **D1 (deferred, blocker):** `txqtpvcPocket` / `gamma23Full8X > 0.0171` on
  `y1 ∈ [2.4635,2.6508] × [2,2.4]⁴ × [2.79,√8]`.  Missing terminal: solid-angle
  lower bound (`solX`/`vol3f456`/`γ3` sum) — est. 800–1200 lines; **not**
  attempted (would be a new schema, forbidden by the workorder).
* **D5 (deferred):** the dih/rad2/eta **cover** of the rest of the box.  Fill-in
  data is in §5; it is a generator job (or a 6-D interval-cell job), not a
  2-cell split.
* Not touched: `Nli.lean` (no patch), any statement/definition, certtm / D-layer.

## 5. Design hand-off (measured, for the next lane)

* **dih lower branch** (`dih < 1.946`): certificate
  `F := S²·4x1Δ − (max(−Δ4)0)² > 0` is separately **concave** in `x2,x3,x5,x6,x4`
  ⇒ vertex table (the `RqwudduVerts` shape).  Feasibility (`gen/certchk2.py`,
  32-vertex exact scan): holds on `y4 ≤ 2.45` with margin `+88.5` (scale 4·10³),
  fails at `y4 ≤ 2.5` (−96) — the band.
* **dih upper branch** (`dih > 2.089`): no vertex certificate (convex
  direction); use **ψ-monotonicity**: `ψ = (−Δ4)/√(4x1Δ)` has
  `∂ψ/∂x1, ∂ψ/∂x4 > 0` and `∂ψ/∂x2, ∂ψ/∂x3, ∂ψ/∂x5, ∂ψ/∂x6 < 0` on the whole
  box (measured ranges in `PLAN.md` §2; `∂ψ/∂x4 = (8x1²Δ + 2x1D²)/X³ > 0` is
  an identity) ⇒ one corner check per cell plus a `Δ4 < 0` certificate.
* **rad2**: `rhoX − 8Δ` is increasing in all six coordinates (measured
  partials ≥ +1.9) ⇒ one corner check + monotone lemma (`Δ > 0` needed).
* **eta**: `etaY²` monotone in `y1, ya, yb`; corner `eta²(2.4635, 2, 2.45) =
  1.80861 > 1.7956` (margin 0.013; at `yb = 2.43` the margin collapses to
  `1e-4` — use 2.45).
* Cover search with vertex certificates only (`gen/cover.py`) gives
  103 leaves / 46 unresolved at depth 9 — confirms the band needs the ψ design.
* Census parity data: `nli-checker-census-w1/matrix.tsv` row 34: 583 nodes,
  `mul 173 / div 12 / add 188 / sub 145 / sqrt 17 / matan 9 / cst 12 / or 5`,
  FARM ≈0.60 h engine; the 264-node one-shot `decide` wall
  (`nli-6d-step4-w1`) and the `maxRecDepth` prohibition make the 6-D
  interval-certificate route unattractive at this node count.

## 6. Costs (`/usr/bin/time -l`, one `lean` at a time, `nice -n 19`, guard-sourced)

| module | rc | wall | peak RSS | errors | log |
|---|---|---:|---:|---:|---|
| `Kepler/Nli/Txqtpvc/Mirror` | 0 | 4.89 s | 5.95 GB | 0 | `logs/gate_mirror.out` |
| `Kepler/Nli/Txqtpvc/Eta134` | 0 | 6.51 s | 5.96 GB | 0 | `logs/gate_eta.out` |
| `Kepler/Nli/Txqtpvc/Demo` | 0 | 3.59 s | 5.87 GB | 0 | `logs/gate_demo.out` |
| `Kepler/Nli/Txqtpvc/Gate` | 0 | 3.68 s | 5.86 GB | 0 | `logs/gate_gate.out` |

Total 18.7 s, ≤ 6.0 GB.  No `lake`, no `auto_gate.sh`, no `exec`; island
`lean -o` into the lane pool (580 MB copy of the `nli-dih-t2-w1` pool,
**0 symlinks**), `LEAN_PATH` = lane pool → repo `.lake` (4.36) → mathlib deps →
core.

## 7. Files

| path | what |
|---|---|
| `PLAN.md` | Phase-0: statement, pocket, certificate-direction analysis, cover feasibility, verdict, line estimates |
| `GATE.md` | verbatim `#print axioms`, per-module costs, main-repo status, snapshot hashes |
| `lean/Kepler/Nli/Txqtpvc/{Mirror,Eta134,Demo,Gate}.lean` | the four modules (byte-identical to `/tmp/txqtpvc-6d-w1/src/...`) |
| `gen/` | `mirror.py` (faithful mirror of all six disjuncts + `gamma23Full8X`), `scan0/1/2/3/4/5/6/7/8.py`, `scan_psi.py`, `certchk2.py` (vertex certificates), `cover.py` (cover search), `scan_psi.py` (the ψ monotonicity table) |
| `logs/` | `gate_*.out`/`gate_*.time` (authoritative clean rebuilds), `pool_copy.log`, iteration logs |
| `env.sh`, `build.sh` | lane harness (island `lean -o`, guard, no `exec`, no `lake`) |
