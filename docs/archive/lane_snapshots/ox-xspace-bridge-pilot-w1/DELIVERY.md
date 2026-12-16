# DELIVERY — `ox-xspace-bridge-pilot-w1`

> Lane 2026-12-04. Object: `nliOx3q1h_n1_i30` only. Base HEAD observed
> `d144fd7951` (`git rev-parse HEAD` at lane start). Work `/tmp/ox-xspace-bridge-pilot-w1/`.
> **Verdict: NO-GO** on the pilot's single gate (x-space value-channel slack on
> ≤16 leaves), pinned to the value channel / current representation / budget.
> The bridge half of the work is a **GO** asset: `HOL_expr(y²) = −LeanLHS(y)` is
> now a theorem.

## 1. Deliverables

| # | path | lines | what |
|---|---|---:|---|
| 1 | `lean/Kepler/Text/OxXSpaceBridge.lean` | 306 | x-space layer + `solYSum_eq` + `vol4f_eq` + `gchi_eq_lin` + **`xOxF_sq`** (bridge) |
| 2 | `lean/Kepler/Text/OxXSpaceCert.lean` | 285 | 203-node x-space DAG head as `NLICert 6` + **`xbox_fold_none`** + `prefix_fold_some` |

`patch.diff` = the two files as `a/lean/... b/lean/...` new-file diffs, applies
clean on the base HEAD (`git apply --check` PASS, recorded in
`logs/patch_check.log`).

Total 591 lines ≤ 800; 2 files ≤ 2. Zero `axiom` / `sorry` / `admit` /
`native_decide`; zero statement edits; zero deletions.

## 2. Axioms (orchestrator should re-run; lane output quoted)

```
'Kepler.Text.solYSum_eq'   depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.vol4f_eq'     depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.gchi_eq_lin'  depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.xOxF_sq'      depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxXSpaceCert.xbox_fold_none'    depends on axioms: [propext]
'Kepler.Text.OxXSpaceCert.prefix_fold_some'  depends on axioms: [propext]
```

Zero `sorryAx` anywhere. (`logs/bridge_compile.log`, `logs/cert_compile.log`.)

## 3. The bridge (reusable, debt-independent parts)

```lean
theorem xOxF_sq (y1..y6 : ℝ)
    (h1l : 2*h0 ≤ y1) (h1h : y1 ≤ 7*h0/4 + hplus/4)
    (h2l h3l h5l h6l : (2:ℝ) ≤ ·) (h2h h3h h5h h6h : · ≤ 2*hminus)
    (h4l : h0/2 + 3*hplus/2 ≤ y4) (h4h : y4 ≤ 2*hplus) :
    xOxF (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
      = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1/2) - bump (y4/2))
        + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + 0.094709*y1
        + 0.098535*(y2+y3+y5+y6) + (-0.692034)
```

Pieces any other Ox debt will reuse verbatim:

* `dihY_sym23` / `dihY_sym26` — local re-proof of the landed
  `PackingAuto25/Part03` pair (kept local so the module does not pull the PA25
  hub, which is **not** in the `.lake` pool).
* `solYSum_eq` — **G2**: `Σ_{4 solY} = 2·Σ_{6 dihY of vol4f} − 4π`, proved by an
  explicit twelve-term Klein-four rewrite table + `ring` (this is the piece the
  recon estimated at 100–180 lines; it is 30).
* `vol4f_eq` — `vol4f` in six-dihedral form (kills the `solY` block for every
  Ox debt).
* `gchi_eq_lin` — **G3**: `gchi y = 4mm1/π − (8mm2/π)·lmfun(y/2)` on `y/2 ≤ h0`.
* `xDih1..6` — **G4**: HOL `dihatn_x`/`dih{2..6}atn_x` *are* `dihXf` on the six
  `rotate` tuples; `xDih_i(y²) = d_i` is `rfl` for `i = 1,2,3,6` and one
  `dihY_sym26` for `i = 4,5` (verified numerically first: `out/permchain.txt`).
* **G5** (`lmfun` branches) and **G6** (assembly) are the `b1..b6` + `ring` block
  of `xOxF_sq`.

## 4. The NO-GO evidence

* `xbox_fold_none`: on the recon x box the S1 checker's `Fold` over the 203-node
  head of the DAG is `none` — the `sqrt` of `4·x₂·Δ` fails `dSqrtOK` (its box
  enclosure is `[-1841.6, 14001.3]`). One kernel decision, axioms `[propext]`.
* `prefix_fold_some`: nodes 0–201 fold fine — the rejection is localised to the
  `sqrt` guard, not a malformed DAG.
* Exact-rational kit simulation (`scripts/kit.py`, a line-by-line transcription
  of `NLI6/Jet6` + `AtanN` + `Wt0Jet` with the kit's outward `2^-256`
  rounding), validated against the S1 *semantic* property (every node's `dVB`
  contains the node function at random box points, 0 violations over 337 nodes
  on a small sub-box, `logs/validate.txt`):

  | cover | boxes | built | root slack min | median | max |
  |---|---:|---:|---:|---:|---:|
  | single (recon box) | 1 | 0 | guard fail | — | — |
  | k=2 per wide axis | 16 | 16 | -9.420e4 | -3.159e2 | -1.901e1 |
  | k=3 | 81 | 81 | -1.979e2 | -2.769 | -2.454e-1 |
  | k=4 | 256 | 256 | -1.693e1 | -2.888e-1 | +2.598e-1 |
  | k=5 | 625 | 625 | -4.470 | +4.791e-2 | +3.678e-1 |

  The target's true margin on the box is `+4.1768e-4` (corner
  `(2.52, 2, 2, 2.6508, 2, 2)`); the slack needs `> 0`. `min` improves ≈4× per
  k ⇒ complete cover at `k ≈ 8–10`, i.e. ~10⁴ leaves (3 orders past budget).

## 5. Files / reproduce

```
scripts/core.py       float reference of every Lean/HOL object (mm1/mm2/dih/sol/vol/bump/lmfun/HOL_expr)
scripts/kit.py        exact S1 checker simulator (QR/QI, roundQI, dVB/dPB/dMul/dInv/dSqrt/dAtanWide)
scripts/emit.py       the x-space DAG (316/321/337 nodes by option) + slack readout
scripts/perms.py      HOL_expr(y²) = −LeanLHS(y) to 1.1e-15; gchi; lmfun branches; F corners
scripts/permchain.py  the Klein-four words matching the 12 solY dihY tuples to the 6 vol4f ones
scripts/validate.py   S1 semantic membership check of the simulator
scripts/sweep.py      greedy 1/2/4/8/16-box table
scripts/uniform.py    uniform k-per-wide-axis table
scripts/emit_lean_cert.py  emits Kepler/Text/OxXSpaceCert.lean
```

Compiles (island protocol, `pgrep -x lean` = 2 throughout, pressure 1):

```
cd lean && nice -n 19 lake env lean /tmp/ox-xspace-bridge-pilot-w1/Kepler/Text/OxXSpaceBridge.lean
cd lean && /usr/bin/time -l nice -n 19 lake env lean /tmp/ox-xspace-bridge-pilot-w1/Kepler/Text/OxXSpaceCert.lean
```

`OxXSpaceBridge.lean` ≈ 6 s / 2.9 GB, `OxXSpaceCert.lean` 10.76 s / 6.37 GB.

## 6. Landing notes for the orchestrator

* Both files are **new-file only** → `git add -N` then the module build + island
  protokol is enough; the `auto_gate.sh` roots step is disabled (§4) and would
  not add anything.
* `Kepler.Text.OxXSpaceCert` imports only `NLI6/Sound` + `NLI6/Jet6` (both in the
  pool) — it is a *self-contained* kernel-checked negative, safe to land as a
  recorded measurement.
* `Kepler.Text.OxXSpaceBridge` imports `SphereKit`, `PackingAuto2`,
  `PackingAuto20`, `Nli.Banks.Rest.NliBanks17` (all in the pool) and
  deliberately **not** `PackingAuto25` (its `dihY_sym*P25` pair is re-proved
  locally in 20 lines).
* If landed, `nliOx3q1h_n1_i30`'s statement line stays `:= sorry` — the bridge
  makes the *x-space* replay meaningful, it does not close the debt.
