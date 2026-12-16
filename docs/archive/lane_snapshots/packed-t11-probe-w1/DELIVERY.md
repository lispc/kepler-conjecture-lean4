# DELIVERY — lane `packed-t11-probe-w1`

**Packed checker cost probe on the landed T11 `1_1_1` leaf (149 nodes):
`pCheck` at `2^-96` → end-to-end `ValidA` in the shape of `NliT11.t11Exists`,
cost measurement vs the A2 path (2.31 s/leaf), negative controls, GO/NO-GO.**

- **Base HEAD**: `e11335756` (main repo `~/repos/kepler-conjecture-lean4`).
- **Toolchain**: Lean 4.32.2 (`lean/lean-toolchain = leanprover/lean4:v4.32.2`,
  pool `.lake` = 4.32.2).
- **Work dir**: `/tmp/packed-t11-probe-w1/` (sources, probes, logs).
- **Snapshot**: `~/c17_backup/lane_snapshots/packed-t11-probe-w1/`
  (`DELIVERY.md`, `Evidence.md`, `patch.diff`, `logs/`, `src/`, `SHA256SUMS`;
  **0 symlinks**).
- **Main repo tracked changes**: **zero** (`git status --porcelain` empty at
  delivery; the two temporary oleans installed in the untracked pool were
  deleted before delivery).
- **Trust**: no `axiom` / `sorry` / `admit` / `native_decide`; every delivered
  theorem is `[propext, Classical.choice, Quot.sound]` or a subset; **zero
  `sorryAx`** (verbatim `#print axioms` in `Evidence.md`).
- **Patch**: **2 new files**, 333 lines, headers `a/lean/... b/lean/...`;
  `git apply --check` PASS against `e11335756`. No existing file touched, no
  statement/definition modified (`NliT11`, `Packed*`, `NliKit` untouched).

## 0. Verdict

**NO-GO** on the lane's criterion `packed < A2`.

| quantity | value |
|---|---|
| packed `pCheck`, 149 nodes, `2^-96`, **checker-only (base-subtracted)** | **3.17–3.22 s/leaf**, user-time mean **3.18** (3 repeats; wall marginals 3.10–3.21, base jitter ±0.1) |
| A2 T11 path (lane anchor; landed range 2.3–2.8 s) | **2.31 s/leaf** |
| ratio | **1.37–1.38× A2** (1.14× the 2.8 s upper end) |
| exact S1 checker on the same leaf (landed, 2026-12-02) | 16.1 s/leaf ⇒ packed = **5.1× faster** |
| exact `evalStep` fold alone (measured today) | 7.75 s/leaf ⇒ packed = 2.4× faster |
| C549 93-node packed (landed 2.44 s; today same protocol 1.64 s) | T11 = 1.30× / 1.93× |
| Ox 93-node packed (landed 1.20 s) | T11 = 2.64× |

The packed path **does** close the full `ValidA` (Hessian included) with the
same statement shape as the landed `NliT11.t11Exists`, and it is the fastest
landed route to that statement (5.1× faster than exact S1).  It is **not**
faster than the A2 value/gradient path: A2 deliberately drops the Hessian, so
the raw s/leaf comparison is conservative against packed — but the lane's
criterion is explicit (`GO iff packed < A2`), and packed does not meet it.
**Keep A2** for the value/gradient terminal; use packed only if a
Hessian-bearing `ValidA` is needed at scale, where it is the current best.

Why the floor is where it is: a diagnostic with every delegated node
(`5`/`6`/`10`) replaced by a constant leaves the 149-node packed fold at
**0.13 s marginal**, i.e. **96 % of the 3.17 s is the 13 exact `evalStep`
nodes** (4 `inv`, 6 `sqrt`, 3 `atan`) that the packed layer delegates by
design.  A future GO would need a packed `inv`/`sqrt`/`atan` rule with its
own soundness proof (a new definition layer + new domination proofs:
`coversJet` of the packed local computation against the kit's `dInv`/
`dSqrt`/`dAtan` + `roundQI`), which is **out of scope** for this probe (the
lane forbids changing definitions/statements).  At the current layer no
legitimate tuning can remove that 3.0 s.

## 1. What is delivered

| module | lines | content |
|---|---|---|
| `lean/Kepler/Text/TaylorCert/PackedT11.lean` | 201 | `packQRup`, `t11WP` (packed widths), `t11Lit7P` (tag-`7`: `a=0` π, `a=1` `const1`, else reject), `packQRup_le`/`t11W_le`/`t11W_nonneg` (weight bridge), `t11NodesVocab`/`t11_hvocab` (**no tags 8/9/11**), **`t11PackedCheck`** (kernel `decide`, whole 149-node DAG), `t11Lit7_guard`/`t11Lit7_wf`, **`t11PackedValid`**, **`t11PackedValid_exists`** |
| `lean/Kepler/Text/TaylorCert/PackedT11Neg.lean` | 132 | 6 kernel-decided negative controls (§4) |

The end-to-end statement is **byte-identical in type** to the landed
`NliT11.t11Exists` (audit `#check`, `Evidence.md` §5):

```
PackedT11.t11PackedValid_exists :
  ∃ root, ValidA targetFun (nliBox NliT11.cert) (nliData NliT11.cert root)
NliT11.t11Exists :
  ∃ root, ValidA targetFun (nliBox NliT11.cert) (nliData NliT11.cert root)
```

`t11PackedValid` is the generic form: for **any** semantic root
`r : NliT11.SJ` of the leaf's own `Fold (sStepOf CTX) cert.nodes`, there is a
packed-checker root with `ValidA r.f (nliBox cert) (nliData cert root)`;
`t11PackedValid_exists` composes it with the landed `t11FoldExists` and the
landed function identity `t11RootFun_eq_target` (so `r.f = targetFun`).

Chain used (all landed, unchanged): `pCheck_nliCheck` (packed check ⇒ exact
`nliCheckWith` on the packed recomputation) → `nliValidAWith` (root envelope ⇒
`ValidA`) — no `r.J.e_mem`, no `checkNLI_sound`.

## 2. The T11 leaf through the packed checker

- Certificate: `NliT11.cert` = `T11Pilot.Leaf0.cert`, verbatim, 149 nodes,
  tags `{0:7, 1:6, 2:54, 3:29, 4:38, 5:4, 6:6, 7:2, 10:3}`; **tags 8/9/11 do
  not occur** (kernel `t11NodesVocab = true`, axioms `[propext]`), so
  `pWfNeed`/`pjWfB` is never triggered.
- Tag-`7` nodes: index 2 (`a = 0`, `piLit`) and index 126 (`a = 1`,
  `const1Lit`).  `t11Lit7P` mirrors `NliT11.t11Lit7` (π / const1 / reject).
- Delegated exact nodes (13): `inv` at 4, 72, 96, 119; `sqrt` at 71, 95, 118,
  130, 135, 140; `atan` at 74, 98, 121.
- **`t11PackedCheck : pCheck t11Lit7P t11WP NliT11.cert = true`** — one kernel
  decision, **all 149 nodes pass at `2^-96`**, no prefix diagnostic needed and
  no certificate/definition change (C549's `2^-48` sqrt failure does not
  recur here; every T11 sqrt passes at `2^-96`).
- Scale: `2^-96` (the landed sound scale from `taylor-cert-packed-sound-w1`);
  widths `wp = packQRup wq` (upward packing, `t11W_le`); weights nonnegative
  (`t11W_nonneg`).

## 3. Cost measurements (same machine, single lean, serial)

`nice -n 19 lake env lean -R <src> -o <olean> <file>`; `/usr/bin/time -l`;
user time is the primary metric (a concurrent C549 re-emission lean — 1
process, ~6.5 GB — was running; lean count 2/3, pressure level 1).

| arm | raw wall / user / maxRSS | **marginal (base-subtracted)** |
|---|---|---|
| base (imports `PackedCheck` + `NliT11` only) | 4.56 / 2.17 / 5.73 GB (repeat 4.45 / 2.16) | — |
| **`pCheck` full 149 nodes** (`decide +kernel`) | 7.73 / 5.34 / 6.32 GB (7.60/5.32, 7.66/5.38) | **3.17 wall / 3.17 user** (3.15/3.16, 3.21/3.22) |
| packed fold `pFoldWith … .isSome` | 7.84 / 5.38 / 6.31 GB (7.68/5.33) | 3.28 / 3.21 (3.23/3.17) |
| exact `evalStep` fold `.isSome` | 12.36 / 9.92 / 7.02 GB (12.05/9.66) | **7.80 / 7.75** (7.60/7.50) |
| packed-only diagnostic (tags 5/6/10 → const) | 4.57 / 2.30 / 5.78 GB | 0.01 / 0.13 |
| C549 93-node packed (calibration) | 6.18 / 3.82 / 6.05 GB | 1.64 / 1.64 |
| C549 base | 4.54 / 2.18 / 5.71 GB | — |
| **full delivered module** `PackedT11.lean` | **7.88 / 5.76 / 6.36 GB** | 3.32 / 3.59 |
| `PackedT11Neg.lean` | 4.58 / 2.31 / 5.76 GB | 0.02 / 0.14 |

Delivered-module artifacts: `PackedT11.olean` = **292,744 B** (vs
`NliT11.olean` 152,160 B; the module adds the packed data, checker proof and
`ValidA` bridge), `PackedT11Neg.olean` = 63,728 B.
Full T11 exact `NliT11` module (landed lane, 2026-12-02): 23.9 s TC / 27.35 s
wall / 9.09 GB — packed full module is **0.29× wall / 0.70× RSS**.

Interpretation:
- the packed arithmetic proper (149 nodes: 54 add, 29 sub, 38 mul, 121 of
  them `Int`-only) is **free** (0.13 s for the whole DAG);
- **3.04 s of 3.17 s = the 13 delegated exact `evalStep` nodes**
  (≈ 0.23 s/node), i.e. the cost is the kit's exact `inv`/`sqrt`/`atan` jets,
  not the packed layer;
- the packed checker is 2.4× cheaper than even the exact **fold** alone,
  because the exact fold forces full big-rational jets at 136 nodes while
  packed add/sub/mul stay at 56–112 bits.

## 4. Negative controls (kernel-decided, all reject)

`PackedT11Neg.lean` (all `[propext]`-only or standard three, no `sorryAx`):

1. `negLit7WrongTable : coversJet (packJet (dCst jpiV)).toJet (dCst const1V)
   = false` — the wrong tag-`7` table (`a = 1` mapped to the packed `π`
   bracket) is **not dominated** by the leaf's true `const1` literal; paired
   with `t11Lit7_a1_is_const1` (the true table returns `const1V` at DAG
   index 126).
   *Caveat proven by this control*: `pCheck` itself never compares the tag-`7`
   table with `nd.lit`; the domination guard `hLit` in `pCheck_nliCheck` is
   load-bearing.
2. `negIndexFwd : pCheck … (node 5 with operand a = 10) = false` — forward
   operand index rejected by the packed shape guard `pKidsOK`.
3. `negCoordOOB : pCheck … (tag-1 node 6 with a = 6) = false` — coordinate
   index outside `Fin 6` rejected (`pRuleWith = none`).
4. `negRevPackedInterval : covers (revPQI (packJet (dCst jpiV)).v).toQI
   (dCst jpiV).v = false` — reversed packed interval endpoints fail
   containment (the interval-endpoint control).
4b. `negRevBox : ¬ ((NliT11.cert.hi 0).toQ ≤ (NliT11.cert.cq 0).toQ)` — a
   reversed certificate box (`lo := hi`) violates the `mkCtx` obligation
   `lo ≤ cq` on coordinate 0.  Note: **`pCheck` never reads `cert.lo`/
   `cert.hi`** (the box enters only through `nliBox`/`nliData` and the landed
   `Leaf0.cq_low/cq_high/w_ge_lo/w_ge_hi` adapter facts), so a box reversal is
   not a `pCheck` decision; the control is stated at the obligation that a
   reversed box actually breaks.
5. `negZeroWidthBridge : ¬ ((cert.wq 0).toQ ≤ (⟨0⟩ : PInt).toQ)` — the zero
   width vector fails the weight bridge `hW` of `coversJet_pMulJet`; `pCheck`
   alone would not validate `wp`.

## 5. GO/NO-GO and projections

**NO-GO** (keep A2).  Projection formulas (single-threaded kernel cost,
`3.17 s/leaf`; A2 at 2.31 s/leaf; exact S1 at 16.1 s/leaf):

- **4_4_4 farm (15.6k leaves)**: packed `15600 × 3.18 = 49,608 s ≈ 13.78 h`;
  A2 `15600 × 2.31 = 36,036 s ≈ 10.01 h`; A2 upper 2.8 s → 12.13 h;
  exact S1 (16.1 s) → 69.8 h.
- **35-triple fleet**: cost = `Σ_t L_t × 3.18 s` where `L_t` is triple `t`'s
  HOL leaf count (per-triple leaf census is the `t11-debt-map-w1` deliverable;
  not assumed here).  Per 1,000 leaves: `3,180 s ≈ 0.88 h`; per 10,000 leaves
  ≈ 8.83 h.  The packed route is 5.1× cheaper than exact S1 at any `L`, but
  1.37–1.38× more expensive than A2.

If the user/orchestrator wants a GO later, the only honest path is a new
packed local rule layer for tags `5`/`6`/`10` (+ domination proofs against
`dInv`/`dSqrt`/`dAtan`/`roundQI`); the present probe cannot reach A2 on cost
without it, and that layer is a definition change requiring its own charter.

## 6. Files in the patch

```
lean/Kepler/Text/TaylorCert/PackedT11.lean     +201 (new)
lean/Kepler/Text/TaylorCert/PackedT11Neg.lean  +132 (new)
```

`patch.diff` headers are `a/lean/... b/lean/...`; `git apply --check` PASS at
`e11335756`.  Nothing existing is deleted or modified.

## 7. Hygiene

- Work products only in `/tmp/packed-t11-probe-w1/` and the snapshot; main repo
  `git status --porcelain` empty at delivery.
- Temporary oleans installed in the untracked pool for the two new modules
  (`PackedT11.olean`, `PackedT11Neg.olean`) were **deleted before delivery**.
- 0 symlinks in the snapshot; `SHA256SUMS` covers every snapshot file.
- No `lake build`, no `auto_gate.sh`, no map instruments; one lean at a time
  (plus the concurrent C549 lane's single lean, total 2 ≤ 3; RSS ≈ 12 GB < 24).

## 8. Caveats / UNRESOLVED (scoped)

- **Cost protocol**: marginal = single-file compile minus the import-only
  base compile; per-leaf numbers are for a cohort of one leaf (T11 has one
  landed 149-node certificate), so they carry the usual compile-overhead
  noise; three repeats agree to ±0.03 s.
- **A2 is not like-for-like**: A2 drops the Hessian; packed produces the full
  `ValidA` (43 channels).  The NO-GO is on the lane's literal criterion.
- **`pCheck` blind spots** (by design, verified here): it does not read
  `cert.lo/hi`, does not validate `wp`, and does not compare the tag-`7` table
  with `nd.lit`; the soundness chain covers all three via `hW`/`hLit` and the
  adapter box facts.
- Measurement host: 36 GB arm64 macOS, pressure level 1; concurrent C549
  full-reemission lean (~6.5 GB).  Toolchain 4.32.2.
- No statement/definition changes; if the packed `inv/sqrt/atan` layer is
  desired, it is a separate lane with a new-layer charter.
