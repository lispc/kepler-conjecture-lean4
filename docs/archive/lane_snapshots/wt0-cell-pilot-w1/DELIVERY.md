# DELIVERY — `wt0-cell-pilot-w1`

Lane: `/tmp/wt0-cell-pilot-w1`. Main repo read-only (`git status --porcelain`
empty at start and end; nothing landed, no commits, no push). Serial
`nice -n 19`, ≤1 Lean process (`GUARD_LEAN_MAX=1` + `guard_wait`), Lean 4.32.2,
read-only reuse of the `/tmp/wt0-align-w1/pool` (Wt0AlignP, AlignKit2, Leaf,
LeafF263), `/tmp/wt0-generic-literal-w1/pool` (Wt0Instance, GenericSound,
AlignKit), `/tmp/wt0-jet-box-w1/pool` (full `Kepler/` tree),
`/tmp/wt0-jet-checker-w1/dep/*`; my own oleans in `/tmp/wt0-cell-pilot-w1/pool`.
Snapshot: `~/c17_backup/lane_snapshots/wt0-cell-pilot-w1/`.

## Verdict

| asked | result |
|---|---|
| 2–3 pass cell pilot from `cell0_tree80.json`, distinct boxes | **DONE** — passes 1 (`LLLLLLLR`, node id 9), 39 (`LRRRRL`, id 80), 79 (`RRRR`, id 158); pass 0 (`LLLLLLLL`) reused from the align lane |
| share the 264-node cert/DAG | **PARTIAL — shape yes, data no**: the 9 `sqrt` nodes' four stored endpoints are per-pass. Sharing pass 0's nodes fails **79/80** passes (first failure node 44 `dSqrtOK`); a union-widened literal set fails **61/80**; a cell-wide single pass fails slack |
| if sound, a single `sRoot_f263` alignment | **DONE** — `Wt0Cell.sRoot_f263_share` + `Wt0AlignP.hfoldP263`, one application per pass; **no per-pass `Wt0AlignP`** |
| each pass: `checkNLI2 pre cert_i = true` (`decide +kernel`) | **DONE** — `CellP1.P1hcheck`, `CellPilot.P{1,39,79}hcheck`, axioms `[propext, Quot.sound]` |
| each pass: a `checkNLI2_sound` application | **DONE** — `P{1,39,79}pass` |
| final leaf about the emitter's `f263`, same function | **DONE** — `P{1,39,79}leaf : ∀ x ∈ Box, 0 < f263 x` (six `MatanOracleG` hypotheses, 0 axioms) |
| measurements (per pass, whole cell, wall/CPU/instr/RSS, olean) | **DONE** — tables below |
| `#print axioms` standard three, zero `sorryAx` | **DONE** — `logs/ax1.out`, `logs/ax2.out` |
| no 79 glue / `dMatan` / 80-pass mass production / new axioms | **OK** |
| no `maxRecDepth`/`maxHeartbeats` raise, no statement change | **OK** |
| SORRIED | **−0** |

## 1. Answers to the three questions

### Q1 — Are the 264-node nodes/functions and the alignment shareable?

**The functions and the function-level alignment are shareable; the certificate
node *data* is not.**

Measured, with an exact Python mirror of the checker's `evalStep2` (validated:
it reproduces all **264/264** stored channels of the checker's own `dOp` dump
`wt0-generic-literal-w1/logs/dump2.out`, and the root value
`887509…823`; `gen/cellshare_experiment.py`, `logs/experiment.out`):

| experiment | result |
|---|---|
| replay fidelity (pass 0 vs checker dump) | 264/264 channels identical |
| share pass-0 node list with every other pass | **79/80 fail** (first failure: pass 1, node 44, `dSqrtOK(A.v,V1)` with `A.v = 43.57` but `V1 = 6.5188`) |
| regenerate the 9 `sqrt` pairs per pass (`V1 = outward sqrt(child value)`, `V2 = outward sqrt(child widened box)`) | **80/80 pass**, root value 0.00766–0.01482 |
| one union-widened pair set for all 80 passes | **19/80 pass** (61 fail; root goes negative) |
| one cell-wide pass (root-box centre/width) | **fails slack** (root value 0.0120 but inflation exceeds it) |

What is shared in Lean (proved):
* the DAG shape (`Wt0AlignP.pnodes` keys: op, a, b, tag-0 `p0`, positions, tag-7
  payload) — `Wt0Cell.pkey_replace` / `hkeys_replace`;
* the 264-step function-level fold `hfoldP` / `hfoldP263` (Wt0AlignP, compiled
  once, 58.35 s / 1.31 T instr / 8.51 GB, reused as an olean);
* `hpos`, `hpre` (`posOk_key`, `all_pre_key`);
* the `f263` alignment (`sRoot_f263_share`), the six `MatanOracleG` interface,
  the four proved literal constants (`lit52G`/`lit176G`/`lit179G`/`lit258G`);
* the `cQ/wQ` **cannot** be cell-shared: sibling leaves have different centres,
  and the semantic `hw` needs `|x − c| ≤ w` on the leaf box (the R1 card's
  "cQ/wQ cell-shared" is refuted by the tree data and by the failing cell-wide
  check).

Per pass only the nine `sqrt` literal pairs (36 rationals) and
`(lo, hi, cQ, wQ)` differ. **A per-pass `Wt0AlignP` is not needed.** For the
counterfactual, I measured the per-pass function-level fold for pass 1
(`FoldP1.lean`, generated from `Wt0AlignP` with only the node data replaced):
**26.25 s / 619.5 G / 7.06 GB**, and the full pass-0 alignment was 58.35 s
(align lane). 80 per-pass alignments would be ≈ 80 × 58 s ≈ **4,700 s**, versus
58.35 s once with sharing.

### Q2 — Cell D5 with a shared alignment

HOL cell = 147.508340 s (`R1 card`, stdout:1128).

| variant | arithmetic | D5 |
|---|---|---|
| task's formula (9.35 s/pass from the status table + 57.3 s) | (80×9.35 + 57.3)/147.508 = 805.3/147.508 | **5.46×** (9 % over the 5× acceptance) |
| this pilot, measured cell-marginal (7.10 s/pass) + shared alignment 58.35 + kit 4.60 + floor 3.38 | 634.3/147.508 | **4.30×** (inside 5×) |
| per-pass alignment (no sharing) | 80×(58.35+7.10) = 5,236 | **35.5×** |
| per-pass fold only (even with everything else shared) | 80×26.25 = 2,100 | **14.2×** |

The gap between 5.46× and 4.30× is the import/elaboration floor: the 9.35 s/pass
status figure was measured for a **per-pass module** (floor paid per pass); a
**cell module** pays the 3.38 s floor and the shared defs once, and the measured
marginal is **7.10 s/pass** = (25.84 − 11.64)/2 (wall) = (312.6 − 141.4)/2 G =
**85.6 G/pass**. The per-pass marginal is entirely the kernel `decide +kernel`:
a cert+check-only module (`CertOnly.lean`, 3 passes) is 25.11 s / 282.7 G, i.e.
(25.11 − 3.38)/3 = **7.24 s/pass**, and adding the full context + alignment +
leaf costs < 0.8 s over three passes.

### Q3 — Packaging vs the R1 card (24–58 KB/cell, 0.07–0.35 MB/cell)

| quantity | measured | extrapolated cell (80) | R1 card estimate | ratio |
|---|---|---|---|---|
| certificate source (cert defs only) | 7.5 KB/pass (`CertOnly.lean` 22,608 B / 3) | **603 KB** | 24–58 KB | **10–25×** |
| certificate olean (cert `decide` included) | 155,488 B/pass (`CertOnly.olean` 466,464 / 3) | **38.0 MB** (incl. shared 2.18 MB CellShare + 23.35 MB Wt0AlignP) | 0.07–0.35 MB | **108–542×** |
| full pass source (with per-pass context proofs) | 15.1 KB/pass (`CellPilot.lean` 45,371 B / 3) | 1.21 MB | — | — |
| full pass olean | 479,280 B/pass (CellPilot − CellP1)/2 | 63.9 MB | 0.07–0.35 MB | 182–912× |

The R1 card's estimate assumed the 264-node DAG (and cQ/wQ) were cell-shared.
They are not: the nine `sqrt` literal pairs are per-pass, and each pass carries
its own `(lo, hi, cQ, wQ)`; the 264-node `decide` proof + cert terms are
≈155 KB of olean per pass. The card's 24–58 KB/cell is **refuted by 10–25× on
source and 108–542× on olean**. Two mitigations are available and were not
implemented here: (a) the per-pass context proofs (`hc0`/`hseg`/`hwid`/`hcdef`/
`hW0-2`, ≈325 KB olean/pass) are generic given `hc0` and could be templated
once; (b) the shared alignment olean (23.3 MB) dominates the cell — its
`hstpK` proof terms could be replaced by one `decide +kernel` over the
positional fold (not attempted; would need a measurable sharpness argument).

## 2. What was built

### `CellShare.lean` (705 lines, standard three; 4.60 s / 65.1 G / 5.87 GB / 2.18 MB)

* `PKey`/`pkey` — the function-level key of a `PNode2` (op, a, b,
  `p0` only for constants, `pa`, `pb`, `lit`);
* `fStepP_key` (proved by `rfl`: `fStepP` ignores everything outside the key);
* `FoldP_key_congr` — the positional-fold congruence along key-equal lists
  (a named theorem, so per-pass instantiation never re-evaluates the fold);
* `posOk_key`, `all_pre_key`, `pre0_key` — shape preconditions transfer;
* `SqrtTab`/`replaceSqrt`/`pkey_replace`/`map_congr_mem`/`hkeys_replace` —
  the per-pass 9-pair table and its key invariance;
* `MatanOracleG`/`MatanOracleG.step`/`seedG`/`lit52G`/`lit176G`/`lit179G`/
  `lit258G`/`hypStepG`/`sStepG`/`sStepG_sound`/`hfPG` — the semantic step and
  its two agreements, generic in `(cert, ctx)`.  `sStepG_sound` and `hfPG` are
  **mechanically transported** from `Wt0Instance.hstep0` / `Wt0AlignP.hfP`
  (only the `cert`/`ctx`/`MatanOracleG` types changed; the transport script and
  inputs are in `gen/`);
* `sRoot_f263_share` — one application of `AlignKit2.sRoot_f_eqP` per pass,
  reusing `Wt0AlignP.hfoldP263` through `FoldP_key_congr`.

### Generated per-pass modules (`gen/gen_pass.py`)

`CellP1.lean` (211 lines) and `CellPilot.lean` (583 lines: passes 1, 39, 79)
contain, per pass: box/centre/width defs and their `hc0`/`hseg`/`hwid` proofs,
the `SqrtTab`, `nodes := pnodes.map (replaceSqrt tab)`,
`cert := {lo, hi, cq, wq, nodes := nodes.map PNode2.src}`, `ctx`, `step`,
`hstep`, `hcheck` (`decide +kernel`), `pass`, `hkeys`/`hpos`/`hpre`,
`sRoot_f263`, and `leaf : ∀ x ∈ Box, 0 < f263 x`.
`CertOnly.lean` (82 lines) is the same cert + `hcheck` without context/alignment.
`FoldP1.lean` (generated, 1.16 MB) is the per-pass fold counterfactual.

## 3. Measurements (serial, `/usr/bin/time -l`)

| module | real s | instr | peak RSS | olean B |
|---|---:|---:|---:|---:|
| `CellShare` | 4.60 | 65.1 G | 5.87 GB | 2,184,288 |
| `CellP1` (1 pass) | 11.64 | 141.4 G | 6.75 GB | 831,624 |
| `CellPilot` (3 passes) | 25.84 | 312.6 G | 6.93 GB | 1,790,184 |
| `CertOnly` (3 certs + checks) | 25.11 | 282.7 G | 6.83 GB | 466,464 |
| `FoldP1` (per-pass fold) | 26.25 | 619.5 G | 7.06 GB | 10,269,040 |
| `ProbeAx1/2` (import floor) | 3.38 | 42.0 G | 5.57 GB | — |
| `Wt0AlignP` (align lane, imported) | 58.35 | 1,312 G | 8.51 GB | 23,345,560 |

Derived: per-pass marginal **7.10 s / 85.6 G**; cert+check marginal **7.24 s /
80.2 G**; context+alignment marginal **< 0** within noise.

## 4. Axioms (zero `sorryAx`)

```
'CellP1.P1hcheck'              [propext, Quot.sound]
'CellP1.P1pass'                [propext, Classical.choice, Quot.sound]
'CellP1.P1sRoot_f263'          [propext, Classical.choice, Quot.sound]
'CellP1.P1leaf'                [propext, Classical.choice, Quot.sound]
'CellPilot.P1hcheck / P39hcheck / P79hcheck'   [propext, Quot.sound]
'CellPilot.P1leaf / P39leaf / P79leaf'          [propext, Classical.choice, Quot.sound]
'Wt0Cell.sRoot_f263_share'                      [propext, Classical.choice, Quot.sound]
'Wt0Cell.fStepP_key'                            [propext, Classical.choice, Quot.sound]
'Wt0Cell.hkeys_replace'                         [propext]
'FoldP1.hfoldP'                                 [propext, Classical.choice, Quot.sound]
```
`grep -c sorryAx` on every log: 0.

## 5. Residuals / limits of the claim

1. The six `matan` nodes remain `MatanOracleG` hypotheses (`dMatan` out of
   scope, exactly as in the pass-0 lanes). The oracle's literal `X` is the
   pass-0 `X68 … X253`, reused at every pass; the oracle is a hypothesis, not an
   axiom, but strictly it is box-parametric and a fully rigorous per-pass leaf
   would want per-pass literal jets. The pilot's leaves are no stronger than the
   existing `Wt0AlignP.sRoot_f263` leaf.
2. Only 3/80 passes are Lean-checked; the other 77 were verified by the exact
   Python replay only (which reproduces the checker's own `dOp` bit-for-bit on
   pass 0). 80-pass mass production was explicitly out of scope.
3. The per-pass context proofs are generated boilerplate (~325 KB olean/pass)
   and could be factored once; the shared alignment olean (23.3 MB) is the
   dominant packaging cost.
4. The `sqrt` literal rule used for the per-pass tables is the natural outward
   `isqrt` of the child value / widened box; the checker verifies every literal,
   so the generator is untrusted and the rule need not be canonical.
5. No glue (79) — unchanged gap; no `dMatan`; no bank/Assembly wiring.

## 6. Files

```
lean/CellShare.lean          NEW  shared kit (705 lines, hand-written + transported)
lean/CellP1.lean             NEW  generated: pass 1 (LLL...LR) with shared alignment
lean/CellPilot.lean          NEW  generated: passes 1, 39, 79 in one module
lean/CertOnly.lean           NEW  generated: 3 certs + 3 checks only
lean/FoldP1.lean             NEW  generated: per-pass fold counterfactual
lean/baseline/               byte-identical copies of the imported lane sources
                             (Wt0Instance, GenericSound, AlignKit, AlignKit2, Wt0AlignP, Leaf, LeafF263)
gen/qr.py                    exact checker arithmetic mirror
gen/certlib.py               cert parser + fold + dump validation
gen/gen_pass.py              per-pass module generator
gen/cellshare_experiment.py  the three shareability experiments
gen/hstep0.txt / hfP.txt / transport.txt   transport inputs for CellShare
gen/build.sh                 serial guarded builder
logs/                        all *.out / *.time (see GATE.md)
probes: src/ProbeDepth.lean, src/ProbeAx1.lean, src/ProbeAx2.lean
```

`SORRIED −0`. Nothing landed in the main repo.
