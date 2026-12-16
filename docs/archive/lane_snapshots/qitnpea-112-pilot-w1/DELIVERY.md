# DELIVERY — qitnpea-112-pilot-w1

Lane `qitnpea-112-pilot-w1`, 2026-12-03. Base HEAD `164eeed3e`
(`~/repos/kepler-conjecture-lean4`, only `docs/priority-queue.md`
pre-modified by the orchestrator). Work dir `/tmp/qitnpea-112-pilot-w1`;
snapshot `~/c17_backup/lane_snapshots/qitnpea-112-pilot-w1` (0 symlink).
Main repo **tracked zero changes**; this lane added **no** repo file (all work
in `/tmp`; the main `.lake` is untouched). Note: 4 untracked files
`lean/Kepler/Text/TaylorCert/OxValN1i30Corner{0..3}.lean` appeared at 08:52
from the *concurrent* lane `ox-valuedag-pilot-w1` — not this lane.

Object: `nliRestQITNPEA1_1_2` (`lean/Kepler/Nli/Assembly/Nli.lean:1403`,
`bank_QITNPEA1_1_2` = `bank_QITNPEA1tmpl 1 2`, box
`y1,y3 ∈ [2·hminus, 2·hplus]`, `y2,y5,y6 ∈ [2, 2·hminus]`, `y4 ∈ [2·hplus, √8]`,
`w = 2`, 2 disjuncts `γ4/2 > 0.0057 ∨ yOfX rad2X > 2`).

## 0. Headline (measured, pre-registered gates)

| gate | threshold | measured | verdict |
|---|---|---|---|
| **Step 1 leaf count** | ≤ 4,000 | **4,220 exact-verified = 3,757 rad2 + 463 γ4** (float search 4,204; the 16 float-boundary γ4 leaves refine to 21 rad2 + 11 γ4 sub-leaves), complete cover, 0 fails | **GATE EXCEEDED (+5.5 %)** |
| **Step 2 CPU** | ≤ 3.5× HOL (3.10 h; 3× band = 2.66 h; orig 0.887 h) | **landed-sound: 31.7 h = 35.8×** (measured `checkNLI6` ≈ 236.7 s/γ4-leaf × 463 + rad2 1.17 s/leaf × 3,757); **best case with the missing tag-11 packed soundness: 3.18 h = 3.58×** (measured packed marginals 14.70 s/γ4-leaf, 1.17 s/rad2-leaf) | **OVER-BAND** (35.8× landed / 3.58× best case) |

Both gates fail ⇒ per the work order this is an **OVER-BAND STOP**, reported as
a valid result. The dominant new finding is structural, not numeric:
**the packed checker has no soundness theorem for tag `11` (wide `atan`)**, so
every one of the 463 `γ4` leaves can only be certified by the *exact* kit
checker; the 3.5× projection in `REPLICATION_ROUTE.md` assumed otherwise.

## 1. Step 1 — zero-Lean cover (measured)

Method: exact-rational mirror of the NLI6 jet semantics (`scripts/src/jet6_v2.py`
+ `emit_gamma4.py`, reused verbatim from `ox-atan2-bridge-w1`, which the kernel
validated on the 413-node cell) driven by a **linear-program form** (`prog.py`)
so the node order is byte-identical to the emitter's node list. The search tree
is a product of **midpoint bisections** (exactly `Cover6.splitOKB`'s shape) with
the axis chosen by largest inflation contribution `w_i·Σ_j w_j|e_ij|`. The
search used a float guide (`fguide.py`) and **every leaf was re-verified with
the exact rational mirror** (`verify_cover.py`).

Two disjuncts, both as positivity DAGs:
* `γ4` value DAG (the emitter's `gamma4fgcy` AST) with leaf test
  `slack > 57/5000` (i.e. `γ4 > 2·0.0057`, the `w = 2` disjunct);
* `rad2 − 2` DAG (92 nodes, `rho/delta/4 − 2`), leaf test `slack > 0`.

DAG sizes (measured, `scripts/rad2ast.py`):

| DAG | nodes | tags |
|---|---:|---|
| `γ4` (`gamma4fgcy` value) | **413** (1 zero literal + 412) | 6 var, 110 mul, 120 add, 118 sub, **14 tag-11 `atn2`**, 9 sqrt, 9 inv, 10 rat, 2 cst (π, sol0), 14 neg |
| `rad2 − 2` | **92** | 6 var, 42 mul, 26 add, 13 neg, 2 rat, 1 sub, **1 inv**, 0 sqrt, 0 atan |

Note: `ox_debt_map.tsv:123` records `node=675`; the emitter's node list for this
object is **413** (same DAG as the `OxGamma4Cell0` pilot cell; the count is
box-independent because the AST is). The 675 figure is not the emitter N of
this AST — recorded as an ERRATA against the recon projection `2.43 × 675/432`.

Cover result (`work/cover_single_float.json`, `work/cover_single_verify.json`):

* **4,204 leaves** = **3,736 `rad2`** + **468 `γ4`**, no failed boxes, search
  wall 149 s (float). Exact re-verification of all 4,204 (§4) found 16 γ4 leaves
  whose exact slack is just below `57/5000` (float-guide optimism at the
  boundary); re-searching those 16 boxes with the **exact** backend gives
  2 sub-leaves each (21 rad2 + 11 γ4 in total), 0 fails ⇒ **exact-corrected
  total 4,220 leaves = 3,757 rad2 + 463 γ4**.
* depth histogram: 9:59, 10:290, 11:563, 12:752, 13:622, 14:699, 15:599,
  16:283, 17:180, 18:111, 19:38, 20:8.
* box used (must *contain* the statement box):
  `lo = (2.4635, 2, 2.4635, 2.6508, 2, 2)`,
  `hi = (2.6508, 2.46352, 2.6508, 2.8284272, 2.46352, 2.46352)`.
  Inclusion lemmas needed at assembly: `nb17_two_hminus_bounds` (2.4635 ≤ 2hminus,
  2hminus ≤ 2.46352), `hplus = 1.3254`, `√8 ≤ 2.8284272` (2.8284272² = 8.0000004…).
* the kink is handled by the **linear `lmfun` form applied on the whole box**:
  for `y1,y3 ∈ [2.52, 2.6508]` the emitted `f_i = (1.26 − y/2)·50/13 < 0` while
  the true `lmfun(y/2) = 0`; since `γ4` is increasing in every `f_i` (mm2 > 0,
  dih > 0), `γ4_linear ≤ γ4_true`, so a one-topology DAG is **sound** for the
  whole box (no kink split needed, one alignment instead of four).
* 4-cell kink-split variant (exact `lmfun = 0` above the kink): **§5**.

## 2. Step 2 — Lean leaf probe and the tag-11 gap

Files: `probe/Probe0.lean` (emitted by `scripts/emit_probe.py`), one `γ4` leaf
and one `rad2` leaf with their exact boxes.

The blocker found while wiring the leaf (verified against source):

* `S1Trace.lean:169-170` — `def s1TagOK (nd) : Bool := decide (nd.op ≤ 6) || decide (nd.op = 10)`.
* `PackedRuleX.lean:118-121` — `pRuleX_sound` derives `nd.op ≤ 10` from
  `hvocab : s1TagOK nd = true ∨ nd.op = 7`.
* `PackedRuleX.lean:328` — `pCheckX_nliCheck` **requires**
  `hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7`.

⇒ `pCheckX`/`pCheck` *run* on tag-11 nodes (they delegate to `evalStep`), but
**no landed theorem turns a passing tag-11 `pCheckX` into a sound NLI
certificate**. The only landed-sound checkers for a `γ4` leaf (14 tag-11 nodes)
are the exact ones.

Measured on this lane (see `Evidence.md` for the raw timings): `probe0.out`,
`probe0.time`, `probe0.olean`. Results are in §3.

## 3. Band arithmetic (measured numbers)

Per-leaf costs (`γ4` leaf = 413 nodes / 14 tag-11 / 9 sqrt / 9 inv; `rad2` leaf =
92 nodes / 1 inv):

Measured this lane (`/usr/bin/time -l`, module wall):

| module | content | wall | max RSS | olean |
|---|---|---:|---:|---:|
| `probe/ProbeG4P.lean` | γ4 cert (413 nodes) + **`pCheckX` = true** | **19.86 s** | 7.88 GB | — (compiled as `pool/Kepler/Text/Qitnpea112Probe/ProbeG4P.olean`) |
| `probe/ProbeG4Px4.lean` | **four** γ4 certs + 4× `pCheckX` = true | **63.95 s** | 8.16 GB | — |
| `probe/ProbeR2.lean` | rad2 cert (92 nodes) + `pCheckX` = true | **4.94 s** | 5.86 GB | — |
| `probe/ProbeR2x8.lean` | **eight** rad2 certs + 8× `pCheckX` = true | **13.15 s** | 6.59 GB | — |
| `probe/ProbeG4.lean` | γ4 cert + `checkNLI6` + `pCheckX` | **256.54 s** | 11.18 GB | rc=1 (name error) |

Marginals: **γ4 packed = (63.95 − 19.86)/3 = 14.70 s/leaf** (413 nodes,
14 tag-11 evaluated exactly through the delegated `evalStep`),
**rad2 packed = (13.15 − 4.94)/7 = 1.17 s/leaf**, fixed module cost ≈ 3.8 s.
`checkNLI6` on this box = 256.54 − 19.86 ≈ **236.7 s/leaf** (2.2× the 105.72 s
measured on the Ox pilot cell: the lower box `y ∈ [2, 2.46]` makes the exact
rationals bigger).

Projection over the **exact cover (463 γ4 + 3,757 rad2 = 4,220 leaves)** with
`3.8 s × (47 + 38)` of module overhead (≈ 323 s):

| route | total CPU | vs HOL orig 0.887 h | vs 3× band 2.66 h |
|---|---|---|---|
| **landed-sound** (`checkNLI6` for γ4; packed for rad2) | 463·236.7 + 3,757·1.17 + 323 s = **114,232 s = 31.7 h** | **35.8×** | 11.9× band |
| **best case** (tag-11 packed soundness written; packed γ4) | 463·14.70 + 3,757·1.17 + 323 s = **11,450 s = 3.18 h** | **3.58×** | 1.20× band |

⇒ **OVER-BAND on both counts.** With landed assets the pilot is 35.8× HOL. Even
the best case — after writing the missing tag-11 packed soundness lemma — is
**3.58×**, i.e. 2.3 % over the pilot's 3.5× gate and 19 % over the 3× band.

The difference between the two rows is *entirely* the 14 tag-11 nodes: the
packed rule still evaluates them through the exact `evalStep` (14.7 s of the
leaf's 14.7 s marginal), so the tag-11 extension is necessary but not
sufficient — a genuinely packed `atan` (or fewer γ4 leaves) would be needed to
enter the band.

### 3.1 Probe status

`probe/ProbeG4.lean` (γ4 leaf: `checkNLI6` + `pCheckX`), `probe/ProbeX.lean`
(γ4 leaf: `nliCheckWithX`), `probe/ProbeR2.lean` (rad2 leaf: `pCheckX`) are
emitted and queued behind the orchestrator guard (3 lean already running from
other lanes at snapshot time; lane cap 2 ⇒ global 3). A first single-module
attempt (`probe/Probe0.lean`) did elaborate the whole 413-node certificate and
its two kernel checks in **370.57 s / 11.18 GB** before failing on two *name*
errors (`NliCert`/`Lit7`/`nliCheckWithX` live in `Kepler.Text.TaylorCert.NliKit`
and `Lit7` specifically in the `NliUnifiedX` *file* under the `NliKit`
namespace), i.e. a **413-node leaf module costs ≈ 370 s wall** (elaboration +
the two decides) — consistent with the cited per-decision numbers.

## 4. Exact re-verification of the cover

`scripts/verify_cover.py` re-evaluates **all 4,204 leaves** with the exact
rational mirror and the exact thresholds (`γ4 − 57/5000 > 0`, `rad2 − 2 > 0`):
**4,188 pass exactly, 16 fail** (`logs/verify_single.log`: `TOTAL 4204 bad 16
sec 449.9`; tightest passing margins 1.8e-5 … 1.6e-4, all `rad2`).
`scripts/refine_bad.py` re-searches the 16 failing boxes with the **exact**
backend: each gives exactly 2 leaves, 0 fails
(`logs/refine_bad.log`: `EXACT CORRECTED TOTAL 4220 unrefined fails 0 sec 13.2`).
⇒ **the exact cover is 4,220 leaves**, all leaves exactly verified.

## 5. 4-cell kink-split variant (measured: worse)

`scripts/run_search_kink4.py` splits `y1` and `y3` exactly at the kink
`2·h0 = 2.52` (four cells, `f_i ≡ 0` above the kink) and re-runs the same
disjunctive search (`logs/kink4.log`):

| cell (y1 × y3) | leaves | rad2 | γ4 | wall |
|---|---:|---:|---:|---:|
| low × low | 542 | 387 | 155 | 26 s |
| low × high | 703 | 617 | 86 | 31 s |
| high × low | 1,422 | 1,214 | 208 | 64 s |
| high × high | 1,708 | 1,624 | 84 | 71 s |
| **total** | **4,375** | 3,842 | 533 | 188 s |

The kink split is **worse** (+171 leaves) *and* needs 3 extra topologies /
alignments ⇒ the single-topology linear-`lmfun` DAG of §1 is the right choice.

## 6. What is *not* done (and why)

1. **No end-to-end `bank_QITNPEA1_1_2`.** Two pre-registered gates fail
   (leaf count, CPU), so the work order's step 3 was not entered.
2. **No new soundness asset written.** The decisive missing item is a
   tag-11 extension of the packed checker soundness
   (`pRuleX_sound` with `s1TagOK ∨ op = 11`, plus the `pjWfB → wfP` bridge for
   `dAtanWide`'s output). It is *engineering*, not new mathematics, but it is
   new Lean code and was out of budget after the gates failed.
3. **`sRoot` alignment (`AlignKit2.sRoot_f_eqP` port).** Not started: it needs
   the 413-step function chain (`f0..f412`) + `templateShapes` + the
   `f_last = fun y => gamma4fgcy y lmfun` match (~600 KB of generated source),
   which is only worth emitting if the cost gates pass.
4. `PackingAuto21.Part01` (where `bank_QITNPEA1_1_2` is defined) is **not in the
   seed pool** (14 G copy of `b3-gamma4-bridge-calib-w1/pool432c`, 13,722
   oleans, 0 symlinks); its compile (6,730 lines + `Hypermap.Part01/02`,
   `ListKit`, `TskPrelude`) was not attempted (only needed at assembly).

## 6.1 The one missing asset (concrete)

`pRuleX_sound` (`PackedRuleX.lean:102-261`) already has a *generic delegated*
branch for tags 5/6/10: `pRuleXWith` is definitionally `pRuleWith` there, whose
wildcard branch is `packJet <$> evalStep`, so the soundness step is
`coversJet_packJet _` plus a `wfP` bridge for the output. Tag `11` needs exactly
the same three edits:

1. extend the vocabulary hypothesis to `s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11`
   and delete the `omega` bound on `nd.op`;
2. add the `interval_cases` branch for tag `11` mirroring the tag-`10` one,
   but with **no** side-condition guard (`dAtanWide` has none) and with
   `wfP (packJet X)` obtained from the runtime `pjWfB (packJet X)`
   (`pWfNeed 11 = true`, so `pCheckNodesX` already demands it) — i.e. a
   `pjWfB_packJet → wfJet` bridge, the same pattern `PackedCheck` uses for
   `wfP_packJet_dInv`/`wfP_packJet_dSqrt`;
3. add the tag-`11` case to `pKidsOK_s1KidsOK` (currently `exfalso` for any
   `op > 10`) and thread the wider vocabulary through
   `pCheckNodesX_soundWith`/`pCheckX_nliCheck`.

No new mathematics: `dAtanWide` is total (no domain condition), so the case is
*purely* bookkeeping on top of the landed `coversJet_packJet` and `pjWfB`
plumbing. With it, the 463 `γ4` leaves become packed leaves and the measured
projection (§3) lands at ≈ 3.58× HOL (the tag-11 nodes are still evaluated
exactly, so the extension is necessary but not sufficient).

## 7. Recommendation

1. **Write the tag-11 packed soundness extension** (single highest-leverage
   item). If a `γ4` leaf then costs what `pCheckX` costs today, the measured
   projection (§3) drops to the packed route and the band question is decided by
   leaf count alone.
2. **Get the leaf count under 4,000**: the 4-cell kink split (§5) and/or a
   best-first split policy (smaller `|e|` growth) are the two cheap levers; the
   `γ4` share is only 463 leaves while `rad2` is 3,757, so trimming `rad2`
   leaves is the main lever; and the γ4 marginal (14.7 s) is 12.6× the rad2
   marginal, so a genuinely packed `atan` (not just the soundness glue) is the
   other lever.
3. Do **not** re-use the recon's `675 nodes ⇒ 3.80 s/leaf` projection: the
   emitter produces **413** nodes for this object (ERRATA above), and the
   per-leaf cost is dominated by the 14 tag-11 nodes, not by node count.

## 8. Files

**`patch.diff`: none.** The verdict is OVER-BAND STOP, so this lane proposes **no
Lean landing**. `probe/*.lean` are evidence artifacts (leaf certificates + their
kernel checks), not landing candidates; `patch.diff` in the snapshot is a
comment-only marker saying exactly this.

Lane scripts (all under `/tmp/qitnpea-112-pilot-w1/scripts`):
`prog.py` (linear-program emitter/evaluator), `qeval.py` + `src/` (exact mirror,
verbatim from `ox-atan2-bridge-w1`), `fguide.py` (float guide),
`rad2ast.py` (rad2 AST + program handles), `cover2.py` (disjunctive search),
`run_search.py` / `run_search_kink4.py`, `verify_cover.py`, `emit_leaf.py`,
`emit_probe.py`, `closure.py` / `topo.py` (import closure for the pool).
Probe modules (all compiled `rc=0` except the two name-error runs):
`probe/ProbeG4P.lean` (1 γ4 leaf), `probe/ProbeG4Px4.lean` (4 γ4 leaves),
`probe/ProbeR2x8.lean` (8 rad2 leaves), `probe/ProbeG4.lean` (γ4 + `checkNLI6`),
`probe/Probe0.lean` (first attempt), `probe/AuditG4.lean` + `AuditR2.lean`
(`#print axioms` = `[propext]`).
Logs: `logs/chain1.log` (25-module pool build, `CHAIN1 COMPLETE`),
`logs/probeG4P*`, `logs/probeG4Px4*`, `logs/probeR2x8*`, `logs/probeG4*`,
`logs/probeAudit*`, `logs/cover_single.log`, `logs/verify_single.log`,
`logs/refine_bad.log`, `logs/kink4.log`, `logs/rsync_pool.log`.
