# DELIVERY — qitnpea-tag10-probe-w1

Lane `qitnpea-tag10-probe-w1`, 2026-12-03. Follow-up of `qitnpea-112-pilot-w1`.
Work dir `/tmp/qitnpea-112-pilot-w1` (same pool/scripts); this lane's snapshot is
`~/c17_backup/lane_snapshots/qitnpea-tag10-probe-w1` (**0 symlink**).
Lean `4.32.2`; **≤1 lean at a time** (lane cap 2 so that the global ≤3 holds);
main repo **zero changes** by this lane.

Object: the pilot `γ4` cover leaf `g4[0]` of
`/tmp/qitnpea-112-pilot-w1/work/cover_single_float.json`
(depth 18, Python slack 0.02212, i.e. a healthy non-boundary leaf):

```
lo = (4927/2000, 2, 4927/2000, 6627/2500, 2, 2)
hi = (198953/80000, 102897/50000, 100413/40000, 6738017/2500000, 202897/100000, 202897/100000)
```

Question: can the 14 `atn2` nodes of the `γ4` value DAG be switched from
tag 11 (wide `atan`) to **tag 10** (narrow `atan`, guard `dAtanOK`), so that the
*landed* packed checker (`s1TagOK = op ≤ 6 ∨ op = 10`) certifies the leaf?

## 0. Verdict — **STOP / UNRESOLVED (single-leaf cost threshold)**

| item | measured | gate |
|---|---|---|
| tag-10 leaf, first leaf of a module | **13.82 s**, 7.03 GB | — |
| tag-10 leaf, marginal (4-leaf module 36.74 s) | **7.64 s/leaf** | **> 7 s ⇒ STOP/UNRESOLVED** |
| tag-11 baseline (same leaf, same module shape) | 19.86 s first / **14.70 s** marginal | — |
| ratio | **7.64 / 14.70 = 0.520 ⇒ 1.92× faster** | — |
| `dAtanOK` on all 14 nodes | **all true** (value box sign-definite, \|t\| ≤ 1 on value box **and** on the inflated box) | — |
| `pCheckX` on the tag-10 leaf | **`true`** (kernel) | — |
| `#print axioms` (all 5 theorems) | **`[propext]`** | — |
| negative controls (2) + positive controls (2) | **2 rejected, 2 accepted**, exactly as designed | — |

Per the task's own rule ("若 tag-10 单叶 >7 s … 直接写 STOP/UNRESOLVED，不要扩大
scope") this lane stops here: **no fleet emission, no assembly.**

The *projection* is nevertheless recorded below because it is the number the
route decision needs (stated, not scheduled): at the measured marginals the
tag-10 route lands **inside** the 3× band.

## 1. What was changed (and what was not)

Only the 14 `NNode.op` codes: tag `11` → tag `10` (`atnw` → `atn`). Box
rationals, `π`/`sol0` literals, node order/indices, sqrt brackets, `cq`/`wq`,
`pCheckX`, `lit7P` and the literal table are **unchanged**. This is a pure
*checker-representation* change on the certificate, not a statement/definition
change (the DAG's *function* is `arctan` under both tags; only the interval
enclosures differ).

Verification that the emitted cert is really tag-10:
`grep -c '^    ⟨ 10,' = 14`, `grep -c '^    ⟨ 11,' = 0`, sqrt 9, inv 9.

## 2. Zero-Lean pre-gate (before any Lean work)

`scripts/tag10.py` switches the program and mirrors the Lean guard
(`AtanN.lean:368-380`):

```
dAtanVOK A       = (0 < A.v.lo ∨ A.v.hi < 0) ∧ atanR A.v ≤ 1
dAtanFOK (dVB A) = dVB.lo ≤ dVB.hi ∧ atanR (dVB w A) ≤ 1
atanR V          = max |lo| |hi|                       (AtanN.lean:291)
```

Result on the pilot leaf:

| node | sign_ok | R_ok | max\|q\| value box | max\|q\| inflated box |
|---:|---|---|---:|---:|
| 85 | ✓ | ✓ | 0.173672 | 0.239368 |
| 109 | ✓ | ✓ | 0.829442 | 0.885454 |
| 129 | ✓ | ✓ | 0.705041 | 0.765997 |
| 151 | ✓ | ✓ | 0.173672 | 0.239368 |
| 175 | ✓ | ✓ | 0.782553 | 0.843899 |
| 200 | ✓ | ✓ | 0.458363 | 0.515729 |
| 228 | ✓ | ✓ | 0.091075 | 0.153825 |
| 245 | ✓ | ✓ | 0.782553 | 0.843899 |
| 264 | ✓ | ✓ | 0.705041 | 0.765997 |
| 284 | ✓ | ✓ | 0.091075 | 0.153825 |
| 302 | ✓ | ✓ | 0.829442 | 0.885454 |
| 321 | ✓ | ✓ | 0.458363 | 0.515729 |
| 374 | ✓ | ✓ | 0.091075 | 0.153825 |
| 398 | ✓ | ✓ | 0.782553 | 0.843899 |

**guard failures: 0/14**; max |q| = 0.829442 (value) / 0.885454 (inflated);
closest approach to 0 = 0.091075 — comfortable margins (the orchestrator's
fleet audit quotes max |q| = 0.8948 and a 3.86e-4 zero-margin for the *fleet*;
this leaf is far from both).

Slack effect of the narrow box:

| DAG | root slack |
|---|---:|
| tag-11 (wide `atan`) | 0.021037 |
| tag-10 (narrow `atan`) | **0.020802** |

⇒ the tag-10 enclosure costs **0.000235** of slack (1.1 %) and the leaf still
passes with a 0.0208 margin ⇒ **the tag-10 envelope being looser than wide does
not endanger positivity on this leaf**.

## 3. Lean probe (`/tmp/qitnpea-112-pilot-w1/tag10/ProbeT10.lean`, 515 lines)

| theorem | statement | kernel result |
|---|---|---|
| `g4t10CheckP` | `pCheckX lit7P g4W g4Cert = true` (413-node tag-10 leaf) | **true** |
| `neg_range10_two` | tag-10 `atan` on a child with value box `2` | **false** (rejected) |
| `neg_range10_1001` | tag-10 `atan` on `1001/1000` (just past the boundary) | **false** (rejected) |
| `pos_range10_one` | tag-10 `atan` on `1` (boundary `atanR ≤ 1`) | **true** (accepted) |
| `pos_range11_two` | the *same* out-of-range child with tag `11` | **true** (accepted) |

Negatives are the two required rejections; the two positive controls show the
rejections come from the **tag-10 guard**, not from the harness (the same node
with tag 11 has no side condition and is accepted; and `|t| = 1` exactly is
accepted because the test is `≤ 1`).

Compiled `rc=0`, `errors: 0` — i.e. all five kernel decisions agree with the
prediction.

### 3.1 Timings (`/usr/bin/time -l`, module wall)

| module | content | wall | max RSS |
|---|---|---:|---:|
| `tag10/ProbeT10.lean` | 1 tag-10 leaf + 2 negatives + 2 controls | **13.67 s** | 7.06 GB |
| `tag10/ProbeT10x1.lean` | 1 tag-10 leaf (clean baseline, same shape as x4) | **13.82 s** | 7.03 GB |
| `tag10/ProbeT10x4.lean` | 4 tag-10 leaves | **36.74 s** | 7.28 GB |
| tag-11 baseline (lane `qitnpea-112-pilot-w1`) | 1 leaf / 4 leaves | 19.86 s / 63.95 s | 7.88 / 8.16 GB |

⇒ **tag-10 marginal = (36.74 − 13.82)/3 = 7.64 s/leaf**;
**tag-11 marginal = (63.95 − 19.86)/3 = 14.70 s/leaf**.
Fixed module cost ≈ 3.8 s. The tag-10 leaf is **1.92× cheaper**.

Where the 7.64 s goes (estimate, not separately measured): the cert *literal*
(413 node structures with 28-channel jets) dominates — the 92-node rad2 leaf
costs 1.17 s/leaf marginal, and 413/92 × 1.17 ≈ 5.2 s; the tag-10 packed check
itself is fully `Int` arithmetic (`pAtanJet`) so only ≈ 2.4 s remains for it.

### 3.2 Axioms (`tag10/AuditT10.lean`, rc=0)

```
'Kepler.Text.QitnpeaTag10Probe.g4t10CheckP' depends on axioms: [propext]
'Kepler.Text.QitnpeaTag10Probe.neg_range10_two' depends on axioms: [propext]
'Kepler.Text.QitnpeaTag10Probe.neg_range10_1001' depends on axioms: [propext]
'Kepler.Text.QitnpeaTag10Probe.pos_range10_one' depends on axioms: [propext]
'Kepler.Text.QitnpeaTag10Probe.pos_range11_two' depends on axioms: [propext]
```

Zero `sorryAx`, zero `native_decide`, zero `axiom`.

## 4. Structural consequence: tag 10 is *landed-sound*

Unlike tag 11 (`s1TagOK = op ≤ 6 ∨ op = 10`, `S1Trace.lean:169`), tag 10 is
**inside** the packed checker's proven vocabulary, so
`pCheckX → pCheckX_nliCheck → nliValidAWith` is a complete sound path **with
landed assets**. The tag-10 route therefore does not need the missing tag-11
soundness lemma that blocked the previous pilot — only this certificate
transform plus the (unbuilt) `sRoot` alignment.

## 5. Projection of the 463-leaf fleet (stated, **not scheduled**)

At the measured marginals, with modules of ≈ 40 `γ4` / 100 `rad2` leaves
(≈ 3.8 s fixed each):

| route | γ4 | rad2 | overhead | total | vs HOL 0.887 h | vs 3× band 2.66 h |
|---|---:|---:|---:|---:|---:|---:|
| tag-11 packed (previous pilot) | 463·14.70 = 6,806 s | 3,757·1.17 = 4,396 s | 323 s | 11,525 s = **3.20 h** | **3.61×** | 1.20× band |
| **tag-10 packed (this probe)** | 463·7.64 = 3,537 s | 3,757·1.17 = 4,396 s | 323 s | **8,256 s = 2.29 h** | **2.59×** | **inside (0.86× band)** |
| landed-sound exact (`checkNLI6`) | 463·236.7 = 109,592 s | 4,396 s | 323 s | **31.7 h** | **35.8×** | 11.9× band |

⇒ tag 10 takes the best-case projection from **3.61× to 2.59×** (−28 %), i.e.
**inside the 3× band** and inside the 3.5× pilot gate. This is *conditional* on:
(a) the missing `sRoot` alignment (413-step function chain) being emitted — the
same one-time cost for both tag-10 and tag-11 routes; (b) the fleet-wide
`dAtanOK` audit staying clean (§6).

Caveat on this projection: 7.64 s/leaf exceeds the task's 7 s stop threshold by
9 %, so per the work order the fleet is **not** scheduled from this lane.

## 6. Fleet-level `dAtanOK` audit (zero Lean, complete)

`scripts/fleet_tag10.py` runs the same exact-mirror guard check over **all 468
`γ4` leaves of the float cover** (14 nodes each; the exact cover's 463 are 16 of
these plus 32 strictly smaller sub-boxes, so the guards cannot get worse) and
records guard failures, non-positive tag-10 slacks and the worst margins.
`logs/fleet_tag10.log` + `work/fleet_tag10.json`:

```
TOTAL g4 leaves 468 guard_fail 0 neg_slack 0 sec 157.0
worst max|q| value box (top5): [(0.89480082, 115), (0.89476123, 114),
                                (0.89121019, 92), (0.89062231, 94), (0.88776806, 98)]
worst max|q| inflated box (top5): [(0.97073003, 115), (0.96230601, 114),
                                   (0.96229436, 229), (0.95542817, 98), (0.95236054, 94)]
closest to 0 (bottom5): [(0.00038555, 422), (0.00053592, 355), (0.00072901, 202),
                         (0.00085766, 182), (0.00088556, 389)]
```

* **0/468 leaves with any guard failure; 0/468 with a non-positive tag-10 slack.**
* worst `|t|` on the **value** box = **0.89480** (this reproduces the
  orchestrator's fleet audit value 0.8948 exactly) and on the **inflated** box =
  **0.97073** — both `< 1`, the binding one with a 0.029 margin;
* closest approach to `0` = **3.86e-4** (leaf 422) — again exactly the
  orchestrator's quoted margin, which cross-validates the mirror against their
  independent audit.

⇒ the tag-10 guard is **fleet-feasible** (zero-Lean evidence), even though the
single-leaf *cost* threshold stopped the lane.

## 7. Files

`tag10/ProbeT10.lean` (main + controls), `tag10/ProbeT10x1.lean`,
`tag10/ProbeT10x4.lean`, `tag10/AuditT10.lean`;
scripts `scripts/tag10.py` (tag-11→tag-10 switch + guard mirror),
`scripts/emit_tag10.py`, `scripts/fleet_tag10.py`;
logs `logs/probeT10*`, `logs/probeAuditT10.out`, `logs/fleet_tag10.log`.
`patch.diff`: none (no Lean landing; probe artifacts only).
