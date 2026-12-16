# DELIVERY — `tag11-halfatn-packed-w1`

Lane `tag11-halfatn-packed-w1`, 2026-12-03. Baseline **`4761a09cf`**; mid-lane
the repo HEAD advanced to **`41a4a8063`** (ox-wave0 docs + 3 new files
`OxRibcyxuAlign/Bridge/Data`, none in this lane's import closure — the patch
and all measurements are unaffected). Work dir `/tmp/tag11-halfatn-packed-w1`;
snapshot `~/c17_backup/lane_snapshots/tag11-halfatn-packed-w1/` (0 symlink).
Main repo **tracked zero changes by this lane** (only the pre-existing
`docs/nli-campaign.md` modification remains). No `axiom` / `sorry` / `admit` /
`native_decide`; no landed statement or definition modified.

## 0. Headline

| item | result |
|---|---|
| **genuinely packed tag-11** | **YES** — new tight value channel, no delegation on the 14 real-leaf nodes (`tightOnly` kernel decision) |
| Route | **B′** (checker-level packed atan, **no DAG rewrite, +0 nodes, no bridge change**); Route A (halfatn4 emitter rewrite) rejected by measurement, see GAP §2 |
| real 413-node Ox leaf | `pCheckXT = true` + `tightOnly = true` (all 14 tag-11 tight) + `nliCheckWithX` + `ValidA`, all standard three / `[propext]`, 0 `sorryAx` |
| **cost, same-conditions pair** | tight **10.96 s wall / 10.79 s user** marginal vs landed wide `pCheckX` **18.51 / 18.38** ⇒ **1.69× cheaper** |
| **16-leaf pilot** | 152.83 s wall / **160.37 s user** / 9.05 GB ⇒ **9.55 s wall / 10.02 s user per leaf** (incl. per-leaf data), all 16 checks pass |
| **RIBCYXU projection** | 21,133 × 10.02 s = **58.7 CPU·h** (user) / 56.1 h (wall) ⇒ **inside the 80 CPU·h gate** (73% of budget); target 2–5 s/leaf **NOT met** (packed-arithmetic floor ≈ 7–8 s) |
| vs exact 172.85 s/leaf (cited) | **17.3×** cheaper |
| consumers | 3/3 rc=0 (`PackedJetX`, `PackedRuleXWide`, `QitnpeaTermHybrid`); patch = 4 new files, `git apply --check` PASS |

## 1. Phase 0 — GAP (`GAP.md`)

Key findings (full detail in `GAP.md`):

1. `dAtanWide` is the wide `atan` (not `atan2`), unconditional; value
   `atanValueWide` (4-branch pointwise envelope), second `atanSecondWide`
   (`≤ 13/20`).
2. **ERRATA to the work order**: the landed `pAtanJet` value channel is the
   *constant* `[-1,1]` (`PackedJetX.lean:182-186`), not `pVB`-based; the
   `pVB`/`dAtanOK` gate is the *guard*.  Therefore Route A (halfatn4 → tag 10)
   would still need a new value channel.
3. The 14 tag-11 arguments on the real leaf are all **negative, |t| ∈
   [0.2287, 0.3986]** (C0) / [0.346, 0.356] (16 pilot leaves); the packed
   per-node floor is ≈16.6 ms (`ProbePackOnly`: 413 nodes, no atan).
4. **Route A rejected**: 4 halfatn steps = +25 nodes per atan (+350; 413→763)
   ⇒ ≈12.7 s/leaf at the measured floor, plus a new `Fcert_eq_target` bridge
   and a new value channel anyway.

## 2. Phase 1 — implementation and kernel evidence

Two new library modules + leaf/toy evidence (all in the snapshot; the patch
lands `PackedAtanTight`, `PackedRuleXTight`, `ToyTight`):

* **`PackedAtanTight.lean`** (619 lines) — the tight packed value channel:
  * `pMulDn`/`pMulUp`, `pDivDn`/`pDivUp` (directed rounding on the `2^-96` grid);
  * `pAtanWinLo/Hi` = `x − x³/3 + x⁵/5 − x⁷/7` / `x − x³/3 + x⁵/5` in packed
    arithmetic, with `atanWinLo_le` / `le_atanWinHi`: the packed windows lie
    below/above the landed order-19/17 windows on `[0, 1/2]`;
  * `pAtanValueTight` (sign branches via the odd extension) and
    `covers_pAtanValueTight` — the bracket contains `atanValueWide V.toQI` at
    the *same rational endpoints* (no monotonicity/inclusion argument: the
    exact checker reads the packed image);
  * `pAtanTightJet` — tight value channel + the landed constant
    `[0,1]`/`[-1,1]` gradient/Hessian brackets (`covers_pPM1_atanSecondWide`:
    `|atanSecondWide| ≤ 13/20` unconditionally) and
    `coversJet_pAtanTightJet : coversJet (pAtanTightJet …) (dAtanWide …)`.
* **`PackedRuleXTight.lean`** (437 lines) — `pRuleXT`: `pRuleXWith` everywhere,
  tag 11 tight when `pAtanTightOK` holds (sign-definite, `|child value| ≤ 1/2`)
  and the landed delegated exact branch otherwise; `pRuleXT_sound`,
  `pCheckNodesXT_soundWith`, `pCheckXT_nliCheck`, `pCheckXT_validA` (the
  parallel wide chain, reusing `PackedRuleXWide` for the fallback and all
  non-11 tags).  Probe defs `pRuleXTNo`/`pCheckXTNo` = the rule with the
  fallback removed (used to certify "all tight").
* **`OxLeafTight.lean`** — the real Ox 413-node leaf (`OxGamma4Cell0Data`):
  * `check : pCheckXT lit7P w cert = true` — `[propext]`;
  * `tightOnly : pCheckXTNo lit7P w cert = true` — `[propext]` ⇒ **all 14
    tag-11 nodes take the tight packed branch**;
  * `nliCheck : ∃ outP, Fold (pRuleXT …) … ∧ nliCheckWithX … = true` —
    standard three;
  * `valid : ∃ root, ValidA …` (conditional on the exact `sStepX` fold, the
    133.7 s/leaf exact terminal) — standard three.
* **`ToyTight.lean`** — synthetic controls: `boundaryFallback` (`|x0| = 5/2`,
  tight guard out of range → delegated fallback accepts), `negTightGuard`
  (tight-only checker rejects it), `negIndex` (tag-11 operand index 99
  rejects), `tightToy` (`x0 ∈ [1/10,1/5]`: tight-only accepts).  All
  `[propext]`.

All `#print axioms` = `[propext]` (decisions) or `[propext, Classical.choice,
Quot.sound]` (theorems), **zero `sorryAx`** (`logs/build_*`).

## 3. Phase 2 — cost (measured, `/usr/bin/time -l`, one lane Lean at a time)

Machine conditions: another lane's Lean was intermittently co-resident
(guard showed `lean=1..2`); user time is the robust CPU measure.

| module | content | wall | user | max RSS |
|---|---|---:|---:|---:|
| `LeafBase` | cert import + widths + vocabulary | 5.90 s | 3.23 s | 5.78 GB |
| `LeafCheckT` | + `pCheckXT` decide | 16.86 s | 14.02 s | 7.47 GB |
| `LeafCheckW` | + landed `pCheckX` decide (baseline) | 24.41 s | 21.61 s | 7.78 GB |
| ⇒ tight marginal | `LeafCheckT − LeafBase` | **10.96 s** | **10.79 s** | — |
| ⇒ landed marginal | `LeafCheckW − LeafBase` | **18.51 s** | **18.38 s** | — |
| ratio | | **1.69×** | **1.70×** | — |
| `OxLeafTight` | leaf + 2 decides + soundness + `ValidA` | 29.36 s | 26.24 s | 7.49 GB |
| **`OxPilot16Tight`** | **16 pilot leaves inline (data + vocab + `pCheckXT`)** | **152.83 s** | **160.37 s** | **9.05 GB** |
| ⇒ per leaf | /16 | **9.55 s** | **10.02 s** | — |

Negative controls: `negTightGuard = false`, `negIndex = false`,
`boundaryFallback = true` (fallback), `tightToy = true` (tight).

### Projection (RIBCYXU `nliTskRIBCYXUsym`, 21,133 HOL leaves)

21,133 × 10.02 s = **58.7 CPU·h** (user) / × 9.55 = **56.1 h** (wall).  Inside
the **80 CPU·h** gate at **73% of budget**, **3.13× cheaper than the 13.36
s/leaf baseline** (78.4 h) and **17.3× cheaper than exact** (172.85 s/leaf).
The 2–5 s/leaf target is **not reached**: the packed checker floor on this
413-node DAG is ≈7–8 s/leaf (the 399 non-atan nodes alone), so the remaining
gap is the packed representation, not the atan channel.  Per-leaf soundness
instantiation adds ≈1.4 s (measured on `OxLeafTight`: 2 decides + `nliCheck` +
`ValidA` = 26.24 s user vs ≈21.6 s for the 2 checks alone).

## 4. Phase 3 — consumers / bridge

No DAG rewrite, so the `Fcert_eq_target` bridge and the
`QitnpeaTermHybrid`/`QitnpeaTermFleet` consumers are **untouched and
unchanged** (my rule consumes the same `dAtanWide` semantics; the exact-side
terminal `pCheckXT_validA` is the same `ValidA`).  Regression: `PackedJetX`,
`PackedRuleXWide`, `QitnpeaTermHybrid` recompiled rc=0
(`logs/consumer_*.log`).  The patch is 4 new files, `git apply --check` PASS
(`a/… b/lean/…` headers, no renames).

## 5. UNRESOLVED / not done

* **21,133-leaf fleet not run** (explicitly out of scope); projection only,
  from the 16-leaf pilot.
* **2–5 s/leaf not reached** — 9.6–10 s/leaf; the bottleneck is the packed
  arithmetic on the 399 non-atan nodes (and the `pVB`/`pPB` inflation folds),
  not the atan channel (now 0.54 s/node delegated → packed).
* The RIBCYXU bank's **9-disjunct / wlog-cover assembly** (another lane) is
  untouched; leaves whose arguments leave `|t| ≤ 1/2` fall back to the old
  delegated cost (correct, just slower).
* The exact `sStepX` fold (133.7 s/leaf) and the `γ4/2 > 0.0057` bank form are
  not re-run here; `ValidA` is proved conditionally on that fold, exactly as
  the landed tag11-packed-soundness `g4PackedValid` precedent.

## 6. Snapshot contents

`GAP.md`, `DELIVERY.md`, `Evidence.md`, `SHA256SUMS` (0 symlink), `patch.diff`,
`src/Kepler/Text/TaylorCert/` (8 modules: 2 library, leaf, toy, 4 cost probes),
`scripts/` (Python probe/generator), `logs/` (build logs + `/usr/bin/time -l`).
