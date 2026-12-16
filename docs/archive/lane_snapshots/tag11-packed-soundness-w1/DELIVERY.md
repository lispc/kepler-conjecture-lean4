# DELIVERY — tag11-packed-soundness-w1

Lane `tag11-packed-soundness-w1`, 2026-12-03. Baseline `774ec9ba3` (the lane
work order's commit; at hand-off the repo HEAD had advanced to `f5d858d7e`,
which only adds `CollapseCheck.lean` + docs — none of it in this lane's import
closure, so the pool and measurements are unaffected). Lean 4.32.2
(`lean/lean-toolchain`). Work dir `/tmp/tag11-packed-soundness-w1`; snapshot
`~/c17_backup/lane_snapshots/tag11-packed-soundness-w1` (0 symlink).
Main repo **tracked zero changes by this lane** (`git status` before/after:
only the pre-existing `docs/nli-campaign.md` + `docs/priority-queue.md`
modifications). No `axiom` / `sorry` / `admit` / `native_decide`; no landed
statement or definition modified.

## 0. Headline

| item | result |
|---|---|
| **tag-11 packed soundness** | **WRITTEN, kernel-checked** (`PackedRuleXWide.lean`, 370 lines, standard three, 0 `sorryAx`) |
| synthetic wide-atan leaf (`|x0|>1`, 6 nodes) | `pCheckX = true` **and** `ValidA` for the packed root, standard three; 4 negatives rejected |
| real 413-node γ4 leaf (14 tag-11) | `pCheckX = true` + `nliCheckWithX` sound terminal, standard three, 0 `sorryAx` |
| cost, single leaf module | **21.31 s / 7.91 GB** (pilot rule-layer-only module: 19.86 s / 7.88 GB ⇒ soundness glue ≈ +1.45 s) |
| cost, marginal per leaf | **13.36 s/leaf** (2-leaf module 34.67 s − 1-leaf 21.31 s) |
| vs exact `checkNLI6M` 211.8 s/leaf | **15.9× cheaper** |
| vs pilot packed rule-layer 14.70 s/leaf | **same cost** ⇒ *necessary but not sufficient*: the 14 tag-11 nodes are still evaluated through the exact delegated `dAtanWide`; a feasible value route needs a genuinely packed `atan` |
| consumers | **10/10 rc=0** (PackedJet/Dom/Rule/Check/JetX/RuleX, NliUnifiedX, PackedAudit, PackedT11X, QitnpeaTermHybrid) |
| patch | **2 new files**, `git apply --check` PASS, no edits to existing files |

## 1. Phase 0 — GAP (`GAP.md`)

Source-checked at `774ec9ba3` (full table in `GAP.md`):

* `S1Trace.lean:169` `s1TagOK := op ≤ 6 ∨ op = 10` — tag 11 excluded;
  `PackedRuleX.lean:114/274/328` thread that vocabulary;
  `PackedRuleX.lean:118-121` bounds `nd.op ≤ 10` with `omega`.
* `PackedRuleX.lean`'s conclusion targets `NliKit.nliCheckWith`
  (`NliKit.lean:93`), whose rule rejects tag 11 — **this is the structural
  reason the landed chain cannot be extended in place**: the conclusion type,
  not just the hypothesis, would have to move to the unified checker
  `NliUnifiedX` (`nliRuleWithX`/`nliCheckWithX`, landed 2026-12-02 with
  `s1step_std11` / `s1encl_atanWide`). Consumers `PackedT11X.lean:63` and
  `QitnpeaTermHybrid.lean:118-168` sit on `nliCheckWith`.
* `PackedRule.lean:107` `pWfNeed 11 = true` (verified by `rfl` in `ProbeKit`);
  `pjWfB_sound` (`PackedJet.lean:169`) is the "`pjWfB → wfP` bridge" the pilot
  asked for — **already landed**, no new bridge needed (a *symbolic*
  `wfP_packJet_dAtanWide` was added on top, see §2).
* `AtanN.lean:1486` `dAtanWide` and `:1198` `atanValueWide_mem` are
  side-condition free; `evalStep` tag 11 = `some (dAtanWide …)`.

## 2. Phase 1 — the three bookkeeping edits (landed as new theorems)

Design choice (documented in `GAP.md` §2): a **parallel wide chain** in a new
module, so every landed statement/consumer is untouched (the sanctioned
fallback of the work order's Phase 3; in-place widening would have forced the
landed `QitnpeaTermHybrid` terminal off `nliCheckWith`). The three fixes:

**① vocabulary** — `pRuleX_soundW` (`PackedRuleXWide.lean`):
`hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11` (the landed `omega`
bound `op ≤ 10` is replaced by the wide `by_cases h11 : nd.op = 11` split; the
narrow case is delegated to the landed `pRuleX_sound` and bridged by
`nliRuleWithX_eq_nliRule`; tags 8/9 stay rejected).

**② tag-11 branch** (no `interval_cases` needed — the wide statement carries no
`op ≤ 11` hypothesis; the branch is a `by_cases` on `op = 11`):
`pRuleXWith` at tag 11 is `rfl`-equal to the delegated
`packJet <$> evalStep`, then `evalStep = some (dAtanWide cert.wq A.toJet)` with
**no side-condition guard** (contrast the landed tag-10 branch, which needs
`dAtanVOK ∧ atanR(pVB) ≤ 1`), and `wfP (packJet (dAtanWide …))` from
`wfP_packJet_dAtanWide` — the wide analog of `wfP_packJet_dAtan`, needing only
the child value bracket's nonemptiness (`wfJet A` from `hpre`). The runtime
`pjWfB` obligation (`pWfNeed 11 = true`) is kept as-is (see the negative
control §3).

**③ kids + threading** — `pKidsOK_s1KidsOKX` (tag 11: `pKidsOK = a<bound ∧ b<bound`
⊇ `s1KidsOKX = a<bound`), and `pCheckNodesXW_soundWith` /
`pCheckX_nliCheckW` with the wide vocabulary, concluding
`nliCheckTraceWithX` / `nliCheckWithX`.

## 3. Phase 1 — kernel-verified results

### 3.1 Library (`Kepler/Text/TaylorCert/PackedRuleXWide.lean`)

```
theorem pRuleX_soundW : (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11) →
  pRuleXWith lit7P wp cert preP nd = some Rp →
  (pWfNeed nd = true → pjWfB Rp = true) →
  ∃ Re, nliRuleWithX lit7E cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp

theorem pKidsOK_s1KidsOKX : (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11) →
  pKidsOK bound nd = true → s1KidsOKX bound nd = true

theorem pCheckNodesXW_soundWith : pCheckNodesX … = true →
  ∃ outP zs, Fold (pRuleXWith …) nodes preP = some outP ∧ outP = zs.reverse ++ preP ∧
    (∀ A ∈ outP, wfP A) ∧ nliCheckTraceWithX lit7E cert (preP.map toJet)
      (nodes.zip (zs.map toJet)) = true

theorem pCheckX_nliCheckW : (hvocab wide) → pCheckX lit7P wp cert = true →
  ∃ outP, pFoldXWith lit7P wp cert [] cert.nodes = some outP ∧
    nliCheckWithX lit7E ⟨cert, outP.map PJet.toJet⟩ = true

theorem pCheckXW_validA : (hvocab wide) → pCheckX … = true →
  Fold (sStepX L cert ctx) cert.nodes [] = some (r :: rs) →
  ctx.D = (nliBox cert).toSet →
  ∃ root, ValidA r.f (nliBox cert) (nliData cert root)
```
`#print axioms`: `s1TagOK_imp_s1TagOKX`, `nliRuleWithX_eq_nliRule`,
`pKidsOK_s1KidsOKX` = `[propext, Quot.sound]`; `validQI_atanValueWide`,
`wfP_packJet_dAtanWide`, `pRuleX_soundW`, `pCheckNodesXW_soundWith`,
`pCheckX_nliCheckW`, `pCheckXW_validA` = `[propext, Classical.choice,
Quot.sound]`. **Zero `sorryAx`.**

### 3.2 Synthetic wide-atan leaf (`ToyPackedWide.lean`, also in the patch)

The landed `NliUnifiedToy` 6-node 6D DAG (`x0 ∈ [2,3]`, `|x0| > 1`, tag-11 atan
node), driven through the packed checker:

| theorem | result | axioms |
|---|---|---|
| `toyPackedCheck` | `pCheckX toyLit7P toyWP cert = true` (kernel decide) | `[propext]` |
| `toyNliCheckW` | sound terminal `∃ outP, pFoldXWith … ∧ nliCheckWithX …` | standard three |
| `toyPackedValid` | `∃ f root, ValidA f (nliBox cert) (nliData cert root)` (**semantic end-to-end**, packed root) | standard three |
| `negToyTag10` | same DAG with tag `10`: rejected (`|t|>1` breaks `atanR ≤ 1`) | `[propext]` |
| `negToyIndex` | tag-11 operand index out of range: rejected | `[propext]` |
| `negToyBadWf` | tag-11 output with an **inverted** value bracket: rejected by `pjWfB` (`pWfNeed 11 = true`) | `[propext]` |
| `certBad_rule_ok` | the *local rule alone* accepts that same node (the `pjWfB` gate is what rejects) | `[propext]` |

Measured note: reversing the packed `π` bracket does **not** invert the wide
atan output (the `atanPtLoQR`/`atanPtHiQR` padding absorbs it); the control
uses a `[1000, 0]` bracket, which does.

### 3.3 Real 413-node γ4 leaf (`LeafG4PackedWide.lean`, snapshot evidence)

`nliRestQITNPEA1_1_2` γ4 value DAG, 413 nodes, **14 tag-11**, 9 sqrt, 9 inv,
box/widths identical to the 112-pilot probe:

| theorem | result | axioms |
|---|---|---|
| `g4PackedCheck` | `pCheckX g4Lit7P g4W g4Cert = true` (kernel decide) | `[propext]` |
| `g4NliCheckW` | `∃ outP, pFoldXWith … ∧ nliCheckWithX g4L.tab ⟨g4Cert, outP.map toJet⟩ = true` | standard three |
| `g4PackedValid` | `ValidA` for the packed root, **conditional on the exact `sStepX` fold** (`hfold`) | standard three |
| `g4Vocab` | 413-node wide vocabulary (`decide`, 1.4 s of the build) | `[propext]` |

**Zero `sorryAx`** in all of them (`logs/build_LeafG4PackedWide.log`).

## 4. Phase 2 — cost (measured, `/usr/bin/time -l`, one Lean at a time)

| module | content | wall | max RSS |
|---|---|---:|---:|
| `LeafG4DataOnly` | 413-node cert data + widths + vocabulary, **no `pCheckX`** | **5.03 s** | 5.82 GB |
| `LeafG4PackedWide` | + `pCheckX` kernel decide + sound terminal + `#print axioms` | **21.31 s** | 7.91 GB |
| `LeafG4X2` | two independent leaves, two `pCheckX` decides | **34.67 s** | 7.99 GB |
| ⇒ `pCheckX` + soundness, marginal | (34.67 − 21.31) | **13.36 s/leaf** | — |
| ⇒ `pCheckX` + soundness, first leaf | (21.31 − 5.03) | **16.28 s** | — |

Comparisons (cited): exact `checkNLI6M` on this leaf **211.8 s / 11.15 GB**
(`774ec9ba3` docs, the 413-DAG exact terminal); the 112-pilot's packed
rule-layer module on the same cert **19.86 s / 7.88 GB**, marginal
**14.70 s/leaf**. The sound extension costs **≈ +1.45 s fixed, ≈ −1.3 s
marginal** — i.e. within noise of the rule-layer `pCheckX`.

**Verdict: soundness is necessary but not sufficient.** 13.4 s/leaf vs 211.8 s
is 15.9×, but the 14 tag-11 nodes are still evaluated through the delegated
exact `dAtanWide` (`atanValueWide` + `atanFirst` + `atanSecondWide` + exact
`dPB` rationals) — that is the 13.4 s. The minimum genuinely-packed route (not
implemented here):

1. `atan x = 16·atan(halfatn4 x)` on `|x| ≤ 1` and `π/2 − atan(1/x)` for
   `x > 1` (sign-symmetric for `x < -1`), reusing the landed `AtanHalf.lean`
   half-angle chain (`halfatn4`), with a *packed* `pAtanWideJet` whose value
   channel is a genuine wide bracket (the landed `pAtanJet`'s `[-1,1]`
   constant is why the fully-packed `pCheckXTerm` was measured false); or
2. keep the value channel from `atanValueWide` (13.4 s includes it) and pack
   only the g/e channels.

Either way the tag-11 extension above is the prerequisite: without it no
packed rule can be concluded sound for these leaves at all.

## 5. Phase 3 — consumers (all rc=0, 0 errors)

`lean -R src/consumers -o <scratch>` on byte-copies of the landed sources
(pool = pilot pool + post-b3 oleans copied from the main `.lake`):

| module | wall | RSS |
|---|---:|---:|
| PackedJet | 4.56 s | 5.81 GB |
| PackedDom | 4.35 s | 5.77 GB |
| PackedRule | 4.09 s | 5.59 GB |
| PackedCheck | 4.64 s | 5.79 GB |
| PackedJetX | 4.29 s | 5.74 GB |
| PackedRuleX | 4.49 s | 5.77 GB |
| NliUnifiedX | 4.38 s | 5.76 GB |
| PackedAudit | 4.22 s | 5.58 GB |
| PackedT11X | 7.59 s | 6.24 GB |
| QitnpeaTermHybrid | 4.89 s | 5.79 GB |

(`logs/consumers.log`, per-module logs `logs/consumer_*.log`.) No signature of
any landed theorem changed, so these recompilations are pure regression
evidence. Caveat: the loop ran sequentially (1 Lean from this lane) but the
`guard_wait` function was not sourced in that shell invocation — no other lane
was compiling at the same time (checked before/after), and each compile
finished before the next started.

## 6. Patch

`patch.diff` (relative to `774ec9ba3`, headers `a/lean/... b/lean/...`,
`git apply --check` PASS):

| file | lines | role |
|---|---:|---|
| `lean/Kepler/Text/TaylorCert/PackedRuleXWide.lean` | 370 | the tag-11 soundness chain (9 new theorems) |
| `lean/Kepler/Text/TaylorCert/ToyPackedWide.lean` | 224 | wide-atan regression: packed check + `ValidA` + 4 negatives |

Not in the patch (snapshot evidence, probes): `LeafG4PackedWide.lean`,
`LeafG4DataOnly.lean`, `LeafG4X2.lean`, `ProbeKit.lean` (the 413-node leaf
probe would add a 21-s module and a 38 KB cert literal to the tree; the pilot
precedent keeps such leaves out of patches).

## 7. UNRESOLVED / honest limits

1. **Full leaf set not tested.** One 413-node γ4 leaf measured; the other
   γ4/rad2 leaves of the 4,220-leaf cover were not run through the sound
   terminal (the pilot's cover data is box-dependent; the node DAG is shared).
2. **Genuinely packed `atan` not implemented** (explicitly out of scope per the
   work order). 13.36 s/leaf is the floor of the *delegated* tag-11 rule.
3. **Semantic `ValidA` on the real leaf is conditional** on the exact `sStepX`
   fold (the 211.8 s-class exact item). `g4PackedValid` states the implication;
   the fold itself needs a `fold_sound` + 413-node `stepAgree` asset (the
   landed `QitnpeaTerm*` has it for its own DAG shape, not for this one) and
   was not built here.
4. **The 7.49 s/leaf "rule-layer" figure** cited in the work order was not
   reproduced independently (the pilot's own measurement on this cert is
   14.70 s/leaf marginal, which my 13.36 s matches); the two figures refer to
   different DAGs/leaves.
5. `pWfNeed` was deliberately **not** relaxed (tag-11 runtime `pjWfB` stays);
   the symbolic `wfP_packJet_dAtanWide` is an addition, not a replacement.
