# DELIVERY — `ox-wave0-align-w1`

Lane `ox-wave0-align-w1`, 2026-12-03. Base HEAD **`83af55139`**
(`~/repos/kepler-conjecture-lean4`, Lean 4.32.2). Work dir
`/tmp/ox-wave0-align-w1`; snapshot `~/c17_backup/lane_snapshots/ox-wave0-align-w1/`
(SHA256SUMS, 0 symlink). **Main repo tracked zero changes**; deliverable =
`patch.diff` (new files only, `a/lean/… b/lean/…`, `git apply --check` PASS).
Pool = `rsync -a --update` copy of `/tmp/qitnpea-align-assembly-w1/pool`
(13,803 oleans, 0 symlink); island `lean -o` only, ≤1 lane Lean, guard
(`lean ≤3 / RSS ≤24 GB / pressure <2`); no `lake build` / `auto_gate.sh` /
map instruments.

Object: `nliTskRIBCYXUsym : bank_TSKAJXYRIBCYXUsym`
(`lean/Kepler/Nli/Assembly/Nli.lean:759`, statement frozen; bank
`PackingAuto21/Part01.lean:279`, HOL `ineq.hl:183`), the first consumer of the
QITNPEA `9076aa55d` alignment/assembly template on the Ox `gamma4fgcy`
14-atn2 class. **Statement and existing definitions unchanged; no wiring.**

## §0 判词

1. **`sRoot` shape: MATCH.** The Ox 413-node `gamma4fgcy` value DAG (tag-11
   wide `atan`) is node-for-node the QITNPEA `L0000` 413-node DAG except the
   **14 atan nodes** (`tag 10` → `tag 11`); `fStepPS` maps both tags to
   `Real.arctan`, so the landed `f0..f412` chain, `pshapes` (widened in-lane),
   and the `Fcert_eq_target` proof body transfer. On the leaf box
   `sRoot.f = f412 = gamma4Lin` is an **exact (definitional + `ring_nf`)
   equality**, hence `gamma4fgcy … lmfun`-shaped (not merely an inequality).
2. **Single-leaf end-to-end is CLOSED** (`OxRibcyxuData` + `OxRibcyxuBridge` +
   `OxRibcyxuAlign`):
   * `checkNLI6M preC ribCert (1/10) = true` — one exact kernel decision,
     **133.74 s / 11.17 GB** (tag-11; the QITNPEA tag-10 anchor was 461–470 s,
     the Ox tag-11 C0 anchor 105.7 s);
   * `ribLeafPos : 1/10 < sRoot.f` on the leaf box;
   * `Fcert_eq_target_rib : f412 x = gamma4Lin x` **box-free** (`x_i > 0`,
     `Δ > 0`) — 12.68 s / 6.10 GB, reusable by every leaf;
   * `ribAlign : sRoot.f = gamma4Lin` on the leaf box;
   * `ribLeafGamma4Pos : 0 < gamma4fgcy … lmfun` on the leaf box (the bank’s
     first disjunct), via `γ4_lin ≤ γ4`.
   All `#print axioms` = standard three (or `[propext]`), **zero `sorryAx`**.
3. **Cost: exact terminal 130–220 s/leaf (single-leaf anchor 133.7 s; 16-leaf
   mean 176.6 s, marginal 172.9 s), NOT 2.43 s and NOT 461 s.** The 2.43 s/leaf
   anchor is the 432-node `-f''/S` DAG; the 461 s anchor is the tag-10 QITNPEA
   cert. The tag-11 413-node exact terminal is ~106 s (landed Ox `C0`) to
   220 s (y2-upper pilot leaves); the cost depends on the cell.
4. **`656` is a census MODEL, not a landed certificate** (`MATAN_TAG_CENSUS.tsv` /
   `matrix.tsv`: `class = MODEL (formula census; no landed cert)`; histogram
   sums to 643 + 8 `or` markers). Every actually emitted certificate (QITNPEA
   `L0000`, Ox `C0`, this lane’s `ribCert`, the 16 pilot leaves) is exactly
   **413 nodes**; post-CSE the value DAG is 413 for the whole 14-atn2 class.
5. **The bank is 9-disjunct (γ4 ∨ 8 coord-cmp), so the QITNPEA
   single-disjunct assembly skeleton is not sufficient.** Mirroring HOL’s
   “wlog y1 largest, y2 largest among y2,y3,y5,y6” needs a `gamma4fgcy`
   permutation-symmetry lemma and an ordered-cone cover. This is the structural
   blocker for SORRIED −1 (interface + missing lemmas in §6); **not attempted
   in this lane** (coordinator-approved scope: template + measurements + gaps).
6. **`Δ` is positive on the whole RIBCYXU box** (numeric: min `128.063951…` at
   `(2.001,2,2,2,2,2)` over all corners + a 5⁶ grid + 200k random samples), so
   the 14-atn2 class does **not** need the `Δ ≤ 0` constant-branch split that
   the 5/9/23-atn2 classes need. A Lean `Δ` lower bound on the full box is not
   landed (`dX_box_ge_wide` covers `[2.4627328,2.6508]×[2,2.463509]^5`, which
   contains the Phase-1 leaf); that is a mechanical gap (§6.1 item 3).
7. **STOP at the full fleet**: the 16-leaf measured marginal is **172.85
   s/leaf**, so the exact projection on the stated 21,133 leaves is **~1,015
   CPU·h** (621–786 CPU·h at the single-leaf anchors), ~13× the 80 CPU·h gate. The now-landed hybrid packed terminal
   (`1ea9e6d94`, 12–15 s/leaf) would project to **70–88 CPU·h**, but it is
   sound only for the tag-10 S1 vocabulary (`s1TagOK` excludes tag 11) while
   the 14-atn2 class is tag-11-only — reusing it needs a new tag-11 semantic
   chain (§5.1). **No 21,133-leaf run; no wiring; `nliTskRIBCYXUsym` stays
   `sorry`.**

## §1 Files (patch)

| file | lines | content |
|---|---:|---|
| `lean/Kepler/Text/TaylorCert/OxRibcyxuData.lean` | 581 | `ribLo/Hi/Cq/Wq`, `ribCert` (413 tag-11 nodes), `ribCtx`, `ribCheckM` (exact margin `1/10`), `ribCheck`, `ribLeafPos`, endpoint facts, `ribBankBox`, `ribBox_in_bank`, inverted-box negative, `dBoxOK` boundary |
| `lean/Kepler/Text/TaylorCert/OxRibcyxuBridge.lean` | 948 | `Fcert_eq_target_rib` (box-free `f412 = gamma4Lin`, generated from the landed `QAL0000Bridge` body: per-node `have`s + 14 `dihAtnP*_eq_dihY` + `ring_nf`) |
| `lean/Kepler/Text/TaylorCert/OxRibcyxuAlign.lean` | 156 | `widenAtan`, `fStepPS_widen`, `FoldPS_widen`, `ribPshapes`, `ribShape`, `ribPos`, `ribFold`, `ribDelta50`, `ribAlign`, `ribLeafGamma4Pos` |

Lane-only (snapshot, not in `patch.diff`): `OxRibcyxuPilot00..15.lean` (16
single-leaf exact terminals), `OxRibcyxuFleet16.lean` (single-module variant,
not compiled), emitters/scripts, `GAP.md`, `Evidence.md`, `logs/`.

## §2 Axioms (`#print axioms` 原文)

```
'Kepler.Text.OxRibcyxu.ribCheckM' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxRibcyxu.ribCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxRibcyxu.ribLeafPos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxRibcyxu.ribBox_in_bank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxRibcyxu.ribNegBoxInverted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxRibcyxu.ribBoxOK' depends on axioms: [propext]
'Kepler.Text.OxRibcyxu.Fcert_eq_target_rib' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxRibcyxu.fStepPS_widen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxRibcyxu.FoldPS_widen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxRibcyxu.ribShape' depends on axioms: [propext]
'Kepler.Text.OxRibcyxu.ribPos' depends on axioms: [propext, Quot.sound]
'Kepler.Text.OxRibcyxu.ribFold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxRibcyxu.ribDelta50' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxRibcyxu.ribAlign' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxRibcyxu.ribLeafGamma4Pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
**Zero `sorryAx`, zero `native_decide`.**

## §3 Controls

| control | content | result |
|---|---|---|
| `ribNegBoxInverted` | leaf `lo 0` raised to `53/20 = 2.65 > hi 0 = 2.4635` | `checkNLI6M … = false` (kernel) |
| `ribBoxOK` | leaf box well-formed | `dBoxOK ribCert = true` |
| `ribBox_in_bank` | every leaf point satisfies the frozen RIBCYXU statement box (`2.001 ≤ y1`, `2 ≤ y2..y6`, `≤ 2*hminus`) | proven |
| `ribDelta50` | every leaf point has `Δ ≥ 50` | proven (`deltaX_ge_50_of_ybox`) |

## §4 Phase-0 conclusions (see `GAP.md`)

* `sRoot` shape verified by a parsed node-list diff: QITNPEA `L0000Cert` vs Ox
  `C0` vs this lane’s `ribCert` → 413/413 nodes, exactly 14 mismatches, all
  `tag 10 → tag 11`. All other `(op, a, b)` identical.
* The 14 `dihAtnP*` permutations in `QitnpeaAlignKit` are exactly the emitter
  `DIHS`; no new dih/coefficient/lmfun instance is needed for the 14-atn2 class.
* Differences that had to be handled: (a) the `pshapes` template widened at the
  14 atan ops (`widenAtan`, `fStepPS_widen`, `FoldPS_widen`, `ribFold`);
  (b) `Fcert_eq_target` re-stated **box-free** with only `x_i > 0`, `Δ > 0`
  (QITNPEA’s version bakes in its statement box), so one bridge serves all
  leaves; (c) the leaf certificate re-emitted at a RIBCYXU box with tag-11
  wide atan and exact sqrt brackets (Python exact slack `0.367620276…`).
* `Δ` numeric evidence on the whole box: min `128.063951…` (corners + 5⁶ grid +
  200k random); the `Δ ≤ 0` constant-branch split of the 5/9/23-atn2 classes is
  **not** needed for RIBCYXU.

## §5 Phase 2 — 16-leaf exact-terminal pilot (MEASURED)

Parent `L0 = [2.4627328,2.44⁵]..[2.4635⁶]` (slack `0.367620276`), bisected at
midpoints on `y1..y4` into 16 sub-boxes (slacks `0.36849…0.37562`); one exact
`checkNLI6` kernel decision per module (`OxRibcyxuPilot00..15.lean`),
sequential island compiles through the same guard. Full per-leaf table (wall,
RSS, axioms, result) in `Evidence.md` §5 (`logs/pilotNN.time/.out`).

| item | measured |
|---|---:|
| leaves | 16 |
| wall per leaf | min **130.45 s**, max **219.81 s**, mean **176.60 s** |
| import baseline | 3.75 s |
| **marginal per leaf** | **172.85 s** (mean − baseline) |
| **projection on 21,133 leaves** | **1014.7 CPU·h** |
| 80 CPU·h gate speed | ≤ 13.63 s/leaf (or ≤ 2153 exact leaves) |
| decision | **STOP** (projection ≫ 80 CPU·h) |

The per-leaf cost varies 130→220 s with the cell (the `y2`-upper halves are
~55 % slower); the projection uses the mean. Even the most optimistic single
anchor (105.7 s, the landed Ox `C0`) projects to ~621 CPU·h, and the hybrid
packed terminal (12–15 s/leaf) is tag-10-only (§5.1), so the exact route is
stopped and no 21,133-leaf run is made.

### §5.1 Terminal-cost alternatives (why STOP holds)

| terminal | s/leaf | 21,133-leaf projection | status |
|---|---:|---:|---|
| exact `checkNLI6`, tag 11, **16-leaf marginal (this lane)** | **172.9** | **1,014.7 CPU·h** | landed, sound (the STOP anchor) |
| exact `checkNLI6(M)`, tag 11, single leaf / Ox C0 | 133.7 / 105.7 | 786 / 621 CPU·h | landed, sound |
| exact `checkNLI6(M)`, tag 10 (QITNPEA `L0000`) | 461.3 | 2,708 CPU·h | landed, sound (tag-10 certs) |
| hybrid packed `pCheckTermH` (`1ea9e6d94`) | 12–15 | 70–88 CPU·h | landed, sound **for the tag-10 S1 vocabulary only** |
| delegating packed `pCheckTerm` (`1ea9e6d94`) | 34 | 200 CPU·h | landed, sound, tag-10 vocabulary only |
| tag-10 fleet rule-layer `pCheckX` | 7.49 | 44 CPU·h | **not a sound leaf terminal** (no root slack/term; ERRATA `83af55139`) |

**The packed terminal is not reusable for RIBCYXU without new proofs.** The
landed soundness chain requires
`hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7`
(`QitnpeaTermSound.lean:198`, `QitnpeaTermHybrid.lean:261`), and `s1TagOK`
(`S1Trace.lean:169-170`) accepts only `op ≤ 6` or `op = 10` — **not tag 11**.
The 14-atn2 class is tag-11-only (`gap_table.tsv`: `|t| > 1` witnessed ⇒ tag 10
impossible), so the landed hybrid cannot certify `ribCert`. Extending the S1
semantic chain to tag 11 (`s1TagOK`/`s1rule`/`semTrace` hypothesis, ~50–200
lines) is a **new soundness proof**, outside this lane’s “reuse without
expanding scope” allowance; not attempted. With such an extension the hybrid
anchor would project to **70–88 CPU·h**, i.e. right at the 80 CPU·h gate — the
recommended next step.

To fit 80 CPU·h the exact route needs ≤ **2,153 leaves** (80·3600/133.7) or a
sound terminal at ≤ **13.63 s/leaf**. Neither is available for tag 11 in this
lane; hence no fleet run and no wiring (coordinator-approved STOP condition).

## §6 The other four atn2 classes (template gaps only; not implemented)

| class | debts (gap_table) | emitter/value-DAG | extra gap vs the 14-atn2 template |
|---|---|---|---|
| 1-atn2 | `nliRestRQWUDDU` (already **closed**: T2 `dihP` + 5-cell cover, standard three) | 104/120 nodes | different target (`T2_dihP_poly` + 32-vertex table); the 413-DAG port does not apply, no action needed for this debt |
| 5-atn2 | `nliRestPEMKWU` (29,563 HOL leaves) | 250/371 nodes | `OK+DELTA_CASE`: genuine `Δ ≤ 0` cells → constant branches (`0/π/3π/2`); `h0cut`/`bump` piecewise (`lmfun` two-cell cover); new DAG emitter |
| 9-atn2 | `IXPOTPA` (131,816 leaves), `TEWNSCJ`, `TXQTPVC`, `QITNPEAv24003532128` | 330/569–585 nodes | same `DELTA_CASE` + `h0cut`/`bump`, `disjunctive/or+coord-cmp` terminals |
| 23-atn2 | `FHBVYXZb` (93,351 leaves), `QITNPEA5400790175b` | 650/1065–1069 nodes | 23 atan nodes, `DELTA_CASE`, disjunctive terminals, larger DAG fold |

Common to the four: a per-class value-DAG emitter (the 413 template is
14-atn2-specific), the `Δ ≤ 0` branch kit integrated into `fStepPS` semantics,
piecewise `h0cut`/`bump` shapes in the f-chain, and the same 9-disjunct
assembly gap (§0.5). None is attempted here. Note the debt map’s
`proj_cpu_h_at_2p43` column is computed with the 432-node `-f''/S` anchor; it
is **not** the cost of these emitter DAGs (the tag-11 exact terminal measured
≥105 s/leaf, ~44× the 2.43 s anchor).

### §6.1 Interface for the missing RIBCYXU wlog/ordered-cone reduction

To close `bank_TSKAJXYRIBCYXUsym` one needs, beyond the landed template:

1. **Permutation invariance** `gamma4fgcy_perm`:
   ```lean
   theorem gamma4fgcy_perm (σ : Equiv.Perm (Fin 6)) (hσ : σ ∈ W)
       (y : Fin 6 → ℝ) :
       gamma4fgcy (y ∘ σ) lmfun = gamma4fgcy y lmfun
   ```
   where `W` is the subgroup of `S6` used by HOL’s “wlog y1 largest, y2
   largest among y2,y3,y5,y6” (to be read off the HOL prep: the 6 `dihY` terms
   and 4 `solY` terms are permuted among themselves). Missing.
2. **Ordered-cone reduction** `order_cone_reduce`:
   ```lean
   theorem order_cone_reduce (y : Fin 6 → ℝ) (hy : ribBankBox y)
       (h₁ : ¬ y1 < y2) … (h₈ : ¬ y2 < y6) :
       ∃ z, z ∈ canonBox ∧ gamma4fgcy y lmfun = gamma4fgcy z lmfun
   ```
   (`canonBox` = the canonical box/union inside the ordered cone; the 8
   hypotheses are exactly the negation of the bank’s coord-cmp disjuncts).
   Missing.
3. **`Δ` lower bound on the full box** (numerically ≥ 128, §0.6): a Lean
   polynomial bound on `[2.001,2*hminus]×[2,2*hminus]^5` generalising the
   landed `dX_box_ge_wide` / `deltaX_ge_50_stmt`. Missing (mechanical).
4. **Canonical-cover fleet** (`canonBox` leaves + `CoverTree`): the 21,133-leaf
   scale cost (§5); the QITNPEA `G4Leaf`/`CoverTree` skeleton is reusable, but
   the leaf interface needs the ordered-cone predicate (a box alone is not
   enough if leaves leave `canonBox`).
5. **Assembly** `bank_of_cover`:
   ```lean
   theorem ribcyxu_bank_of_cover
       (h : ∀ z, ribBankBox z → (ordering disjuncts false) → 0 < gamma4fgcy z lmfun) :
       bank_TSKAJXYRIBCYXUsym
   ```
   (by `by_cases` on the 9-way disjunction; the 8 false branches feed `h`).
   Missing.

## §7 未接线 boundary

`nliTskRIBCYXUsym` remains `:= sorry`. Not closable in this lane because:
(a) the bank is 9-disjunct and needs the wlog/ordered-cone reduction
(§0.5, §6); (b) no RIBCYXU cover inventory exists (21,133 HOL passes are not a
Lean leaf list); (c) the projected exact cost (~1,015 CPU·h measured; 621–786 at single-leaf
anchors) is ~13× the 80 CPU·h gate, and the landed hybrid packed terminal (12–15 s/leaf → 70–88 CPU·h)
is tag-10-vocabulary-only while RIBCYXU is tag-11-only (§5.1). SORRIED
unchanged. The contributed value is the **portable template** (Data + Bridge +
Align, single leaf end-to-end, standard three) and the **measured cost
anchors** for the 14-atn2 class.
