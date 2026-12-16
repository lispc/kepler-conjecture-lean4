# DELIVERY — `qitnpea-align-assembly-w1`

Lane `qitnpea-align-assembly-w1`, 2026-12-03. Base HEAD `6bf2690b7`. Work dir
`/tmp/qitnpea-align-assembly-w1`; snapshot
`~/c17_backup/lane_snapshots/qitnpea-align-assembly-w1/` (SHA256SUMS, 0
symlink). **Main repo tracked zero changes**; deliverable = `patch.diff`
(new files only, `a/lean/… b/lean/…`, `git apply --check` PASS). Lean 4.32.2;
pool = `rsync -a --update` copy of `/tmp/qitnpea-tag10-fleet-w1/pool`
(13,794 oleans, 0 symlink); island `lean -o` only, ≤1 lane Lean, 3-slot guard
(`lean ≤3 / RSS ≤24 GB / pressure <2`); no `lake build` / `auto_gate.sh` /
map instruments.

Object: `nliRestQITNPEA1_1_2 : bank_QITNPEA1_1_2`
(`lean/Kepler/Nli/Assembly/Nli.lean:1403`;
`bank_QITNPEA1_1_2 = bank_QITNPEA1tmpl 1 2`, `PackingAuto21/Part01.lean:634`).
**Statement and existing definitions unchanged.**

## §0 判词

1. **The 413-node `sRoot` alignment and the `chain → gamma4fgcy` expression
   bridge are CLOSED** — the two gaps the Ox pilot listed as "the real first
   brick's missing half":
   * `QitnpeaAlignKit` — linear `lmfun` branch + `γ4_lin ≤ γ4` (one-sided kink
     bridge), `Δ ≥ 50` on the statement box, 14 dihedral `atn2 → arctan` +
     `deltaX` permutation instances, the exact checker with a **root-slack
     margin** (`checkNLI6M`), and the statement box;
   * `QAL0000Align` — 413 `f_k` + `PShape6` template + `posOkS` + the fold
     witness `FoldPS fStepPS pshapes [] = some (f412 :: fTail)` by **one
     `rfl`** (11.8 s / 6.1 GB) instead of the ≈2.5 MB step chain;
   * `QAL0000Bridge` — `Fcert_eq_target : f412 x = gamma4Lin x0…x5` on the
     statement box (965 lines, `ring_nf` close), axioms standard
     three, zero `sorryAx` (16.8 s).
2. **1-leaf end-to-end** (`QAL0000Cert` + `QAL0000Leaf`, tag-10 fleet leaf
   `L0000`): `checkNLI6M preC L0000Cert (57/5000) = true` — one kernel
   decision, **461 s / 11.18 GB**; leaf
   positivity `57/5000 < sRoot.f`; `sRoot.f = γ4_lin` on the statement box;
   **local bank form** `γ4/2 > 0.0057` on leaf box ∩ statement box.
   Controls: inverted-box rejection (`= false`, kernel) + `dBoxOK` boundary
   positive.
3. **Phase-2 (whole-cover assembly) skeleton, proven** (`QACoverAssembly` +
   `QACoverData` + `QAL0000Cover`): midpoint-bisection `CoverTree` with a
   decidable split invariant, `covers_point`, `assembly_stmt` /
   `assembly_bank` (a valid tree whose root contains `stmtBox` proves
   `bank_QITNPEA1tmpl 1 2`), `stmtBox ⊆ coverRoot`, and the **513-box
   inventory** (413 free + 100 repair children) with kernel-checked
   count/inside-root facts and the `L0000` leaf instance.
   **Remaining obligation = exactly one `G4Leaf` per cover box**: 1 done, **512
   pending**. Each pending leaf needs its own `checkNLI6M`-style kernel run
   (measured 470 s ⇒ ≈67 CPU·h) **or** the packed-terminal route (§5). The
   rad2 half (3,757 leaves) is the separate in-flight lane
   `qitnpea-rad2-fleet-w1`.
4. **Phase-0 conclusions** (`GAP.md`): the statement box is contained in the
   pilot cover root ⇒ **single cover, no HOL 8-case split** (HOL's
   `8 case / 2,948 pass` is the azure pipeline partition); the bank function is
   the DAG's `gamma4fgcy` with the *linear* `lmfun`; the alignment template
   exists (`T11Pilot.AlignKit`, tags 0–7/10/11 — the recon's "0 templates" is
   ERRATA).
5. **Fleet caveat (new, source-checked)**: the tag-10 fleet's 563
   `pCheckX = true` theorems are **rule-layer only** — `pCheckNodesX`
   (`PackedRuleX.lean:80-87`) and `nliCheckWith` (`NliKit.lean:149-155`) have
   **no root slack/term condition**, so `pCheckX` does not certify leaf
   positivity. `checkNLI6M` adds the margin on the exact fold root.

**SORRIED**: unchanged (no wiring; the statement is the full statement box and
only 1 of 513 g4 leaves + the skeleton are in place — see §5). The lane's
contribution is the previously missing alignment/bridge and the leaf/assembly
machinery.

## §1 Files (patch)

| file | lines | content |
|---|---:|---|
| `QitnpeaAlignKit.lean` | 644 | kit; `lmfunLin`/`gamma4Lin`/`γ4_lin ≤ γ4`; `mm2_pos`; `dihY_nonneg`; `stmtBox`/`boxMem`; `two_hminus_bounds`; `sqrt8_le_cover`; `deltaX_ge_50_stmt`; 14 `dihAtnP*` (+`deltaX_sym*`, `_eq_dihY`); `checkNLI6M`; `slackN_margin`; `pos_of_slackN_margin`; `checkNLI6_of_checkNLI6M`; `checkNLI6M_sound` |
| `QAL0000Align.lean` | 878 | 413 `f_k`, `pshapes`, `fTail`, `posOkSB`, **`hfoldPS := rfl`** |
| `QAL0000Bridge.lean` | 965 | `Fcert_eq_target` (per-node `have`s + 14 dih bridges + `ring_nf`) |
| `QAL0000Cert.lean` | 525 | `L0000Cert` (verbatim fleet data), box/`mkCtx`, `L0000CheckM`, `L0000LeafPos`, `L0000Shape`, controls |
| `QAL0000Leaf.lean` | 58 | `L0000Align`, `L0000LocalBank` |
| `QACoverAssembly.lean` | 270 | `G4Leaf`, `CoverTree` (+`okB`/`ok`/`covers_point`), `assembly_stmt`, `assembly_bank`, `stmtBox_subset_coverRoot` |
| `QACoverData.lean` | 608 | `g4Free` (413), `g4Children` (100), kernel-checked length/inside-root |
| `QAL0000Cover.lean` | 58 | `L0000Leaf : G4Leaf`, `L0000Tree`, `L0000Tree_leaf_pos` |

## §2 Axioms (`#print axioms` 原文)

```
'Kepler.Text.QitnpeaAlign.hpos' depends on axioms: [propext, Quot.sound]
'Kepler.Text.QitnpeaAlign.hfoldPS' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.Fcert_eq_target' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.L0000CheckM' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.L0000LeafPos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.L0000Shape' depends on axioms: [propext]
'Kepler.Text.QitnpeaAlign.L0000NegBoxInverted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.L0000BoxOK' depends on axioms: [propext]
'Kepler.Text.QitnpeaAlign.L0000Align' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.L0000LocalBank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.CoverTree.covers_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.assembly_stmt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.assembly_bank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.stmtBox_subset_coverRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.g4Free_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.g4_cover_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.g4Free_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.g4Children_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
```
**Zero `sorryAx`, zero `native_decide`** in every module.

## §3 Controls

| control | content | result |
|---|---|---|
| `L0000NegBoxInverted` | leaf `lo 0` raised to `53/20 = 2.65 > hi 0` | `checkNLI6M … = false` (kernel) |
| `L0000BoxOK` | leaf box well-formed (`lo ≤ hi`) | `dBoxOK L0000Cert = true` |
| `L0000CoverBoundary` | `2*hminus ≤ 2.46352 ∧ √8 ≤ 2.8284272` | cover super-box edges |

## §4 Phase-0 conclusions (see `GAP.md`)

* statement box ⊂ cover root
  `(2.4635,2,2.4635,2.6508,2,2)..(2.6508,2.46352,2.6508,2.8284272,2.46352,2.46352)`;
  the only non-`rfl` inputs are `nb17_two_hminus_bounds` and `√8 ≤ 2.8284272`.
* **No HOL 8-case split** for our route.
* DAG: 413 nodes (6 var, 11 rat, 2 cst π/sol0, 110 mul, 120 add, 132 sub,
  9 sqrt, 9 inv, 14 `atan`), root `sub(volY, vol4f)`; the 14 dih sqrt args CSE
  down to 6 because only `x_{p1}` varies.
* Leaf boxes stick out of the statement box (lower `y1`/`y3`, upper `y4`) —
  by design; the leaf's local bank form carries the statement hypotheses.

## §5 What is *not* done (precise)

1. **512 g4 leaf certificates** (Phase 2 g4 half). Each is one exact
   `checkNLI6M preC L####Cert 57/5000` kernel run: measured **461 s / 11.18 GB**
   on `L0000` ⇒ ≈66 CPU·h for 512. All 513 boxes pass the Python exact mirror
   (`work/obligation_checks.md`: min `slack10 = 0.0114894 > 0.0114`, 0/513 at or
   below the threshold), so the checks are expected `true`.
   * Cheaper route (recommended next lane): a **packed terminal** checker
     `pCheckXTerm := pCheckNodesX … && dSlackOk wp (pFoldXWith … root)` with the
     `coversJet` + `slackN_margin` transfer (≈150–250 lines). `pCheckX` is
     ≈8 s/leaf ⇒ ≈1.2 h for 512. Requires re-emitting the fleet with a **shared
     prelude** (the current 37 fleet modules each define `lit7P`/`packQRup` in
     one namespace, so they cannot be imported together).
2. **Cover tiling in Lean**: `QACoverData` kernel-checks counts and
   inside-root for all 513 boxes; the 100 midpoint splits are verified in
   zero-Lean (`100/100`, `work/obligation_checks.md`) because `Rat` `+`/`/` do
   not reduce in the kernel (an `Int` cross-multiplication encoding is the
   mechanical port). The exact tilings (513 boxes over the 463 certified g4
   boxes; 4,220 leaves over the statement box) are the landed zero-Lean
   evidence (`cover_check.py` / `verify_cover.py`, 0 problems).
3. **The 513-leaf `CoverTree` instance**: mechanical once the 512 `hpos` fields
   exist (the node data are `g4Free`/`g4Children`).
4. **rad2 half** (3,757 leaves): separate lane `qitnpea-rad2-fleet-w1`.

## §6 Measured costs

| step | wall | max RSS |
|---|---:|---:|
| `QitnpeaAlignKit` | 15.5 s | 5.94 GB |
| `QAL0000Align` (413 f's + `hfoldPS := rfl`) | 11.7 s | 6.12 GB |
| `QAL0000Bridge` (`Fcert_eq_target`) | 14.8 s | 6.11 GB |
| `QAL0000Cert` (**exact `checkNLI6M`**) | **461.3 s** | **11.18 GB** |
| `QAL0000Leaf` | 5.2 s | 5.74 GB |
| `QACoverAssembly` | 6.0 s | 5.79 GB |
| `QACoverData` (513 boxes, kernel checks) | 12.8 s | 6.55 GB |
| `QAL0000Cover` | 4.9 s | 5.73 GB |

Everything except the one exact check is ≤16 s; the whole g4 half's remaining
cost is the 512 per-leaf exact checks (≈66 CPU·h) or the packed-terminal route
(≈1.2 h + the bridge).

## §7 Recommendation (next lane)

1. **Packed terminal** (`pCheckXTerm` + `coversJet`/`slackN_margin` transfer),
   with the fleet re-emitted under one shared prelude: turns the 512 pending
   leaves into ≈1.2 h of kernel time. Estimated 150–250 lines of new Lean
   (the `pCheckNodesX_soundWith` output already gives `∃ outP, pFoldXWith … =
   some outP ∧ nliCheckWith …`; only the root-slack transfer is new).
2. Then emit the 513-leaf `CoverTree` from `g4Free`/`g4Children` (mechanical)
   and `assembly_bank` yields `bank_QITNPEA1tmpl 1 2`; wire
   `nliRestQITNPEA1_1_2 := …` (SORRIED −1) after the rad2 half joins for the
   right disjunct.
3. rad2 half: `qitnpea-rad2-fleet-w1` (in flight).

## §8 Discipline

- Main repo: `git status --porcelain` empty before/after; `git apply --check`
  PASS on `patch.diff` (7 new files, no other path).
- No new `axiom`/`sorry`/`admit`/`native_decide`; certtm / D layer untouched;
  `AlignKit`/`NliKit`/`checkNLI6`/`sRoot_f_eq_shape` unmodified (only used).
- Guard on every compile start; measured peaks in `logs/*.time`.
- Snapshot: `~/c17_backup/lane_snapshots/qitnpea-align-assembly-w1/` —
  134 files, `SHA256SUMS` all OK, **0 symlink**; `patch.diff` = 8 new files,
  4,054 lines, `git apply --check` PASS (main repo at `f8a90a1dc`, clean).
