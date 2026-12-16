# DELIVERY — `qitnpea-packed-terminal-w1`

Lane `qitnpea-packed-terminal-w1`, 2026-12-03. Base HEAD **`9076aa55d`**; work dir
`/tmp/qitnpea-packed-terminal-w1`; snapshot
`~/c17_backup/lane_snapshots/qitnpea-packed-terminal-w1/` (`SHA256SUMS`, 0
symlink). **Main repo tracked zero changes**; deliverable = `patch.diff` (new
files only, `a/lean/… b/lean/…`). Lean 4.32.2; pool = `rsync -a --update` copy
of the main repo's `.lake/build/lib/lean` (13,910 oleans, 0 symlink); island
`lean -o` only, ≤1 lane Lean, 3-slot guard (`lean ≤3 / RSS ≤24 GB /
pressure <2`); no `lake build` / `auto_gate.sh` / map instruments.

## §0 判词

1. **The packed terminal is CLOSED — the missing half of the `pCheckX` rule
   layer now exists and is sound.**  `QitnpeaTerm` adds
   * `pCheckTerm wp cert m` — a **single-pass** packed check+fold
     (`pFoldChk`) plus `dBoxOK` plus the root margin
     `(pInfl wp root).toQ + m < root.v.lo.toQ` on the packed fold root;
   * `pCheckTerm_sound` — a passing terminal proves **`m < ff`** on the whole
     certificate box, where `ff` is the aligned shape-fold root
     (`FoldPS fStepPS pshapes [] = some (ff :: fs)`), i.e. `f412 = γ4_lin`;
   * `pCheckTerm_bank` — the leaf's local bank form `γ4/2 > 0.0057` on the leaf
     box ∩ statement box.
2. **Design correction (measured, load-bearing).  Three rules compared; the
   third is delivered.**
   * **FULLY PACKED** (`PackedRuleX.pRuleXWith`, the align lane's
     `pCheckXTerm` sketch): **FALSE on the g4 leaves**.  `PackedJetX.pAtanJet`
     (`PackedJetX.lean:182`) gives the `atan` node the **constant `[-1,1]`
     value bracket** — a value loss of ~1 per `atan` node × 14 nodes ≫ the
     0.0114 threshold.  Kernel-measured: `pCheckXTerm L0000W L0000Cert
     (57/5000)` decides **`false`**.
   * **DELEGATING** (`PackedCheck.pRuleWith`: tags `5`/`6`/`10` = the kit's
     exact `evalStep` on the declared packed hints): sound *and* tight
     (measured slack calibration on `L0000`, exact `slack10` = 0.0208019986:
     the terminal passes at `m = 0.0208`, so the packed slack ≥ the exact
     slack), but **≈34 s/leaf** (the exact `dSqrt`/`dInv`/`dAtan` on packed
     data dominate).  Delivered as the **Phase-1** terminal (`pCheckTerm`,
     `QitnpeaTermSound`) because it is the simplest sound design and gives the
     L0000 cross-check against `checkNLI6M`.
   * **HYBRID** (`QitnpeaTerm.pRuleH`): tags `0`–`7` fully packed
     (`pInvJet`/`pSqrtJet` keep the kit's sign/bracket structure, so no
     tightness is lost) and **only tag `10` delegated** (keeping `atanBox`).
     Measured on `L0000`: the terminal decides `true` in **≈12 s** (vs ≈34 s
     delegating, and `false` fully packed) — same tightness as the delegating
     rule.  **This is the Phase-2/3 terminal** (`pCheckTermH`).
3. **Missing piece of the sketch found and supplied**: `pCheckNodesX` /
   `nliCheckWith` alone say nothing about the leaf function — the *semantic
   chain* (`Fold (sStepOf ctx)`) was the unstated gap (the exact data fold is
   what `checkNLI6M` uses).  `semTrace` builds the semantic chain over the
   certificate's own declared hints, with each jet's `X` **being** the declared
   hint and `S1Encl` holding for it, so the root envelope is obtained without
   any exact-chain evaluation.  (`semTrace` + `SJet.s1encl` + the slack transfer
   are the ≈150–250 new lines the align lane sketched, plus its real
   requirement: the tag-`7` literal-step lemma and the guard-transfer lemma
   `sStepOf_exists_of_evalStep`.)
4. **`L0000` end-to-end (Phase 1)**: `L0000Term : pCheckTerm L0000W L0000Cert
   (57/5000) = true` — one kernel decision, **38.3 s / 8.03 GB** for the whole
   module; `L0000TermPos` (`57/5000 < f412`) and `L0000TermBank`
   (`γ4/2 > 0.0057`) both `[propext, Classical.choice, Quot.sound]`, zero
   `sorryAx`; the exact `checkNLI6M` on the same leaf also passes
   (`L0000TermCheckM`), so the two terminals agree; negative control: the
   inverted box is rejected.
5. **Phase 2 (513 leaves): COMPLETE, measured.**  All 33 fleet modules
   (`FleetR_00..06` + `FleetT_00..25`) built `rc=0`, **0 failures**, total
   **7,983.8 s = 2.22 h** wall (`logs/fleet_progress.log`, start 14:11:34,
   `[ALLDONE]` 16:24:41; per-module wall/RSS in `work/fleet_timings.tsv`, max
   RSS 9.88 GB).  513/513 cover leaves emitted and verified
   (`scripts/verify_fleet.py`: missing 0, extra 0, problems 0); two independent
   generations byte-identical (`work/determinism.md`).
6. **Phase 3 (513-leaf g4 cover + merge interface): BUILT, green.**  `QitnpeaTermCover`
   compiles in 5.68 s / 6.02 GB; `g4Leaves` carries one `G4Leaf` per cover box
   (513 entries, `g4Leaves_length = 513`) with its own `TermBank` proof;
   `g4_cover_pos` gives the γ4 disjunct on the g4 cover region, and
   `assembly_bank_of_cover` is the merge interface with the rad2 half.
   **The literal `g4_half : ∀ x, stmtBox x → γ4/2 > 0.0057` is FALSE** — the
   513 g4 boxes cover only **8.84 %** of the statement box's volume (exact
   rational computation, `work/cover_volume.md`); the other ≈91 % is the rad2
   half.  Not claimed; not weakened silently — the correct form plus the merge
   interface are delivered instead.

**SORRIED**: unchanged (no wiring into `Nli.lean`; the rad2 half is the
separate in-flight lane `qitnpea-rad2-fleet-w1`).

## §1 Files (patch, new files only)

| file | content |
|---|---|
| `QitnpeaTermKit.lean` | `packQRup`/`packQRup_le`; `lit7P` (packed π/sol0), `lit7E` (exact π/const1/sol0); `lit7_guard` (packed dominates exact), `lit7_wf`; `vocabB`/`vocab_of_vocabB` |
| `QitnpeaPackedTerm.lean` | `nodeOK_of_evalStep`, `sStepOf_exists_of_evalStep` (guard transfer), `sStepOf_lit` (tag-7 literal step), `SJet.s1encl`, **`semTrace`** (the semantic chain over the declared hints + the shape-fold linkage) |
| `QitnpeaTermSound.lean` | `pCheckTerm` (single-pass delegating terminal), `pCheckTerm_elim`, `dSum2_toQ`/`dErr_toQ`/`dInfl_le_w`, `pCheckTerm_sound` |
| `QitnpeaTermBank.lean` | `pCheckTerm_bank` (the local bank form, generic over the leaf) |
| `QitnpeaTermShape.lean` | `opsOKB`/`opsOK_of_opsOKB`, `vocab_of_shape`, `nodesPos_of_shape`, shared `posShapes_ops`/`posShapes_len` |
| `QitnpeaTermLeaf.lean` | Phase-1 `L0000`: `L0000W`, `L0000Term` (packed terminal), `L0000TermPos`, `L0000TermBank`, `L0000TermCheckM` (exact agreement), controls (`L0000TermNegBox`, `L0000TermBoundary`) |
| `QitnpeaTermHybrid.lean` | **the delivered Phase-2/3 terminal**: `pRuleH` (packed except tag 10), `pRuleH_sound`, `pCheckNodesH`(+`_soundWith`), `pFoldChkH`(+`_sound`), `pCheckTermH`, `pCheckTermH_sound`, `pCheckTermH_bank` |
| `QitnpeaTermFleet/FleetT_*.lean`, `FleetR_*.lean` | the 513 cover leaves re-emitted with the shared prelude (33 modules; per leaf: cert data verbatim, `W`, `W_le`, `W_nonneg`, `Shape`, `Vocab`, `NodesPos`, the context, `Term` (one kernel decision), `TermBank`) |
| `QitnpeaTermCover.lean` | `g4Leaves : List G4Leaf` (513 entries with their proofs), `g4Leaves_length`, `g4_cover_pos`, `assembly_bank_of_cover` (rad2 merge interface) |
| `QitnpeaTermFleetAudit.lean` | axiom audit probe: all 33 fleet modules in one `lean` run, 16 `#print axioms` (6 leaf samples + the 4 generic soundness theorems) |

## §2 Axioms (`#print axioms` 原文)

Generic machinery (all in `logs/*.log`):

```
'QitnpeaTerm.nodeOK_of_evalStep'            depends on axioms: [propext]
'QitnpeaTerm.sStepOf_exists_of_evalStep'    depends on axioms: [propext, Classical.choice, Quot.sound]
'QitnpeaTerm.sStepOf_lit'                   depends on axioms: [propext, Classical.choice, Quot.sound]
'QitnpeaTerm.SJet.s1encl'                   depends on axioms: [propext, Classical.choice, Quot.sound]
'QitnpeaTerm.semTrace'                      depends on axioms: [propext, Classical.choice, Quot.sound]
'QitnpeaTerm.dSum2_toQ' / 'dErr_toQ' / 'dInfl_le_w'  depends on axioms: [propext, Classical.choice, Quot.sound]
'QitnpeaTerm.pCheckTerm_sound'              depends on axioms: [propext, Classical.choice, Quot.sound]
'QitnpeaTerm.pCheckTerm_bank'               depends on axioms: [propext, Classical.choice, Quot.sound]
'QitnpeaTerm.vocab_of_shape' / 'nodesPos_of_shape'  depends on axioms: [propext, Quot.sound]
'QitnpeaTerm.pRuleH_sound'                  depends on axioms: [propext, Classical.choice, Quot.sound]
'QitnpeaTerm.pCheckNodesH_soundWith'        depends on axioms: [propext, Classical.choice, Quot.sound]
'QitnpeaTerm.pFoldChkH_sound'               depends on axioms: [propext]
'QitnpeaTerm.pCheckTermH_sound'             depends on axioms: [propext, Classical.choice, Quot.sound]
'QitnpeaTerm.pCheckTermH_bank'              depends on axioms: [propext, Classical.choice, Quot.sound]
```

Phase 1 (`L0000`):

```
'Kepler.Text.QitnpeaAlign.L0000Term'         depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.L0000TermPos'      depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.L0000TermBank'     depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.L0000TermCheckM'   depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.L0000TermNegBox'   depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaAlign.L0000TermBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Fleet + cover axioms — **full 1,029-probe audit** (one `lean` run over all 33
fleet modules + the cover module; `work/audit/full_axioms_audit.log`):

```
probes: 1,029 = 513 `L####/R####TermBank` + 513 `…Term` + 3 cover theorems
every single line: depends on axioms: [propext, Classical.choice, Quot.sound]
non-standard-three lines: 0        sorryAx: 0        error lines: 0
'Kepler.Text.QitnpeaTerm.g4Leaves_length'      depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaTerm.g4_cover_pos'         depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QitnpeaTerm.assembly_bank_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Sample audit module (`QitnpeaTermFleetAudit.lean`, 16 probes) is in the patch;
the full 1,029-probe generator + log are in `work/audit/`.  **Zero `sorryAx`,
zero `native_decide`, zero new `axiom`.**

## §3 Costs (measured)

| item | wall | max RSS |
|---|---:|---:|
| `QitnpeaTermKit` | 4.82 s | 5.75 GB |
| `QitnpeaPackedTerm` | 4.84 s | 5.61 GB |
| `QitnpeaTermSound` | 4.27 s | 5.77 GB |
| `QitnpeaTermBank` | 5.03 s | 5.75 GB |
| `QitnpeaTermShape` | 3.93 s | 5.61 GB |
| `QitnpeaTermHybrid` | 4.23 s | 5.79 GB |
| `QitnpeaTermLeaf` (`L0000`, delegating terminal + controls) | 38.33 s | 8.03 GB |
| one hybrid terminal decision (`pCheckTermH`) | ≈12 s | — |
| one delegating terminal decision (`pCheckTerm`) | ≈34 s | — |
| `FleetT_00` (16 leaves, hybrid) | 195.5 s | 10.39 GB |

The fully-packed rule would be ≈10 s/leaf but is **false** on the g4 leaves
(§0.2); the hybrid is the delivered compromise (same tightness as the
delegating rule, 2.8× faster).

## §4 Phase-0/1 conclusions (design, as measured)

* The *semantic chain* is the piece both the align sketch and the fleet's
  `pCheckX` lacked; `semTrace` closes it by walking the certificate's own
  declared hints (no exact-chain evaluation).
* Guard transfer `evalStep ⟹ stdStep` (`sStepOf_exists_of_evalStep`) is what
  lets the semantic chain use the packed hints as its data.
* `pAtanJet`'s constant `[-1,1]` value bracket is the reason a fully-packed
  terminal cannot carry the 0.0114 margin.

## §5 What is *not* done (precise)

1. **rad2 half** (3,757 leaves): separate in-flight lane `qitnpea-rad2-fleet-w1`.
2. **Wiring `nliRestQITNPEA1_1_2`**: not touched.  Interface (see §7).
3. `g4_half` in the literal all-statement-box form: **false** (8.84 % volume
   coverage), not claimed — see §0.6.
4. **UNRESOLVED (deliberate)**: the g4 half alone does not close
   `bank_QITNPEA1tmpl 1 2`; that needs the rad2 boxes + their disjunct.  The
   delivered `assembly_bank_of_cover` is the *exact* remaining obligation
   (two hypotheses).  The rad2 lane's leaf certificates are not in this patch;
   `nliRestQITNPEA1_1_2` therefore remains a `sorry` (SORRIED unchanged).
5. The `g4Leaves` list's boxes are the leaves' own `(L####Lo i).toQ` boxes
   (definitionally the certificate boxes, the same 513 boxes as
   `QACoverData.g4Free`/`g4Children`); the *identity* with those two literal
   lists is checked zero-Lean (the cover tsv/`cover_check.py`), not by a kernel
   `decide` (the boxes are ℚ functions, not literals).

## §6 Measured cost (Phase 2, complete)

513 leaves in 33 modules (16/module; last modules 13 and 4), built serially
(`nice -n 19`, one lane Lean, guard before each):
**7,983.8 s = 2.22 h** total wall, mean 241.9 s/module (min 64.0, max 351.0),
**15.56 s/leaf** including module fixed cost, max RSS **9.88 GB**, **0 error
lines**, 33/33 `rc=0` (`work/fleet_timings.tsv`, `logs/fleet_progress.log`,
start 14:11:34 → `[ALLDONE]` 16:24:41).  The whole-cover module
(`QitnpeaTermCover`) builds in 5.68 s / 6.02 GB.  The full 1,029-probe axiom
audit in 4.56 s / 5.77 GB.

## §7 Wiring the rad2 half (for the follow-up)

`QitnpeaTermCover.assembly_bank_of_cover (rad2 : List QBox)` takes
* (a) `h2 : ∀ x, (∃ c ∈ rad2, boxMem c.lo c.hi x) → yOfX rad2X (x 0) … (x 5) > 2`
  — the rad2 disjunct on the rad2 boxes;
* (b) `hcov : ∀ x, stmtBox x → (∃ b ∈ g4Leaves, boxMem b.lo b.hi x) ∨ (∃ c ∈ rad2, boxMem c.lo c.hi x)`
  — the two halves cover the statement box (the 4,220-leaf cover check,
  `qitnpea-112-pilot-w1/scripts/verify_cover.py`, 0 problems).

It concludes `bank_QITNPEA1tmpl 1 2`.  So once `qitnpea-rad2-fleet-w1` lands
its 3,757 rad2 boxes + per-leaf `yOfX rad2X > 2` certificates, the wiring is
one application of `assembly_bank_of_cover` in `Kepler/Nli/Assembly/Nli.lean`
(`nliRestQITNPEA1_1_2 := …`), giving SORRIED −1 for that id.

## §8 Discipline

- Main repo: the lane wrote **zero** files there (no `lean/Kepler/Text/TaylorCert/Qitnpea*`
  or `QitnpeaTermFleet` entries appear in `git status`); the only working-tree
  modifications at closing time are `docs/nli-campaign.md` / `docs/priority-queue.md`
  from the orchestrator's own bookkeeping, untouched by this lane.
  `patch.diff` = **42 new files**, `git apply --check` **PASS** (HEAD at check
  time `47a3e7bc9`, ahead of the base `9076aa55d` — pure additions, no context).
- Snapshot: `~/c17_backup/lane_snapshots/qitnpea-packed-terminal-w1/` — 134
  files, `SHA256SUMS` all OK, **0 symlink**.
- No new `axiom`/`sorry`/`admit`/`native_decide`; no edits to landed
  statements/definitions (only imports).
- Guard (`orch_guard.sh`) before every compile; lane ≤1 Lean; measured peaks in
  `logs/*.log` (`/usr/bin/time -l`).
