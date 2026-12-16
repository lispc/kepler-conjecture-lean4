# DELIVERY — lane lkgrqui-eq4-w3 (LA35 root SUM_AZIM_EQ_ANGLE_EQ4_p35)

## ① 闭合度
NOT closed — the frozen statement is **unprovable as stated** (statement
defect, not a proof gap). All deliverable proof content WAS produced and
lands standard-three:

- The only hypothesis constraining `HS` in the frozen statement is `hfan`.
  Countermodel: `HS := hypermapOfFan 0 V E` (full-fan hypermap,
  Fan.lean:1169 — a legitimate `Hypermap`). Then
  `vPrime_p3 V (HS.face (u, rhoNode1 FF u)) = V` and
  `ePrime_p3 (E ∪ {{u, w}}) (...) = E` (the diag `{u, w}` is realized by no
  full-fan dart), so `hfan` reduces to the full-fan
  `ConvexLocalFan V E FF` from `hMM`, while `HS.face (u, rhoNode1 FF u)` is
  the full dart cycle — on it the RHS interior angles differ from the slice
  split (i = 0 term: `azim 0 u u1 (full-fan pred u)` vs slice
  `azim 0 u u1 w`; strictly larger by the diag split; i = 2 successor of w
  is `vv (q'+1)`, not `u`). HOL is safe only because it pins the hypermap to
  the canonical `hypermap (HYP (vec 0, V, E UNION {{u, w}}))`; the Lean
  freezing abstracted `HS` and dropped exactly the `IsHypE_p35` carrier that
  its own DISCHARGES recipe (V/E/F_PRIME_EQ_*_p35) consumes.
- Ruling needed (1-line statement fix): add
  `hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS` to `SUM_AZIM_EQ_ANGLE_EQ4_p35`;
  closure is then `exact SUM_AZIM_EQ_ANGLE_EQ4_HS_p35 ..` (proved below).
- The frozen root's `sorry` is KEPT (zero new sorry; 5 slots unchanged).

## ② #print axioms 实测 (full-file, lean v4.32.2, LEAN_PATH from /tmp/leanpath.txt)
New ladder pieces (this lane's additions) — all standard three:
```
Kepler.Text.eq4Core_p35    [propext, Classical.choice, Quot.sound]
Kepler.Text.face3Rho_p35   [propext, Classical.choice, Quot.sound]
Kepler.Text.face3Ivs_p35   [propext, Classical.choice, Quot.sound]
Kepler.Text.modPeel_p35    [propext, Quot.sound]
```
Corrected twin (proved; composes eq4Core + F_PRIME):
```
Kepler.Text.SUM_AZIM_EQ_ANGLE_EQ4_HS_p35
                           [propext, sorryAx, Classical.choice, Quot.sound]
```
The `sorryAx` is **inherited, not added** — via the baseline's own chain
`F_PRIME_EQ_F_vv_p35` ⟵ `TECOXBMv2_p35` ⟵ `pmPlaneCrowding_p35` (the LA35
root at :2690). It upgrades to standard three automatically when
`pmPlaneCrowding_p35` closes.
Baseline premises checked (mandate ①):
```
QKNVMLB3_LE4_p35           [propext, Classical.choice, Quot.sound]  ✓
QKNVMLB1_EQ4F_p35          [propext, Classical.choice, Quot.sound]  ✓
SUM_AZIM_EQ_ANGLE_LE4_p35  [propext, Classical.choice, Quot.sound]  ✓
tausplit_le4, slots3_le4   standard three                           ✓
QKNVMLB1_LE4F_p35          [propext, sorryAx, ...] — consumes EJRCFJD_p35
                           (root :4840) in its 4 ≤ k' branch, by design
EJRCFJD_p35 / pmPlaneCrowding_p35: the two sorry roots, as expected
SCS_HALF_SLICE_IS_A_SCS_p35, VV_INJ_p35, TRIO_V/E_OF_FACE_p35: standard three
```

## ③ 剩余
- Frozen root `SUM_AZIM_EQ_ANGLE_EQ4_p35` (:6685 in the draft): open —
  blocked on the statement ruling above (needs `hHS`). Its full proof
  content exists as `SUM_AZIM_EQ_ANGLE_EQ4_HS_p35` + `eq4Core_p35`.
- Unchanged sibling roots: pmPlaneCrowding (:2690), EJRCFJD (:4840),
  CARD_FF×2 (:6717/:6731 in draft). Note: closing `pmPlaneCrowding`
  standardizes the whole V/E/F_PRIME trio AND the corrected twin.
- Sorry census in draft: exactly 5 (`^  sorry` at 2690/4840/6685/6717/6731) —
  5 → 5 (no change possible without the ruling).

## ④ Kit + 闸 + commit 草案
- Kit: `kit-eq4-incremental.diff` (359 ln; normalized
  `--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/...`).
- `git apply --check` against pristine baseline: **PASS**
  (verified in throwaway repo /tmp/applytest-eq4);
  roundtrip `git apply` + `cmp` vs draft: **IDENTICAL**.
- Content: additive only — 4 new private helpers (`_p35` new names) +
  `eq4Core_p35` (private) + `SUM_AZIM_EQ_ANGLE_EQ4_HS_p35` (new name) +
  an extended DISCHARGES comment on the frozen root + the axiom-audit block
  at EOF. No tracked-repo file is modified by this lane.
- Gate command (NOT run by this lane): 
  `cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean SUM_AZIM_EQ_ANGLE_EQ4_p35`
- Full-file compile: `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19
  ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean <draft>` →
  **exit 0, 2 runs** (run 1 + extended-audit run 2), zero errors, warnings
  only (pre-existing unusedVariable style).
- Commit draft:
  ```
  LA35(lkgrqui-eq4-w3): corrected SUM_AZIM_EQ_ANGLE_EQ4 twin (standard-three
  core) + face3 rho/ivs determinations; frozen EQ4 root diagnosed unprovable
  as stated (missing IsHypE_p35 carrier; countermodel = full-fan hypermap);
  DISCHARGES note updated with ruling path.
  ```

## ⑤ 纪律
- `git status --porcelain` (main repo, measured at lane start and re-checked
  at end): `?? lean/Kepler/A2QITNPEAGlue.lean` ONLY — the唯一 allowed
  untracked; untouched by this lane. HEAD moved mid-lane by another actor
  (`2df7aea2` at lane start → `29dd0c61` at delivery); this lane made zero
  repo commits/edits. (Kit targets the lane baseline stack16 snapshot, not
  the repo's LocalAuto35, per mandate.)
- All artifacts confined to
  `~/c17_backup/lane_snapshots/lkgrqui-eq4-w3/`
  (PLAN.md, DELIVERY.md, kit-eq4-incremental.diff, drafts/{LocalAuto35_base,
  LocalAuto35}.lean, probes/probeA.lean) and /tmp (applytest-eq4, probe runs).
- No `lake` command used; build lock /tmp/kepler_build_lock.dir untouched;
  no worktree/symlink; probes single-process serial via the mandated
  LEAN_PATH invocation; `#print axioms` outside the namespace with full
  names; no `open Classical` added; no native_decide; statement of the
  frozen root untouched verbatim.
- Tool calls ≈ 67 of 110 cap; wall clock within 2h (orchestrator meters
  tokens).
