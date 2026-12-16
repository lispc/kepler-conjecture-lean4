# DELIVERY — lane `k8-arrow-w1` (VASYYAU gate family; K8 `MIQMCSN_p32` 3T7 chain)

**Verdict: DONE — 6/6 items closed, all standard three.**
Base: `eaa72287` (start `b/START_HEAD.txt`). Orchestrator HEAD at delivery: `840a9f7c`
(docs-only commit; `lean/Kepler/Text/LocalAuto32.lean` byte-identical to `eaa72287`,
`git diff eaa72287..HEAD -- .../LocalAuto32.lean` empty ⇒ patch base valid).
Worktree: `/tmp/k8arrow-w1-wt` (detached, zero main-repo tracked changes; no commit/push).

Patch: `patch.diff` — one file, 3 hunks, **+65 / −19** (6 `sorry` + 13 stale NEEDS comment lines
removed; 59 code/comment lines added). **No `import` change. No statement change.**
`git apply --check -p1` against `840a9f7c` ⇒ **RC=0** (`logs/apply_check.log`).

## 1. Per-item status

| # | Item (HOL) | HOL line | Status | Route |
|---|---|---|---|---|
| 1 | `MM_4M7_IMP_STAB_4M7_p32` (LA32:964) | MIQMCSN.hl:1101 | **DONE** | `XWNHLMD_MM_p33` over the already-proved `BB_4M7_IMP_BB_STAN_4M7_p32` + `MMS_IMP_BBS_p28`; `STAB_4M7_SCS_p33` for the `is_scs`/`basic` slots |
| 2 | `SCS_3T7_OPP_IS_SCS_p32` | MIQMCSN.hl:3350 | **DONE** | `OPP_IS_SCS_p33 scs3T7 SCS_3T7_IS_SCS_p32` (generic `peropp` kit; **no** 21-conjunct re-verification needed) |
| 3 | `SCS_4M8_13_ARROW_3T7_p32` | MIQMCSN.hl:3336 | **DONE** | `FZIOTEF_TRANS` via `{pe scs3T7 1}`: `SCS_4M8_13_SLICE_13_p32` + (`YXIONXL3_p33` at 2 collapsed by `PRO_EQU_ID1_p33`) |
| 4 | `SCS_4M8_13_ARROW_3T7_OPP_p32` | MIQMCSN.hl:3357 | **DONE** | `FZIOTEF_TRANS` via `{pe (opp scs3T7) 2}`: `SCS_4M8_02_SLICE_02_p32` + (`YXIONXL3_p33` at 1 collapsed by `PRO_EQU_ID1_p33`) |
| 5 | `SCS_4M8_02_ARROW_4M8_13_p32` | MIQMCSN.hl:3410 | **DONE** | `FZIOTEF_TRANS` via `{opp scs4M8_02}`: `YXIONXL2_p33` (k=4>3) then `YXIONXL3_p33` at 2 against `OPP_IS_SCS_p33`, target rewritten by `PROP_OPP_4M8_13_p32` |
| 6 | `SCS_4M8_02_ARROW_3T7_p32` | MIQMCSN.hl:3428 | **DONE** | `FZIOTEF_TRANS` via `{scs4M8_13}` over items 5 and 3 |

All routes were read off the HOL sources (`reference/flyspeck/text_formalization/local/MIQMCSN.hl:3336-3436`)
first, per AGENTS §8.

### Item 1 — statement comparison (the requested check)

Public skeleton vs the K7 private twin (`b/LocalAuto32.lean.start:2429`, `la32MM_4M7_IMP_STAB`),
normalized for the declaration name only:

```
theorem ... (v : ℕ → V3) (i j : ℕ)
    (h1 : v ∈ MMsV39 scs4M7) (h2 : scsDiag 4 i j)
    (h3 : dist (v i) (v j) ≤ cstab) :
    MMsV39 (scsStabDiagV39 scs4M7 i j) ≠ ∅
```

`diff` after stripping the name ⇒ **verbatim identical, zero differing lines** (artifacts `b/pub.txt`,
`b/priv.txt`; both carry the same HOL tag `MIQMCSN.hl:1101`).

**Deviation from the one-liner plan, and why**: `exact la32MM_4M7_IMP_STAB …` is *not* expressible at
`:964` — the private twin sits at `:2429`, below the public skeleton, and Lean has no forward
references. The twin's body was therefore restated at `:964` (8 lines, same terms) rather than
referenced; the only ingredient below `:964` was `K_SCS_4M7_p32` (`:986`), replaced by the `rfl`
`have hk4 : scs4M7.k = 4`. The twin itself is left untouched (its consumer
`SCS_4M7_ARROW_STAB_4M7_4M6_p32` is unaffected; probe standard three).
Alternative (moving the twin above `:964`) was rejected: it would edit `:2429`, outside this lane's
assigned surface, and would create a needless conflict surface with `k8-body-w1`.

## 2. Compile (island, single lean process)

`logs/compile2.log` — direct compile of the worktree file, `LEAN_PATH` = main pool:

```
cd /tmp/k8arrow-w1-wt/lean
LEAN_PATH=$(lake env printenv LEAN_PATH) \
  lean --root=/tmp/k8arrow-w1-wt/lean -o /tmp/k8arrow-w1-out/Kepler/Text/LocalAuto32.olean \
       Kepler/Text/LocalAuto32.lean
```

- **rc = 0**, **`error` count = 0** (`rg -c 'error:'` ⇒ 0; the log contains warnings only).
- `declaration uses 'sorry'` = **12** (was 18) ⇒ exactly the 6 closed items.
  Independent check: bare `sorry` lines 18 → 12 (`b/LocalAuto32.lean.start` vs `b/LocalAuto32.lean.end`).
- Peak RSS 1.31 GB, guard `go (lean=0 rss=0.0GB p=1)` before start; strictly one lean.
  (`logs/compile1.log` is the discarded first attempt — the fresh worktree had no
  `lean/.lake/packages`, so `lake env` tried to clone mathlib and died on the network; not a Lean error.)

## 3. Probes (island olean, `logs/P1.lean`)

Island = `/tmp/k8arrow-w1-island` (symlink farm of the main pool's `Kepler/` tree + the new
`LocalAuto32.olean`; per AGENTS §7.1-9 the island entry owns the `Kepler/` tree).

```
'Kepler.Text.MM_4M7_IMP_STAB_4M7_p32'        depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.SCS_4M8_13_ARROW_3T7_p32'       depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.SCS_3T7_OPP_IS_SCS_p32'         depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.SCS_4M8_13_ARROW_3T7_OPP_p32'   depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.SCS_4M8_02_ARROW_4M8_13_p32'    depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.SCS_4M8_02_ARROW_3T7_p32'       depends on axioms: [propext, Classical.choice, Quot.sound]
-- consumers / neighbours
'Kepler.Text.SCS_4M7_ARROW_STAB_4M7_4M6_p32' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.SCS_4M8_13_SLICE_13_p32'        depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.SCS_4M8_02_SLICE_02_p32'        depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.PROP_OPP_4M8_13_p32'            depends on axioms: [propext, Classical.choice, Quot.sound]
```

10/10 standard three. Dependency kit pre-probe (`logs/P0.lean`, main pool):
`XWNHLMD_MM_p33` — **standard three** (the `2026-10-28` "sorryAx standing at the LA24 bank" comment on
it is stale/cleared; this is what makes item 1 clean), plus `SCS_4M7_IS_SCS_p29`,
`STAB_4M7_SCS_p33`, `OPP_IS_SCS_p33`, `YXIONXL2_p33`, `YXIONXL3_p33`, `PRO_EQU_ID1_p33` — all
standard three. (`BB_4M7_IMP_BB_STAN_4M7_p32` lives in LA32 itself, hence the `unknown identifier` in
`P0`; it is covered by the `P1` import of `LocalAuto32`.)

## 4. Root face

Root probe `#print axioms Kepler.the_kepler_conjecture_e2e` (`logs/root.lean`), run twice:

- with the island olean (`logs/root_probe.log`): md5 **`d97f95f284f8102a61b9d1e59903db03`**, 589 lines;
- against the untouched main pool (`logs/root_probe_baseline.log`): md5 **`d97f95f284f8102a61b9d1e59903db03`**, 589 lines;
- `diff -q` ⇒ **byte-identical / IDENTICAL**.

⇒ this patch is **root-face neutral** (as expected: no new axiom, only `sorry`s removed; `sorryAx`
is a single axiom *name* and stays in the list from the cone's other sorries — LA32 still has 12,
and the cone total is unaffected). The canonical value
`246e952cde4498a802ca0aabe6842d79` is the orchestrator's `root.txt` format/install (AGENTS
`docs/handoff-2026-11-13.md:193`: install-then-probe is orchestrator work), so it is not reproducible
in-lane; the accepted evidence here is the byte-level neutrality above.

## 5. Discipline

- Forbidden items: `WGDHPPI_*`, `NOT_STR_IN_CASES_4*`, `TUAPYYU_IMP_CASES_p25`,
  `delta4_y_imp_obtuse_p22`, `MIQMCSN_p32`, `SCS_4M8_ARROW_STEP_ONE_p32` — **0 modifications**
  (`MIQMCSN_p32` appears once in the patch as trailing *context* only). Nothing in `:1505` or
  `:2590-2770` touched (that is `k8-body-w1`'s surface).
- Deletion surface = 6 `sorry` + 13 stale NEEDS lines; nothing else deleted.
- No `lake build` / `auto_gate.sh` / map instrumentation. `rg` only; `-n` written separately.
  ≤1 lean at all times (`guard_wait` before every compile/probe).

## 6. Notes / UNRESOLVED

- **ERRATA on the item-4 NEEDS note** (`+ YXIONXL2 (opp arrow on scs_3T7)`): not usable — HOL
  `YXIONXL2` and the LA33 twin `YXIONXL2_p33` both carry the gate `~(k <= 3)` / `3 < s.k`, and
  `scs3T7.k = 3`. It is also not needed: the HOL block's `SCS_OPP_REFL`/`YXIONXL2` tail is an
  identity step that the `PRO_EQU_ID1` collapse already performs. Same substantive chain
  (`SLICE_02` → `pe (opp 3T7) 2` → `YXIONXL3` → back to `opp 3T7`), recorded in the in-file comment.
- **Stale docstring** in `LocalAuto32.lean:56` ("`SCS_3T7_IS_SCS_p32` (all sorry)") predates
  `SCS_3T7_IS_SCS_p32`'s discharge; not touched (outside assigned surface). FYI for the orchestrator.
- Item 1 duplicates 8 lines of the K7 twin rather than calling it (declaration order). If a later lane
  is allowed to edit `:2429`, the dedupe is: keep this body, turn the private twin into
  `exact MM_4M7_IMP_STAB_4M7_p32 v i j h1 h2 h3`. Not done here — zero-risk principle.
- No other UNRESOLVED items.

## 7. Artifacts

```
~/c17_backup/lane_snapshots/k8-arrow-w1/
  patch.diff            # +65 / −19, single file, apply-check RC=0
  DELIVERY.md  Evidence.md  STATUS.md
  b/START_HEAD.txt b/LocalAuto32.lean.start b/LocalAuto32.lean.end b/pub.txt b/priv.txt
  logs/compile1.log compile2.log P0.lean P1.lean root.lean root_probe.log
       root_probe_baseline.log apply_check.log
```
