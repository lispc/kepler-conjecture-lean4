# PA25 MCELL4 residue lane — DELIVERY (2026-10-22)

Workspace: `/tmp/p4p7` (APFS clone of main HEAD `20748bee`, warm `.lake`).
Lane file (only tracked file touched): `lean/Kepler/Text/PackingAuto25.lean`.
Diff: 1 hunk, **+225 / −1**; the sole deletion is the `  sorry` body of
`MCELL4_REPARAM`.  Statements, docstrings and existing proof lines are
byte-identical (verified on the exported diff).  No `admit`, no
`native_decide`, no new axiom, no new `sorry` (grep on added lines: none).

## Axiom-audit result (target 3)

`MCELL4_REPARAM` type mentions only `mcell4`/`barV`/`setOfList`/`nullSet`
(transparent defs with no `ccKe`/`ccUh`), so the usual type-level `sorryAx`
taint does **not** apply here.  Both audits agree on the standard three:

```
#print axioms Kepler.Text.MCELL4_REPARAM
-- 'Kepler.Text.MCELL4_REPARAM' depends on axioms:
--   [propext, Classical.choice, Quot.sound]

#valax3 Kepler.Text.MCELL4_REPARAM
-- 'Kepler.Text.MCELL4_REPARAM' theorem-call axioms:
--   [propext, Classical.choice, Quot.sound]
-- 'Kepler.Text.MCELL4_REPARAM' theorems visited: 39276
```

Raw logs: `pa25r_final_probe.log` (probe source `pa25r_final_probe.lean`).

## Targets

### 1. `MCELL4_AZIM_LT_PI` (PA25:3301) — BLOCKED (no edit)
- Still a direct source (`sorry` at :3309).
- The analytic route is fully mapped and clean: `¬(a=π)` via
  `AZIM_EQ_0_PI_IMP_COPLANAR` + `p25m_coplanar_hull_null`, `¬(π<a)` via
  `CONVEX_HULL_4_SUBSET_AFF_GE_2_2` + `p25rpi_affGe22_subset_wedgeGe` +
  `WEDGE_GE_ALMOST_DISJOINT` + `NULLSET_AFF_2_1`.  The only missing input is
  the hull equality `mcell4 V ul = hull {u0,u1,f i,f(i+1)}` (`MCELL4_FI`).
- `MCELL4_FI`'s **proof value** is tainted: `MCELL4_FI_EL` → `LEAF_IN_WEDGE_GE`
  → `LEAF_RANK_ONTO` → `MCELL4_LEAF_S_LEAF` → `HDTFNFZ`/`LEPJBDJ`; `LEPJBDJ`
  contains the `k=2,3` `sorry` branches (PA11:365,401) and `LEPJBDJ_0`
  (PA11:418).  `#print axioms` confirms `sorryAx` on `LEPJBDJ`/`HDTFNFZ`.
- `WEDGE_GE_ALMOST_DISJOINT` (PA18:1228) is a bare sorry; PA24's proved twin
  `WEDGE_GE_ALMOST_DISJOINT_p24` is clean and importable (no name collisions,
  no cycle), but that alone does not unlock the target.
- Closing this needs a clean k4 `LEPJBDJ` specialization **and** a clean
  `CFFONNL`/`MCELL4_LEAF_S_LEAF` (the latter currently consumes
  `EDGEX_SUBSET_MCELL`/`BumpP4.EDGE_IMP_K2`, both value-tainted), i.e. a
  multi-lane repair, not a lane-sized fill.

### 2. `MCELL4_DIHX_AZIM` (PA25:3311) — BLOCKED (no edit)
- Consumes target 1 (open) and the `dihX`/cellParamsD kit.
- PA20 `DIHX_DIH_Y_lemma` (:1177) is reachable but value-tainted (`#print
  axioms` shows `sorryAx`); its `(u0,u1)` slot needs `p20k_dihX_m4` →
  `HDTFNFZ`/`LEPJBDJ` (tainted).  Doing it in-lane would need a clean k4
  `V ∩ mcell4` lemma plus the cellParamsD analysis (~250 lines), on top of T1.

### 3. `MCELL4_REPARAM` (PA25:3360) — **CLOSED**
- Proof: 1 line in the target body
  (`exact p25r_mcell4_reparam V ul vl hp hs hc hs' hl hnn hb`) + 224 lines of
  private kit (`p25r_*`, inserted immediately before the theorem).
- Structure: `mcell4` equality is pure `setOfList`/`hl` rewriting (non-null
  forces `hl ul < √2`, and `hl`/`convexHull` respect the equal point set);
  `barV V 3 vl` is `QZKSYKG1` at `k=4` (clean) applied to a **constructively
  built** index permutation `p` (`List.idxOf`, identity above index 3).
  `LEFT_ACTION_LIST_3_EXISTS` (PA15, sorried) is not used.
- Axioms: `[propext, Classical.choice, Quot.sound]` (both `#print axioms` and
  `#valax3`; see above).  Zero new sources; no tainted declaration on the
  call graph (`QZKSYKG1`/`RVFXZBU_p14`/`YIFVQDV_1`/`CARD_SET_OF_LIST...`).
- Build: `nice -n 19 lake build Kepler.Text.PackingAuto25` — EXIT=0,
  "Build completed successfully (8711 jobs)".  Log: `pa25r_build_final.log`.
  (Wall time not instrumented; the coordinator's memory-pressure hold started
  after this build, so it was not re-timed/re-run.)
- Reproduction:
  ```
  cd /tmp/p4p7/lean
  export PATH="$HOME/.elan/bin:$PATH"
  nice -n 19 lake build Kepler.Text.PackingAuto25      # EXIT=0
  nice -n 19 lake env lean /tmp/pa25r_final_probe.lean # see raw log
  ```
  (the probe must be re-run outside the memory-pressure window).

### 4. `MCELL4_GG` (PA25:3369) — BLOCKED (no edit)
- HOL proof is exactly "the qualifying set is the singleton `{X}`"; the
  `⊆ {X}` direction is `MCELL4_FULL_WEDGE` (PA25:3348, bare `sorry`), which in
  turn consumes open `MCELL2_DIHX_POS`/`MCELL3_DIHX_POS` (PA25:2452/2594) and
  `LEAF_RANK_REUHADY`.  No debt-free route in the tree.

## Counts

- Bare `  sorry` bodies: 83 → 82 (one removed: `MCELL4_REPARAM`).
- Tracked files modified: only `lean/Kepler/Text/PackingAuto25.lean`
  (`git status --porcelain` = `M lean/Kepler/Text/PackingAuto25.lean`).

## Snapshot contents

- `PackingAuto25.lean` — final lane file.
- `pa25r_lane.diff` — full `git diff` (+225/−1).
- `pa25r_build_final.log` — final build (EXIT=0, 8711 jobs).
- `pa25r_final_probe.lean` / `.log` — `#print axioms` + `#valax3` raw output.
- `ingredient_probe{1,2,3,24}.log`, `ingredient_api.log` — Phase-0 probes
  (clean/tainted classification; PA24 twin cleanliness; list-API signatures).
- `SCOUT.md`, `PROGRESS.md`, `MD5SUMS`.
