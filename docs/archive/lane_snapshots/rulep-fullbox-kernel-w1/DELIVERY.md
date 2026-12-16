# DELIVERY — rulep-fullbox-kernel-w1

- Lane: `rulep-fullbox-kernel-w1`, orchestrator ZCode main session, 2026-11-16 → 2026-11-18.
- Workspace: `/tmp/rulep-fullbox-kernel-w1` (pool copy; main repo untouched).
- Snapshot: `~/c17_backup/lane_snapshots/rulep-fullbox-kernel-w1`.
- Orders: `ORDERS.md` (TSKAJXY full box, remaining 5,212 leaves).
- No commit / no push / no `lake build` / no `auto_gate` / no map / no root build.
  Main repo `git status --porcelain` = empty (checked during the run).

## 1. Result

| stage | result |
|---|---|
| Preflight (old leaf 0, famA A10_0, family B regression 4471) | 3 / 3 PASS |
| Phase 1 kernel replay (Rule P @ 4096) | **5,212 / 5,212 PASS, 0 FAIL, 0 not attempted** |
| `_check` axioms (5,212 / 5,212) | `[propext, Quot.sound]` |
| `_pos` axioms (5,212 / 5,212) | `[propext, Classical.choice, Quot.sound]` |
| per-block axiom probe (350 blocks, 5,212 theorem pairs) | all PASS, 0 mismatch |
| `sorryAx` / `error:` in any leaf log | 0 / 0 (5,212 logs scanned) |
| new `axiom` / `sorry` / `admit` / `native_decide` | 0 |
| checkpoints | `DONE/` 5,212, `PROBED/` 5,212, `FAILED/` 0 |

Breakdown: 5,012 old leaves (`rulep-fullbox-prescan-w1/modules`) + 200 family A
subleaves (`famsplit-w1/modules`). Family B (1,400 leaves) was carried over from
`rulep-replay-w2` and is **not** recompiled: its 1,400 oleans were re-verified
byte-identical against w2's `SUMMARY.tsv` hashes (0 mismatch). Pool total: 6,612 leaf oleans.

## 2. Cost (measured, not estimated)

- kernel compile wall: **42.59 h** (sum of per-leaf `lean` wall; 29.42 s/leaf mean,
  P50 27 s, P95 43 s, min 25 s, max 77 s).
- axiom probe wall: **0.36 h** over 350 blocks.
- lane wall, first launcher to final report: **50.07 h** (includes harness restarts
  every ~60–65 min, co-resident lean waits, one 18 min `e2e_reach_map` run, and the
  final retry block).
- max RSS: **10,202,644,480 bytes = 9.502 GiB**; mean 9.402 GiB over 5,212 leaves
  (macOS `/usr/bin/time -l`). Under the 20 GiB envelope at all times.
- olean size: 1,259.5 MB over 5,212 new oleans (241.7 KB/leaf mean).
- pool on disk: 1.6 GB (1,695.3 MB real bytes + 30,653 symlink-farm entries adding no bytes).
- strictly one lean for this lane; guardrail at every acquire: `/tmp/lean_global_lock`
  held, lean count ≤ 2, existing lean RSS + 9.6 GiB reserve ≤ 20 GiB, pressure < 2;
  `nice -n 19`; 2400 s per-leaf alarm.

## 3. Artifacts

| file | content |
|---|---|
| `SUMMARY.tsv` | 5,213 lines = header + **5,212 rows** (tag, kind, module, rc, wall, rss, check_ax, pos_ax, status, note, olean sha256, olean bytes, src sha256, completed_at); all status = PASS |
| `KERNEL_REPLAY.md` | PASS/FAIL, preflight, cost, RSS, pool size, 6,612-leaf catalogue |
| `LEAVES_6612.tsv` | 6,613 lines = header + 6,612 leaves (tag/family/module/source lane/olean sha/size/status) |
| `MANIFEST.sha256` | 13,573 lines: 5,212 sources + 5,212 oleans (this lane), 1,400 sources + 1,400 oleans (family B), 349 probe files |
| `DONE/`, `PROBED/`, `FAILED/` | 5,212 compile checkpoints, 5,212 probe checkpoints, 0 failures |
| `PROBES.tsv` | 5,212 probe rows, all PASS |
| `blocks.tsv` | 350 blocks ledger (per-block attempted/compiled/pass/fail/wall/probe wall) |
| `logs/` | 5,212 per-leaf compile logs + probe logs in `probes/` |
| `GUARD_WAITS.log` | guardrail waits (co-resident lean RSS) |
| `FAILED_NOTE.log` | the two transient external kills and their retry |
| `GLOBAL_LEAN_NOTE.log` | cross-lane lean observations |
| `scripts/` | `next_chunk.py`, `run_campaign.sh`, `poll.sh`, `make_deliverables.py`, `leanpath.txt` |
| `HANDOFF.md` | resumable state machine (kept current through the run) |

## 4. Method (reproduction)

1. `cp -a /tmp/rulep-replay-w1/pool /tmp/rulep-fullbox-kernel-w1/pool`; verify the
   1,400 family-B oleans against w2 `SUMMARY.tsv`.
2. Stage the 5,012 + 200 source modules into `$POOL/Kepler/Interval/Cases/`.
3. Per leaf, strictly one lean:
   `env LEAN_PATH="$POOL:<main LEAN_PATH>" nice -n 19 lean -R "$POOL" -o "$POOL/Kepler/Interval/Cases/<Mod>.olean" <src>`.
4. Block of 15 leaves, then an axiom probe importing the block's modules and
   `#print axioms` for every `_check` and `_pos`; a leaf counts as PASS only when
   compile rc = 0, no `error:`/`sorryAx`, in-log axioms match, and the block probe matches.
5. Checkpoints per leaf (`DONE/`), probe checkpoints (`PROBED/`); the campaign is
   fully resumable and survived ~47 harness kills with zero loss.
6. Interfaces only: no changes to certtm, checkers, statements, certificates, or the repo.

## 5. Notes / deviations

- Two leaves were killed by an external signal, not by the proof:
  tag 1298 (rc=143 SIGTERM, 22 s in, 2026-11-16 18:12) and tag 2680 (rc=137 SIGKILL,
  23 s in, 2026-11-17 06:03). Both were recorded in `FAILED/` and retried at the end;
  both PASS in 27 s with standard axioms. Final `FAILED/` is empty.
- Coordinator ruling 2026-11-16 13:20 allowed a second sanctioned lean lane
  (`ztgmain-w1`); this lane never exceeded one lean and always respected the ≤2 leans /
  ≤20 GiB / pressure<2 envelope. `ixpotpa-poly-w1` appeared intermittently later;
  observations are in `GLOBAL_LEAN_NOTE.log` / `GUARD_WAITS.log`.
- Harness kills managed background tasks at ~60–65 min; 47 relaunches, all lossless
  (checkpoint = `PROBED/`). No long single call was used.
- Final assembly (`packIneqTskXLLIPLS_of_hull`) is out of scope per ORDERS §4.

## 6. Consumer recipe

```
POOL=/tmp/rulep-fullbox-kernel-w1/pool
LEAN_PATH="$POOL:$(cat scripts/leanpath.txt)"
```

All 6,612 modules import as `Kepler.Interval.Cases.TskXLLIPLSAtan1PLeaf<idx>` /
`...PFamA<idx>H<half>`; theorems are
`tskaJXY_xllipls_p_leaf<tag>_check` and `tskaJXY_xllipls_p_leaf<tag>_pos`
(root namespace), with `<tag>` = leaf index or `A<parent>_<half>`.
