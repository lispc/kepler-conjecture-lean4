# DELIVERY — rulep-replay-w2 (takeover of rulep-replay-w1)

- Lane: `rulep-replay-w2`, orchestrator ZCode main session, 2026-11-15/16.
- Workspace: `/tmp/rulep-replay-w1` (linked git worktree, HEAD `7f9ce6df`,
  reused unchanged; main repo `kepler-conjecture-lean4` HEAD `218c6d79`).
- Snapshot: `~/c17_backup/lane_snapshots/rulep-replay-w1`
  (all w1 artifacts preserved) + this w2 snapshot for the paperwork.
- Orders: `rulep-replay-w2/ORDERS.md`. No new worktree, no new pool.

## 1. Result

| stage | result |
|---|---|
| Phase 0 prescan (Rule P @ rung 4096, in-process oracle) | **1,400 / 1,400 PASS, 0 FAIL** |
| Phase 1 kernel replay (strictly 1 lean, pool farm) | **1,400 / 1,400 PASS, 0 FAIL, 0 not attempted** |
| Axioms, every `..._check` (1,400/1,400) | `[propext, Quot.sound]` |
| Axioms, every `..._pos` (1,400/1,400) | `[propext, Classical.choice, Quot.sound]` |
| `sorryAx` / `error:` in any leaf log | 0 / 0 (farm marks any occurrence FAIL; none) |
| New `axiom`/`sorry`/`admit`/`native_decide` | 0 |
| Checkpoints | `DONE/` 1,400, `FAILED/` 0, `prescan_done/` 1,400 |

The kernel leaf proofs are `decide +kernel` on `checkPosTMHullP`; the
`_pos` corollaries go through `checkPosTMHullP_sound`. Nothing was added to
the trust base by this lane beyond the leaf oleans themselves.

## 2. Cost (measured, not estimated)

- prescan: **4.81 h** total over 1,400 leaves (12.38 s/leaf mean, P50 11.84,
  P95 13.42; gen 2.39 h + oracle verify 2.39 h).
- kernel: **10.97 h** total (28.21 s/leaf mean, P50 28 s, P95 30 s,
  min 26 s, max 40 s), one `lean` at a time.
- campaign wall: **15.78 h** (stages serial; also the CPU-time bound).
- kernel max RSS: **9.620 GiB** (mean 9.581 GiB), macOS `/usr/bin/time -l`.
- w2 takeover span: 15:27 → 05:33 = **14.1 h** (790 prescan ~2.9 h,
  1,397 kernel ~11.1 h), well inside the 24 h stop-loss.
- w1+w2 campaign span: 2026-11-15 12:52:51 → 2026-11-16 05:32:13.

## 3. Execution (chunked, checkpoint-diff driven)

`--limit N` truncates the index before skipping done leaves, so it cannot
resume. Every block was selected by diffing `b/familyB.idx` against the
checkpoint dir (`rulep-replay-w2/next_chunk.py`), then run by `--only`:

- prescan: 27 invocations = 26 × 30 leaves + 1 × 10 (≈ 5.9 min each);
- kernel: 94 invocations = 1 × 12 + 92 × 15 + 1 × 5 (≈ 7 min each);
- undone recomputed after every block; `STATUS.md` overwritten each block;
- no single tool call ran the batch; no call approached the 10 min cap.

## 4. Artifacts (w1 snapshot unless stated)

| file | content |
|---|---|
| `W2_TAKEOVER.md` | w1 checkpoint state, hashes, protocol, chunk sizing |
| `REPLAY.md` | PASS/FAIL, cost, P50/P95, maxRSS, pool size, method, axioms |
| `SUMMARY.tsv` | 1,401 lines = header + 1,400 rows (idx, rc, wall, rss, check_ax, pos_ax, status, note, olean sha, src sha) |
| `PRESCAN.tsv` | 1,401 lines = header + 1,400 rows (lb/salv/certs/gen/verify/wall/rss) |
| `MANIFEST.sha256` | 2,802 lines = 1,400 src + 1,400 olean + CertTM + TskXLLIPLSAtan1Base |
| `IMPORT_TEMPLATE.lean` | 1,400 unique `import Kepler.Interval.Cases.TskXLLIPLSAtan1PLeaf<idx>` lines |
| `POOL.md` | pool path, composition, rebuild/consume recipe, assembly caveat |
| `logs/` | `farm_progress.log` (1 line/leaf) + per-leaf `leaf<idx>.log` with the `#print axioms` output |
| `prescan_logs/` | 1,400 per-leaf prescan logs |
| `DONE/`, `FAILED/`, `prescan_done/` | checkpoints (1,400 / 0 / 1,400) |
| `PRESCAN_COMPLETE` | `all 1400 PASS at 2026-11-15 18:22:51` |
| w2 `w2_probe.lean`, `next_chunk.py`, `status.py`, `w1_script_hashes.txt` | probe + helper scripts + provenance |

Campaign pool: `/tmp/rulep-replay-w1/pool` (374 MB: 1,400 real src +
1,400 real oleans 369.8 MB, 30,653 zero-byte symlinks to the main pool).
Note `/tmp` is ephemeral; the oleans are reproducible from
`prescan_mods/` + `replay_farm.sh`, and their hashes are pinned in
`MANIFEST.sha256`.

## 5. Verification performed

1. `SUMMARY.tsv`: 1,400 rows, 1,400 unique idx, all `rc=0`, `attempts=1`,
   `status=PASS`; `check_ax` and `pos_ax` exactly the two expected sets
   (1,400/1,400 each).
2. `MANIFEST.sha256` vs `SUMMARY.tsv` hashes: **0 src mismatches,
   0 olean mismatches** (2,802 entries).
3. `IMPORT_TEMPLATE.lean`: 1,400 imports, unique, set == `familyB.idx`.
4. All 1,400 leaf oleans are real files (no symlink), all present with srcs;
   spot-check src == `prescan_mods` module (5/5 byte-identical).
5. End-to-end consumer probe on w2-built oleans 4496 / 5866 / 6472
   (import + `#print axioms`, 3.25 s, 5.48 GB RSS): six axiom lines exactly
   as tabulated above; `#check ..._pos` shows the expected statement.
6. `pgrep -x lean` = 0 and no `/tmp/lean_global_lock` at close; main repo
   `git status --porcelain` empty (tracked files untouched; worktree shows
   only untracked lane dirs `gen/ pool/ prescan_mods/ prescan_out/ w2_probe.lean`).

## 6. Discipline notes

- Strictly one `lean`: every compile went through `replay_farm.sh`
  (`pgrep -x lean` = 0, `mkdir /tmp/lean_global_lock`, re-check, `nice -n 19`,
  2400 s alarm, `rmdir`). No `lake build`, no `auto_gate.sh`, no maps, no root.
- No commit/push; no certtm/checker/statement changes.
- Script change (documented): `scripts/make_report.py` had a units bug from
  w1 (`bytes / 2^20` labelled GB → reported "9850.69 GB"). w2 fixed the
  conversion to GiB, added campaign-wall and real-file pool-size lines, and
  added a generator note; measured data untouched.
  Hash before `8cd16d90…` → after `7b7009309252128c3b488996aa1eb8728ff2a935220085ace4d356aa192dfbd1`.
  `prescan.py` and `replay_farm.sh` were **not** modified (hashes in
  `W2_TAKEOVER.md` §2 still match).
- `rss_kb` column in `SUMMARY.tsv` stores **bytes** (w1 column label);
  the report and all prose use GiB.

## 7. Next step (orchestrator)

1. Assembly: consume `IMPORT_TEMPLATE.lean` together with the prior
   full-box campaign's 5,012 leaf imports (this pool holds only these 1,400),
   using this pool + the main pool; then run `#print axioms` on the
   assembled `the_kepler_conjecture_e2e`.
2. If a durable pool is wanted, copy `/tmp/rulep-replay-w1/pool/Kepler/Interval/Cases/*.olean`
   before `/tmp` is cleared; `MANIFEST.sha256` is the acceptance list.
3. Return the lane to idle; no further kernel work is queued here.
