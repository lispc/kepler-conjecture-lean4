# DELIVERY — olean-recovery-2w-w1

State: **COMPLETE** (2026-11-23 13:53 CST). Closure missing = 0; Final-closure
missing = 0; root-face probe runs and reproduces the documented 589 shape.

## Start

- 2026-11-23 ~07:40 CST, repo HEAD `aef71422`.
- Closure (`Kepler/Assembly` + `Kepler/NliBanks27`, NliBanks22–27 from the
  `cell3-wt2a-prod-w1/src` snapshot): **8,868** modules; main-pool regular-file
  oleans **7,837**; **missing 1,031** = `1,332 (2026-11-22 scan) − 301 (Phase-D
  install)`. Stable rescan matched 1,031 exactly (early scans saw 2–3 transient
  extras caused by another lane's `lake build`).

## Final state

- **Closure: 8,868 / present 8,868 / missing 0** (`rescan_final.log`).
- **Final closure: 8,869 / present 8,869 / missing 0** (`final_gap_final.log`).
- Main pool: **9,048** regular-file `.olean` under `Kepler/`; **0** olean symlinks.
- Repo: tracked changes **0**; untracked **37**, all pre-existing at lane start
  (`.DS_Store` + 36 `lean/Kepler/Interval/Cases/Iys*` files from another lane).
  This lane created no repo files.
- Lean processes/slots at end: 0 / 0.

## Built

- Scheduler-compiled unique modules with rc=0: **1,029** (`progress.tsv`).
- Manually compiled (repo path/import defect D1, staged copy of tracked source):
  **1** (`Kepler.Text.Reduction3ElementsOfListNtrans`, not in the 1,031 worklist).
- Audited prebuilt restores (missing oleans from `goodlist-w4`, see below): **3**
  (`Kepler.Graphs.CertPent`, `CertHex`, `TopReplayHex`).
- Total new genuine oleans delivered: **1,033**.
- **Not counted**: the 301 Phase-D oleans installed 2026-11-23 07:25.

Families built: Graphs assembly/shard residue (all), Interval 19+ cases (up to
~32 min each, `C6096597438b/Shard1` 1,912 s), Text and Text.TameSpine (the bulk).
Hardest single builds: `TopReplayPentShardS013` 719.9 s / 22.17 GB,
`C6096597438b/Shard1` 1,911.9 s / 10.88 GB.

## Remaining

**0** in the lane's scope (`empty_missing_final.txt`). The only remaining root-face
debt is the documented 49 in-cone `sorry` / `sorryAx` (AGENTS §1), untouched here.

## Failures

`failures.tsv` has 7 historical rows; **all resolved, 0 deferred at end**:

- `Kepler/Graphs/CertPent` — cross-world instance-name blocker; resolved by the
  audited prebuilt restore (`SHARD_WORLD_BLOCKER.md`).
- `NliQitnpea`, `PackingAuto23`, `LocalAuto2`, `ClosedSyKit`, `LocalAuto8` — all
  `PackingAuto13.olean does not exist`: another lane's `lake build` transiently
  unlinked/rewrote the dependency; classified TRANSIENT, retried after cooldown, all
  built successfully.
- `TameSpine/Reduction3HbridgeElim` — dependency `Kepler.Text.Reduction3ElementsOfListNtrans`
  had no olean (repo defect D1); staged compile supplied it, consumer then built rc=0.
- 1 planned stop-loss kill (`PackingAuto22` at 29 GB total lean RSS) — retried and built.

## Root-face verdict (raw, verbatim source: `logs/acceptance_main/`)

```
== acceptance replay ==  (pool = main pool)
present: Kepler/Final.olean
present: Kepler/Assembly.olean
present: Kepler/Graphs/CertTri.olean
RC=0
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, sorryAx,
 Classical.choice, Quot.sound, Kepler.Graphs.hex_shard_100... , ...
 Kepler.Graphs.tri_shard_4._native.native_decide.ax_1_1]

axioms_printed=589 unique=589
std_present=['Classical.choice', 'Quot.sound', 'propext']
npresent_585=585/585
sorryAx=True
UNEXPECTED_AXIOMS: ['sorryAx']
RESULT=FAIL
```

Interpretation: the probe now **loads and prints** (before this lane: BLOCKED, first
missing `Kepler.Graphs`). The axiom set is exactly the AGENTS §1 baseline
**589 = 585 native_decide axioms + standard three + sorryAx**; all 585 trust-base
names are present exactly once and there is no unexpected axiom other than `sorryAx`.
The harness's `RESULT=FAIL` is solely the `sorryAx` entry, i.e. the 49 documented
in-cone sorries — not a recovery gap. Closing those is outside this lane's charter.

## Throughput / budget

- First build 07:48:05 → last build 13:53:05 = **6 h 05 m** wall.
- 1,030 compiled modules / 6.08 h ≈ **169 modules/h** (2 workers), plus 3 restores.
- The platform stops background tasks after ~1 h; the scheduler was restarted
  idempotently 13 times (each rescan skips present oleans; no double-compiles, no
  lost ledgers). Estimated 7–11 days in the dispatch was superseded by measured
  throughput (most Text modules compile in 3–35 s; the old 3.6/h estimate reflected
  shard-heavy modules).

## Key findings (details in linked files)

1. **`SHARD_WORLD_BLOCKER.md`** — the pool mixes `instInhabitedGraph` (canonical,
   300 Phase-D shards) and `instInhabitedGraph_lean` (old-root chain, 360 oleans).
   `CertPent`/`CertHex` need shards from both worlds and cannot be elaborated from
   source under either single world (proved both ways). Resolved by restoring three
   source-identical canonical prebuilts from `lane_snapshots/goodlist-w4` (SHA +
   source identity + full axiom audit: `same_2` 198 pent axioms, `same_3` 290 hex
   axioms, both = trust-base subsets + standard three, no sorryAx). Residual
   mixed-world debt and permanent-fix options are documented; no source/trust-base
   changes were made.
2. **`REPO_DEFECTS.md` D1** — `Reduction3ElementsOfListNtrans` is tracked at
   `lean/Kepler/Text/TameSpine/...` but imported as `Kepler.Text.Reduction3ElementsOfListNtrans`
   (no such source). Compiled from a staged byte-identical copy under the imported
   module name; audited standard three. Recommend an SF/ERRATA source fix.
3. Transient-race handling: another lane's `lake build` rewrites Text/Interval oleans
   in the shared pool; the scheduler classifies `object file ... does not exist` as
   TRANSIENT (4 retries, 120 s cooldown) instead of a genuine failure.

## Evidence index

`REPORT.md` (method/differences), `SHARD_WORLD_BLOCKER.md`, `REPO_DEFECTS.md`,
`worklist.tsv`, `progress.tsv`, `measurements.csv`, `failures.tsv`,
`staged_modules.tsv`, `restore_goodlist_w4/` (SHA256SUMS + source identity),
`probe_samples.tsv`, `logs/` (per-module logs + scheduler + acceptance),
`STATUS.md`, `empty_missing_final.txt`, `discipline_evidence.txt`,
`event_counts.txt`, `leaked_slot_evidence.txt`, `MANIFEST.sha256`.
