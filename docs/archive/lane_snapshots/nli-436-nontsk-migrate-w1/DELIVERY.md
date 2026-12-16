# DELIVERY — lane `nli-436-nontsk-migrate-w1` (NLI cone 4.36, non-Tsk part)

Lane `/tmp/nli-436-nontsk-migrate-w1`, snapshot
`~/c17_backup/lane_snapshots/nli-436-nontsk-migrate-w1/`.  User mandate
(2026-11-30):「4.36 迁移：你先启动非 tsk 的部分。tsk 要么我们优化别的办法，要么最后做」.
Lean **4.36.0** (`611c117bfa`), Mathlib **`fc4f59e577fe`**.  Main repo HEAD
`a88dadbf` — tracked files untouched, `.lake` untouched, no commit, no push.
One Lean at a time (`nice -n 19`, island `lean -o`, `-M 24576 -j 1
--threads=1`, guard `GUARD_LEAN_MAX=1`), copy pool (0 symlink).

## 0. Verdict in one table

| item | result |
|---|---|
| Phase 0 (static extraction, `PLAN.md` + `NONTSK_BUILD_MAP.md`) | **330 non-Tsk NEED modules / 805,607 lines** out of the 9,163-module NLI cone; 0 Tsk modules reached; every direct Kepler dep resolves to a reused 4.36 olean or an in-target module |
| Phase 1 (island builds) | **237/237 of the feasible set rc=0, 0 errors** = 232 `Text.TaylorSecond` + `W1DCAssemblyFinal` + `CQITNPEAx3725403817` + `TopBoundsHexShardS000` + `TopBoundsHex` + `CertHex`; total 11,672 s Lean time (3.24 h), max RSS 7.89 GB |
| Score against the 330 | **237 built / 93 not attempted**; the 93 are the measured wall (below) |
| Phase 2 (declaration gate, non-Tsk only) | `Kepler.NonTskGate.wt1_bank` and `Kepler.NonTskGate.cqitnpea_pos` = **`[propext, Classical.choice, Quot.sound]`**, no `sorryAx` (island probe, no Tsk stub) |
| Proof changes | **one proof-only port**: `CQITNPEAx3725403817.lean` two `by decide` → `by decide +kernel` (`patch.diff`, `git apply --check` PASS).  Statements/definitions/imports untouched |
| `maxRecDepth` raised | **no** (the file already carries `set_option maxRecDepth 1000000`; the fix does not touch it) |
| Stop-loss (450 hand-written lines / 3 stalls) | not approached: **2 hand-written lines**, 0 structural stalls |

## 1. The main finding: the non-Tsk part has its own ≈100 h wall

`MIGRATION_MAP.md` (previous lane) estimated the non-Tsk subtree at ≈5–9 h by
applying the W1DC "55–67 s/box" figure to the 87 `Graphs.CertShards` modules.
The map's own census data says otherwise, and this lane confirms it:

| measured evidence | value |
|---|---|
| `Graphs.CertShards.QuadR.K000` (census 2026-11-27) | **4,478.36 s**, rc=0, 75.5e12 instructions |
| `Graphs.CertShards.QuadR.K001` (this lane, re-measured) | see `GATE.md` §5 (same order of magnitude) |
| `Graphs.CertShards.HexR.K001` (census) | 2,216.29 s |
| `Graphs.CertShards.PentR.K001` (census) | >4,800 s, BUDGET_CAP |
| census R-family estimate, 360 modules | **≈222–450 h** |

All **87** `CertShards` modules in the non-Tsk target are R-family
(`8 PentR3.K002–K009` + `79 QuadR.K001–K079`), i.e. `native_decide` replay
shards over the worklist closure.  Their measured/estimated cost is
**≈54–109 h**, more than the whole Tsk family (5,934 modules ≈48 h).  The
remaining chain `CertQuad → TameClassification → Kepler.Graphs` cannot be
completed without them, and `CertPent` additionally needs
`TopReplayPentShardS013` (**25.77 GB peak**, above the global ≤24 GB guard) plus
the 8 `PentR3` shards.

⇒ **A correct statement of what the NLI cone still needs in 4.36** is: Tsk
5,934 (≈48 h) **and** Graphs 93 (≈105 h + one >24 GB window), not "only Tsk".

What this lane does prove is that the feasible 237 modules are 4.36-clean with
exactly one proof-only fix, and that the `Nli.lean` non-Tsk imports
`W1DCAssemblyFinal` and `CQITNPEAx3725403817` are 4.36-standard-three today.

## 2. What was built (237 modules)

| batch | modules | Lean wall | max RSS | axioms |
|---|---:|---:|---:|---|
| A: `Text.TaylorSecond.*` (232) + `Nli.Banks.Cell3.W1DCAssemblyFinal` | 233 | 11,630.6 s (3.23 h) | 7.89 GB | per-module in-source `#print axioms` = standard three; `wt1_hcore`/`wt1_bank` standard three |
| B: `Interval.Cases.CQITNPEAx3725403817` (patched `decide +kernel`) | 1 | 8.07 s | 6.21 GB | `CQITNPEAx3725403817_pos` standard three |
| C: `Graphs.TopBoundsHexShardS000`, `TopBoundsHex`, `CertHex` | 3 | 1.54 + 1.28 + 2.96 s | 1.88 GB | `topBoundsHexS000`/`topBoundsHexAll` = `[propext]` (kernel `decide`, no native axiom) |
| D: `Graphs.CertShards.QuadR.K001` (wall measurement) | 1 | see `GATE.md` §5 | 1.6 GB | — |

All module-level RC/wall/RSS rows: `logs/batch_a_summary.tsv`,
`logs/batch_b_patched_summary.tsv`, `logs/batch_c_summary.tsv`,
`logs/probe_quadr_summary.tsv`.

## 3. The 93 modules not attempted (the wall)

| group | modules | measured basis |
|---|---:|---|
| `Graphs.CertShards.QuadR.K001-K079` | 79 | 4,478 s for `K000` (census) + this lane's `K001` (same order) ⇒ ≈98 h |
| `Graphs.CertShards.PentR3.K002-K009` | 8 | R-family; `PentR.K001` >4,800 s |
| `Graphs.TopReplayPentShardS013` | 1 | 25.77 GB peak > 24 GB guard (user-held) |
| `Graphs.TopReplayPent`, `CertPent` | 2 | depend on the above |
| `Graphs.CertQuad`, `TameClassification`, `Kepler.Graphs` | 3 | depend on the 79 `QuadR` (and `CertPent` chain) |

Exact list: `work/reconcile.tsv` rows with `MISSING`, or
`work/nontsk_targets.tsv` minus the 237 built names.  This is a **budget/trust-
base replay** boundary per `AGENTS.md` §7.2, not a mathematical NO-GO and not a
proof-migration failure.

## 4. Proof changes

```
patch.diff (19 lines, relative to a88dadbf; both sides a/lean/... b/lean/...)
  Kepler/Interval/Cases/CQITNPEAx3725403817.lean
    -  ... := by decide          (arctanT1Box, line 129)
    +  ... := by decide +kernel
    -  ... := by decide          (halfPiBox, line 135)
    +  ... := by decide +kernel
```

Why: in 4.36 the `decide` **elaborator** hits `maximum recursion depth` on
`arctanPoint ⟨115,-13⟩ 24 (-40)` even with the landed `maxRecDepth 1000000`;
the repo-standard `decide +kernel` (`GoodListShard*`, 7,403 files) makes the
**kernel** do the reduction, which succeeds in 8.07 s.  `decide +kernel` also
does **not** add a `native_decide` axiom: the probe prints
`[propext, Classical.choice, Quot.sound]`.  This is proof-only (tactic form),
no statement/def/import change, no option raise.  `git apply --check` PASS.

## 5. Gates

All `#print axioms` verbatim output and per-module numbers are in `GATE.md`;
repo hygiene (git status 0, `.lake` zero-write, 0 symlink, no `maxRecDepth`
change) is in `GATE.md` §7.

## 6. Files

```
PLAN.md                     Phase 0 plan (written before the builds; §5 outcome appended)
NONTSK_BUILD_MAP.md         extraction, cost model, batches, the 93-module wall
DELIVERY.md                 this file
GATE.md                     verbatim axiom output, per-batch numbers, hygiene checks
patch.diff                  the CQITNPEA proof-only 4.36 port (19 lines)
src/Kepler/Interval/Cases/CQITNPEAx3725403817.lean   patched copy used for the build
gate/NonTskGate.lean        the non-Tsk declaration probe (compiled; axioms printed)
gate/out/                   probe output (verbatim)
scripts/phase0.py           closure extraction from migration_map.tsv (zero Lean)
scripts/reconcile.py        built-vs-target reconciliation
scripts/build.sh            island builder (guard, orphan check, resumable)
scripts/gate.sh             island probe compiler
scripts/sync_snapshot.sh    snapshot syncer (excludes pool/)
work/phase0_stats.txt       Phase 0 numbers
work/nontsk_targets.tsv     the 330 modules (lines, stratum, census, deps, source)
work/nontsk_order.tsv       topological order (330)
work/order_a/b/c*.tsv       batch orders (incl. the patched CQITNPEA source path)
work/reconcile.tsv          330 rows: BUILT 237 / MISSING 93
work/missing_with_unmet_deps.tsv   the 93 + their unmet deps
logs/                       every compile log + summary TSVs + driver output
SHA256SUMS                  sha256 of everything above (0 symlink)
```

`pool/` (3.5 GB copy of the previous lane's `poolm` + this lane's 238 new
oleans) is not snapshotted; the recipe is
`rsync -a /tmp/nli-cone-436-migrate-w1/poolm/Kepler/ pool/Kepler/` then rerun
`scripts/build.sh` on `work/order_a.tsv`, `work/order_b_patched.tsv`,
`work/order_c.tsv`.

---

## 7. Post-hoc re-scope (2026-11-30, coordinator message) — banks phase + ERRATA

### 7.1 ERRATA to §1 above

- **"non-Tsk ≈105 h wall" is WRONG.**  The 87 R-family shard replays cost
  **≈4–8 h** with the orchestrator's precompile route (13.889× measured on 580
  shards, `docs/priority-queue.md` §8 `9d5398e1`), not the 54–109 h the census
  per-module numbers extrapolate to.  The per-module measurements stand; the
  total did not.  (Also: those shards are owned by `shard-precompile-436-w2`.)
- **The Graphs branch is no longer in the NEED set.**  `f1702294` removed the
  dangling `import Kepler.Graphs` from `Nli.lean` (the shard tree's only entry
  is the `Kepler/Graphs.lean` aggregator; `Nli.lean` names no `Kepler.Graphs.*`
  declaration).  The 93 Graphs modules this lane reported are **auxiliary**,
  not blocking.  The 3 feasible ones (S000/TopBoundsHex/CertHex) are built and
  gated; ignore the rest for Nli.lean.
- **The current HEAD grew the target by 65 modules** (Wt0W 57, C4717/C8405 6,
  TskPrelude 1, NliKcblrqcSplit 1) after the previous map's base.  21 of them
  are built (§7.2); the Wt0W 44 are the single remaining non-Tsk blocker.

### 7.2 Banks phase — 14/14 rc=0 from source

Recompiled all 14 attainable `Nli.Banks.*` from current sources in the strict
island, dependency order (`work/order_banks.tsv`), `FORCE=1`:

```
rows 14, rc!=0 0, error lines 0, 13.6 min Lean wall, max peak RSS 7.22 GB
(per-module: logs/banks_verify_summary.tsv; NliBanks18 127.9 s,
 NliSqrt8 331.9 s, NliBanks2 201.3 s, rest ≤ 36 s)
```

The 14 recompiled oleans are **byte-identical** to the prior lanes' oleans
(manifest: `UPDATED 0`), which independently confirms the prior 4.36 pool was
genuine.  The 15th, `Nli.Banks.Tsk.PackIneqTskXLLIPLSClose`, needs
`Interval.Cases.TskXLLIPLS` (5,934-module Tsk family, user out-of-scope) —
**scoped UNRESOLVED, not attempted**.

### 7.3 The one remaining non-Tsk blocker — Wt0W, UNRESOLVED

`Nli.lean` imports `Kepler.Text.TaylorSecond.Wt0W.BankWt0W` (`dfa7d044`,
2026-11-30).  Of its 57 modules: 21 kits build rc=0; the 33 generated
`*Passes*.lean` files fail at default depth on every `P<k>leaf` wrapper (613
sites; `maximum recursion depth`), while the `P<k>pass` declarations and the
`by decide +kernel` checks in the same files succeed.  Five proof-only shapes
were tried and all fail (`GATE.md` §9): inline `@checkNLI2_sound`, `have`+`rw at`,
term-mode `▸`, ascription+`rwa`, and `attribute [irreducible]` on the pass
constants (4.36 rejects reducibility attributes on theorems).  **No source change made; the fix belongs
in the Wt0W generator** (emit the `sRoot` form / a term-mode `@` declaration,
or a separate `Eq`-transport lemma that never mentions the pass constant) or in
a user decision on depth.  `maxRecDepth` was not raised.

### 7.4 `Nli.lean` attempt and the exact remaining gap

```
Nli.lean:12: error: object file '…/Wt0W/BankWt0W.olean' … does not exist
```

Name-by-name check of all 48 direct imports: **exactly two** are missing —
`Wt0W.BankWt0W` (§7.3) and `Nli.Banks.Tsk.PackIneqTskXLLIPLSClose` (§7.2).
`gate/NliGate.lean` is prepared for the four foreground debts
(`nliOx3q1h`/`nliMainNonlinearTerminalV11`/`nliLpIneqs`/`nliKcblrqcIneqDef`);
it cannot run until those two imports exist.  The landed file still has **464**
`:= sorry` split sub-debts (HEAD `18ea9905`), so the expected gate shape is
4.32-identical (foreground `sorryAx` present; closed sub-debts standard three).

### 7.5 Olean manifest for pour-back

`work/olean_manifest.tsv`: 3,169 Kepler oleans in the lane pool =
**2,911 REUSED** (byte-identical to `poolm`) + **258 NEW** (this lane: 233
batch A + 1 patched CQITNPEA + 3 batch C + 21 batch D) + **0 UPDATED**.
The 14 recompiled banks are byte-identical to their prior oleans, hence
classified REUSED; they are still inside the "verified from source" set.
