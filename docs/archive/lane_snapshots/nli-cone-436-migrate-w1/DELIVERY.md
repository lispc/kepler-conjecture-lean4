# DELIVERY — lane `nli-cone-436-migrate-w1` (NLI cone → Lean 4.36)

Lane `/tmp/nli-cone-436-migrate-w1`, snapshot
`~/c17_backup/lane_snapshots/nli-cone-436-migrate-w1/`.  User mandate:
「NLI cone 4.36 migrate：做这个」 (2026-11-29).  Lean 4.36.0 (`611c117bfa`),
Mathlib `fc4f59e577fe`.  Main repo tracked files untouched (`git status
--porcelain` empty, HEAD `1b75eba1`).

## 0. Verdict

| phase | verdict |
|---|---|
| Phase 0 (plan, zero Lean) | **DONE** — `PLAN.md` written before the first Lean call; closure 9,163 modules / 2,293,844 lines; minimal closure 78 modules, 78/78 already had 4.36 oleans. |
| Phase 1a (strict rebuild of the 78-module minimal closure) | **GO** — 78/78 rc=0, 0 errors, 2,505.5 s, no source change (GATE.md §2). |
| Phase 1b (27 attainable `Kepler.Nli.*` modules) | **GO** — 27/27 rc=0, 1,043 s, **one proof-only fix** (`Gamma4VolY`, 6 sites, 19-line patch, standard three after fix) (GATE.md §3). |
| Phase 2 (RQWUDDU gate) | **GO at the declaration level; NO-GO at the file level.** `Kepler.Assembly.nliRestRQWUDDU` (same namespace / statement / proof term as the patched line) = `[propext, Classical.choice, Quot.sound]`, no `sorryAx`, strict 4.36 island (GATE.md §1). The real `Nli.lean` is **4 direct imports** from compiling; those subtrees are the remaining 6,265 modules / ≈55–60 CPU·h (GATE.md §4). |
| Phase 3 (resumable full-cone map) | **DONE** — `MIGRATION_MAP.md` + `work/migration_map.tsv` (9,163 rows: state / stratum / census / deps) + `work/closure_nli.tsv` + `work/order.tsv` + `work/order_1b_clean.tsv`. |

**No statement, no definition, no import of any tracked file was changed.**
Zero `axiom` / `sorry` / `admit` / `native_decide` added; no `maxRecDepth` /
`maxHeartbeats` raise; all Lean runs island `lean -o`, `nice -n 19`,
`-M 24576 -j 1 --threads=1`, guard-sourced `GUARD_LEAN_MAX=1`, one process at a
time.

## 1. What the lane adds over `nli-dih-t2-w1`

`nli-dih-t2-w1` proved `rqwudduClosed : bank_RQWUDDU` (standard three) and wrote
the patch.  This lane adds:

1. **The exact post-patch declaration gate** (`gate/NliRqwudduGate.lean`): the
   same `theorem nliRestRQWUDDU : bank_RQWUDDU := Kepler.Nli.Rqwuddu.rqwudduClosed`
   in namespace `Kepler.Assembly`, compiled in 4.36 and axiom-printed.  Before,
   only `rqwudduClosed` itself was gated.
2. **A strict-source rebuild of the declaration's 78-module closure** (no Kepler
   fallback pool at all), so "REUSED" is verified at source level.
3. **27 more NLI modules compiled in 4.36** — the first 4.36 compile for every
   one of them (none is in the census).  This removes 27 of the 30 missing
   `Kepler.Nli.*` entries in the cone; only `W1DCAssemblyFinal` (TaylorSecond),
   `PackIneqTskXLLIPLSClose` (Interval) and `Assembly.Nli` itself remain.
4. **A new 4.36 incompatibility found and fixed**: `Gamma4VolY` (6 sites,
   `positivity` on `12 * Real.sqrt (deltaY …)`), proof-only, with a
   `git apply --check`-clean 19-line patch and standard-three axioms after.
5. **The precise file-level gate**: the patched `Nli.lean` is 4 direct imports
   / 6,265 modules / 1,364,770 lines from compiling (GATE.md §4), with the
   compile order (`layer` column) for resuming.

## 2. Why `Kepler/Nli/Assembly/Nli.lean` is not compiled here

Attempt recorded in GATE.md §4 (`logs/g4_nli.out`): Lean rejects the patched
file on the first unresolved import (`Kepler.Graphs`); the static overlay lists
the other three.  Together they are the 6,265 modules of MIGRATION_MAP.md §1.

This is **not** a claim that the file is un-migratable — it is a claim that the
remaining work is a 55–60 CPU·h multi-lane replay (W1 TskXLLIPLS 5,934, W2
TaylorSecond 233, W3 Graphs 96 with 3 `BUDGET_CAP`, W4 one depth fix), not a
single-lane migration.  Per `AGENTS.md` §7.2 the verdict is scoped to this lane
and this budget.

## 3. Files

```
PLAN.md                       Phase 0 (written before any Lean)
MIGRATION_MAP.md              full-cone map (strata, walls, resume recipe, results)
DELIVERY.md                   this file
GATE.md                       #print axioms verbatim + per-module RC/wall/RSS + g4 + repo state
lean/patch.diff               the RQWUDDU patch (identical to nli-dih-t2-w1/patch.diff)
lean/patches/Gamma4VolY-436.patch.diff   the one proof-only 4.36 fix (19 lines)
lean/Kepler/Nli/...           the 4 new modules, the patched Nli.lean, the fixed Gamma4VolY
gate/NliRqwudduGate.lean      the declaration probe (compiled; axioms printed)
scripts/closure2.py           multi-root comment-stripping closure
scripts/order.py              topological order for a closure TSV
scripts/build.sh/build1b.sh/build2.sh   island builders (strict by default; POOL/OUT/EXTRAS knobs)
scripts/g2.sh, scripts/g4.sh  probe gate; full-file attempt
scripts/mk_table.py, mk_gate.py, map.py  reporting
work/closure_nli.tsv          the 9,163-module closure (module, path, lines, importers)
work/closure_rqwuddu.tsv      the 78-module minimal closure
work/migration_map.tsv        per-module state/layer/census/deps for all 9,163
work/order.tsv                Stage A build order (78)
work/order_1b_clean.tsv       Stage B build order (27)
work/failed_1b.txt, order_g4fix.tsv      intermediate
logs/                         every compile log + summary TSVs + g2/g4
SHA256SUMS                    sha256 of every file above (0 symlink)
```

`poolm/` (3.5 GB merged 4.36 olean tree) is **not** snapshotted; it is
reproducible from the five public pools with the `rsync` recipe in
MIGRATION_MAP.md §0.1.
