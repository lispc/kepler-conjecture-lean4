# DELIVERY — lane `rqwuddu-432-port-w1` (RQWUDDU 4.36 → 4.32 port)

**Status: GO.**  The 4.36-verified RQWUDDU proof set (`nli-dih-t2-w1`,
4 modules + 1,519 lines) was ported to **Lean 4.32.2** with **one import-line
change** and zero proof/math changes.  The real patched
`Kepler/Nli/Assembly/Nli.lean` island-compiles on 4.32 with rc=0, 0 errors,
and `#print axioms`:

```
'Kepler.Assembly.nliRestRQWUDDU'  depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Rqwuddu.rqwudduClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

zero `sorryAx`; `:= sorry` in `Nli.lean` goes 54 → 53.  `patch.diff` passes
`git apply --check` at current HEAD; main repo tracked files and `.lake-432`
have **zero writes**.  Everything below is measured, not asserted.

## 1. What was ported

| module | lines | 4.32 source delta | compile |
|---|---:|---|---|
| `Kepler/Nli/DihT2/Kit.lean` | 536 | none (byte-identical to the 4.36 snapshot) | rc=0, 0 errors |
| `Kepler/Nli/DihT2/RqwudduVerts.lean` | 508 | none (byte-identical) | rc=0, 0 errors |
| `Kepler/Nli/Rqwuddu/EtaBranch.lean` | 179 | none (byte-identical) | rc=0, 0 errors |
| `Kepler/Nli/Rqwuddu/Close.lean` | 296 | **1 import line**: `Kepler.Text.PackingAuto21.Part01` → `Kepler.Text.PackingAuto21` | rc=0, 0 errors |
| `Nli.lean` (target) | — | `:= sorry` → `:= Kepler.Nli.Rqwuddu.rqwudduClosed` (+1 import) | rc=0, 0 errors |

The import fix is required because 4.32 predates the C1a split
(`cbe8273d`, 2026-11-28): the 4.32 `Kepler.Text.PackingAuto21` is the
monolithic module (olean 2026-11-23, 4.32.2) that defines the same
`bank_RQWUDDU` and `eta_y`; the current 4.36 umbrella re-exports
`Part01`/`Part02`, so the same import works on both trees.  No statement,
definition, or proof term changed.

Phase 0 (`PORT_MAP.md`) contains the full 4.36→4.32 difference list with
evidence (module layout, olean paths/dates, Mathlib lemma names, PR-36/9
pool design).  All 44 imports of `Nli.lean` resolve as 4.32 oleans
(0 missing).

## 2. Acceptance evidence (verbatim, `logs/`)

- `logs/nli_gate.out`: patched `Kepler/Nli/Assembly/Nli.lean`,
  `lean -o` island, rc=0, `errors: 0`, `sorryAx: 0`, 36.8 s / 8.97 GB.
- `logs/probe_nli.out` (no `open`, so full axiom names):
  `nliRestRQWUDDU` and `rqwudduClosed` both
  `[propext, Classical.choice, Quot.sound]`; 0 errors, 0 `sorryAx`.
- `logs/gate.out`: the `Nli.lean`-shaped gate (`open Classical` present)
  prints `[propext, choice, Quot.sound]` — `choice` is 4.32's short
  rendering of `Classical.choice` (same axiom); the no-open probe is the
  canonical artifact.
- `logs/assembly.out`, `logs/final.out`: `Kepler/Assembly.lean` and
  `Kepler/Final.lean` island-rebuilt against the new `Nli` olean, rc=0,
  0 errors; the root face is `589 = 585 native_decide + propext +
  Classical.choice + Quot.sound + sorryAx` (Final's own tail probe).
- All NLI module logs (Kit/Verts/Eta/Close/Gate/Nli/probe) have
  `grep -c sorryAx` = 0.

Costs (4.32.2, one lean at a time): Kit 9.98 s/6.10 GB, Verts 12.53 s/
6.24 GB, Eta 5.90 s/5.79 GB, Close 7.81 s/5.78 GB, gate 3.73 s/5.68 GB,
Nli 36.78 s/8.97 GB, probe 5.20 s/8.33 GB, Assembly 6.11 s/8.59 GB,
Final 5.19 s/8.50 GB.  Total ≈ 94 s, peak 8.97 GB.

## 3. Patch

`patch.diff` (5 files, +1,522/−1) with `a/lean/... b/lean/...` both sides;
hunks `@@ -31,6 +31,7 @@` and `@@ -1578,7 +1579,8 @@`.  `git apply --check`
PASS at HEAD.  Built from a scratch baseline repo whose `Nli.lean` was
copied byte-identically from HEAD, so the index/context are current.

## 4. Landing gate script for the orchestrator

`scripts/land_gate_432.sh` (no `exec`, orphan self-check, `guard_wait`,
`GUARD_LEAN_MAX=1`, never `lake`):

1. `APPLY=1` → `git apply --check` + apply the patch;
2. island-compile the four modules from the repo into `$POOL`
   (default `$REPO/lean/.lake-432/build/lib/lean`, so the new oleans sit in
   the same `Kepler/` tree; a full copy can be passed for dry runs);
3. island-compile `Kepler/Nli/Assembly/Nli.lean`;
4. probe `#print axioms Kepler.Assembly.nliRestRQWUDDU` and
   `Kepler.Nli.Rqwuddu.rqwudduClosed` (must be the standard three);
5. island-rebuild `Kepler/Assembly.lean` and `Kepler/Final.lean`, then count
   the root-face axiom list (expects exactly 589 = 585 native + 3 +
   `sorryAx`);
6. `LAND_GATE=PASS/FAIL`.

The script was self-tested end-to-end against a staged patched tree
(`gate_repo` = the 4 patched sources + `Nli.lean` + `Assembly.lean` +
`Final.lean`; `POOL` = this lane's pool), result in `logs/land_gate_selftest.out`
(see §5).

## 5. Self-test of the landing script

`REPO=/tmp/rqwuddu-432-port-w1/gate_repo POOL=/tmp/rqwuddu-432-port-w1/pool
APPLY=0 bash scripts/land_gate_432.sh` — result: **`LAND_GATE=PASS`**
(full output in `logs/land_gate_selftest.out`): seven compiles rc=0,
0 errors, 0 `sorryAx` in every NLI module; probe
`[propext, Classical.choice, Quot.sound]` for both declarations;
`ROOT_FACE names=589 native=585 propext=1 choice=1 quot=1 sorryAx=1 =>
PASS`.  This exercises the same code path the orchestrator will run (the
only differences are the `APPLY=1` step and the target `$POOL`).

## 6. Constraints honoured

- ≤1 Lean; 4.32.2; island `lean -o`; `nice -n 19`; guard sourced; no `exec`;
  no `lake build` / `auto_gate.sh` / map instruments.
- Main repo tracked files: `git status --porcelain` = 0 (empty) after all
  work.  `.lake-432`: opened read-only only; lane pool is a copy with
  `find … -type l | wc -l` = 0.
- No new `axiom` / `sorry` / `admit` / `native_decide`; statements and
  definitions untouched; `maxRecDepth` untouched.
- Stop-loss (450 lines/phase): 1 hand-written line this port.

## 7. Files

| path | what |
|---|---|
| `PORT_MAP.md` | Phase-0 evidence: diffs, olean inventory, Mathlib 4.32 check, pool plan, GO |
| `GATE.md` | verbatim `#print axioms`, per-module costs, root face, patch, non-claims |
| `patch.diff` | 4 new modules + the `Nli.lean` import/`sorry` swap |
| `lean/Kepler/Nli/…` | the four ported modules (byte-identical to patch payload) + `Gate.lean` + the patched `Nli.lean` reference copy |
| `scripts/env432.sh`, `scripts/build.sh`, `scripts/land_gate_432.sh` | lane harness + orchestrator landing gate |
| `logs/` | all compiles, probes, root-face output, landing-script self-test |
| `SHA256SUMS` | checksums of every snapshot file (0 symlinks) |
