# DELIVERY — lane `nli-436-depth-fix-w1`

Date 2026-11-29. Lean 4.36.0 (`611c117bfa`), Mathlib `fc4f59e577fe`.
Island protocol only: `nice -n 19 lean -M 24576 -j 1 --threads=1`,
`source ~/c17_backup/orch_guard.sh`, `GUARD_LEAN_MAX=1`, serial, no `lake build`,
no `exec`, no `auto_gate.sh`, no map instruments. Repo tracked files untouched.

## 0. Verdict

| item | verdict |
|---|---|
| (1) wt0 leaf wrapper `wt0_generic_pass` under 4.36 | **SOLVED** — proof-only 4-hunk patch, RC=0, standard three, no raise |
| (2) wt1 pilot `maxRecDepth 2,000,000` | **NOT Dlt-driven**; structural floor of the fold < default; true need ≈ 8 000 (full file), 4–5 k (`chk`), 1.3 k (`s_pos`); see §3 |
| (3) DCMatan `htwo` 4.36 proof-only fix | **necessary and sufficient** on the shared pool (`try push_cast; try ring`); tracked source fails without it; see §4 |
| fallback to 4.32 for wt0 | **not needed** — see `FIX.md` §4 for the one consumer caveat |

## 1. wt0 — the blocker and the fix

Reproduction: `lean/Repro.lean` (`import Wt0Check`, one theorem), default
options:

```
Repro.lean:17:0: error: maximum recursion depth has been reached
```

3.53 s / 5.87 GB / 38.5 G instr; elaboration (not kernel). Prefix bisection:
`checkNLI2_sound pre0 wt0Cert ctx0` elaborates, adding `sStep0` fails
(`lean/matrix/Diag2.lean`). The plain application needs `maxRecDepth` ∈
(1140, 1145] (`lean/matrix/D1140.lean` fail / `D1145.lean` pass); the `@` form
needs none.

The fix (`lean/Wt0Instance_at.lean`, patch `lean/patches/Wt0Instance_at.patch.diff`):
`dsimp only [ctx0]` after both `simp only [sStep0]` in `hstep0` (rw motive), and
the final theorem becomes the term `@checkNLI2_sound pre0 wt0Cert ctx0 sStep0
hstep0 hcheck0`. Statements unchanged; no SF/DEF-FIX.

Full single-file build: **rc=0, 24.0 s, 7.59 GB, 272.9 G instr, 0 errors**;
olean rebuild 26.5 s (`logs/r04-wt0full-at.*`, `logs/w18-wt0instance-olean.*`):

```
'…wt0_generic_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
'…hcheck0'           depends on axioms: [propext, Classical.choice, Quot.sound]
'…hstep0'            depends on axioms: [propext, Classical.choice, Quot.sound]
```

Attribution: `@` alone fails on the rw motive (`Wt0Instance_onlyAt.lean`,
826/833); `dsimp` alone fails at the final theorem (`Wt0Instance_onlyDsimp.lean`,
846); both → green.

### Workaround matrix (all default depth, each compiled separately)

| form | rc | note |
|---|---:|---|
| plain term / plain `exact` | 1 | rec depth (`Repro`, `T11`; `T11` leaves `sorryAx`) |
| `@checkNLI2_sound …` term (`T08`) | **0** | std three |
| `by exact @…` (`T09`) | **0** | std three |
| `by refine @…` (`T10`) | **0** | std three |
| `show`/`change` to `ctx0.D` (`M1`) | 1 | rec depth |
| `let h := …` (`M2`) | 1 | rec depth |
| `have h : … := …` (`M3`) | 1 | rec depth |
| `simpa only [ctx0] using …` (`M4`) | 1 | rec depth |
| `Eq.mp (… rfl) (…)` (`M5`) | 1 | rec depth |
| `have h := @…; exact h` (`M6a`) | 1 | rec depth at `exact h` |
| `have h := @…; exact h x hx` (`M6`, `M6b`, `M6d`) | 1 | rec depth |
| `apply @…` (`M7`) | 1 | rec depth (`refine @…` works) |
| `sStep0D`/`passAbs` wrapper, `@` inside (`M8`) | 1 | rec depth at `passAbs sStep0D …` |
| named args `(pre := …)` (`T13`) | 1 | rec depth |
| eager `(ctx0 : NLCtx wt0Cert)` (`T12`) | 1 | rec depth |
| partial `(@… ctx0) sStep0` (`T14`) | 1 | rec depth |
| `abbrev ctx0` / `@[reducible] ctx0` / `abbrev sStep0` | 1 | rec depth |
| `@` only, full file | 1 | rw motive 826/833 |
| `dsimp` only, full file | 1 | rec depth 846 |

Diagnosis: the non-`@` path delta-unfolds `sStep0`/`NNode2.op`/`nthOptG`/`QR.*`
under binders; `set_option trace.Meta.isDefEq.delta true` at depth 1005 records
the runaway (`logs/DT.out`). Reducibility of `ctx0` is not the lever.

### Consumer caveat (important)

The constant is green but expensive to *apply* at default depth. Failing:
`example : T := wt0_generic_pass`, `fun x hx => wt0_generic_pass x hx`,
`#check (wt0_generic_pass : T)` (also at `ctx0.D`, also same-file), ascribed-`@`
then applied. Working: `#check wt0_generic_pass`, `#print`,
`#print axioms`, `#check (@wt0_generic_pass : T)`, and the re-derivation
`@checkNLI2_sound pre0 wt0Cert ctx0 sStep0 hstep0 hcheck0` in the consumer's own
file (verified, `lean/Consumer9.lean`). Consumers should use the re-derivation
or the split facts `hcheck0`/`hstep0`; no 4.32 artifact is needed.

## 2. wt0 split modules (unchanged, re-verified by import)

Pool `Wt0Check` + `Wt0InstanceND` load in 4.36; `hcheck0`, `hstep0`,
`checkNLI2_sound` all standard three (from the published pool; see
`nli-checkcell-generic-w1/MIGRATION_MAP.md` §2).

## 3. wt1 pilot — characterization of the `maxRecDepth` raise (task 3)

**All numbers below are one-off diagnostics, non-delivery and non-proof.**
The pilot file `CellProbe15869.lean` (raised 2,000,000 / 32,000,000) was not
changed for delivery; no Dlt data-ization was attempted.

Default options (`CellProbe15869_noOpts.lean`): rc=1, 8.05 s, 11 errors —
`s_pos` 73, `s2_pos` 74, `s_eq` 77 (cascade), `chk` 853, `fun_eq` 869,
`G{0,1,2}_eq` 879–881, `val_facts` 939, `dcSlack` 941, `Top_pos` 956.

Experiments (4.36, pool; `logs/w01…w15`, `lean/wt1/`):

| # | experiment | result |
|---|---|---|
| A | `s_pos`/`s2_pos` isolated (`2^(-200)`, `2^(-201)` via `zpow_pos`) | `1200` fail, `1300` pass; `2^(-20)` passes at default → cost ∝ \|exponent\|, **no Dlt involved** |
| B | `chk` decide, real cert | `2000/3000/4000` fail, `5000` pass (full evaluation) |
| C | `chk` decide, `cert.dltJS` replaced by small synthetic `⟨[200,0,0], 0⟩`, rest of the real 152-node data kept | `2000` fail, `3000` fail, `4000` completes (decide proves `false`), `5000` same → **small Dlt does not remove the need** |
| D | `checkPair` decide on a synthetic 152-node all-const DAG (no big literals, no Dlt) | **passes at default 1000** (std three) → fold structure itself is not the driver |
| E | full file at `maxRecDepth 5000` / `6000` | only line 941 (`dcSlack` zpow rewrite, `KZ=1024`, `2^-1200` literals) fails |
| F | full file at `8000` / `10000` | rc=0, 0 errors, 33.9/35.3 s, 8.13 GB; all `#print axioms` standard three (`val_facts`: propext only) |

Conclusion: the raise is **not** “Dlt literal too large”. The fold/decide
structure alone is under the default. The real demand is (i) the real per-node
DC data evaluated by `decide` (`chk` ≈ 4–5 k) and (ii) the L1-verbatim zpow
chains (`s_pos` ≈ 1.3 k; `dcSlack` 6–8 k). The pilot's `2,000,000` is ~250× the
true full-file need; `8,000` + `maxHeartbeats 32 M` suffices for the whole file.
Shrinking the Dlt component would not remove the need — a data-ization lane must
target the zpow chains / the `decide` evaluation shape, and can only be a
delivery change if it eliminates the raise entirely (per the lane rules).

Controls: `SProbe.lean` (exponent 20 vs 200; `(0:ℝ)<2` by `norm_num` passes),
`StructDepth.lean` (152 const nodes, default pass), `DltSmall.lean`,
`DepthSmall*.lean`, `DepthReal*.lean`.

## 4. DCMatan.lean:714–718 (task 5)

Tracked `lean/Kepler/Text/TaylorSecond/DCMatan.lean` sha256
`9dbf9a39…`, the `htwo` hunk (714–718) is

```lean
    convert h using 1
    push_cast
    ring
```

Compiled standalone against the shared pool (4.36) with its imports
(`DCMatan` → `DCKit`, `LeafKitPrec`, `Wt1TowerKit`):

* as-is: **rc=1**, `DCMatan.lean:717:4: error: No goals to be solved`
  (`push_cast` has no goal: `convert h using 1` already closes it; the `try`
  variant also warns “Unused tactic linter: there are no goals left for
  `try push_cast`”). `dMatanD_mem` then carries `sorryAx`.
* `try push_cast` / `try ring` (`lean/dcm/DCMatan_try.lean`, patch
  `lean/patches/DCMatan_try.patch.diff`): **rc=0**, all `#print axioms`
  standard three (`matan_deriv_eq`, `dMatanD_mem`, `shiftLeft_mul_zpow`, …).
* deleting both lines: also rc=0 (same reason).

So the proof-only fix is **necessary** for the tracked plain form on the shared
pool and **sufficient**; `try` keeps it robust to the goal shape. This is a
one-hunk proof-only change (no statement change, no DEF-FIX).

## 5. Pool observations (ERRATA-class, no repo change)

1. `/tmp/nli436-base/pool/Kepler/Text/TaylorSecond/CellKit.olean`
   (`5cc1b9f9…`) is an **older CellKit**: it lacks `Wt1Cell.checkPair` /
   `checkPair_sound`, so `CellProbe15869` cannot be rebuilt from the pool alone
   (`checkPair` unknown). The pilot dir
   `/tmp/wt1-cell-pilot-436-w1/olean/…/CellKit.olean` (`64f3565c…`) is the
   matching one; wt1 work must put it first in `LEAN_PATH`.
2. The pool's `DCMatan.olean` (`68e7bf52…`) equals the pilot's and was built
   from a `htwo` proof that passes; the tracked source's plain
   `push_cast; ring` does not (§4). Rebooting the pool from tracked sources
   needs the `try` fix first.
3. `/tmp/nli436-base/pool` has no `Wt0Instance.olean` (by design — the lane's
   M6 was UNRESOLVED); the fixed olean is in this snapshot's `out/`.

## 6. Inventory

```
FIX.md                          this lane's fix report
DELIVERY.md                     this file
SHA256SUMS                      all files below
lean/Repro.lean                 minimal repro (pre-fix)
lean/Wt0Instance_at.lean        THE FIX (orig + 2×dsimp + @)          rc=0 std3
lean/Wt0Instance_onlyAt.lean    attribution: @ only                   rc=1 rw
lean/Wt0Instance_onlyDsimp.lean attribution: dsimp only                rc=1 recdepth
lean/Wt0Instance_abbrev*.lean   negative: abbrev ctx0 / reducible / abbrev sStep0
lean/Wt0Instance_use.lean       same-file consumption (rec depth)       rc=1
lean/Consumer*.lean             consumer probes (see FIX.md §4)
lean/matrix/                    T01–T14, Diag1–3, M1–M8, D1120–D1150
lean/wt1/                       CellProbe noOpts, d8000 (NON_DELIVERY_DIAGNOSTIC),
                                SProbe/SOnly*/StructDepth/DltSmall/Depth*/ImportProbe
lean/dcm/                       DCMatan_try.lean, DCMatan_del.lean (proof-only)
lean/patches/                   Wt0Instance_at.patch.diff, DCMatan_try.patch.diff
out/                            Wt0Instance.olean (4d3d7ab3…) + patches (not in SHA256SUMS)
logs/                           every compile: .out (stdout/stderr) + .time (rc/wall/RSS/instr)
```

Key hashes: `Wt0Instance_at.lean` `40b724f8…`, `Wt0Instance.olean`
`4d3d7ab3…`, patches `80677ff9…` / `c98e64d8…`.

## 7. Limits / not done

* No Dlt data-ization (explicitly out of scope; §3 only characterizes).
* No attempt to make `wt0_generic_pass` directly applicable (the consumer
  recipe is the `@checkNLI2_sound` re-derivation; the defeq pathology is a
  Lean 4.36 elaborator issue, not a statement issue).
* No 4.32 run for the wt0 file (not needed; the 4.32 artifact is preserved in
  the `nli-checkcell-generic-w1` snapshot).
* All wt1 depth numbers are diagnostics only; they are not a licence to raise
  limits in any landed file.
