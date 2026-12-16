# DELIVERY — `wt0-pass79-fix-w1`

Lane `/tmp/wt0-pass79-fix-w1`; main repo **read-only** (`git status --porcelain`
empty; no tracked file touched, nothing committed). Toolchain: **Lean 4.32.2**
(4.32 lane island `lean -o`, `env432.sh`), ≤1 Lean, `guard_wait`, no
`lake build` / `auto_gate.sh` / `exec` / instruments. No `axiom` / `sorry` /
`admit` / `native_decide`; no statement or definition change.

## 0. Verdict — **BLOCKED**: the requested box split does not exist

The task assumed pass 79's failure is a *widening* failure (the child's widened
value box has a negative lower endpoint because the RRRR box is 4–16× wider
than the deep leaves), so that subdividing the box would shrink the widening
below the (positive) centre value. Exact-rational analysis and three kernel
decisions show this is **not** the case:

* at the **top corner of `P79Box`** (`x = (hi4, hi5, hi6)`, `hi = 485510066029/80000000000`)
  the `matan` arguments are **genuinely negative** — node 67
  (`matan` 68/122/172's child): `−8.191444712614882e−4`; node 205 (`matan`
  206/229/253's child): `−4.539610125134566e−2` (exact fractions in
  `logs/evidence.out`);
* they are negative on an **open corner region** (1-D scans: node 205 < 0 for
  `x4 ≥ ~0.6·w` when `x5 = x6 = hi`, and symmetrically; 4×4×4 census: the four
  cells `(2,3,3),(3,2,3),(3,3,2),(3,3,3)` fail, all 60 others pass);
* `dMatanOK` requires the child's value box and widened value box to be
  **strictly positive** (`0 < A.v.lo`, `0 < (dVB A).lo`), so no box containing
  a point where the child function is negative can ever pass — independent of
  how fine the split is. The data value box `dVB` is a sound enclosure of the
  child function over the whole sub-box (`dVB.lo ≤ f(corner) < 0` is directly
  visible in every measurement below), so shrinking only makes `dVB.lo`
  *converge to the negative corner value*, never positive.
* **Kernel-confirmed**: a 1/16 corner sub-box cert has
  `checkNLI2 pre0 C16cert = false` (kernel `decide +kernel`, standard three);
  a 1/16 **low**-corner control box has `checkNLI2 pre0 L16cert = true` (same
  pipeline, standard three); the **shipped** `P79cert` (from `Cell0Passes4`)
  has `checkNLI2 pre0 P79cert = false` (kernel).

So `cell0_root` / `cell0_hcell0` stay conditional on `h79`, the bank keeps the
`h79` argument, and no sub-passes/glue were generated: the acceptance target
(80/80 unconditional, `h79` removed) is **not reachable under this lane's
charter**. This is a limit of the *cheap-P3 `matan` representation*
(positive-branch-only bracket), not of the proposition: at the corner
`f263 > 0` still holds (root `v = 1.671170015e−2`), but `f263` evaluates
`matan` on a negative argument there.

The 4.36 Text cone already documented the same phenomenon for the `Dlt`
subtree — “the naive DC interval of the `Dlt` subtree straddles zero and makes
every `matan` gate false” — and solved it at the *definition* level:
`lkB_matan_neg_pt` artanh bracket + corner bracket
(`lean/Kepler/Text/TaylorSecond/W1DC_15867_LRRRR_zero_0.lean:29-43`). That is
a DEF-FIX, outside this lane's charter.

## 1. Exact model — pass 79 original box

`gen/split79.py` / `gen/evidence.py`; exact `Fraction` arithmetic, the same
emulator that reproduces the lane's pass-0 slack `3.815766639793401367e−3`
verbatim (`logs/evidence.out` last block).

```
node  68 child  67: v.lo= 2.287827e-03 dVB.lo=-1.591122e-03 FAIL
node 122 child 121: v.lo= 2.291251e-03 dVB.lo=-1.607155e-03 FAIL
node 172 child 171: v.lo= 2.287827e-03 dVB.lo=-1.591122e-03 FAIL
node 206 child 205: v.lo= 1.296554e-01 dVB.lo=-1.662218e-01 FAIL
node 229 child 228: v.lo= 1.293202e-01 dVB.lo=-1.636939e-01 FAIL
node 253 child 252: v.lo= 1.293202e-01 dVB.lo=-1.636939e-01 FAIL
root slack = 1.241801e-02 (OK)
```

The centre values are positive; the failure is the widening at the *centre*.
But the corner reveals the real obstruction.

**Why “80/80 fold + slack” and the kernel disagree.** `gen_pass8.run_pass`
checks only `invOK` / `dSqrtOK` and the root slack; it does **not** evaluate
`dMatanOK`, although `evalStep2` does. `fold + slack` is necessary but not
sufficient for `checkNLI2`. Pass 79 is the one box where the omitted side
condition is the binding one.

## 2. The obstruction: negative `matan` arguments at the corner

Exact point evaluation `c = (hi,hi,hi)`, `wQ = 0` (`logs/evidence.out`):

| node | expression | exact value | float |
|---|---|---|---|
| 67 | `matan` 68/122/172 child | `-948504497…/2^256` | `−8.191444713e−04` |
| 205 | `matan` 206/229/253 child | `-1314127351…/2^254` | `−4.539610125e−02` |
| 206 | `matan 205` output | `117593531…/2^256` | `1.015557560e+00` |
| 263 | root | `1935082675…/2^256` | `+1.671170015e−02` |

So the proposition is fine (root positive), but `dMatanOK`'s positivity gate on
the *child* is violated at the corner.

**Shrink table** — box `[hi − w/2^k, hi]^3`, centre = box centre:

| k | node 67 v | node 205 v | `dMatanOK` fails | root slack |
|---|---|---|---|---|
| 1 | `7.167e−04` | `4.016e−02` | all six | `1.541e−02` |
| 2 | `−5.551e−05` | `−3.093e−03` | all six | `1.614e−02` |
| 3 | `−4.384e−04` | `−2.436e−02` | all six | `1.644e−02` |
| 4 | `−6.290e−04` | `−3.491e−02` | all six | `1.658e−02` |
| 6 | `−7.717e−04` | `−4.278e−02` | all six | `1.668e−02` |
| 10 | `−8.162e−04` | `−4.523e−02` | all six | `1.671e−02` |

The centre value converges to the negative corner value; the slack stays
positive throughout (the leaf is true, just not certifiable this way).

**Negative region has non-empty interior.** At `x5 = x6 = hi`, node 205 is
`+5.516e−02` at `x4 = 0`, crosses zero near `x4 ≈ 0.55·w`, and is
`−4.540e−02` at `x4 = w`; symmetrically in `x5` (crossing near `0.58·w`) and
`x6`. 4×4×4 census: **60/64 cells pass**, the four failing cells are exactly
`(2,3,3),(3,2,3),(3,3,2),(3,3,3)` (two coordinates in the top quarter).

**Off-centre certificates do not help** (the NLCtx permits any centre
`c ∈ D` with `wQ ≥ max|x−c|`): `c = low corner, wQ = full w` gives
`dVB.lo = −6.14` at node 206 (infl `6.46`), `c = top corner` gives
`dVB.lo = −3.56`; all six still fail. `dVB` is a sound enclosure, so a
negative point in the box forces `dVB.lo < 0`.

## 3. Kernel evidence (island `lean -o`, 4.32.2)

| module | statement | rc | axioms |
|---|---|---|---|
| `Probe79Corner.lean` | `C16check_false : checkNLI2 pre0 C16cert = false` (1/16 corner box) | 0 | `[propext, Quot.sound]` |
| `Probe79Low.lean` | `L16check_true : checkNLI2 pre0 L16cert = true` (1/16 low-corner control) | 0 | `[propext, Quot.sound]` |
| `Probe79Orig.lean` | `P79orig_check_false : checkNLI2 pre0 P79cert = false` (shipped cert) | 0 | `[propext, Quot.sound]` |

`C16` is `[hi − w/16, hi]^3` with `c` = its centre, `wQ = w/32`; `L16` is
`[lo, lo + w/16]^3` — same emission pipeline, same `SqrtTab` scheme, so the
true/false split is a property of the boxes, not of the generator. Logs:
`logs/p79-probe.out`, `logs/p79-low.out`, `logs/p79-orig.out`.

## 4. Why no split can work (mechanism, not budget)

`dMatanOK` (`wt0-cell-80-w1/lean/Wt0MatanData.lean:170-172`) is

```
0 < A.v.lo  ∧  A.v.lo ≤ A.v.hi  ∧  0 < (dVB w A).lo  ∧  (dVB w A).lo ≤ (dVB w A).hi
```

The `matan` value bracket `dP3 t = [1 − t/3 + t²/5 − t³/7, 1 − t/3 + t²/5]`
is only a value bracket on the **positive** branch (`dP3 t`.lo ≤ hi requires
`t ≥ 0`; soundness `lk_matan_direct` is used under `0 < v.lo`,
`wt0-cell-80-w1/lean/Wt0MatanSound.lean:208-216`). The data enclosure `dVB`
of the child is the Taylor range bound produced by the earlier (unconditional)
`stdStep`/`dInv`/`dSqrt` nodes; it encloses the child function on the whole
sub-box. Since the child is negative at the corner, every sub-box whose
closure contains the corner has `dVB.lo < 0`, hence `dMatanOK = false`. A
finite closed cover of `P79Box` must contain the corner in one member, so no
sub-pass cover can certify pass 79. This is a *current-representation* NO-GO
(the cheap-P3 step), not a statement about `f263`.

## 5. Consequences / next step

* `cell0` stays **79/80 unconditional** (pass 79 conditional) — no change to
  `Cell0Glue`, `cell0_root`, `cell0_hcell0`, `BankCell0_432`; `h79` remains.
* No sub-passes/glue were emitted (there is no certifiable cover to emit);
  total pass count unchanged at 80; D5 increment **0**.
* To close pass 79 the `matan` step needs a **negative-branch** bracket
  (DEF-FIX / new definition), e.g. the 4.36 Text M9 channel:
  `lkB_matan_neg_pt` artanh bracket + endpoint-monotone hull
  (`W1DC_15867_LRRRR_zero_0.lean:29-43`), or the oracle-style tag-7 `matan`
  literal (pilot `MatanOracleG`) with those brackets proved. Both are outside
  this lane's “no definition change” charter and should be dispatched as a
  DEF-FIX lane (`docs/def-fix-charters/`).

## 6. Reproduction

```bash
cd /tmp/wt0-pass79-fix-w1
python3 -I gen/evidence.py                # all exact numbers (logs/evidence.out)
python3 -I gen/split79.py orig            # original-box matan table
./build432.sh Probe79Corner p79-probe     # corner box: check = false
./build432.sh Probe79Low p79-low          # control: check = true
./build432.sh Probe79Orig p79-orig        # shipped P79cert: check = false
```

## 7. Files

| file | status |
|---|---|
| `gen/split79.py` | exact box folder + probe emitter (`fold_box`, `grid`, `emit_probe`) |
| `gen/evidence.py` | reproducible evidence driver (§1–2 numbers) |
| `gen/{gen_pass8,model,qr,sens}.py`, `gen/per_pass.json`, `data/cell0_tree80.json` | lane copies used by the model |
| `src/Probe79Corner.lean` | NEW — 1/16 corner box, `checkNLI2 = false` (kernel) |
| `src/Probe79Low.lean` | NEW — 1/16 low-corner control, `checkNLI2 = true` (kernel) |
| `src/Probe79Orig.lean` | NEW — shipped `P79cert`, `checkNLI2 = false` (kernel) |
| `logs/evidence.out` | exact numbers (§1–2) |
| `logs/p79-{probe,low,orig}.{out,time}` | probe compiles + `/usr/bin/time -l` |
| `GATE.md`, `SHA256SUMS` | gate / hashes |

No `lean/` sub-pass or glue files: see §0.

## 8. Residuals / errata

* **ERRATA (task premise)** — “细分 P79Box 可修” is **refuted** by §2–4: the
  failure is not the box width but the sign of the `matan` argument at the
  RRRR corner; widening the box makes it worse, narrowing it converges to the
  negative corner value.
* **R5 (pass 79)** stays open; class of blocker: *cheap-P3 positive-branch-only
  `matan`*. Not a budget or tooling limit.
* The 4.36 Text cone does not have this problem at the definition level (M9
  negative bracket); porting it to the NLI `dMatan` is a DEF-FIX, not a
  certificate-only change.
