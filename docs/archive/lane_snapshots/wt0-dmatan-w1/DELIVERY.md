# DELIVERY — `wt0-dmatan-w1`

Lane: `/tmp/wt0-dmatan-w1`. Main repo **read-only** (`git status --porcelain`
empty at start and end; nothing landed, no commits, no push). Serial
`nice -n 19`, ≤1 Lean process (`GUARD_LEAN_MAX=1` + `guard_wait` + no
`exec`), Lean 4.32.2 / `.lake-432` pools read-only reuse of
`/tmp/wt0-generic-literal-w1/pool`, `/tmp/wt0-jet-box-w1/pool`,
`/tmp/wt0-generic-sound-w1/pool`, `/tmp/wt0-align-w1/pool`,
`/tmp/wt0-jet-checker-w1/dep/*`; my own oleans in `/tmp/wt0-dmatan-w1/pool`
(baseline comparison oleans in `pool_base/`). Snapshot:
`~/c17_backup/lane_snapshots/wt0-dmatan-w1/`. `SORRIED −0`.

## Verdict

| asked | result |
|---|---|
| **1.** add a `matan` tag to the v2 data step + semantic mirror, statements of `checkNLI2`/`checkNLI2_sound` unchanged | **DONE** — tag `8` in `NLI2.evalStep2` (data) and the mirror `NLI2.sStepM`; `checkNLI2`, `checkNLI2_sound`, `stdStep`, `stdStep_sound`, `fold_sound` **statements byte-identical** |
| **2.** prove the new step sound and lift it through the fold | **DONE** — `NLI2.stepMatanBox` (the `JetEq`, 6 Hessian channels + v/g), `NLI2.matanSJet`, `NLI2.stepMatan_sound` (tag-`8` data↔semantic agreement); lifted by the instance's `hstep0` into the **unmodified** `checkNLI2_sound` |
| **3.** instantiate the six `matan` nodes with concrete proofs, remove the six `MatanOracle` parameters; keep `(sRoot …).f = f263` | **DONE** — all six nodes are tag `8` with `dMatan`; `MatanOracle` **deleted**; `wt0_generic_pass` / `wt0_leaf_e2e` / `wt0_leaf_f263` unconditional; **`sRoot_f263` unconditional** (`(sRoot wt0Cert ctx0 sStep0).f = f263`) |
| **4.** `#print axioms` standard three, zero `sorryAx`, no new `axiom`/`sorry`/`admit`/`native_decide`, no limit raise, no 80-cell/glue | **OK** — every new/changed theorem is `[propext, Classical.choice, Quot.sound]` (`dP9` axiom-free); **no** `maxRecDepth`/`maxHeartbeats` anywhere (an earlier local `set_option maxHeartbeats` was removed and the proof re-done under the default) |
| measurement (wall/CPU/instr/RSS/olean) | **DONE** — `GATE.md`; the leaf is **28.4 s / 320 G** vs the oracle leaf **12.3 s / 161 G** (see §4) |
| missing endpoint bound in the kit | **none** — the order-9/11 pair `lk_matan_direct9` (`LeafKitPrec`) and `DDp_mem` (`W1aFJet`) suffice for all four brackets |

All six `matan` nodes are discharged; no `MatanOracle` hypothesis remains
anywhere in the cone.

## 1. What the tag is

`evalStep2` tag `8` (the child is `n.a`, looked up exactly like tags `5`/`6`):

```lean
| 8 => match idxGetG prev n.a with
       | some A =>
         if hOK : dMatanOK (cert.wq 0) (cert.wq 1) (cert.wq 2) A
         then some (dMatan (cert.wq 0) (cert.wq 1) (cert.wq 2) A) else none
       | none => none
```

`dMatanOK` is the *whole* data side condition:
`0 < A.v.lo ∧ A.v.lo ≤ A.v.hi ∧ 0 < (dVB A).lo ∧ (dVB A).lo ≤ (dVB A).hi`
(the two `matanBoxOf` `hI`/`ho` pairs).  Nothing else is assumed — in
particular **no bracket data, no oracle, no literal**.

The data arithmetic (`Wt0MatanData.lean`, 216 lines) recomputes the frozen kit's
shapes from the child alone:

| data op | kit shape it mirrors | bridge |
|---|---|---|
| `dP9` | `W1aFJet.P9` = `LeafKitPrec.lk_matan_direct9`'s bracket | `toQI_dP9` |
| `dGE` / `dDP` | `LeafGenKit.gE` / `W1aFJet.DDp` | `toQI_dGE`, `toQI_dDP` |
| `dGM` / `dGMD` / `dGMDD` | `LeafGenKit.gM` / `gMD` / `gMDD` | `toQI_dGM`, `toQI_dGMD`, `toQI_dGMDD` |

`dMatan` is then exactly `hComp matan`'s channel shapes with `roundQI`:

```
v   = roundQI (gM Plo Phi)                       (Plo = P9 A.v.lo,  Phi = P9 A.v.hi)
g_i = roundQI (gMD A.v V * A.g_i)                (V   = gM Plo Phi)
e_ij= roundQI ((gMDD Dl Dh * PBq_j) * PBq_i + gMD (dVB A) (gM PBl PBh) * A.e_ij)
```

## 2. The proof (`Wt0MatanSound.lean`, 283 lines)

* `stepMatanBox` is the `matan` analogue of `stepInvBox`.  It takes the two
  `UnaryBox matan`es (`Ja.v`, `VBq Ja`) as *variables* plus their three shape
  equations, exactly like `stepInvBox`, and proves `JetEq (gridJetK (hComp …))
  (dMatan …)` channel by channel (`toQI_roundQI` → `toQI_mul/add` →
  `toQI_dGMD/dGM/dDP` → `VBq_eq`/`PBq_eq` → `ha.v`/`ha.g`/`ha.e`).
* `matanSJet` instantiates the boxes with `matanBoxOf` (the frozen
  `W1aFJet` box) and discharges *all four* bracket memberships **without
  hypotheses**:
  `lk_matan_direct9` for the value brackets, `DDp_mem` for the `matanDD`
  brackets, at `A.X.v.lo/hi` and at `(dVB A).lo/hi`.
* `sStepM` is the semantic mirror (`Option`, matching `evalStep2`'s `none`
  cases); `stepMatan_sound` is the tag-`8` agreement.
* The instance's `hstep0` dispatches tag `7` (4 literals) / tag `8`
  (`stepMatan_sound`) / `op ≤ 6` (`stdStep_sound`) and is fed to the
  **unchanged** `checkNLI2_sound`.

Theorem names (exact):

```
Kepler.Text.TaylorSecond.Wt0Jet.dMatan{,OK}, dP9, dGE, dDP, dGM, dGMD, dGMDD
  + toQ_dP9_{lo,hi}, toQI_dP9, toQ_dGE_{lo,hi}, toQI_dGE,
    toQ_dDP_{c,k}, toQI_dDP, toQI_dGM, toQI_dGMD, toQI_dGMDD
Kepler.Text.TaylorSecond.NLI2.stepMatanBox            (= dMatan_spec)
Kepler.Text.TaylorSecond.NLI2.matanSJet, sStepM, sStepM_def, stepMatan_sound,
  dMatanOK_facts
Kepler.Text.TaylorSecond.NLI2.fStepPStd8_f            (alignment, tag 8)
Kepler.Text.TaylorSecond.Wt0GI.hstep0, hcheck0, wt0_generic_pass   (no params)
Kepler.Text.TaylorSecond.Wt0GILeaf.wt0_leaf_e2e{,',} wt0_leaf_f263{,',}
Kepler.Text.TaylorSecond.Wt0GILeaf.sRoot_f263, hfP                (no params)
```

## 3. The six nodes, and the cert data

| node | child | checker `v` (lo..hi) | emitter literal `X.v` |
|---|---|---|---|
| 68 | 67 | 0.994127858323853..0.994127858486492 | **identical** |
| 122 | 121 | 0.995907790866787..0.995907790893091 | **identical** |
| 172 | 171 | 0.994262782449969..0.994262782594585 | **identical** |
| 206 | 205 | 0.829845331247104..0.843788324300514 | **identical** |
| 229 | 228 | 0.666459717828969..0.862057684983511 | 0.741816043010236..0.778065286207029 (**wider**) |
| 253 | 252 | 0.628810711666509..0.879296687406587 | 0.739406901183038..0.766346806614787 (**wider**) |

Nodes 229/253 are wider because the *emitter* bracketed `matan` at its own
**exact** child interval, while a data-driven checker may only use the child's
*outward-rounded* interval (which is much wider there).  That is the price of
removing the oracle; it is still sound and the root slack survives:

```
root v.lo   = 743311676171919780837245637799175593177139120842265630400830410613567398942 / 2^256
root dInfl  (exact rational from the checker's own channels)
root slack  = 4.7030352588378855e-3      (baseline literal ladder: 6.3038537656581e-3; 74.6 % kept)
dSlackOk    = true                       (and `hcheck0 : checkNLI2 pre0 wt0Cert = true` by `decide +kernel`)
```

Evidence: `gen/model.py` is an exact-rational (`Fraction`) emulator of the
whole data fold; it reproduces **264/264** of the previous lane's kernel dump
(`dump2.out`, every channel bit-exact) and then, with the six `dMatan` nodes,
predicts the six jets and the root slack above; the Lean probe
`gen/ProbeMatan.lean` (`#eval` of the same fold restated computably) reproduces
the same numbers, and the kernel `hcheck0` decision confirms `dSlackOk`.

## 4. Cost (measured, this machine, serial, `/usr/bin/time -l`)

| module | wall | instr | peak RSS |
|---|---|---|---|
| `Wt0MatanData.lean` | 3.94 s | 47.6 G | 5.74 GB |
| `GenericSound.lean` (tag 8) | 4.31 s | 50.6 G | 5.77 GB |
| `Wt0MatanSound.lean` | 4.03 s | 47.7 G | 5.75 GB |
| `Wt0Instance.lean` (unconditional) | **28.41 s** | **320.4 G** | 7.38 GB |
| `Leaf.lean` | 3.90 s | 43.3 G | 5.71 GB |
| `AlignKit.lean` (re-run) | 4.10 s | 47.2 G | 5.75 GB |
| `AlignKit2.lean` (tag 8) | 4.14 s | 49.0 G | 5.75 GB |
| `Wt0AlignP.lean` (generated, 3,938 lines) | 61.40 s | 1,306.6 G | 8.43 GB |
| `LeafF263.lean` | 3.74 s | 43.2 G | 5.71 GB |
| **baseline** `GenericSound` | 3.96 s | 50.4 G | 5.76 GB |
| **baseline** `Wt0Instance` (oracle leaf) | **12.33 s** | **160.9 G** | 6.82 GB |
| **baseline** `Leaf` | 3.55 s | 43.0 G | 5.70 GB |

Decide-only probes (same source, `example : checkNLI2 pre0 wt0Cert = true :=
by decide +kernel`, import floor ≈3.5 s / 40 G included):

| cert | wall | instr |
|---|---|---|
| baseline (6 literal oracles) | 10.96 s | 127.3 G |
| new (6 × `dMatan`) | 24.35 s | 288.0 G |

So the *kernel* price of soundness is **+13.3 s / +161 G per leaf**, i.e.
≈2.2 s per `matan` node; the leaf goes 12.3 → 28.4 s.  In HOL terms the wt0
leaf moves from ≈5.07× to **≈11.7×** HOL (1.84 s/pass) — **OVER-BAND**; this
is a *measured* consequence of discharging the oracle, reported as such (see
`OPEN_QUESTIONS` note below).

Two optimisations were tried and **did not pay** (measured): sharing `dPB`
across the six Hessian channels (320.0 G vs 320.3 G) and computing `dP9` on a
common denominator `10395·(d+1)⁵` instead of the chained `QR.sub` form
(317.7 G vs 320.3 G, −0.8 %).  The cost is in the number of exact-rational
`QI.mul`/`roundQI` steps, not in the bit widths.  The common-denominator
variant was **not** kept (parity with the frozen `P9` shape wins over 0.8 %).

olean bytes: `Wt0MatanData` 415,696 / `Wt0MatanSound` 614,048 /
`GenericSound` 1,268,984 (baseline 1,244,064) / `Wt0Instance` 2,908,440
(baseline 3,137,616) / `Leaf` 11,696 / `LeafF263` 12,888 / `AlignKit2`
814,312 / `Wt0AlignP` 22,573,816.

## 5. Alignment (`(sRoot …).f = f263`), unconditional

`AlignKit2.fStepPStd` gained the tag-`8` branch (`matan ∘ operand`) and a new
lemma `fStepPStd8_f` (tag-`8` function-level agreement, generic in the node);
`gen/gen_align2.py` regenerates the 3,938-line `Wt0AlignP.lean` with
`fStepP` = 4 literals + `fStepPStd`, a **generic** tag-`8` case in `hfP`
(`fStepPStd8_f`), and

```
sRoot_f263 : (sRoot wt0Cert ctx0 sStep0).f = f263          # standard three
wt0_leaf_f263 : ∀ x ∈ w0Box, 0 < f263 x                    # standard three
```

`opIdx` is unchanged (`tag 7 → a-1`, everything else `→ a`), which is exactly
what tag `8` wants (child index `a`).

## 6. Every changed / new file

| file | status |
|---|---|
| `lean/Wt0MatanData.lean` | NEW, 216 lines, axiom-free (`dP9`) / `[propext, Quot.sound]` (`dMatan`) |
| `lean/Wt0MatanSound.lean` | NEW, 283 lines |
| `lean/GenericSound.lean` | `+1` import, `+5` body lines in `evalStep2` (the `| 8 =>` branch), 4 docstring lines; diff vs baseline = 13 lines; **all statements unchanged** |
| `lean/Wt0Instance.lean` | 6 node entries `(7,id,…)→(8,id-1,…)`; `MatanOracle`+`MatanOracle.step` deleted; `hypStep`=4 literals; `litOK` 4 disjuncts; `opOK` allows 8; `sStep0`/`hstep0`/`wt0_generic_pass` unconditional; the six `X*` literals kept as the emitter's record (no longer in the certificate) |
| `lean/Leaf.lean` | rewritten: `wt0_leaf_e2e`/`wt0_leaf_e2e'` (no hypotheses) |
| `lean/AlignKit.lean` | copy of the landed lane file, recompiled against the new `GenericSound` |
| `lean/AlignKit2.lean` | copy + tag-`8` branch in `fStepPStd` + `fStepPStd8_f` |
| `lean/Wt0AlignP.lean` | generated, 3,938 lines |
| `lean/LeafF263.lean` | NEW: `wt0_leaf_f263`/`wt0_leaf_f263'` |
| `gen/model.py` | exact-rational fold emulator (264/264 validation) |
| `gen/gen_align2.py`, `gen/extract_nodes.py`, `gen/hfP_block.lean`, `gen/nodes.json` | alignment generator + extracted DAG |
| `gen/ProbeMatan.lean`, `gen/ProbeDecide.lean` | `#eval` fold probe / decide-only probe |
| `gen/build*.sh`, `gen/run*.sh`, `gen/base/`, `gen/Wt0MatanData.{sharedPA,bak}.lean` | lane builders, baseline sources, optimisation variants |
| `logs/` | every measurement (see `GATE.md`) |

### Why the tag-`8` mirror is `sStepM`, not `stdStep`

`stdStep` (tags `0`–`6`) is defined in `GenericSound`, whose import surface is
`Wt0JetKit` only.  The `matan` mirror needs `matanBoxOf` (`W1aFJet`, whose
closure includes `Kepler.Nli.Banks.Cell3.NliBanks21`), so adding tag `8` to
`stdStep` would drag that whole closure into `GenericSound` (and into every
module importing it).  The mirror therefore lives in `Wt0MatanSound` as
`sStepM`/`matanSJet`/`stepMatan_sound`; `stdStep`/`stdStep_sound` are left
**byte-identical**, and the lift into `checkNLI2_sound` goes through the
instance's `hstep0` — i.e. a conservative extension, which is what
`checkNLI2_sound`'s `hstep` hypothesis is for.  The statement of
`checkNLI2_sound` is unchanged.

No `axiom` / `sorry` / `admit` / `native_decide` added; no existing *statement*
changed (`checkNLI2`, `checkNLI2_sound`, `stdStep`, `stdStep_sound`,
`fold_sound`, `NNode2`, `NLICert2`, `SJet`, `NLCtx`, `sRoot`, and the whole
`Wt0JetKit`/`W1aFJet`/`LeafKitPrec` surface are untouched).
