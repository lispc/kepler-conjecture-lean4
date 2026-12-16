# DELIVERY — `wt0-fused-checker-w1`

Lane: `/tmp/wt0-fused-checker-w1`. Main repo read-only (`git status --porcelain`
empty at start and end). No `lake build`, no `auto_gate.sh`, no map instruments.
Serial `nice -n 19`, ≤1 Lean process (`GUARD_LEAN_MAX=1` + `guard_wait`).
Lean 4.32.2, read-only reuse of `/tmp/wt0-generic-literal-w1/pool`,
`/tmp/wt0-jet-box-w1/pool`, `/tmp/wt0-generic-sound-w1/pool`,
`/tmp/wt0-jet-checker-w1/dep/*`; my own oleans in
`/tmp/wt0-fused-checker-w1/pool`. Snapshot:
`~/c17_backup/lane_snapshots/wt0-fused-checker-w1/`.

## Verdict

**NO-GO on the ≤5.53 s/pass (3× HOL) target, and NO-GO on beating the
9.35 s/pass baseline.** The fused single-read checker is implemented and
*proved sound*, but it is **net-neutral** in the full instance:

| variant | wall | instr retired | peak RSS | net vs shell (instr) | net vs shell (wall) |
|---|---|---|---|---|---|
| shell floor (`Shell.lean`) | 3.35–3.37 s | 41.06–41.09 G | 5.55 GB | — | — |
| **baseline** `Wt0Instance` (runs 1/2) | 13.17 / 13.22 s | 160.18 / 159.96 G | 6.83 GB | **118.9–119.1 G** | 9.82–9.87 s |
| **fused** `Wt0Fused` (runs 1/2) | 12.56 / 12.15 s | 160.87 / 160.67 G | 6.81 GB | **119.6–119.8 G** | 9.21–9.78 s |
| **unsound ceiling** `Wt0Ceiling` (all side-condition tests removed) | 11.87 s | 144.74 G | 6.76 GB | **103.7 G** | 8.50 s |

The fused check *is* cheaper in isolation (81 G vs 85 G for the same
`decide`, and 66 G with the side-condition tests removed), but the instance is a
wash because (a) the fold's duplicated side-condition pass is worth only
~1.3 s and (b) the sound side-condition tests re-add ~1.2 s, while (c) the
ten-channel Hessian pass and the instance elaboration (2.7 s) are untouched.

The decisive number is the **unsound ceiling**: even with every `inv`/`sqrt`
side condition free (which is not a sound checker), the fused instance is
**103.7 G = 8.5 s net = 4.6× HOL**, i.e. **1.54× above the 5.53 s target**.
No fused-read variant can reach 5.53 s in this architecture.

## 1. What was built (all proved, standard three, zero `sorryAx`)

`lean/FusedSound.lean` (new module, imports `GenericSound` only, 470 lines):

* `Ten` — the ten channels as an explicit structure (`tenOf`/`tenJet` are the
  `JetD` isomorphism, both `rfl`);
* `sum2T`/`errT`/`inflT`/`vbT`/`pbT` — `dSum2`/`dErr`/`dInfl`/`dVB`/`dPB`
  restated on the ten channels (same formulas, same `if`/`Fin` accessor shape);
* `addT`/`subT`/`mulT`/`invTK`/`sqrtTK` — `dAdd`/`dSub`/`dMul`/`dInv`/`dSqrt`
  restated so that each child channel and each derived box is a *single* `let`
  local of the node body; `invTK`/`sqrtTK` take the child's inflated box as an
  argument so that the side-condition test and the Hessian channels read the
  **same** `vb`;
* definitional bridges, all `rfl`: `tenJet_addT`, `tenJet_subT`, `tenJet_mulT`,
  `tenJet_invTK`, `tenJet_sqrtTK`, `dVB_tenJet`, `dSlack_tenJet`;
* `stepF` (the fused data step, one `Option (Ten × Bool)` per node),
  `FoldF` (ten-channel accumulator + per-node side-condition Bool),
  `slackT`, `checkNLI3` (the fused checker);
* `stepF_imp`, `foldF_snd`, `foldF_imp`, **`checkNLI3_imp_checkNLI2`**.

`lean/Wt0Fused.lean` (generated from `Wt0Instance.lean` by
`gen/gen_fused_instance.py`; everything except the checker call is
byte-identical: same box, same 264 `f` defs, same ten literal jets, same six
`matan` oracles, `ctx0`, `sStep0`, `pre0`, `hstep0`):

```lean
theorem hcheck3 : checkNLI3 pre0 wt0Cert = true := by decide +kernel
theorem hcheck0 : checkNLI2 pre0 wt0Cert = true :=
  checkNLI3_imp_checkNLI2 pre0 wt0Cert hcheck3
theorem wt0_generic_pass ... := ... checkNLI2_sound pre0 wt0Cert ctx0 ... hcheck0
```

**Soundness route**: not a new invariant — the fused data path is proved
*definitionally* the baseline's (`rfl` bridges), so `checkNLI3 = true` implies
`checkNLI2 = true` by a linear fold induction, and `checkNLI2_sound` is reused
unchanged. No statement changed, no existing declaration touched,
`checkNLI2`/`checkNLI2_sound` untouched.

`#print axioms` (from `logs/wf.out`):

```
'Kepler.Text.TaylorSecond.Wt0GF.wt0_generic_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.Wt0GF.hcheck0'          depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorSecond.Wt0GF.hcheck3'          depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorSecond.Wt0GF.hstep0'           depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI3.checkNLI3_imp_checkNLI2' depends on axioms: [propext, Quot.sound]
```

Zero `sorryAx`; no `axiom`/`admit`/`native_decide`; no `maxRecDepth` /
`maxHeartbeats` raise.

## 2. Cost decomposition (probes, net of the import floor)

Import floor (`p_noop`): 3.34 s / 41.35 G. All figures net, in G instructions
(`/ 12.4` ≈ s at this machine's measured rate).

| probe | net G | reading |
|---|---|---|
| `p_fold` (fold only, same side conditions as the baseline) | 22.8 | the fold's side-condition pass |
| `p_v` (+ value channel of the root) | +2.8 | value channel is nearly free |
| `p_g0` (+ one gradient channel) | +5.9 | |
| `p_e00` (+ one Hessian channel) | **+56.9** | one Hessian channel ≈ the whole slack |
| `p_e00x2` (the same demand twice, textual duplicate) | 0.07 G more | duplicate subterms are shared |
| `q_two_defs` (two separately-defined identical demands) | 0.02 G more | sharing is structural, not pointer-only |
| `p_vsum2` (`dSum2`, 3 gradients + value) | 35.1 | |
| `p_verr` (`½ dErr`, 6 Hessians + value) | 82.9 | |
| `p_all` (`dSlackOk` = fold + slack) | **85.1** | slack alone = 62.3 |
| `q_vb` (`dVB` of the root) | 85.3 | same pass, different entry point |
| `q_pb0` (`dPB 0` of the root) | 82.0 | |
| fused `Ten`, side-condition tests **off** (`FusedPath_true`) | 66.1 | best possible fused pass |
| fused `Ten`, tests as in `evalStep2` (`FusedPath_full`) | 81.1 | sound fused check |
| fused `Ent` (derived boxes cached in the entry), tests off (`FusedPath2N`) | 64.2 | cache buys 1.9 G only |

Prefix scaling of the baseline slack (`r_pre*`, net G):
32 → 0.6, 64 → 3.1, 96 → 5.9, 128 → 10.8, 160 → 12.0, 192 → 17.2,
224 → **21.6**, 264 → **85.2**. The last 40 nodes cost **63.6 G** — the cost is
strongly superlinear in DAG depth.

Arithmetic calibration: one 500-bit `Int.mul`, one `Int.ediv` by `2^256` and one
by `1.28e11·2^256` are all below the bare-file floor (2.2 G), and a chain of
160 `QI.mul + roundQI` steps is indistinguishable from the import floor. **The
cost is not the interval arithmetic; it is the kernel's reduction machinery over
the ten-channel term.**

## 3. Why the fused design does not pay (exact bottleneck)

1. `dSlackOk` forces the root's nine non-value channels. Nothing can skip that:
   `dErr` needs `|e00|,|e10|,|e20|,|e11|,|e21|,|e22|`, `dSum2` the three
   gradients, and the check compares against `v.lo`.
2. One Hessian channel alone costs 56.9 G because at every `dMul` the e-channel
   formula demands the child's inflated value box `dVB` (9 channels) and three
   inflated gradient boxes `dPB i` (4 channels each), which recursively demand
   the grandchildren's boxes. The fused step hoists them into `let` locals
   (one read per child channel per body), which is worth only ~5–8%: the kernel
   already shares structurally identical demands (`q_two_defs`).
3. The baseline pays the fold's side-condition pass (22.8 G) *and* the slack
   pass (62.3 G) = 85.1 G. The fused fold merges them into one pass (66.1 G with
   tests off), but the sound tests of the 18 unary nodes then cost 15 G on top
   (81.1 G), because `dInvOK (dVB A)` re-derives the child's box in a different
   demand than the parent's e-channel formula. Net: 85.1 → 81.1 G in isolation,
   and a wash in the instance once the implication proof is added.
4. The instance itself carries 34 G (2.7 s) of non-check cost (cert literal,
   264 `f` defs, `ctx0`, `hstep0`, the four `hmem` proofs). That is 28 % of the
   net and is not addressable without changing the statement.
5. **Unsound ceiling**: with all side-condition tests removed (not a check at
   all) the instance is still 103.7 G = 8.5 s net = 4.6× HOL.
6. Kernel depth: the baseline fold sits just below the default
   `maxRecDepth = 1000` (fold depth 2·264 plus the channel depth). The
   `Ent` (derived-box cache) design's channels are one unfold deeper and hit
   `maximum recursion depth has been reached` with *either* eager or lazy side
   conditions (`FusedPath2E`, `FusedPath2L`). Raising `maxRecDepth` is
   forbidden, so the only design where the tests would be free (cached `vb`
   shared between the test and the channels) is unavailable.

## 4. Where the remaining factor actually is

The measured floor for a sound one-`decide` wt0 checker in this representation:

```
Hessian-dominated ten-channel pass   62 G ≈ 5.0 s
instance elaboration (cert + f-defs) 34 G ≈ 2.7 s
-----------------------------------------------
net floor                                   ≈ 7.7 s  = 4.2× HOL
```

The 3× band (5.53 s) is **1.4× below that floor** and even the unsound ceiling
(8.5 s) is 1.54× above it. Per AGENTS §7.2 this is a statement about *this
representation / this engine / this one-`decide` architecture*, not about the
mathematics.

The one lever with a large expected win is **DAG segmentation** (cell
architecture): the prefix scaling (224 nodes = 21.6 G, 264 = 85.2 G) says the
top 40 nodes carry 63.6 G, so cutting the cert at the ~20 boundary literals and
checking each segment with its own `decide` (gluing with a root `JetEq`
extracted from each segment's `fold_sound`) should collapse the superlinear
factor. That needs (a) a generic `checkNLI*_rootJet : check = true → ∃ S, JetEq S.J root`
extraction, (b) a generated segmented instance whose `hypStep` returns each
segment root's `SJet`, and (c) the boundary data as `JetD` literals (one per
cut, ~0.4 G elaboration each). Not attempted here: it is a new architecture
(~250+ lines + generator), beyond this pilot's stop-loss.

## 5. Files

```
lean/FusedSound.lean     NEW: Ten/Ten-steps/FoldF/checkNLI3 + the implication proof (470 lines)
lean/Wt0Fused.lean       NEW: the wt0 fused instance (896 lines, generated; 264 f-defs + cert unchanged)
lean/Wt0Ceiling.lean     probe-only UNSOUND ceiling instance (tests removed; not a checker)
lean/FusedSoundNT.lean   the ceiling module's data path
lean/probes/             all cost probes (p_*, q_*, r_* prefix, m_* arithmetic, FusedPath*, FusedPath2*, MicroChain)
gen/                     gen_fused_probe.py, gen_fused2.py, gen_fused_instance.py, gen_probes{,2,3}.py,
                         gen_micro.py, dag_shape.py, build.sh, run.sh
logs/                    every .out/.time from this round (see GATE.md)
```

Nothing landed in the main repo; `SORRIED −0`; no `sorry`/`axiom`/`admit`/
`native_decide` added; no `maxRecDepth`/`maxHeartbeats` change; no statement or
definition change; `GenericSound.lean` and `Wt0Instance.lean` byte-identical to
the `wt0-generic-literal-w1` baseline.

## 6. Reproduce

```
cd /tmp/wt0-fused-checker-w1
./gen/build.sh GenericSound gs            # 4.26 s
./gen/build.sh FusedSound fs              # 3.82 s, 0 errors
python3 -I gen/gen_fused_instance.py      # src/Wt0Fused.lean
./gen/build.sh Wt0Instance inst           # baseline  13.17 s / 160.18 G
./gen/build.sh Wt0Fused wf                # fused     12.56 s / 160.87 G
./gen/build.sh Wt0Ceiling wc              # ceiling   11.87 s / 144.74 G (UNSOUND)
./gen/run.sh Shell.lean shell2            # floor      3.35 s /  41.09 G
```
