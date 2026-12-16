# DELIVERY — lane `t11-prulex-k2-chain-w1` (pRuleX K2 chain continuation)

Date: 2026-12-08. Base: main repo `015f71cf5` + 5546 patch (lane pool
`/tmp/t11-prulex-k2-chain-w1/pool/`, Lean 4.32.2).

## Verdict: `PRULEX-K2-CONDITIONAL`

(implementation-scope conditional; **not** a mathematical negative result)

Scope statement (per AGENTS §7.2):

* **Implemented and proven** (all new modules rc=0/err=0, `#print axioms`
  standard three, zero `sorryAx`):
  - tag-11 **general wide** value channel (`pAtanValuePX`, both signs,
    unconditional covers of `atanValueWide`) and its class-guarded jet
    (`pAtanNativeJetSX`);
  - tag-12 **tight** value channel (`pAtanValuePT`: endpoint-wise band /
    off-band dispatch, π/4 d20 brackets, `(1-|q|)/(1+|q|)` dyadic enclosure)
    and its band-guarded jet (`pAtanNativeJetST`);
  - `NliUnifiedX2` reference-side vocabulary/checker (tag 12 in the rule and
    vocab, `s1encl_atanT`, `s1step_std12`, fold soundness);
  - `pRuleSymK2` + walk + fused terminals with soundness against
    `nliRuleWithX2`;
  - **tag-10 transplant**: `evalStep_covers_of_rule10W12` (hno10 dropped;
    `dAtanOK` transfer through `coversJet`, narrow `coversJet_dAtan`),
    `evalStep_fold_of_pFuseNodesSymK2`, `checkNLI_of_packedCheckK2`,
    `checkNLI6_of_packedK2`;
  - the target transpositions (wide `atan` value/derivative monotonicity on
    the reciprocal regions, tag-12 band-side monotonicity, narrow `atanValue`
    and `atanSecond` monotonicity).
* **End-to-end closed piece (packed check + K2 terminal, rc=0)**:
  Box B `2468307358` **Leaf134** (`11_11_11`, includes the positive-wide
  `+1.0886` and negative-wide `-1.37` tag-11 sites, i.e. exactly the PORT-B11
  gap) — `logs/S2Probe134.out`; and 5546 `5546286427` disj-1 Leaf0
  (atan-free) — `logs/S2Probe104L0.out`.
* **Coverage caveat (quantified, implementation-level)**: leaves containing
  **tag-10** nodes are rejected by the fused terminal's root-slack test
  `pSlackOk`, although the packed **walk succeeds** (kernel diagnostics:
  `walkDbg = none` for all sampled rejects). Cause: the landed tag-10 jet
  `PackedJetX.pAtanJet` carries constant value/derivative brackets
  (`v = [-1,1]`, `g = [0,1]`, `e = PPM1/PUnit`); every tag-10 node widens the
  packed root value box to O(1), so `pInfl < v.lo` fails for leaves whose
  slack is below that width. Measured: Leaf0 packed root `[-1.823, 3.010]`,
  `pInfl = 0.460` (exact slack 0.266); Leaf104 root lo `≈ -2.25`,
  `pInfl = 0.358` (exact slack 0.144). This is pre-existing landed code, not
  introduced here; a tight tag-10 jet (narrow value + `atanSecond`-based
  Hessian) is a well-scoped follow-up lane. The tag-12 `12_10_10` leaves are
  blocked by the same tag-10 nodes, **not** by the tag-12 channel (proven;
  walk passes).
* Nothing here is a mathematical no-go: no counterexample; the tag-11 wide
  and tag-12 channels are proved, and the K2 chain verifies a real Box B
  wide leaf end-to-end.

## Delivered files (patch.diff, 10 new modules, a/lean b/lean headers)

1. `Kepler/Text/TaylorCert/PackedAtanValueW.lean` (old-lane prerequisite,
   byte-identical to `~/c17_backup/.../t11-prulex-tag-coverage-w1/patch.diff`)
2. `Kepler/Text/TaylorCert/PackedJetSymW.lean` (same)
3. `Kepler/Text/TaylorCert/PackedAtanValueX.lean`
4. `Kepler/Text/TaylorCert/PackedJetSymX2.lean`
5. `Kepler/Text/TaylorCert/NliUnifiedX2.lean`
6. `Kepler/Text/TaylorCert/PackedAtanMono2.lean`
7. `Kepler/Text/TaylorCert/PackedFuseSymK2.lean`
8. `Kepler/Text/TaylorCert/PackedToNLI6FoldK2.lean`
9. `Kepler/Text/TaylorCert/PackedToNLI6TermK2.lean`
10. `Kepler/Text/TaylorCert/PackedToNLI6LeafKitK2.lean`

No existing declaration modified; no `set_option` beyond `maxHeartbeats` /
`maxRecDepth` (S2 probes only). The lane pool also contains two old-lane
uncompiled drafts (`PackedAtanMonoW.lean`, `PackedAtanValueT.lean`) which are
**not** part of the patch and not imported by anything delivered.

## Acceptance-relevant facts

* Every delivered theorem: `#print axioms` ∈ {`[propext, Classical.choice,
  Quot.sound]`}, zero `sorryAx` (see Evidence.md §1).
* End-to-end probes: S2Probe134 (Box B wide tag-11) and S2Probe104L0 (5546
  atan-free) compile rc=0 with `leafCheckK2` standard three.
* Main repo: zero lane-caused changes (`git status --porcelain` = 286
  pre-existing T11Pilot755 worktree lines; see Evidence.md §4).
* D5/§7.3: packed check ≈5–10× cheaper per leaf than the unpacked
  `decide +kernel` (11.56 s vs 59.15 s at 369 nodes; 6.08 s at 190 nodes);
  both remain OVER-BAND vs HOL (2.6 h) — cost verdict only.

## Reproduce

```
# from the lane pool (already compiled):
bash /tmp/t11-prulex-k2-chain-w1/work/compile_lane.sh compile Kepler/Text/TaylorCert/PackedToNLI6LeafKitK2
bash /tmp/t11-prulex-k2-chain-w1/work/compile_lane.sh compile Kepler/Text/TaylorCert/S2Probe134
# logs in /tmp/t11-prulex-k2-chain-w1/logs/ ; #print axioms in each .out
```
