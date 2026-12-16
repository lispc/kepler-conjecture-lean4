# DELIVERY — lane `packed-ops-ext-w1` (packed inv/sqrt/atan + domination soundness)

Base HEAD: `7b0428cd9` (main repo `~/repos/kepler-conjecture-lean4`).
Date: 2026-12-03. Executor: single lane agent. Zero tracked changes in the main repo
(`git status --porcelain` empty before, during and after; verified at the end).

## 1. Verdict

**GO.** The T11 `1_1_1` 149-node leaf, checked with **every** node — including the
13 `inv`/`sqrt`/`atan` nodes that the landed packed checker delegated to the kit's
exact `evalStep` — in packed `2^-96` `Int` arithmetic, costs

| path | checker-only (same machine, same runs) |
|---|---|
| landed `pCheck` (13 exact delegations) | **3.16 s/leaf** (7.64 s module − 4.48 s base) |
| new `pCheckX` (0 delegations) | **1.92 s/leaf** (6.40 s module − 4.48 s base) |
| A2 (target, for reference) | 2.31 s/leaf |
| S1 (source, for reference) | 16.1 s/leaf |

`1.92 s < 2.31 s` ⇒ GO. Speedup vs the landed packed checker **1.65×**; projection at
15,632 leaves (4_4_4 family, A2 2.31 s/leaf baseline): **8.34 h** vs 10.03 h (A2) vs
13.72 h (landed packed) vs 69.9 h (S1).

Three runs each, `nice -n 19 lake env lean` single-file islands, one other lane
(`c549-full-reemission-w1`) holding one lean process at ~6 GB throughout; base =
identical module with the `decide` replaced by `trivial` (4.44/4.48/4.53 → 4.48 s).

## 2. What was added (4 new modules, 1,590 lines, pure addition)

`patch.diff` (headers `a/lean/... b/lean/...`, relative to `7b0428cd9`,
`git apply --check` = 0) adds:

* `lean/Kepler/Text/TaylorCert/PackedExt.lean` (796 lines)
  * `pInv` — packed outward reciprocal `packQI I.toQI.inv`: two `Int.ediv`s on
    96/192-bit numbers, no rational composition; `covers_pInv` /
    `covers_inv_hom` (both signs, one formula because `x ↦ x⁻¹` is antitone on
    each half-line), `wfI_pInv`;
  * `pInvFirst` / `pInvSecond` — the `dInv` brackets `(I⁻¹·I⁻¹).neg` and
    `2·((I⁻¹·I⁻¹)·I⁻¹)`, mirrored through `PQI.mul` (`covers_pInvFirst/Second`);
  * `pSqFactor` / `pSqFactorP` / `pSqSecond` — the `dSqrt` brackets
    `(2V)⁻¹` and `((2V)⁻¹·(2W)⁻¹).neg`, with the grid sign tests
    `pScaleTwoOK` / `pScaleTwoPOK` (their extra `dInvOK` on the `2^-S` image of
    `2V` is what makes the packed reciprocal sign-definite);
  * the **constant** `atan` brackets `pPM1 = [-1,1]`, `pUnit = [0,1]` with
    `atanValue_bracket` / `atanFirstRaw_bracket` / `atanSecondRaw_bracket`
    (proved from the `AtanN` Taylor windows: `atanNLo ≥ 0`, `atanNHi ≤ 1` on
    `[0,1]` via `monotoneOn_of_deriv_nonneg` and the existing derivative-gap
    lemmas), plus `covers_pPM1_atanValue` / `covers_pUnit_atanFirst` /
    `covers_pPM1_atanSecond` through `covers_roundQI_p`;
  * guard monotonicity `dInvOK_mono`, `dSqrtOK_mono`, `atanR_mono`,
    `covers_mul_QI`, `covers_trans`, `dPos_of_toQ`/`dNeg_of_toQ`.
* `lean/Kepler/Text/TaylorCert/PackedJetX.lean` (247 lines)
  * `pInvJet`, `pSqrtJet`, `pAtanJet` — packed mirrors of `NLI6.dInv` /
    `NLI6.dSqrt` / `NLI6.dAtan` with the same channel formulas and the same
    four-term grouping;
  * `coversJet_pInvJet` / `coversJet_pSqrtJet` / `coversJet_pAtanJet` — each
    packed output contains the kit rule on the exact images of the packed
    children (under the packed guards), and `wfP_p*` (symbolic validity, so the
    fold's `wfP` precondition is maintained without any `pjWfB` on tags 5/6/10).
* `lean/Kepler/Text/TaylorCert/PackedRuleX.lean` (361 lines)
  * `pRuleXWith` — tags 5/6/10 packed, **every other tag is `pRuleWith`
    verbatim** (`rfl`), so the landed proof covers them;
  * `pRuleX_sound` — per-node dominance (tags 0–4/7 by `pRuleWith_sound`,
    tags 5/6/10 by the new `coversJet_p*` plus the guard implications
    `dInvOK (pVB) ⇒ dInvOK (dVB)`, `dSqrtOK (pVB) ⇒ dSqrtOK (dVB)`,
    `atanR (pVB) ≤ 1 ⇒ atanR (dVB) ≤ 1`);
  * `pCheckNodesX` / `pCheckX` / `pCheckX_nliCheck` — the same forward walk and
    the same fold reduction as `PackedCheck`.
* `lean/Kepler/Text/TaylorCert/PackedT11X.lean` (186 lines)
  * `t11PackedCheckX : pCheckX PackedT11.t11Lit7P PackedT11.t11WP NliT11.cert = true`
    (one kernel decision, 149 nodes, no delegation);
  * `t11PackedValidX` / `t11PackedValidX_exists` — end-to-end `ValidA` for the
    leaf's own `targetFun`, **literally the same statement shape** as
    `NliT11.t11Exists` / `PackedT11.t11PackedValid_exists`;
  * 5 negatives + 1 positive control (§5).

No existing statement, definition, certificate or landed result is modified.

## 3. Acceptance (standard three, zero sorryAx)

`#print axioms` (raw output in `Evidence.md` / `logs/final-PackedT11X.log`):

```
t11PackedCheckX        : [propext]
t11PackedValidX        : [propext, Classical.choice, Quot.sound]
t11PackedValidX_exists : [propext, Classical.choice, Quot.sound]
```

Zero `sorryAx` anywhere (grep over all four modules' logs = 0). The three
dominance/guard lemmas are also standard three
(`pRuleX_sound`, `pCheckNodesX_soundWith`, `pCheckX_nliCheck`).

Compiled as four serial single-file islands, ≤1 lean process, one at a time:

```
nice -n 19 lake env lean -R /tmp/packed-ops-ext-w1/new \
  -o .lake/build/lib/lean/Kepler/Text/TaylorCert/PackedExt.olean \
  /tmp/packed-ops-ext-w1/new/Kepler/Text/TaylorCert/PackedExt.lean
# then PackedJetX, PackedRuleX, PackedT11X (same shape)
```

Timings 5.11 / 4.49 / 4.73 / 7.33 s; peak RSS 5.5 / 5.5 / 5.5 / 5.9 GB
(`/usr/bin/time -l`); `kern.memorystatus_vm_pressure_level` = 1 throughout.

## 4. Measurements (same machine, `nice -n 19`, base-subtracted)

All numbers are `time` real on the island compile minus the same module with the
`decide` replaced by `trivial` (base). See `Evidence.md` §3 for the raw runs.

| object | nodes | landed `pCheck` | `pCheckX` | delta |
|---|---|---|---|---|
| T11 `1_1_1` (13 special: 4 inv/6 sqrt/3 atan) | 149 | 3.16 s | **1.92 s** | −1.24 s (−39%) |
| C549 (2 inv/1 sqrt/1 atan) | 93 | 1.33 s | 1.22 s | −0.11 s (−8%) |
| Ox `vol_t` leaf 0 (3 inv) | 93 | 0.97 s | 0.93 s | −0.04 s (noise) |
| Ox `vol_t` leaf 2 (3 inv) | 93 | 1.00 s | 1.03 s | +0.03 s (noise) |

Per-tag diagnostics:

* **Micro-benchmark** (one node on a hand-made all-nonzero `PJet 6`, all 28
  channels forced): `pInvJet` / `pSqrtJet` / `pAtanJet` each cost **< 0.05 s**
  (4.49 / 4.45 / 4.48 vs base 4.55) — the packed node arithmetic is free.
* **Prefix scan** of the real T11 DAG (`pCheckNodesX` on `nodes.take k`,
  base 4.45 s): `take 71` (70 nodes, no 5/6/10) 4.49; `take 72` (first sqrt)
  5.29 → **+0.80 s**; `take 73` (inv) 5.32 (+0.03); `take 74` (mul) 5.28;
  `take 75` (first atan) 5.63 (+0.35); `take 98` 5.76; `take 131` 5.84;
  `take 141` 5.87; `take 148` 5.96; full 149 nodes 6.40 (1.92 s).
* **Same-prefix comparison against the landed rule** (`pCheckNodes`, same
  probes): `take 71` 4.17, `take 72` 4.99, `take 98` 5.77, `take 131` 6.95,
  `take 141` 7.06, `take 148` 7.08.
  ⇒ two regimes:
  1. **shallow nodes (≤ ~98)**: delegated and packed cost the *same*
     (`take 72` ≈ +0.8 s both) — that cost is the *forcing of the `pVB`/`pPB`
     inflation of the guard's child* (the 784-`mulUp` double sum), which any
     rule keeping the kit's `dInvOK (dVB)` / `dSqrtOK (dVB)` / `dAtanFOK (dVB)`
     guards must pay. The packed node arithmetic itself is < 0.05 s.
  2. **deep nodes (118 sqrt / 119 inv / 121 atan / 130 sqrt)**: `take 71→131`
     costs +2.78 s delegated but only +1.35 s packed (≈ **1.4 s saved in that
     block**); `take 71→148`: +2.91 vs +1.47. There the exact `QI.inv` /
     `QR.mul` / `roundQI` on the accumulated huge denominators dominate, and
     the packed rule removes them.
  The residual packed floor (1.92 s) is the shared `pVB` machinery, not the
  three ops. (A cheaper over-approximation of `pVB` — e.g. max-based instead of
  weighted-sum-based — could shrink it further, at the price of looser guards;
  not attempted here.)

Why C549/Ox do not get faster: their `inv` children are cheap (small exact
denominators), so the delegated exact `dInv` was already cheap; the landside
cost there is the packed `pVB` work that both paths pay. T11's sqrt/atan
children carry the accumulated denominators, which is where exact delegation
was expensive.

## 5. Negative controls (kernel `decide` rejects) + positive control

All five are `decide +kernel` proofs of `= false` (axioms `[propext]` /
`[propext, Quot.sound]`, no `sorryAx`):

| # | test | why it must fail |
|---|---|---|
| 1 | `neg_inv_zero` | reciprocal of a value box exactly `[0,0]` (`dInvOK` on the value) |
| 2 | `neg_sqrt_bracket` | `sqrt` bracket with `p1² = 1/25 < 4` (does not cover the square) |
| 3 | `neg_atan_range` | `atan` argument box `[2,2]` (`atanR > 1`) |
| 4 | `neg_inv_infl_zero` | value `1`, gradient box `[-1,1]` ⇒ packed `pVB = [0,2]` straddles zero (inflation guard) |
| 5 | `neg_t11_bad_sqrt` | the landed 149-node T11 DAG with every `sqrt`'s `p0` replaced by `1` |

Positive control: `pos_t11_landed` — the same certificate still passes the landed
`pCheck` (so the negatives fail on the tampered data, not on the harness).

## 6. Honest notes / deviations

1. **`atan` uses constant brackets.** The value channel of `pAtanJet` is the
   constant `[-1,1]` and the derivative brackets are `[0,1]` / `[-1,1]`; this
   trades hint *width* at the three `atan` nodes for a rule that never
   evaluates a Taylor polynomial in the kernel. Widening is soundness-neutral
   (a wider hint is still a valid enclosure, `ValidA` is unaffected — verified
   end-to-end by `t11PackedValidX_exists`), and it cannot tighten any guard:
   a `sqrt`/`inv` guard can only *fail* on a wider interval, and no
   `inv`/`sqrt` node of this leaf depends on an `atan` output (checked on the
   DAG: the three `atan` nodes feed only one `add` each). A tight packed
   `atanValue` would be a separate (much larger) mirror of the order-19 Taylor
   evaluation and is not attempted here.
2. **Extra guards.** The packed `sqrt` rule tests, beyond the kit's
   `dSqrtOK` on the child value and the packed `pVB`: `dInvOK` on the
   `2^-S` image of `2V1`, of `2V2` and of `2·pVB` (`pScaleTwoOK` /
   `pScaleTwoPOK`). This is `strictly stronger` than the kit guard (it makes the
   packed reciprocal sign-definite on the grid); leaves whose brackets are too
   small for the grid would be rejected (none of T11/C549/Ox).
3. **`pCheckX` has no root slack test**, exactly like the landed `pCheck`; the
   accepted root hint is an enclosure (`ValidA`), not a positivity witness.
4. **Pool discipline.** The four new modules were compiled into
   `.lake/build/lib/lean/...` (new file names only — no existing olean touched,
   `find ... -newer` checked) so that the import chain could resolve; the new
   oleans were deleted after the measurements so the main pool is left as found.
   `git status --porcelain` = empty.
5. Concurrency: ≤1 lean for this lane at any time; one other lane
   (`c549-full-reemission-w1`) held 1 lean / ~6 GB throughout (`pressure` = 1,
   no pageouts observed). No `lake build`, no `auto_gate.sh`, no map instruments.

## 7. Reproduction

```
mkdir -p /tmp/repro && cd /tmp/repro
git clone ~/repos/kepler-conjecture-lean4 . && git checkout 7b0428cd9
git apply ~/c17_backup/lane_snapshots/packed-ops-ext-w1/patch.diff
cd lean
for f in PackedExt PackedJetX PackedRuleX PackedT11X; do
  nice -n 19 lake env lean -o .lake/build/lib/lean/Kepler/Text/TaylorCert/$f.olean \
    Kepler/Text/TaylorCert/$f.lean || break
done
```
(Adjust the `-R` root / `-o` target to the island convention of the day.)
The measurement probes are snapshotted under `src/probes/`
(`PxBase2`/`PxDeleg`/`PxPacked` for T11, `Po*` Ox, `Pc*` C549, `PxMic*`
per-node micro-benchmark, `PxTake*` prefix scan).
