# DELIVERY — `gamma4-val1e6`（~1e−6 认证值链：π / arccos / mm1 / mm2 / atan）

Date 2026-11-05.  Work order `/tmp/gamma4-val1e6-workorder.md`; read first:
`docs/archive/lane-archives/nli-rest-scout/README.md` §B2 回执 (WBL-2).
Base HEAD `b066d427`; working tree **clean before and after** (all builds are
transient copies, removed by the build script).  No `lake build`, no
`auto_gate.sh`, no `git add/stash/checkout/commit`; every compile is an
independent `nice -n 19 lake env lean <single file> -o <olean>`.

## TL;DR

**V1–V5 all DONE** (V4 per the actually-consumed corner parameter set; the
full 14-bank alphabet is enumerated but only the critical subset is
instantiated — see GAP note).  **Do not prove any bank** — none was proved.

| item | result | precision achieved |
|---|---|---|
| V1 π | `π ∈ (3.14159265358979323846, 3.14159265358979323847)` | **1e−20** (Mathlib `pi_gt_d20`/`pi_lt_d20`, reused) |
| V2 sol0 | `[0.551285596, 0.551285600]` | width **4e−9** |
| V2 tau0 | `[1.54065861, 1.54065870]` | width **9e−8** |
| V2 mm1 | `[1.0120808, 1.0120809]` | width **1e−7** (old 9.4e−3) |
| V2 mm2 | `[0.02541450, 0.02541451]` | width **1e−8** |
| V3 arcsin(1/3) | `(0.339836909, 0.339836910)` | width **1e−9** (local re-proof of the private PA19 kernel) |
| V3 arccos(1/3) | `(1.2309594167, 1.2309594178)` | width **1.1e−9** |
| V3 bridge | `2·arctan(1/√2) = arccos(1/3)` and `arctan(1/(2√2)) = arcsin(1/3)` | exact |
| V4 atan | 9 actual corner arguments + classical `{0, ±1/√2, ±1/(2√2), 1/3, 3, 1}` | **9e−9 … 1.2e−8** |
| V5 kit | `g4v_corner_value_bounds` (reusable) | — |
| V5 `(2hplus,2⁵)` | `gamma4fgcy ∈ [2.23e−6, 2.62e−6]` | width **3.85e−7** (true 2.412783872…e−6) |
| V5 `(√8,2⁵)` | `gamma4fgcy ∈ [−1.6e−7, 1.4e−7]`, contains exact `0` | width **2.9e−7** |
| V5 bonus `(2h0,2⁵)` | `gamma4fgcy ∈ [−5.559154e−3, −5.558775e−3]` | width **3.79e−7** |

**WBL-2 is closed as a value-chain bottleneck**: at the refined argmin
`(2h0, 2⁵)` of `BIXPCGW9455898160`, the kit certifies
`main = gamma4fgcy + 0.00569 ∈ [1.30846e−4, 1.31225e−4]`
(`g4v_bixpcgw_9455898160_margin`) — the bank needs `< 1.31e−4`, and the
certified precision is `~3.8e−7` (≈ 345× tighter than the requirement).

## Files (all new, untracked-then-removed; snapshot only)

| file | lines | content |
|---|---:|---|
| `Gamma4Val.lean` | 360 | V1 π; V3 local order-7/9 sin Taylor + arcsin/arccos brackets + bridge; V2 sol0/tau0/mm1/mm2 |
| `Gamma4ValArctan.lean` | 344 | V4 engine (`arctan_abs_sub_partial_le` order 32) + exact special values + the three `(2hplus,2⁵)` corner arguments |
| `Gamma4ValArctan2.lean` | 121 | V4 extension: the three `(2h0,2⁵)` corner arguments |
| `Gamma4ValCorner.lean` | 424 | corner `dihY` values at `(2h0,2⁵)`, `(2hplus,2⁵)`, `(√8,2⁵)`; exact `S`/`D` formulas; `S`/`D`/`volY` bounds |
| `Gamma4ValCornerKit.lean` | 159 | V5 assembly kit + `(2hplus,2⁵)` and `(√8,2⁵)` certificates + strong self-check |
| `Gamma4ValCorner0.lean` | 251 | V5 at the fold corner `(2h0,2⁵)` + WBL-2 margin witness |
| **total** | **1,659** | each file ≤ 450 lines |

Axioms: **83 audited declarations, all `[propext, Classical.choice, Quot.sound]`**;
zero `sorry`/`admit`/`axiom`/`native_decide`.  Every module ends with a
`#print axioms` block (`logs/*.log` show all 83 lines).

## V5 self-check at `(2hplus,2,2,2,2,2)`

`g4v_corner_2hplus_bounds : 0.00000223 ≤ gamma4fgcy (2*hplus) 2 2 2 2 2 lmfun ∧
… ≤ 0.00000262` (true value `0.0000024127838729499775`, from mpmath 50 dps;
the interval contains it strictly).

At `(√8,2,2,2,2,2)` the kit gives `[-1.6e-7, 1.4e-7]` and
`g4v_sqrt8_selfcheck` conjoins it with Gamma4Sharp's exact
`gamma4_at_sqrt8 : gamma4fgcy (√8) 2⁵ lmfun = 0` — the exact value sits
strictly inside the kit interval.

## What B2's 11 banks still lack

The value chain no longer blocks them (WBL-2 closed: `~4e−7` vs the needed
`<1.3e−4`).  Still missing, both outside this wave:
1. **per-bank corner emission**: the refined argmin corners of all 14 banks
   include `2hminus` coordinates (`2·hminus`, an ε-defined number with no
   rational bracket yet) and 38 of the 47 exact-alphabet `atan` arguments
   extracted in `scratch/atan_params.tsv` are not yet instantiated (the
   generic lemma + 8-decimal recipe handles them mechanically, ~1 line each);
2. **the corner→box reduction**: `gamma4-w6`'s concavity/monotonicity kit
   (out of scope here; the B2 receipt already records the wide-box derivative
   envelope is 106× too loose).
Three of the 14 still need `rad2`/`η`/`dihY` branch switching.

## Reproduce

```
# from ~/repos/kepler-conjecture-lean4/lean
# (the helper copies the file under the repo root, compiles it, then removes it)
/tmp/g4val/build.sh Gamma4Val
/tmp/g4val/build.sh Gamma4ValArctan
/tmp/g4val/build.sh Gamma4ValArctan2
/tmp/g4val/build.sh Gamma4ValCorner
/tmp/g4val/build.sh Gamma4ValCornerKit   # needs Gamma4ValCorner
/tmp/g4val/build.sh Gamma4ValCorner0     # needs Arctan2 + CornerKit
```

## Snapshot contents

`*.lean` (6 modules), `patch.diff` (unified add-diff, 1,695 lines),
`logs/` (6 compile logs with all `#print axioms` lines),
`scratch/atan_params.py|tsv` (enumeration of the 47 exact-alphabet `atn2`
arguments at the 14 banks' refined corners), `Evidence.md`.
