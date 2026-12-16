# DELIVERY — `wt0-jet-checker-w1` (2026-11-29, post-ERRATA)

**RETRACTION**: the first snapshot's claim "checker data equals the leaf's `hv263` bit for
bit" was based on an oracle that used the *old loose* matan brackets.  Fixed and
re-verified: see `ERRATA-ACK.md`.  All numbers below are post-fix.

**Verdict**: the generic certificate/checker layer is built and the *gate passes*
(10-node net 40 ms, 1.2× band), and a **faithful** 264-node replay recomputes 258/264
nodes in **0.37–0.58 s net / 11–13 G instructions** with `[propext, Quot.sound]`.
Not delivered: the full 264-node *leaf statement*, because the 28 comp nodes'
`JetEq` elaboration is ≈15 G each (2-check `stepSqrt` already cut 20.7→15.3 G) and
`matan` is still literal data.

## 1. Gate (unchanged protocol, post-fix)

See `logs/GATE.md` for the table.  Key rows:

| variant | nodes | wall | instr | axioms |
|---|---|---|---|---|
| shell (imports + preamble + 5 trivial) | 0 | 3.72–3.89 s | 46.67–48.29 G | — |
| straight-line (`X_n` defs + one `decide +kernel`) | 10 | 3.82–3.87 s | 47.7–49.3 G | [propext, Quot.sound] |
| data-driven (`NLICert` + `checkNLI`) | 10 | 3.78–3.99 s | 49.45–49.48 G | [propext, Quot.sound] |
| sqrt instance (`NLICert`, 6 nodes) | 6 | 3.69–3.72 s | ≤ base | [propext, Quot.sound] |
| sqrt proof (`gate44`, 2-check `stepSqrt`) | 6 | 4.31 s | 63.60 G (net 15.3) | **std three** |
| **faithful 264** (`s_264`) | 264 | 4.28–4.30 s | 59.4–59.5 G (net ~12) | [propext, Quot.sound] |

## 2. Generic vs instance boundary (as requested)

**Generic** (`Wt0JetKit`, 1,340 lines):
* fixed-point arithmetic: `QR` (offset-denominator exact rationals, no gcd),
  `QI` (intervals), `roundQI`/`roundOutK` on the `2^-256` grid, `Int.ediv` flooring;
* the seven spec lemmas: `qadd_spec`, `qsub_spec`, `qneg_spec`, `qmul_spec`
  (with `roundOut`), `qiabs_spec`, `qround_idem`, `qle_spec`;
* `NNode` / `NLICert` (box endpoints, `cq`, `wq`, DAG with absolute operand indices),
  `evalStep` (op tags 0 cst, 1 coord, 2 add, 3 sub, 4 mul, 5 inv, 6 sqrt; `atan`
  reserved), `evalAll`, `dBoxOK`, `checkNLI : NLICert → Bool`;
* the ten-channel `JetD`/`JetEq` relation and the per-op `step*` lemmas (JetEq-level
  soundness, not yet a full `checkNLI_sound`).

**wt0-instance-specific**: the `wt0` box/`cq`/`wq` literals, the 264-node DAG as an
`NLICert` (or as `X_n` defs for the straight-line variant), the `dLit` matan values,
and the semantic bridge `JetEq`-chain → `pos_of_slack` (reusing `mem_VBq`/`mem_PBQ`/
`pos_of_slack` from `Wt0HOL2Kit`).

## 3. Comp-node cost (item 3 of the pivot)

Applied fix (i): the 16 `stepSqrt` side-condition arguments are now folded into two
`dSqrtOK` checks (`dPos/le/positivity/square` all decided in one Bool); `stepSqrt` takes
`hc1 : dSqrtOK Xa.v V1` and `hc2 : dSqrtOK (dVB …) V2` and derives every `UnaryBox`
argument internally (`dSqrtOK_sound : SqrtSide`).  `gate44` net: 20.7 G → **15.3 G**
(−26%).  Remaining ideas in `OPEN_QUESTIONS.md` (specialized per-node step lemmas,
channel-restricted `JetEq`, or `dLit` comp channels — the last needs a user call).

## 4. Faithfulness evidence (post-fix)

* Root: `s_264` proves `(X263.v.lo).n = 887509423340669686594694494730237286389804406886938015689178185715945181823` =
  the leaf's `hv263`.
* All six matan nodes: oracle `v·2^256` == leaf `uC*_vlit` (68,122,172,206,229,253).
* Node 44: `v = ⟨754825735499747749906989721458190243973281660143724117771081939891191475248695,
  754825735499747750022781810695506439396852645152412025624351924556832039288154⟩` = leaf `hv44`;
  `V1 = 3259401140749478981/(5·10^17), 6518802281498957963/10^18` = leaf `uC44`.

## 5. Files

`lean/Wt0JetKit.lean` (kit, RC=0), `lean/Wt0{HOL2,Round}Kit.lean` (inputs, byte-identical),
`gen/` (oracle, DAG dumper, cert/leaf generators, all measured files), `logs/GATE.md`,
`ERRATA-ACK.md`, `OPEN_QUESTIONS.md`, `probes/`.

## 6. Round 2 (comp-node / dMatan / full leaf)

See `ROUND2.md`.  Summary: (c) is a **measured zero** (parent census: every comp node's
parent is `add`/`mul`, both consume all ten channels); (b) is **designed and drafted but
not landed** (stop-loss), expected 2–4 G/node vs the current 15.3; `dMatan` **not
implemented**; the **full 264-node leaf not assembled** (blocked on the comp-node cost:
22 sqrt/inv × 8–15 G ≈ 7–13 s).  The faithful checker replay (`s_264`, net 0.4 s /
11 G) and the 10-node gate stand.  Recompute-vs-literal: **258/264 recomputed, 6 matan
literal (verified equal to the leaf)**.
