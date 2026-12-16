# DELIVERY — `wt0-jet-box-w1` (2026-11-29, round 3)

Task: implement `stepSqrtBox`/`stepInvBox` (opaque boxes + four data equations), measure
the 6-node sqrt probe against the ≤4 G/node target, repeat for `inv` / a mixed probe, and
assemble the full 264-node leaf only if the target is met.

## Verdict

* **`stepSqrtBox` / `stepInvBox` implemented and compiling** (lane kit, rc=0).
* **6-node sqrt probe: 4.17 G net / 3.87 s wall (−shell) — sqrt node 2.86 G** (target
  ≤4 G/node, was 15.3 G). `#print axioms eq44` = `[propext, Classical.choice, Quot.sound]`.
* **Key diagnosis**: the 15.3 G was *not* the box shape — it is the inline `(by decide)`
  repeated 5× inside each `sqrtUnaryBox` argument. Naming the side facts as theorems
  alone gives 4.00 G (51.40 G total); the box formulation gives 4.17 G (51.57 G) and is
  the cleaner interface. Ablation table in `ROUND3.md` §2.
* **inv**: 24-node real inv closure (`probe199`) 6.07 G net (0.25 G/node); **mixed**
  (sqrt+inv, 28 nodes, `probe200`) 7.29 G net (0.26 G/node).
* **Full 264-node leaf assembled**: 264/264 node data + 264 `JetEq` statements,
  **258 proved + 6 `matan` hypotheses** (verified literal hand-offs, `dMatan` not
  implemented this round). Compiles with
  `#print axioms …wt0_leaf_pass = [propext, Classical.choice, Quot.sound]`
  (`eq263` also std three; root cross-check `(X263.v.lo).n = 887509…823` = `hv263`).
  **15.30 s / 210.0 G instr / 7.40 GB peak RSS / 1,654 lines (130,082 B) / olean 2.7 MB.**
* **Time target not met**: net 11.6 s vs ≤3.7 s (2×) / ≤2.2 s (1.2×). The gap is the
  `JetEq`-chain elaboration cost, superlinear with chain depth (last 64 nodes
  1.47 G/node). Same DAG as data only (`s_264`) = 0.4 s net / 11–13 G.
  Best next lever: per-node channel-level `JetEq` (nine constant-size lemmas) →
  linear chain; the structural fix is the generic `checkNLI_sound`.

## Constraints honoured

No `sorry` / `axiom` / `admit` / `native_decide` in the kit or the leaf (the `matan`
nodes are explicit theorem hypotheses, not axioms). No `maxRecDepth` / `maxHeartbeats`
raised (`decide +kernel` is a tactic mode, not a limit change). No `Rat`/`Dyadic`/
`IExpr`/`2^n`/gcd in the checker path. Serial `nice -n 19 lean`, ≤1 process. Main repo
untouched (`git status --porcelain` empty at start and end); nothing landed.

## Fidelity note

The four literal-data nodes (`π`, `√2`, `mm1`, `mm2`) are **not** hypotheses: their data
interval's containment of the true constant is *proved* (`mem_of_QR_le` for the decimal
grid literals, `sqrt2_mem_of_QR` for the tight grid-rounded `√2`). Only `matan` is
handed off by hypothesis (six of them), exactly the round-2 split.

`wt0_leaf_pass` is therefore conditional on six `JetEq` hypotheses (one per `matan` jet)
and on nothing else: `∀ x ∈ w0Box, 0 < f263 x`.

Files: `ROUND3.md` (all measurements + per-node table + gap/lever), `GATE.md`,
`OPEN_QUESTIONS.md`, `lean/Wt0JetKit.lean` + `lean/Wt0JetKit.patch.diff`,
`gen/*`, `logs/*`, `SHA256SUMS`.
