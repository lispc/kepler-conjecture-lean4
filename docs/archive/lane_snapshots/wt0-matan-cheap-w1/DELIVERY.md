# DELIVERY — `wt0-matan-cheap-w1`

Lane `/tmp/wt0-matan-cheap-w1`; main repo **read-only** (tracked files
untouched, nothing committed).  Lean **4.36.0** (`611c117bfa`) + Mathlib
`fc4f59e577fe`; 4.36 island built by read-only copy of the sister-lane pool
(`MIGRATION.md`).  Serial, ≤1 Lean, `guard_wait`, no `exec`, no `lake build`,
no `auto_gate.sh`, no instruments.  Snapshot:
`~/c17_backup/lane_snapshots/wt0-matan-cheap-w1/`.  `SORRIED −0`; no new
`axiom` / `sorry` / `admit` / `native_decide` / `set_option maxRecDepth|
maxHeartbeats`.

## 1. Verdict

| asked | result |
|---|---|
| Phase 0: per-node/per-channel slack sensitivity, GO/NO-GO on cheap brackets | **DONE — GO.** Budgets ≥27 % of the value scale, ≥5.75× the shipped width, endpoint-bracket ε ≥ 0.127 absolute; `SENSITIVITY.md` |
| Phase 1: cheapest *sound* bracket within budget, 10-channel shape and final-leaf statements unchanged, `hcheck0 = true`, root slack > 0 | **DONE — P3 order-3/5 value bracket + constant `[-1/3,0]` / `[0,1]` / `[0,2/5]` boxes**; root slack **3.8158e-3** (81.1 % of 4.703e-3), reproducible with `python3 -I gen/repro_final.py`; `hcheck0` standard three; `stepMatanBox`/`matanSJet`/`stepMatan_sound` standard three.  The *bridge lemma's premise terms* change with the representation (see §3) |
| cost gate (corrected): 6 nodes ≤3 s; leaf net ≤11 s | **FAIL** — measured **9.53 s** for the six nodes and **16.48 s net** (see §4); the residual is the frozen `hComp matan` Hessian shape, not the bracket |
| 4.36 environment | island pool, no `lake build`; `Wt0Check`/`Wt0InstanceND` split; known blocker `wt0_generic_pass` maxRecDepth documented (§5) |

## 2. Phase 0 (zero Lean) — go

Exact-rational emulator (`gen/model.py`, validated **264/264 bit-exact** on
the `wt0-dmatan-w1` kernel dump) reproduces the baseline root slack
**4.703035258837886e-3** and then measures, per node and per channel group,
the halo δ* that drives root slack to 0.  Full tables in `SENSITIVITY.md`;
headline:

* `v` is the most sensitive channel: δ* = 0.136 / 0.164 / 0.137 / 0.443 /
  0.608 / 0.595 (nodes 68/122/172/206/229/253), i.e. the admissible value
  bracket is **27 %–229 % of |v|** (min 27.4 % at 68/172).
* `e` is insensitive (>1.0 absolute at all six nodes); the DD bracket can be
  replaced by a constant range (ε* ≥ 0.5 absolute everywhere).
* The endpoint bracket can be widened by **ε* ≥ 0.127 absolute** on every
  node; the alternative order-3/5 bracket (width t³/7) is 22×–3.5× inside
  the budget at every node.
* Root slack is **exactly linear** in every halo: `slack(δ)/slack0 = 1−δ/δ*`
  (6 digits), so budgets compose additively.
* Ideal-box floor: **6.714e-3**; the shipped P9 precision only spends
  2.01e-3 of slack.  The shipped 2.2 s/node is therefore *not* bought by
  bracket precision.

## 3. Phase 1 — the adopted cheap step

`lean/Wt0MatanData.lean` (new body, same exported statements):

```
dP3 t      = [1 − t/3 + t²/5 − t³/7, 1 − t/3 + t²/5]        (lk_matan_direct, width t³/7)
dB13       = [-1/3, 0]         dB1 = [0, 1]         dB2 = [0, 2/5]
dMatan A   = v   = roundQI (gM (dP3 A.v.lo) (dP3 A.v.hi))
             g_i = roundQI (dB13 * A.g_i)
             e_ij= roundQI ((dB2 * PA_j) * PA_i + dB13 * A.e_ij),  PA = dPB A
```

`lean/Wt0MatanSound.lean` proves soundness from **global** range lemmas only.
What is unchanged vs `wt0-dmatan-w1`: the ten-channel *shape* of `hComp matan`
(`v = uC.value`, `g_i = uC.first * g_i`, `e_ij = uB.second * PBq_j * PBq_i +
uB.first * e_ij`), the final-leaf statements (`checkNLI2`, `checkNLI2_sound`,
`sRoot`, `NLCtx`/`NLICert2`/`NNode2`, `JetD`, the *type* of `dMatan`, and
`dMatanOK`), and the types/statements of `matanSJet`/`sStepM`/`stepMatan_sound`.
What changes with the representation: the data-step **definitions**
(`dP9`/`dGE`/`dDP` → `dP3`/`dB13`/`dB1`/`dB2`; the new body uses only `dP3`,
`dGM` and the constants — `dGMD`/`dGMDD` remain defined but are unused), and the
**premise terms** of the intermediate bridge `stepMatanBox`
(`eqUf/eqBv/eqBf/eqBs` are now the constant-box equations `uC.first =
dB13.toQI`, `uB.value = dB1.toQI`, `uB.first = dB13.toQI`, `uB.second =
dB2.toQI`, and the six `show` types spell `(dB2 * PBq_j) * PBq_i + dB13 * e_ij`).
An earlier draft called this "statements unchanged"; that was imprecise.

| box | containment | source |
|---|---|---|
| value `gM (dP3 lo) (dP3 hi)` | order-3/5 bracket over the whole child interval | `lk_matan_direct` (global: `lk_atan_ge_a7` / `lk_atan_le_a5`, derivatives `∓s⁸/(1+s²)`; **not** an alternating bound on [0,1]) + `g_m_vf` |
| first `[-1/3, 0]` | `matanD` range on (0,∞) | `lkB_matanD_gt_zero_pos` (−1/3 <) + `matanD_neg` (<0) |
| `uB.value [0,1]` | `matan` range on (0,∞) | `lk_matan_eq` + `Real.arctan_pos` + `Real.arctan_le_self` |
| second `[0, 2/5]` | `matanDD` range on (0,∞) | `lkB_matanDD_pos` (>0) + `lkB_matanDD_antitoneOn` + `matanDD_zero` (=2/5) |

Two soundness review points requested by the coordinator:

1. **`lk_matan_direct` covers the actual box range.**  Its statement only
   assumes `0 < t`; the proof instantiates the *global* inequalities
   `lk_atan_ge_a7`/`lk_atan_le_a5` (`s ≥ 0`), divides by `√t > 0` and closes
   with `nlinarith [hlo/hhi, hr.le]` — no `[0,1]` restriction.  The actual
   maximum endpoint in the DAG is `VB.hi ≈ 1.4153` (node 253) and `v.hi ≈
   1.2247`, both covered.  (The bracket is *wide* for `t>1`, not unsound:
   width `t³/7`, still inside that node's 1.44 admissible width.)
2. **`[0,2/5]` direction and sign.**  `gMDD Dl Dh = [Dh.lo, Dl.hi]`, so
   `Dl = Dh = [0,2/5]` gives `[0,2/5]`.  `matanUnaryBox` asks for
   `hDDlo : 0 ≤ matanDD(I.hi)` and `hDDhi : matanDD(I.lo) ≤ 2/5`; both follow
   from `lkB_matanDD_pos` / antitone + `matanDD_zero`.  The data side uses
   `dGMDD dB2 dB2`, so `JetEq` is `rfl` on the `second` field and the semantic
   rule `second_mem` is `matanDD_mem_Icc_of_pos` (antitone endpoint
   envelope).  `dMatanOK` still rejects any node with `VB.lo ≤ 0` (checked:
   all six pass in both designs).

Cost-relevant consequence: only the **value** channel still evaluates a
polynomial (`dP3` at the two child endpoints, 2 QR-muls of `t²`,`t³`);
`first`/`second` are constants, so the g/e channels never touch `gMD`/`dDP`.

## 4. Measurements and the cost blocker (4.36 island, `GATE.md`)

| quantity | shipped P9 | this lane (P3+const) | Δ |
|---|---|---|---|
| `Wt0Check` decide leaf (tag 8) | 23.32 s / 265.3 G | **20.08 s / 230.7 G** | −3.24 s / −34.6 G |
| floor (same six outputs as tag-7 literals) | — | 10.55 s / 125.1 G | — |
| six `matan` nodes | 12.77 s / 140.2 G (2.13 s/node) | **9.53 s / 105.6 G (1.59 s/node)** | −25 % |
| leaf net (wall −3.6 s) | 19.72 s (10.7×) | **16.48 s (8.96×)** | −3.2 s |
| per-node marginals | — | 1.94 / 1.96 / 2.05 / 2.3–3.4 / 2.50 / 2.22 s | — |
| root slack (exact model, kcheck0 true) | 4.7030e-3 | **3.8158e-3 (81.1 %)** | −0.887e-3 |

Against the corrected gate: **FAIL** (needs ≤3 s total / net ≤11 s).

**Unit note.**  The **8.96×** above is the `Wt0Check` decide-module metric
(`20.08 s` wall − 3.6 s floor, ÷ 1.84 s/pass).  The **full-leaf projection is
≈11.8×** (unit: `Wt0Instance`-equivalent): adding `hstep0` (`Wt0InstanceND`,
41.56 G / 3.31 s) and the wrapper/final `checkNLI2_sound` application
(≈13.5 G) on top of the decide module gives ≈21.7 s net.  Ledger entry:
13.5× → ≈11.8× (−13 %).  Do **not** cite 8.96× as the leaf debt.

**Where the 9.5 s is.**  The six Hessian channels are fixed by `hComp matan`:
`e_ij = roundQI ((uB.second × PBq j) × PBq i + uB.first × e_ij)` with
`PBq = g ± Σ w|e|` at ~520-bit denominators (the child channels are 2⁻²⁵⁶
dyadics and `w` is 2⁻²⁵⁶).  Each channel therefore does three `QI.mul`
(12 raw QR products) on values growing to ~1040 bits plus one `roundQI`
division; six channels + the `dPB` recomputation + `dVB`/`dMatanOK` give
~17–21 G instructions per node.  The cheapest possible boxes (this lane) only
remove the P9/`dDP` polynomial cost (the remaining 3.24 s).  Kernel reduction
has **no sharing** (each `let`/structure-field access re-evaluates), so
deduplicating `dPB`/`UF` in the source cannot help (consistent with
`wt0-dmatan-w1`'s "sharing dPB paid nothing").  Going below ~1.5 s/node
requires changing the e-channel shape (a different semantic step) or a
checker that materialises node values once — both outside the frozen
`checkNLI2` / `stepMatanBox` / 450-line lane budget.  Reported as the
**measured lower bound** of this representation, not a mathematical NO-GO.

Reproduction of the final slack: `python3 -I gen/repro_final.py` (from the
snapshot root; parses the 264-node cert and the four tag-7 literals out of
`lean/Wt0Check.lean`) prints `root slack = 3.815766639793401367e-03`, asserts
equality with the lane record, and also prints the rejected all-constant-value
variant `-1.559187e-02`; output in `logs/repro_final.txt`.

Independent validation of the emulator + implementation: the Lean
`dMatan w0 w1 w2 X67 = X68` and `dMatan ... X252 = X253` decide checks
(`probe_dmatan_check`, rc 0) are **bit-exact against the model-emitted
literals**, and `hcheck0 = true` is a 264-node kernel decision.

## 5. 4.36 leaf wrapper blocker (known, documented)

`wt0_generic_pass := fun x hx => checkNLI2_sound pre0 wt0Cert ctx0 sStep0
hstep0 hcheck0 x hx` hits an **elaboration** `maxRecDepth` under 4.36 (tactic,
term and `dsimp only [ctx0]` variants; `set_option` forbidden).  Same blocker
as sister lane `nli-checkcell-generic-w1`.  Everything it consumes is green:
`hcheck0` standard three (264-node kernel decision), `hstep0` standard three
(tag 7 / tag 8 / ≤6 dispatch), all step lemmas standard three.  The 4.32
`Wt0Instance.lean` leaf (28.41 s raw / 24.8 s net) remains the reference for
that one wrapper application.  `hstep0` itself was 4.32→4.36 ported with
`simp only [sStep0, if_neg h7]; dsimp only [ctx0]; rw [if_pos h8]`
(`MIGRATION.md`).

`#print axioms` (verbatim, `GATE.md`): `hcheck0`, `hstep0`, `stepMatanBox`,
`matanSJet`, `stepMatan_sound`, `dB1_mem_real`, `dB13_mem_real`,
`dB2_mem_real`, `dMatan` → `[propext, Classical.choice, Quot.sound]`;
`dP3` → no axioms.  Zero `sorryAx`.

## 6. Files

| file | status |
|---|---|
| `lean/Wt0MatanData.lean` | NEW cheap step: `dP3`, `dB1`/`dB13`/`dB2`, `dGM`/`dGMD`/`dGMDD`, `dMatan` (constant boxes), `dMatanOK`; exported names/statements unchanged |
| `lean/Wt0MatanSound.lean` | NEW proof: global-range lemmas + `stepMatanBox` + `matanSJet` + `sStepM` + `stepMatan_sound`; statements identical to `wt0-dmatan-w1` |
| `lean/Wt0Check.lean` | NEW: 264-node cert + `hcheck0` decide-only leaf (4.36 split) |
| `lean/Wt0InstanceND.lean` | NEW: `ctx0`/`sStep0`/`hypStep`/`hstep0` (4.36 split; `wt0_generic_pass` blocked, §5) |
| `lean/GenericSound.lean` | unchanged copy of the `wt0-dmatan-w1` file (tag-8 `evalStep2`), recompiled against the new data |
| `gen/model.py` | exact-rational fold emulator (264/264 validated) |
| `gen/sens.py`, `phase0a.py`, `phase0b.py`, `phase0c.py`, `bits.py`, `emit_floor.py` | Phase 0 harness, bit-size profiler, literal emitter |
| `gen/ProbeAxioms.lean`, `probe_dmatan_check.lean`, `probe_{v,full,const}.lean` | axiom audit + dMatan/model bit-exactness + single-node probes |
| `GATE.md`, `GATE_ERRATA.md`, `SENSITIVITY.md`, `MIGRATION.md` | measurements / retracted gate / Phase 0 / 4.36 island |
| `logs/` | every compile (`.out` + `/usr/bin/time -l` `.time`) and Phase 0 output |
