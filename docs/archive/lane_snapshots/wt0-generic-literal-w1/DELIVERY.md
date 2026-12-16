# DELIVERY — `wt0-generic-literal-w1`

Lane: `/tmp/wt0-generic-literal-w1`. Main repo read-only (`git status --porcelain`
empty at start and end). No `lake build`. Serial `nice -n 19`, ≤1 Lean process,
Lean 4.32.2 / `.lake-432` pools (read-only reuse of
`/tmp/wt0-jet-box-w1/pool` + `/tmp/wt0-generic-sound-w1/pool`, my own oleans in
`/tmp/wt0-generic-literal-w1/pool`). Snapshot:
`~/c17_backup/lane_snapshots/wt0-generic-literal-w1/`.

## Verdict

| item | asked | result |
|---|---|---|
| 1. cert emitted from the **checker's own `dOp`** | yes | **DONE** — `gen/dump_lits.lean` → `logs/dump2.out`, 264 jets; node 263 `v.lo.n` = `887509423340669686594694494730237286389804406886938015689178185715945181823`, identical to `s_264`'s `gate_eval` (independent cross-check) |
| 2. literal-carrying cert + verified step | reach ≤3.7 s net (2×) | **NOT REACHED, not landed**. Per-node literals: 27.46 s / 344.4 G (**regression**). Root literal + verified equality: 13.64 s / 159.7 G (≈ baseline). Baseline restored and measured: **13.21 s / 159.3 G**, net vs shell **9.63 s / 119.1 G** = **2.6× over the 2× target** |
| 3. `f263` alignment at default `maxRecDepth` | close it | **BLOCKED**, exact goal + smallest sound fix below. `AlignKit.lean` (fold-level alignment machinery) compiles, standard three |
| 4. full measurement + axioms | yes | **DONE** (table in `GATE.md`); all standard three, zero `sorryAx` |
| 5. no `dMatan` / 80-cell / glue / native_decide / raised limits | yes | respected |

## 1. The checker's own per-node `dOp` dump

`gen/gen_probe.py` emits `gen/dump_lits.lean`: imports the existing
`Wt0Instance`, restates `NLI2.evalStep2`'s data path as a computable `def`, and
`#eval`s the fold, printing all 264 output jets as closed `dLit` terms
(all ten channels). This is the *checker's* arithmetic (`Wt0JetKit`'s
`dRat/dCoordK/dAdd/dSub/dMul/dInv/dSqrt`), not the emitter's `dag_grid.json`
channels — the mismatch the pilot hit (node 44 `e00/e10/e11`, 45 `e11`,
58 `e00`) does not arise here because the probe never reads those channels.

Independent cross-check: `NODE|263`'s `v.lo.n` equals the `s_264` `gate_eval`
constant exactly.

## 2. Why the literal fix does not pay (measured)

The pilot's model was "fold 3.0 s + slack 8.1 s, slack on a literal ≈ 0 ⇒ ~3.0 s".
The missing term is the **verification of the literal**, which forces the folded
root again. Probes (each imports `Wt0Instance.olean`; import overhead ≈ 3.4–3.5 s
/ 40 G, so net values subtract that):

| probe | wall | instr | net vs import |
|---|---|---|---|
| no-op fold (walk only) | 3.66 s | 40.6 G | ≈ 0.26 s / 2.6 G |
| fold with `evalStep2` (real data) | 7.00 s | 65.0 G | 3.35 s / 24.4 G |
| fold + `dSlackOk` on the **computed** root | 11.85 s | 125.7 G | 8.35 s |
| fold + `decide (rootLit = root)` | 12.00 s | 125.6 G | 8.50 s |
| fold + `dSlackOk` on the **literal** | 6.59 s | 65.1 G | 3.09 s |

So: slack on a literal is indeed ≈ 0, but proving `rootLit = root` costs exactly
what the slack on the computed root cost (the kernel must evaluate the root's ten
channels once either way). The Lean kernel has no memoisation, so the literal can
only save the *projection* cost, never the *evaluation* cost.

Prefix scaling of the data fold (66/132/198/264 nodes): 1.0 / 10.6 / 17.0 / 24.4 G
net — linear-ish in term work, so the fold itself cannot be reduced.

Variants measured (full `Wt0Instance.lean` compile, same `GenericSound`):

| variant | wall | instr | peak RSS |
|---|---|---|---|
| baseline (proven `wt0-generic-sound-w1`) | 13.16–13.21 s | 158.4–159.3 G | 6.83 GB |
| root literal + verified equality (`rootLit`) | 13.64 s | 159.7 G | 6.83 GB |
| per-node literals, each checked in `evalStep2` | 27.46 s | 344.4 G | 7.57 GB |
| per-node literals, *without* the check (elaboration only) | 9.88 s | 148.2 G | 5.97 GB |

Per-node literals fail twice: the 758 KB of closed jets cost ~110 G to elaborate,
and the kernel's accumulator walk blows up on the large terms. The root literal
is neutral-to-slightly-worse. **The baseline is the measured-good version and is
what the snapshot ships.**

Floor analysis: any sound root check evaluates the DAG's ten channels once
(≈5.1 s net measured); the target 3.7 s net is *below* that floor, so no
literal-carrying variant can reach it. The 2× target as specified is unreachable
with this one-`decide` architecture; the single best next lever would be to
attack the ≈5.1 s root evaluation itself (e.g. a per-channel, single-read
`dSlackOk` and dropping the unused gradient channels from `JetEq` for the slack
path — worth ~30 %, still ≈3.6 s of evaluation, i.e. at best ≈7 s net).

## 3. `f263` alignment — blocked, exact diagnosis

New file `AlignKit.lean` (imports `GenericSound`, 248 lines) contains the whole
generic alignment layer, proven and standard-three:

* `fStepStd` — the function-level mirror of `stdStep` (tags 0–6, data-only side
  conditions dropped because they only decide `none`-ness);
* `stdStep_f` — `fStepStd` produces exactly the `.f` of every `stdStep` success;
* `fold_map_f` — lifts the step agreement through `Fold` (linear induction);
* `sRoot_f_eq` — a passing certificate plus a function-level fold whose head is
  `ff` pins `(sRoot ...).f = ff`.

What does **not** close is the concrete evaluation
`Fold fStep0 wt0Cert.nodes [] = some [f263, …, f0]`:

* as a single `rfl` the kernel reports `maximum recursion depth has been reached`;
* the per-node chain (264 shallow `rfl`s, accumulator written with node
  functions) works up to a 120-element accumulator and fails at 128 with the same
  error. Isolation (all with a 128-element accumulator written as defs):
  - `acc128.length = 128 := rfl` — **OK**;
  - `nthOptG acc128 125 = some f2 := rfl` — **OK**;
  - `acc128.length - 1 - 127 = 0 := rfl` — **FAILS**.

So the blocker is `idxGetG`'s index arithmetic: `prev.length - 1 - i` reduces
`Nat.sub 127 127` non-tail (depth ∝ min(m,n)), and 264 nodes exceed the default
`maxRecDepth = 1000` (~8 depth units per accumulator element). It is *not* the
function unfolding, and *not* `List.length`/`nthOptG` (both pass at 128).

Smallest sound fix (no statement change, no limit raise): make the index a
**literal position**. Add one definitional helper

```lean
def idxAt (prev : List α) (pos : Nat) : Option α := nthOptG prev pos
```

and a fold variant that hands the step the position `k - 1 - n.a` computed once
per node (by the meta-level simplifier, `Nat.reduceSub`, i.e. a shallow proof
term), with the bridge hypothesis `prev.length - 1 - n.a = pos` carried in the
fold invariant. `nthOptG` is tail-recursive and passes at depth 128; the index
positions are then literals for all 264 nodes. This is one helper + one invariant
in `AlignKit`; it changes no statement and no checker code.

Per the task's instruction, `wt0_leaf_pass` is **not silently restated**: the
shipped leaf is the honest `wt0_leaf_generic` about `(sRoot ...).f`. The
user-visible gap is exactly `(sRoot ...).f = f263`.

## 4. Files

```
lean/GenericSound.lean   baseline (byte-identical to wt0-generic-sound-w1)
lean/Wt0Instance.lean    baseline (byte-identical)
lean/Leaf.lean           baseline wt0_leaf_generic
lean/Shell.lean          baseline
lean/AlignKit.lean       NEW: generic alignment layer (compiles, standard three)
gen/gen_probe.py         checker-side per-node dOp dump generator
gen/dump_lits.lean       generated dump probe
gen/gen_instance2.py     cert generator (rootLit / per-node variants)
gen/gen_leaf.py          per-node chain generator (blocked at 128)
variants/GenericSound.rootlit.lean    root-literal checker variant (compiles)
logs/                    all measurements (see GATE.md)
```

Nothing landed in the main repo; `SORRIED −0`; no `sorry`/`axiom`/`admit`/
`native_decide` added; no `maxRecDepth`/`maxHeartbeats` change.
