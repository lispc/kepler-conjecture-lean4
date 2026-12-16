# DELIVERY — `wt0-align-w1`

Lane: `/tmp/wt0-align-w1`. Main repo read-only (`git status --porcelain` empty at
start and end; nothing landed, no commits, no push). Serial `nice -n 19`, ≤1 Lean
process (`GUARD_LEAN_MAX=1` + `guard_wait`), Lean 4.32.2 / `.lake-432` pools
read-only reuse of `/tmp/wt0-generic-literal-w1/pool` (AlignKit, GenericSound,
Wt0Instance oleans), `/tmp/wt0-jet-box-w1/pool` (full `Kepler/` tree:
Wt0JetKit/LeafKit), `/tmp/wt0-jet-checker-w1/dep/*`; my own oleans in
`/tmp/wt0-align-w1/pool`. Snapshot: `~/c17_backup/lane_snapshots/wt0-align-w1/`.

## Verdict

| asked | result |
|---|---|
| close `(sRoot wt0Cert ctx0 sStep).f = f263` at default `maxRecDepth = 1000` | **DONE** — `Wt0GILeaf.sRoot_f263`, axioms `[propext, Classical.choice, Quot.sound]` |
| no limit raise | **OK** — no `maxRecDepth`/`maxHeartbeats` anywhere |
| final leaf theorem about `f263` | **DONE** — `Wt0GILeaf.wt0_leaf_f263 : ∀ x ∈ w0Box, 0 < f263 x` (6 `MatanOracle` hypotheses), plus `wt0_leaf_f263'` |
| existing `wt0_leaf_generic` statement unchanged | **OK** — `Leaf.lean` byte-identical to the baseline snapshot (sha256 `432661b2…`), still standard three |
| zero `sorryAx` | **OK** — `#print axioms` on every new theorem is standard three (see `GATE.md`) |
| no `axiom`/`sorry`/`admit`/`native_decide`, no `dMatan`/80-cell/glue | **OK** |
| SORRIED | **−0** |

## The blocker, re-measured

Baseline diagnosis (`wt0-generic-literal-w1` §3) said the 128-element accumulator
blows up on `idxGetG prev a = nthOptG prev (prev.length - 1 - a)`. Isolation on
this machine (Lean 4.32.2, default options, `probes/p2_depth.lean`,
`logs/p2.out`), with `bigL : List Nat := [263, …, 0]`:

```
bigL.length = 264 := rfl                        FAIL  (maximum recursion depth)
idxAt bigL k = some (263-k) := rfl  for k=32,64,96,128,160,192,224,263   ALL OK
idxGetG bigL a = … := rfl  for a=199,135,103,63,0                       ALL FAIL
```

and separately (`probes/p1.lean`, `logs/p1.out`):

```
0 = 32 - 1 - 31 := rfl … 0 = 263 - 1 - 262 := rfl   ALL OK (incl. decide/omega)
```

So the dominant cost is **`List.length`** on a 264-element list, not `Nat.sub`
alone; `nthOptG` (tail-recursive on a literal index) passes at 263. The fix is
therefore exactly the one the handoff proposed: **look the operand up by a
literal position**, so neither `List.length` nor `Nat.sub` is ever evaluated on
a concrete 264-node accumulator.

## What was built

Two new modules, no change to any existing statement or definition.

### `AlignKit2.lean` (258 hand-written lines, standard three)

* `idxAt prev pos := nthOptG prev pos`, `idxAt_map`, `idxAt_eq_idxGetG`;
* `PNode2` (a node + its two literal operand positions), `opIdx` (tag `7`
  literals use their child `a - 1`), `posOk` / `posOkB` (positions consistent
  with the node index, `Prop` / `Bool` form) and `posOk_of_posOkB` (generic
  extraction — this is what lets a 264-node instance use one `decide +kernel`
  on the `Bool` form instead of a 264-deep nested conjunction, which overflows);
* `FoldP` (the positional fold) + `FoldP_match`, `FoldP_cons`, `FoldP_step`;
* `fStepPStd` (positional mirror of `fStepStd` for tags `0`–`6`) and
  `fStepPStd_eq_fStepStd` (with the positions matching the node indices, the
  positional mirror is `fStepStd`);
* `fold_map_fP` — fold alignment with positions and a shape precondition;
* `sRoot_f_eqP` — a passing certificate plus a positional function-level fold
  whose head is `ff` pin the semantic root's function to `ff`.

### `Wt0AlignP.lean` (generated, 4113 lines, 3.2 MB; standard three)

* `fStepP` — the positional function-level mirror of `sStep0` (`fStepPStd` for
  tags `0`–`6`; the six `matan` children and the four proved literals for tag
  `7`, `if pn.src.op = 7` dispatch);
* `pn0 … pn263`, `pnodes` — the 264 annotated nodes (positions from the DAG
  shape, all literals);
* `hsrc : pnodes.map PNode2.src = wt0Cert.nodes` — via the per-node chain
  `hs0 … hs264` (`List.map_cons` + `nsK` node spines), because a single
  `List.map` over 264 nodes overflows;
* `hpos : posOk 0 pnodes` — via `hp0 … hp264` (one `posOkB` step per node);
* `hstp0 … hstp263 : fStepP accK pnK = some fK := rfl` — the concrete kernel
  checks (only `nthOptG` walks, depth = the position);
* `g0 … g263 : FoldP fStepP spK accK = FoldP fStepP spK+1 accK+1` via
  `FoldP_step` (accumulators spelled explicitly; `spK`/`nsK` are incremental
  spine defs);
* `hfoldP : FoldP fStepP pnodes [] = some fList` — the 264 steps composed by a
  **balanced `Eq.trans` tree** (`have` in the proof; a 264-deep nesting
  overflows the elaborator), and `hfoldP263 : … = some (f263 :: fTail)`;
* `hfP` — the step agreement: tags `0`–`6` through `AlignKit.stdStep_f` +
  `fStepPStd_eq_fStepStd`; tag `7` through the ten `litOK` literal shapes,
  `idxAt_map`, `idxAt_eq_idxGetG` and the two `MatanOracle.step` cases
  (present / absent child, the absent one falling back to `sSeed.f = dfltF`);
* `sRoot_f263 : (sRoot wt0Cert ctx0 (sStep0 …)).f = f263` — one application of
  `sRoot_f_eqP` to `hstep0`, `hfP`, `hcheck0`, `pnodes`, `hsrc`, `hpos`, `hpre`
  and `hfoldP263`.

### `LeafF263.lean` (49 hand-written lines, standard three)

```
wt0_leaf_f263  (O68 O122 O172 O206 O229 O253) : ∀ x ∈ w0Box, 0 < f263 x
wt0_leaf_f263' (x) (hx) …                     : 0 < f263 x
```

`wt0_leaf_generic` is imported unchanged and re-audited (`Leaf.lean` is
byte-identical to the baseline snapshot).

## Implementation notes (why the obvious shapes do not work)

The kernel side is only half of it; the *elaborator* has its own cliffs on
264-node terms, all hit and worked around here:

1. `simp only [FoldP, pnodes, h0, …, h263]` — "possibly looping"/recursion
   overflow. Replaced by explicit `FoldP_step` rewrites.
2. `rw [FoldP_cons …]` with *inferred* `rest`/`acc` — `isDefEq` cannot unify
   `pn :: ?rest` with a flat list, and falls back to unfolding `FoldP` (which
   evaluates the whole fold). Replaced by explicit arguments.
3. `Eq.trans g0 (Eq.trans g1 …)` 264 deep — recursion depth. Replaced by a
   balanced tree (`have`, depth 9).
4. Defs (`accK`) inside `FoldP` arguments — argument comparison that is only
   *definitionally* equal makes the elaborator unfold `FoldP`; the accumulator
   is therefore spelled as an explicit cons chain in every state.
5. Any 264-element structural reduction (`List.map`, `List.length`, flat ↔
   incremental spine) is over the depth limit in one check; every such step is
   a chain of 264 shallow lemmas.

No statement of the library was changed, no definition was redefined, no
`native_decide` was used (`hcheck0`'s existing one predates this lane and is
untouched).

## Files

```
lean/AlignKit2.lean   NEW  positional fold kit (258 lines)
lean/Wt0AlignP.lean   NEW  generated instance: fStepP, pnodes, chain, hfP, sRoot_f263
lean/LeafF263.lean    NEW  wt0_leaf_f263 / wt0_leaf_f263'
gen/gen_align.py           generator for Wt0AlignP.lean (nodes from nodes.json)
gen/extract_nodes.py       parses the 264 nodes out of Wt0Instance.lean
gen/check_fdefs.py         verifies all 264 `fK` bodies against the node ops
gen/nodes.json             extracted DAG (tags, a, b, node terms)
gen/build.sh, gen/run.sh   serial guarded lane builders
probes/p1.lean             Nat.sub/decide/omega depth probe
probes/p2_depth.lean       List.length / nthOptG / idxGetG depth probe (generated)
gen/gen_probe*.py          chain-strategy probes (see logs/)
logs/                      all measurements (see GATE.md)
```

Measurements (this round, serial, `/usr/bin/time -l`):

```
AlignKit2.lean      4.16 s real    45,537,656,162 instr   5.75 GB peak RSS
Wt0AlignP.lean     58.35 s real 1,312,164,928,455 instr   8.51 GB peak RSS
Leaf.lean           3.39 s real    40,642,057,050 instr   5.70 GB peak RSS
LeafF263.lean       3.42 s real    41,447,339,067 instr   5.57 GB peak RSS
```

`SORRIED −0`. Nothing landed in the main repo.
