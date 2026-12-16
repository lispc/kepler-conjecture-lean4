# DELIVERY — `wt0w-f263-fix-w1`

Lane `/tmp/wt0w-f263-fix-w1`; main repo tracked **zero changes** (all work in
the lane; patch handed to the orchestrator). Dual toolchain: **Lean 4.36.0**
(Mathlib `fc4f59e577fe`) and **Lean 4.32.2**. Island `lean -o`, serial,
`GUARD_LEAN_MAX=1`, `nice -n 19`, no `lake build` / `auto_gate.sh` /
instruments / `exec`, copy pool 0 symlink. Patch: 33 generated `*Passes*.lean`
files, proof-only (leaf proof shape), statements byte-identical.

## 0. Verdict

| asked | result |
|---|---|
| 33 `*Passes*.lean` (613 `P<k>leaf`) default depth on 4.36 | **FIXED**: **44/44 rc=0, 0 errors** (33 Passes + 8 Glue + 3 bank; `Cell0Passes1` 644.41 s smoke, `Cell0Passes4` 2316.11 s outlier) |
| `BankWt0W` 4.36 | **rc=0, 0 errors** (3.78 s) |
| `Nli.lean` 4.36 | **rc=1, exactly one error** = missing out-of-scope `Kepler.Nli.Banks.Tsk.PackIneqTskXLLIPLSClose.olean`; every other import (incl. `Wt0W.BankWt0W`) resolves |
| 33 files + BankWt0W + Nli.lean 4.32 | **44/44 rc=0, 0 errors**；`NliKcblrqcSplit` 从源补建；池内 `Nli`/`Assembly`/`Final` 重建全 rc=0 |
| `nliCell3QZECFICwt0` both toolchains | **双工具链标准三、零 `sorryAx`**（4.36 standalone；4.32 真 `Nli.lean` import + standalone 交叉） |
| 4.32 root face 589 sha `b2b6ebff…` | **逐字节相同，ROOT-FACE: PASS**（589 名称 / std3 / sorryAx 1 / native 585） |
| ≥12 pass/leaf pairs both toolchains | **17 对 × 2 = 34 输出全标准三、零 `sorryAx`；双链对表 0 mismatch** |
| statements / definitions | **zero change** (deletion face = 613 x 3 leaf proof lines; `scripts/diff_audit.py`) |
| new `axiom`/`sorry`/`admit`/`native_decide`/depth options | **none** |

## 1. Blocking finding and fix

Tracked leaf shape (all 613):

```
theorem P<k>leaf : ∀ x ∈ P<k>Box, 0 < f263 x := by
  intro x hx
  rw [← P<k>sRoot_f263]
  exact P<k>pass x hx
```

4.36 at default `maxRecDepth` fails at `exact P<k>pass x hx` for every leaf
(reproduced 20/20 on `Cell0Passes1`; 641.95 s, 7.86 GB). The constant
`P<k>pass` is unusable as an applied term: `#check P<k>pass` is fine, but
`#check (P<k>pass : <its own type>)` and `P<k>pass x hx` hit the depth wall.
`trace.Meta.isDefEq.delta` shows the elaborator unfolding the whole `sStepG`
certificate body (`sStepG`/`stdStep`/`Fold` x45, `NNode2.op` x137, `QR.*`).

Tested and **rejected**: `@[irreducible] def P<k>pass` (the suggestion in the
nli-436 report) — the error persists at `exact`; the delta-unfold is of
`sStepG`, not of the pass constant (`gen/FIX_EVIDENCE.md` §3, logs
`probe_irred.out`).

Adopted (proof-only, generator template):

```
theorem P<k>leaf : ∀ x ∈ P<k>Box, 0 < f263 x := by
  have h : ∀ x ∈ P<k>Box,
      0 < (sRoot P<k>cert P<k>ctx (sStepG P<k>cert P<k>ctx)).f x :=
    @checkNLI2_sound pre0 P<k>cert P<k>ctx (sStepG P<k>cert P<k>ctx)
      (sStepG_sound P<k>cert P<k>ctx) P<k>hcheck
  rw [P<k>sRoot_f263] at h
  exact h
```

The leaf re-derives the proposition at the `sRoot` form (cheap, H5 control),
rewrites the *local hypothesis* with `P<k>sRoot_f263`, and closes with it; the
expensive pass constant is never used as a term. `P<k>pass` remains declared
exactly as before and remains axiom-clean.

## 2. Consumer analysis (why leaf statements stay untouched)

- `rg '\bP\d+leaf\b'` outside `*Passes*.lean` hits only the 8 `Cell*Glue.lean`
  files: each `P<k>leaf` occurs exactly once as a terminal proof in the cell
  tree (`cell{k}_root = glue0 (... (P<k>leaf) ...)`), against the `P<k>Box`
  hypotheses spelled in the same glue lemma.
- `P<k>pass` and `P<k>sRoot_f263` have no consumer outside `P<k>leaf`.
- Hence leaf statements (`∀ x ∈ P<k>Box, 0 < f263 x`) and all boxes must stay
  byte-identical; only the proof term changes. Cancelling the leaf would have
  required migrating the 8 Glue trees; not needed.

## 3. Generators and regeneration

| files | generator | source lanes |
|---|---|---|
| Cell0Passes1–3 | `gen_pass8.py` (`emit`) | `wt0-cell-80-w1/gen` |
| Cell0Passes4 | `emit8.py` (pass 79 conditional) + landed P79 block | `wt0-cell-80-w1/gen` + `wt0-matan-neg-w1/patch.diff` |
| Cell1/3 Passes | `gen_cell7.py` | `wt0-cells7-r1-w1/gen` |
| Cell2/4/5/6/7 Passes | `gen_cellW.py` + `wmodel2.py` | `wt0-wform-w1/gen` |

Regeneration is whole-file (`§7.1-17`), not regex patching. Path plumbing was
adapted to the lane (`gen/generator_paths_and_fix.patch`); the only semantic
change is the leaf template above. Reproduction control: the *old* generators
regenerate all 33 tracked files **byte-identically** after the landing import
rewrite (`scripts/cmp_tracked.py`, 33/33). The new files differ from tracked
only in the 613 leaf proof blocks: +3678/−1839 lines, zero non-leaf deletions.
`patch.diff` applies to a clean copy and reproduces the regenerated files
exactly (`out/applytest`).

## 4. Gates

### 4.36 (DONE)

- 44/44 modules rc=0, 0 errors (table in `GATE.md` §3); default `maxRecDepth`.
- `LeafAudit.lean`: 17 `P<k>pass`/`P<k>leaf` pairs, all
  `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`.
- `NliCell3QZECFICwt0Gate.lean`: `Kepler.Assembly.nliCell3QZECFICwt0`
  standard three.
- `Kepler/Nli/Assembly/Nli.lean`: rc=1 with exactly one error, the missing
  Tsk `PackIneqTskXLLIPLSClose.olean` (out of scope); no other errors.

### 4.32（DONE，2026-12-01 收线）

- 44/44 rc=0、0 errors（canonical 表 `GATE.md` §4；raw TSV 的 `rc=143` 行为
  平台回收残留，重建 rc=0 紧随其后）。
- 池缺新路径 `NliKcblrqcSplit`（landing 时代无）→ 从源补建 rc=0；随后池内重建
  `Nli` 166.18 s / `Assembly` 5.52 s / `Final` 4.88 s 全 rc=0、0 errors。
- `NliAxiomGate`（真 `Nli.lean` import）+ `NliCell3Gate432`（standalone）均标准三、
  零 `sorryAx`。
- `RootFaceProbe`：sha `b2b6ebff…` 与基线逐字节同；`axiom_compare.py`
  589 / dup 0 / std3 True / sorryAx 1 / native 585 → **ROOT-FACE: PASS**。
- `LeafAudit432`：17 对全标准三；`cmp_leaf_audit.py` 对 4.36 输出 0 mismatch。
- 信息性：`@[irreducible] def` 在 4.32 亦被接受（`IrredSupport432` rc=0），
  交付修法不使用它。

## 5. Files

```
patch.diff                       # 33 files, a/lean/... b/lean/...
files/                           # 33 regenerated Lean sources (== patch b-side)
gen/                             # modified generators + orig/ + FIX_EVIDENCE.md
data/                            # cell trees used for regeneration
scripts/                         # emit_all2, diff_audit, cmp_tracked, build, probe, ...
logs/                            # per-module .out/.time, summaries, repro, probes
gate/                            # LeafAudit / NliAxiomGate / RootFaceProbe + outputs
GATE.md, SHA256SUMS, STATUS.md
```
