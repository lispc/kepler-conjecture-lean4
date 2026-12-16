# DELIVERY — lane `taylor-cert-s1-checker-w1`

TaylorCert: **S1 semantics** (point `v`/`g`, whole-box `e`, kit derivative
inflation `dVB`/`dPB`/`dMul`) local checker; C549 93-node leaf `ValidA.h_mem`
re-derived **without `r.J.e_mem`**.

- **Base**: task base `495d2c967`; current HEAD `b90528604950c000cbeaa2e479f3b72e01fa51a4`
  (the dispatch commit). `git diff 495d2c967 HEAD -- lean/Kepler/Text/TaylorCert/`
  is **empty**, so the patch is identical for both bases.
- **Patch**: `patch.diff` — 6 new files, **+1,510 lines**, pure addition;
  headers `a/lean/... b/lean/...`; `git apply --check` = OK against current
  HEAD `b90528604` (clean tree after removing the lane sources) **and** against
  the task base `495d2c967` (verified in a detached `git worktree`, removed
  afterwards).
- **Toolchain**: Lean 4.32.2 pool (`.lake`), `lean -o` single-file island
  compiles only. No `lake build`, no `auto_gate.sh`, no map instruments.
- **Trust**: every delivered theorem is `[propext, Classical.choice, Quot.sound]`
  or a subset; **zero `sorryAx`** (verbatim `#print axioms` in `Evidence.md`).

## 1. What was delivered

| module | lines | content |
|---|---|---|
| `S1Trace.lean` | 276 | `S1Encl` (point `v`/`g`, whole-box `e`, `C²`), `S1Encl.toJetN`/`jetEqN`, box bounds `vb_mem`/`pb_mem`, `coversJet` + channel projections + `mono`, `s1TagOK`, `s1rule` (= kit `evalStep` on tags `0`–`6`,`10`; tag `7` = fixed `π` bracket `dCst jpiV`), `s1KidsOK` (acyclicity/arity), `s1checkNode`/`s1check` (reversed-prefix forward walk, containment check), `s1EvalTrace` + `s1check_s1Eval` |
| `S1Sem.lean` | 417 | local soundness of the kit rules on `S1Encl`: `s1encl_const/pi/coord/add/sub/mul/inv/sqrt/atan`. `mul` uses `mem_VBqN`/`mem_PBQN` for the box channels `dVB`/`dPB` and Mathlib `partial2_mul`; `inv`/`sqrt`/`atan` use `invUnaryBox`/`sqrtUnaryBox`/`atanBoxOfC/B` and `partial1_comp`/`partial2_comp` |
| `S1Step.lean` | 244 | `idxGetG_cons`, **`s1step_std`** (per-node `stdStep` soundness for tags `0`–`6`,`10`), **`s1step_pi`** (tag `7` / `piSJet`) |
| `S1Sound.lean` | 127 | `Fold_length`, **`s1check_sound`**: checker pass + semantic `Fold` ⇒ `S1Encl` for every produced (semantic jet, declared hint) pair |
| `S1C549.lean` | 246 | C549 instance: `s1Hints`/`s1HintsEval`/`s1Trace`, **`s1CheckC549`** (one kernel decision), `s1stepC_holds`, **`s1C549RootEncl`**, **`s1C549Hmem`**, **`s1C549Valid`** (`ValidA r.f pilotBox (s1Data root)`), **`s1C549Hmem_old`**, **`s1C549Valid_pilot`** (`ValidA r.f pilotBox (pilotData r)`, same statement as `PilotC549.pilotValid`), **`s1C549_exists`** (closed end-to-end) |
| `S1Neg.lean` | 200 | 7 kernel-decided negative controls + 2 re-exported semantic controls |

Total 1,510 lines (each file ≤450).

## 2. The S1 semantics and the checker

`S1Encl D cR wQ f X`:

* `diff2 : ∀ x ∈ D, ContDiffAt ℝ 2 f x`;
* `v_mem : X.v.toQI.mem (f cR)` — **point** value;
* `g_mem : ∀ i, (X.g i).toQI.mem (∂_i f cR)` — **point** gradient;
* `e_mem : ∀ x ∈ D, ∀ i j (j ≤ i), (X.e i j).toQI.mem (∂²_{j,i} f x)` — **whole-box** Hessian.

`S1Encl.vb_mem`/`pb_mem` derive the kit's box bounds
`dVB w X`/`dPB w X i` from `mem_VBqN`/`mem_PBQN` applied to the carrier built
from the envelope's own channels (`toJetN`, `jetEqN`).  This is the only place
where the Taylor remainder enters; `v`/`g` are never box-propagated (the
kernel-proven dead end of `taylor-cert-jet-trace-w1` is not reintroduced).

The local rule is **literally the kit's `evalStep`** (same `dAdd`/`dSub`/
`dMul cert.wq`/`dInv`/`dSqrt`/`dAtan`, same guards `dInvOK`/`dSqrtOK`/
`dAtanOK`, same `dVB`/`dPB` width weighting), restricted to the tags the lane
is sound for, plus the fixed `π` rule for tag `7`:
`s1rule cert pre nd = if nd.op = 7 then some (dCst jpiV) else if s1TagOK nd then evalStep cert pre nd else none`.

The checker walks the trace (node, declared hint) in evaluation order with the
**reversed** prefix (the kit's `Fold`/`idxGetG` convention), and for every node

1. `s1KidsOK pre.length nd` — every consumed operand index is strictly below
   the node's position (without it the kit's reversed lookup would alias the
   newest node for out-of-range indices);
2. `s1rule cert pre nd = some R`;
3. `coversJet Z R` — the declared hint contains the recalculation on `v`, every
   `g`, and the **lower triangle** of `e` (endpointwise).

## 3. Soundness chain

```
s1encl_* (per rule, S1Sem)
   ⇒ s1step_std / s1step_pi (per node, S1Step)
   ⇒ s1check_sound (fold, S1Sound)
   ⇒ s1C549RootEncl (C549, S1C549)
   ⇒ s1C549Hmem / s1C549Valid / s1C549_exists
```

* `s1step_std` takes the index-free envelope hypothesis
  `∀ a A' A, idxGetG preS a = some A' → idxGetG preD a = some A → S1Encl A'.f A`
  (both folds read children by the same absolute index, so no list arithmetic
  is needed), and concludes `S1Encl S.f Z` from `coversJet Z R`.
* `s1check_sound` maintains the same invariant through the lockstep induction
  against `Fold sStep`; `idxGetG_cons` handles the pushed head.
* On C549 the semantic step is `sStepC` (tag `7` = `piSJet`, else `stdStep`);
  the semantic fold's existence is the landed `PilotC549.exists_dataRoot`
  (generic `fold_sound` + the leaf's `hstepC`), and the hints are the leaf's
  own data fold (`PilotC549.dataFold`).

## 4. C549 result (measured, kernel-decided)

* `s1CheckC549 : s1check c549Cert [] s1Trace = true` — **one kernel decision**
  over the 93 nodes (`axioms = [propext]`).
* `s1C549RootEncl r rs root rest hfold hdata : S1Encl ctxC.D ctxC.c ctxC.wQ r.f root`.
* `s1C549Hmem … : ∀ x ∈ ctxC.D, ∀ i j (hij : j ≤ i),
  (root.e i j).toQI.mem (∂²_{j,i} r.f x)` — the whole-box Hessian of the
  leaf's own `r.f`, all 21 lower-triangular entries.
* `s1C549Valid … : ValidA r.f pilotBox (s1Data root)` — `f_mem`/`g_mem` from
  the same envelope, `h_mem` from the checker.
* `s1C549Valid_pilot … hX : ValidA r.f pilotBox (pilotData r)` — **the same
  statement as the landed `pilotValid`**, with `h_mem` from the checker instead
  of `r.J.e_mem`.
* `s1C549_exists : ∃ r root, ValidA r.f pilotBox (pilotData r)` — closed
  end-to-end (witnesses from `exists_dataRoot`).

**A/B vs `r.J.e_mem`**:

* `s1Data_eq_pilotData : s1Data root = pilotData r` (given `r.X = root`, the
  landed relation).  The two paths certify the *same data*, not two
  different relaxations.
* `s1C549Hmem_old … : (r.J.e i j hij).mem (∂²_{j,i} r.f x)` — the same interval
  the old `e_mem` states, re-derived through `PilotC549.hint_toQI`
  (`r.X.e → r.J.e`, which uses `r.ok`, not `e_mem`) and the checker.

## 5. Negative controls (all kernel-decided; `S1Neg.lean`)

| # | theorem | result |
|---|---|---|
| 1 | `negNarrowE` | root `e` narrowed to `[0,0]` (true `[2,2]`) ⇒ `s1check = false` |
| 2 | `negRevE` | root `e` endpoints reversed (`[3,1]`) ⇒ `false` |
| 3 | `negRootE` | root `e` shifted to `[3,3]`, does not contain the recalculation ⇒ `false` |
| 4 | `negInvZero` | `inv` node with a zero-crossing value box (`dInvOK` fails) ⇒ `false` |
| 5 | `negSqrtNeg` | `sqrt` node with bracket lower end `0` (`dSqrtOK` fails) ⇒ `false` |
| 6 | `negIdxOor` | binary node with a forward/out-of-range operand index ⇒ `false` |
| 7 | `negWeightCheck` / `negWeightNoBound` | `w = 0` on `[0,2]` is **accepted** by the data checker, but the box-width hypothesis consumed by `s1check_sound` is false (`|2−1| = 1 > 0`) — the checker alone is not the semantics |
| 8 | `negSemanticNarrow_check` / `negSemanticNarrow_notValid` | re-exported landed toy: a consistently narrowed `H_int` with positive slack passes `tmCheckA` but is `¬ ValidA` |

Plus `toyCheck` (positive toy trace accepted) and `negSemanticNarrow_check`
(no axioms at all).

**UNRESOLVED (not claimed)**: a `¬ h_mem` for a *tampered C549 certificate* is
not given — it needs the true `∂²f` at a concrete box point (analysis of the
93-node leaf function), which is out of this lane's budget.  The
`¬ ValidA` semantic control is the toy one (row 8).

## 6. Cost (this machine, `nice -n 19`, one lean process at a time)

| file | wall | peak RSS | olean |
|---|---|---|---|
| `S1Trace` | 3.48 s | 5.74 GB | 409,408 B |
| `S1Sem` | 3.47 s | 5.76 GB | 296,136 B |
| `S1Step` | 3.64 s | 5.77 GB | 1,391,648 B |
| `S1Sound` | 3.47 s | 5.74 GB | 304,416 B |
| `S1C549` | 8.42 s | 6.83 GB | 296,248 B |
| `S1Neg` | 3.47 s | 5.75 GB | 189,072 B |

≈3.4 s of every row is the fixed import/elaboration floor.

**Per-leaf checker cost, isolated** (probe importing `S1C549` and re-running the
closed `decide +kernel` on `s1check c549Cert [] s1Trace = true`):

* import floor: 3.24 s / 5.57 GB;
* full re-check: 8.17 s / 6.79 GB ⇒ **increment 4.93 s/leaf**;
* the data fold alone (`PilotC549.dataFold.isSome = true`): 6.66 s − 3.25 s
  (PilotC549 floor) = **3.41 s**;
* **checker-only cost ≈ 1.52 s/leaf** (recompute + 21-entry containment).

Against HOL's 3.606 s/pass-leaf: full increment **1.37×** (within the §7.3
3× band), checker-only **0.42×**.  The 4.3 s/leaf target is exceeded by the
full increment (1.15×) **only because the hints are recomputed in-kernel by
`dataFold`**; with packed literal hints (the format already accepts arbitrary
contained hints) the measured checker cost is 1.52 s/leaf.  Bottleneck =
`evalStep` data-fold (≈69% of the increment), not `dMul`/guards/`coversJet`.

## 7. Independence scope (explicit)

* **Not consumed anywhere**: `r.J.e_mem`, any intermediate `SJet.J.e_mem`,
  `PilotC549.pilotValid`, `checkNLI_sound`, `slack_of_checkN`, `pos_of_slackN`,
  `hMulN`, `hCompN`, `stepMulN`, `stepInvN`, `stepSqrtN`, `stepAtanN`.
* **Consumed (allowed by the work order)**: the *definitions* `evalStep`,
  `stdStep`, `dMul`/`dInv`/`dSqrt`/`dAtan`/`dVB`/`dPB`; the generic Taylor
  bounds `mem_VBqN`/`mem_PBQN`; Mathlib `partial1_*`/`partial2_*`/`ContDiffAt`;
  the generic unary interval certificates `invUnaryBox`/`sqrtUnaryBox`/
  `atanBoxOfC`/`atanBoxOfB`; `Fold`, `PilotC549.dataFold`, and the *existence*
  of the semantic fold via `PilotC549.exists_dataRoot` (generic `fold_sound`
  + the leaf's `hstepC`).
* The Hessian content of `h_mem` is produced by the new `S1Encl` chain
  (`s1encl_*` → `s1step_std`/`s1step_pi` → `s1check_sound`), not by any
  `e_mem` field.

## 8. Deviations / limitations

1. **Tag vocabulary**: the checker is sound for tags `0`–`7`, `10` (the C549
   vocabulary).  Tags `8`/`9` (`matan`) and `11` (wide `atan`) are **rejected**
   (`s1TagOK = false` ⇒ `s1Rule = none` ⇒ `s1check = false`), not silently
   accepted.  Ox fleets that need `matan` need the corresponding local lemma
   (straightforward: `dMatan` is a `hCompN` instance with `dP9/dGM/dGMD/dGMDD`;
   the `S1Sem` pattern applies).
2. **Tag `7` is fixed to `π`** (`dCst jpiV`), matching the kit's `piSJet`;
   a different literal would need its own rule.
3. **The C549 hints are recomputed in-kernel** (`dataFold`), which is 69% of
   the measured increment.  The format itself supports arbitrary hints — the
   checker only requires `coversJet Z R` — so a packed/literal hint source
   (the Phase-0 format) removes that cost.  No statement/proof change needed.
4. `set_option maxRecDepth` in `S1C549`/`S1Neg` only (kernel decisions over the
   93-node list / the list rewrites); elaboration-only, as in the landed
   `C549NLI0`/`JetTraceC549`.
5. The checker's `s1KidsOK` is *stricter* than `evalStep` (which silently
   aliases out-of-range indices to the newest node).  It rejects the malformed
   cases; it does not change the accepted certificates' semantics.

## 9. Next steps (orchestrator)

1. **Mat`an` (tags 8/9) and wide-atan (11) local lemmas** — needed for the Ox
   fleets; `S1Sem` pattern + `stepMatanBoxN`-style unary boxes.
2. **Packed literal hints** — replace the kernel `dataFold` by generator data
   to land the measured 1.52 s/leaf checker cost (the 4.3 s target is met then).
3. **`leafCheckWith` integration** — feed `s1C549Hmem` into the Variant A
   `ValidA` interface (already done by `s1C549Valid`/`s1C549Valid_pilot`).
4. **Ox fleet pilot** — needs (1)+(2); the checker/soundness layer is generic
   over `n` and `NLICert n`.
