# DELIVERY — `nli-6d-lift-w1` (6D jet lift, Steps 1–3)

Lane: 6D (28-channel) jet lift of the NLI checker.  Lean **4.36.0**
(`611c117bfa`), Mathlib `fc4f59e577fe`, exactly the environment of
`nli-checkcell-generic-w1` / `wt1-cell-pilot-436-w1`.  Date: 2026-11-29.

**Verdict: Steps 1, 2, 3 are complete and gated.**  `checkNLI6_sound` exists at
the frozen dimension and is `[propext, Classical.choice, Quot.sound]`, zero
`sorryAx`; a real 6-node, 28-channel certificate is decided by the kernel
(`decide +kernel`, default limits) both positively and negatively; the 3D path
is byte-identically unchanged.  Step 4 (the first real 6D debt) still needs the
emitter plus the tag-8 *instance* wiring listed in §6.

Main repo tracked files: **zero changes** (`git status --porcelain` empty at
handoff; HEAD `68696d42`).

---

## 1. What is delivered (10 modules, 2,466 lines, all island-compiled)

| file | lines | role | axioms |
|---|---:|---|---|
| `lean/Nli6d/TaylorN.lean` | 407 | generic `taylorN_upper/lower`, `taylor2N_upper/lower`, `clm_apply_eq_sum_coordN`, `partial1_coordN/partial2_coordN`, `partial1N_neg/partial2N_neg` | standard three |
| `lean/Nli6d/Jet6.lean` | 196 | Step 1 data layer: `Jet n`, `eL`, `dSum2`/`dErr`/`dInfl`/`dVB`/`dPB`/`dSlackOk`, `dRat`/`dCst`/`dCoordK`/`dAdd`/`dSub`/`dMul`/`dInv`/`dSqrt`/`dMatan`, `dMatanOK` | — (defs) |
| `lean/Nli6d/Jet6Check.lean` | 66 | Step 1 gate: `#check` of all 18 ops at `n = 6`; 6 `decide +kernel` facts (`v`, `v.hi`, `g 5`, `e 5 1`, `eL 1 5`, `dInfl`) | `[propext]` |
| `lean/Nli6d/Sem.lean` | 623 | Step 3a: `HOL2JetN`, `eLN`, `sum2qN`/`errqN`/`VBqN`/`PBqN`, `gridJetN`, `JetEqN`, bridges `sum2q_eqN`…`PBq_eqN`, `mem_VBqN`, `mem_PBQN`, `hRatN`…`hCompN`, `slackN`, `pos_of_slackN`, `slack_of_checkN` | standard three |
| `lean/Nli6d/Steps.lean` | 448 | Step 2: `stepRatN`/`stepCstN`/`stepCoordN`/`stepAddN`/`stepSubN`/`stepMulN`/`stepInvN`/`stepSqrtN`/`stepInvBoxN`/`stepSqrtBoxN`/`stepMatanBoxN` + `invBoxOfN`/`invBoxOfBN`/`sqrtBoxOfN`/`sqrtBoxOfBN` | standard three |
| `lean/Nli6d/Sound.lean` | 470 | Step 3b: `NNode n`/`NLICert n`/`NLCtx`/`SJet`, `nodeOK`, `evalStep`, `stdStep`, `Fold`, `fold_sound`, `checkNLI`, `sRoot`, `checkNLI_sound`, `stdStep_sound`, public `NLICert6`/`checkNLI6`/`checkNLI6_sound` | standard three |
| `lean/Nli6d/Probe.lean` | 162 | Step 3c: 6-node `NLICert6` (`sqrt(x₀+x₁+1)` on `[0,1/2]^6`), `toyCheck`, `badCheck` (negative control), `toyPos` (end-to-end) | `[propext]` / standard three |
| `lean/Nli6d/Audit.lean` | 54 | single entry point: `#check` + `#print axioms` of every public theorem | — |
| `lean/Nli6d/CostBase.lean` | 4 | cost baseline (import only) | — |
| `lean/Nli6d/CostDecide.lean` | 36 | cost driver (import + one 6-node decision) | `[propext]` |

Also: `pool/` (10 oleans under `Nli6d/`, `MANIFEST.sha256`, `READY`), `logs/` (one `.out`/`.time`
per module, clean rebuild), `selfcheck-logs/` + `selfcheck-build.sh` (the
snapshot compiled against itself: 10/10 rc=0, oleans byte-identical to `pool/`), `verify/` (3D-path rebuild: sources, logs, rebuilt
oleans, `HASHES.tsv`), `env.sh`, `build.sh`, `buildall.sh`,
`verify/build3d.sh`, `GATE.md`, `PROGRESS.md`, `MIGRATION.md`, `SHA256SUMS`.

## 2. The frozen representation (A′), as implemented

* `Jet n = ⟨v : QI, g : Fin n → QI, e : Fin n → Fin n → QI⟩` — **full matrix**,
  no dependent proof argument; `Jet.eL` reads the lower triangle and
  transposes (`if _ : j ≤ i then e i j else e j i`).
* Every data sum is a `List.finRange` fold (`dSum2`, `dErr`, `dPB`): `Finset.sum`
  over `QR` is not stateable (probe P6 of Step 0).
* `JetEqN` is the *proof-free* relation `v`, `g i`, and `eLN i j` (canonical
  accessor) — this is what removes the 27 `fin_cases` blocks of the 3D step
  lemmas: each generic step is one `key` block applied at `(i,j)` and at
  `(j,i)` (`eLN_of_le` / `eLN_of_not_le`).
* Everything is generic in `n`; only `NLICert6 := NLICert 6`,
  `checkNLI6 := checkNLI (n := 6)`, `checkNLI6_sound` are instantiated.  There
  are **zero** `fin_cases` and zero `Fin 6` literals in the semantic/step
  modules (the `6` appears only in `Sound.lean`'s public aliases and in the
  probe).

## 3. `checkNLI6_sound` — the contract, verbatim

```
Kepler.Text.TaylorSecond.NLI6.checkNLI6_sound :
  ∀ (pre : NNode 6 → Bool) (cert : NLICert6) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode 6 → Option (SJet ctx.D ctx.c ctx.wQ)),
    (∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) (X : Jet 6),
       pre nd = true → evalStep cert (prev.map (·.X)) nd = some X →
       ∃ S, sStep prev nd = some S ∧ S.X = X) →
    checkNLI6 pre cert = true →
    ∀ x ∈ ctx.D, 0 < (sRoot cert ctx sStep).f x
```

Axioms `[propext, Classical.choice, Quot.sound]`.  This is exactly
`INTERFACE.md` §1, with `NLCtx.hW` as the single `∀ k, (cert.wq k).toQ = wQ k`
field (the 3D `hW0/hW1/hW2` collapsed) and `n0 n1` added to the node record
(schema G3, done before any 6D cert exists).

## 4. Deviations from the WORKORDER (all disclosed, none structural)

**D1 — `dErr` is the full double sum, not the 3D diagonal/off-diagonal form.**
`dErr w X = Σ_i w_i · (Σ_j w_j · |eL i j|)` (n² terms) instead of the 3D
`Σ_i w_i (w_i |e_ii| + 2 Σ_{j<i} w_j |e_ij|)`.  The two are the **same rational
number** (both `QR`-exact, and `eL` is symmetric by construction), so tightness
is identical; only the arithmetic order differs.  Reason: with the full matrix
stored, the double sum makes the semantic mirror (`errqN`) literally the same
fold shape, so the bridge `errq_eqN` is a two-level fold congruence instead of
the "triangular ↔ full double sum" reindexing argument the recon budgeted at
40–60 lines (which would have been Finset index juggling with no mathematical
content).  Cost: 36 instead of 21 `QR.mul`s per `dErr`, i.e. ≈ +0.4 G instr per
`dMul` node in the 6D probe (the measured per-node cost stays at 0.19 G instr
per *certificate* node; see GATE §2).  Recorded here because the WORKORDER's
Step 1 text says "same shape as 3D"; the *real-valued* quantity is unchanged.

**D2 — `Sem.lean` is 623 lines, 23 over the 600-line per-stage stop-loss.**
It landed in one pass with 5 mechanical compile rounds (no structural
blockage); splitting it would have added a module boundary through
`JetEqN`/`gridJetN` with no benefit.  Flagged rather than silently grown.

**D3 — there is no `stepMatan` (concrete) lemma, only `stepMatanBoxN`.**
Same as 3D: tag-8's concrete semantic step needs the `matanBoxOf`/`UnaryBox`
construction, which lives in the *instance* (`Wt0MatanSound.sStepM`).  The
data↔semantic agreement at the box level is what the checker needs and is
proven (`stepMatanBoxN`, standard three).

**D4 — the Step 3c probe uses a `sqrt` node, not a `matan` node.**  The
dispatch allowed "1 matan/sqrt node".  `sqrt` exercises the same 28-channel
shape (tag 6, two `dSqrtOK` brackets, `hCompN` with `UnaryBox`) without
dragging the whole `LeafKit` matan kit into the probe.  `stepMatanBoxN` covers
the matan analogue at the box level.

**D5 — `Taylor3` / `DCTaylor2` are *re-stated*, not renamed.**  Their 3D
statements cannot be instantiated at `n ≠ 3`, so `TaylorN.lean` carries new
generic proofs (textual `Fin 3 → Fin n`).  Unlike the landed 3D files (which
carry `set_option maxHeartbeats 4000000`), the generic versions close under
the **default** 200,000 heartbeats — measured, not assumed (GATE §3).

**D6 — `op = 9` (`matan_arm`) is wired for arm 1 only.**  `evalStep`'s tag 9
dispatches to the tag-8 `dMatan` when `a = 1`, `none` otherwise; `nodeOK`
requires `a = 1` for tag 9.  This is the INTERFACE's "`dMatanArm 1` = the
existing `dMatan`" without inventing an arm table.  Arms 2–12 are G2 work.

## 5. What is *proven* vs what is *wired*

Proven for arbitrary `n` and standard three: the Taylor pair, the two box
bounds (`mem_VBqN`/`mem_PBQN`), the grid round-trip
(`sum2q_eqN`/`errq_eqN`/`infl_eqN`/`VBq_eqN`/`PBq_eqN`), all nine step lemmas,
`fold_sound`, `checkNLI_sound`/`checkNLI6_sound`, `pos_of_slackN`,
`slack_of_checkN`.

Wired but not instantiated (Step 4): tags 7/8/9's *semantic* steps, the cell
bridge, and any real certificate.

## 6. Step 4 — what is still missing (concrete)

1. **`matanSJetN` (~70 lines, mechanical).**  Port `Wt0MatanSound.matanSJet`
   from `HOL2Jet`/`JetD` to `HOL2JetN`/`Jet n`: every ingredient
   (`lk_matan_direct9`, `DDp_mem`, `matanBoxOf`, `dP9`/`dGM`/`dGMD`/`dGMDD`/`dDP`,
   `toQI_dP9`…) is `QI`/`QInterval`-level and **dimension-free**, so the port
   replaces `VBq_eq`/`PBq_eq` by `VBq_eqN`/`PBq_eqN` and `dVB w0 w1 w2` by
   `dVB w`, then closes with `stepMatanBoxN rfl rfl rfl rfl rfl`.
2. **The 6D emitter (`nli-6d-emitter-w1`)** to write `NLICert6` data (28
   channels, `Jet 6` literals for tag 7, `n0`/`n1` for sqrt).
3. **`checkCell6` / `checkCell6_sound_exists` (~60 lines)** reusing the landed
   `CellSound` unchanged (`INTERFACE.md` §2).
4. **The first real 6D leaf measurement** — the number that closes or confirms
   `COSTMODEL.tsv`'s 73 s/leaf EST.  The data-op cost is already ≈
   0.19 G instr/node (GATE §2); what is unmeasured is `matan` (6 nodes) and the
   terminal `dSlackOk` on a real 264-node cert, exactly as Step 0 predicted.
5. Optional: `coord_cmp` terminal (~10 lines), arms 2–12 (G2 brackets), and
   `stepMatanArm_sound` per arm (~30 lines each).

## 7. Trust and discipline

* Axioms: see `GATE.md` §1 — every new theorem is `[propext, Classical.choice,
  Quot.sound]`; the two Bool decisions are `[propext]`.  Zero `sorryAx`.
* No `axiom`/`sorry`/`admit`/`native_decide`; no `set_option` beyond
  `autoImplicit false`; no raised `maxRecDepth`/`maxHeartbeats`.
* ≤1 Lean of this lane at a time; `guard_wait` before every compile; no
  `exec`, no `lake build`, no `auto_gate.sh`, no map instrument; orphan
  self-check in every driver.
* Pools: base pool read-only; lane pool copy-style, 0 symlinks, manifest
  verified, `READY` last.
* 3D path: byte-identical oleans for `GenericSound`, `Wt0InstanceND`,
  `Wt0Check` (GATE §4).
