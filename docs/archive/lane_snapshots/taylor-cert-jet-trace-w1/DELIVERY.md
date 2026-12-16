# DELIVERY — lane `taylor-cert-jet-trace-w1`

TaylorCert: Jet-channel (v/g/e, 21 Hessian entries) trace checker.

- **Base**: `39dcc0671` (task) = `4d0b50d21` (current HEAD; `git diff 39dcc0671 HEAD -- lean/` is
  empty, so the patch is identical for both). Patch: `patch.diff` (6 files, +1,637 lines,
  pure addition; `git apply --check` against HEAD = OK, `a/lean/... b/lean/...`).
- **Toolchain**: Lean 4.32.2 pool (`.lake`), `lake env lean` single-file island compiles only.
  No `lake build`, no `auto_gate.sh`, no map instruments.
- **Trust**: every delivered theorem is `[propext, Classical.choice, Quot.sound]` or a subset;
  **zero `sorryAx`** (see `Evidence.md` §3).

## 1. What was delivered

### 1.1 The artifact (6 modules, 1,637 lines)

| module | lines | content |
|---|---|---|
| `JetTrace.lean` | 328 | `JetQI` (v, g, full `e` matrix, lower triangle consumed), `jrule`/`jruleTag` (tags 0–6, 7 = π, 10 = atan, exact rational interval rules with `roundQI` on the certificate fold), `kid` bounded lookup, `jcheckNode`/`jcheckNodes`, `jEvalOpt` (certificate fold), `coversJI`, `coversJI_round`, `jcheck_jEval` (a self-consistent certificate passes symbolically), `jpiV_mem` |
| `JetTraceSem.lean` | 293 | `jfn`/`jfnAll` (the node DAG's function semantics, tag-dispatched like the kit's `evalStep`), `Encl B X F` (whole-box v/g/e + `C²`), and the analytic bricks: `partial1/2_const`, `partial1/2_coord`, `partial1/2_neg`, `partial1/2_inv`, `partial1/2_sqrt`, `partial1/2_atan`, plus `deriv_deriv_inv/sqrt/arctan` |
| `JetTraceSound.lean` | 371 | interval membership for the kit's unary pieces (`invFirst/invSecond/sqFirst/sqSecond`, `scale_two_pos`, `zeroI_mem`, `oneI_mem`), `coversJI_sound`, per-op local soundness (`const/pi/coord/add/sub/mul/inv/sqrt/atan`), `mul_sound` = the four-term product rule in `partial2_mul`'s grouping, guards `dInvOK`, `sqrt` square bracket, `atan` sign + `|t| ≤ 1` |
| `JetTraceCheck.lean` | 286 | `forall₂_kid`/`forall₂_getD`, `jrule_sound` (10 tag branches), `jcheckNode_sound`, `jcheckNodes_sound` (fold), **`jetTraceCheck_sound`**, `jetTraceCheck_node_sound`, `jfnAll_length` |
| `JetTraceC549.lean` | 113 | C549 instantiation (see §1.2) |
| `JetTraceNeg.lean` | 246 | toy end-to-end + 10 negative controls (see §1.3) |

### 1.2 C549 result (measured, kernel-decided)

- **Whole-box: BLOCKED, exactly at the `sqrt` node.** `c549BoxFails : c549Hints.isSome = false`
  (kernel `decide`), with `c549BoxFailsAt82 : prefix 82 = true` and `c549BoxFailsAt83 : prefix 83 = false`
  isolating node 82.
  Cause (measured, not rounding): plain whole-box propagation loses the dependency between
  `14·5` and `14·5̃` at node 19 (`0 ± 20.18`), and the widths grow through the product chain:
  node 72 `330 ± 391`, node 76 `250 ± 424`, node 80 `169 ± 456`, node 81 `3109 ± 4185`
  (`[-1075.58, 7294.39]`, exact value `≈ 2719.3`).  The `sqrt` bracket carried in the C549
  node is the kit's whole-box bracket `p2/p3 = [42.15, 60.51]` (`p2² = 1776.82`,
  `p3² = 3661.78`), which cannot square-cover `[-1075.58, 7294.39]`; guard bits
  `(dPos A.v.lo, dPos V.lo, V.lo≤V.hi, A.v.lo≤A.v.hi, V.lo²≤A.v.lo, A.v.hi≤V.hi²)`
  = `(false, true, true, true, false, false)` (`logs/sqrt_guard.txt`).
- **Point box (centre): PASS on all 93 nodes.** `c549PointSome`, `c549PointCheck`
  (`jcheckNodes … = true`), and `c549PointEncl`/`c549PointHmem`: the root `(v,g,e)` encloses
  the trace function's jet at the centre, **all 21 lower-triangular entries**.
  So the 21-channel checker runs end-to-end on the real C549 DAG; only the *whole-box* value
  channel diverges.
- **A/B vs the old `e_mem` path** (`probes/JetTraceAB.lean`, proved):
  `abContain : ∀ i j (j≤i), covers (dataRoot.e i j) (s2PointRoot.e i j) = true` — the S2 point
  Hessian is inside the kit's whole-box `H_int` on every entry.  This is the expected relation
  (point ⊆ box); it does **not** give the box-wide `h_mem`.

### 1.3 Toy end-to-end + negative controls (all kernel-checked)

- `toyHmem : ∀ x ∈ [1,2]^6, ∀ i j (j≤i), (root.e i j) ∋ ∂²_{j,i} (x 0 * x 1) x` from
  `jetTraceCheck_node_sound`, i.e. a genuine 21-channel certificate → `h_mem`.
- 10 controls, all `= false` (or `¬ ValidA`): `neg_narrowG`, `neg_revE`, `neg_dropCross`,
  `neg_wrongPair`, `neg_invZero`, `neg_sqrtNeg`, `neg_sqrtBracket`, `neg_idxOor`,
  `neg_rootH`, and the semantic control `toyCheckNarrow : tmCheckA = true` +
  `toyNarrowNotValid : ¬ ValidA` (consistent `H_int` narrowing; slack only grows).

### 1.4 Cost (this machine, `nice -n 19`, single lean process)

| file | wall | peak RSS |
|---|---|---|
| `JetTrace` | 3.64 s | 5.76 GB |
| `JetTraceSem` | 3.80 s | 5.78 GB |
| `JetTraceSound` | 3.70 s | 5.76 GB |
| `JetTraceCheck` | 3.50 s | 5.75 GB |
| `JetTraceC549` | 4.18 s | 6.07 GB |
| `JetTraceNeg` | 4.22 s | 5.91 GB |

≈3.3 s of each row is the fixed import/elaboration floor (Mathlib + NLI6 oleans); the
93-node point certificate (`jEvalOpt` + `jcheckNodes`, kernel) costs **≈0.7 s** on top of
`JetTraceCheck`.  Olean sizes: JetTrace 678 KB, Sem 516 KB, Sound 384 KB, Check 705 KB,
C549 54 KB, Neg 325 KB.

The *only* expensive evaluation is the kit's own fold: proving the A/B containment
(`abContain`) needs `Fold (evalStep c549Cert)` in the kernel and costs **20.4 s / 9.3 GB**
(dominated by `evalStep`, i.e. the landed leaf's own data path — the pilot measured
≈9.35 s for the leaf).  The new S2 fold is cheap; its box-wide failure is detected after
82 nodes in well under a second.

## 2. Independence scope (explicit)

- Every delivered theorem's axiom set is `⊆ {propext, Classical.choice, Quot.sound}`
  (`Evidence.md` §3); no `sorryAx`, no new `axiom`, no `native_decide`.
- The S2 checker's soundness (`jetTraceCheck_sound`) depends only on Mathlib analysis
  (`partial1/2_*`, `deriv*`, `ContDiffAt`) and exact rational interval arithmetic; it does
  **not** mention the C549 jet, `HOL2JetN`, `JetEqN`, `r.J.e_mem`, or any kit step lemma.
  In that sense it is fully independent.
- **But it does not certify the C549 whole box**: the certificate does not exist
  (`c549BoxFails`).  So `ValidA.h_mem` for the C549 leaf is **UNRESOLVED on this route**,
  with a measured cause (whole-box value-channel blowup), not a budget or tooling excuse.
- What *is* proved for C549: the trace function's jet at the centre (21 entries), and its
  containment in the kit's `H_int`.  The leaf's `r.f` is *not* claimed here (the
  `sStepC`/`jfn` fold-correspondence bridge was not completed — see §4).

## 3. Deviations from the work order

1. **`mul` rule is the plain four-term product rule, not the width-weighted `dMul`.**
   Explanation: under whole-box `(v,g,e)` semantics `dVB`/`dPB` are unnecessary (the kit's
   inflation exists precisely because its `v`/`g` are *point* values).  The rule keeps the
   kit's term order, `invFirst/invSecond/sqFirst/sqSecond/atanFirst/atanSecond` pieces and
   all guards.  Measured outcome: the whole-box semantics is **not viable on C549**, so this
   deviation does not lose a viable instance — it identifies why the kit's point+Taylor
   channel semantics is necessary.
2. **`neg` has no tag in the kit's `NNode`** (the kit encodes negation as `sub` from `0`);
   the rule vocabulary covers `neg` only via that encoding.  Documented in `JetTrace.lean`.
3. `maxRecDepth 8000` in `JetTraceC549.lean` only (kernel decisions over 93 nodes), as in
   the landed `C549NLI0`; elaboration-only.
4. The S2 certificate is produced in Lean (`jEvalOpt`) rather than emitted by the Python
   mirror: the `jet6_v2` mirror implements the kit's S1 semantics, and a bit-exact S2 mirror
   would be a second implementation of a semantics that turned out to be unviable.

## 4. Next steps (for the orchestrator)

1. **The real conclusion**: C549 `h_mem` cannot be re-derived by a lightweight local-rational
   checker with whole-box channel semantics (measured blowup).  The viable certificate is the
   kit's S1 semantics (point `v`/`g`, box `e`, `dVB`/`dPB` inflation); a *checker* for it needs
   monotonicity of `dVB/dPB/dMul/dInv/dSqrt/dAtan` in interval inclusion plus the kit's
   `stepX` lemmas — that is the concrete follow-up (≈300–500 lines, no new analysis).
2. Or: sub-box S2 (widths must shrink ~400× at the `sqrt` node) — cost explodes; not viable.
3. The fold-correspondence bridge (`sStepC` → `jfn`) is the missing link for stating the
   point-box result for the leaf's own `r.f`; it is purely structural (no analysis) but was
   out of budget.
