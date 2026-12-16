# DELIVERY — lane `taylor-cert-t11-generic-w1`

**TaylorCert: generic NLI certificate API (`NliCert`/`nliCheck`) + T11 `1_1_1`
(149 nodes) end-to-end + OMKYNLT adapter/gap report + 3D toy.**

- **Base**: task start `git rev-parse HEAD` = `128d37343dca4122f718ba76222f5ee06fb22f14`
  (2026-12-02; lane dispatch). The main repo HEAD moved during the lane
  (current `6090f51d4d5bc8df855619844044f926d1d4e8f7`); the patch is **pure
  addition of 6 new files** and `git apply --check` passes against both (new
  files only; no existing file is touched).
- **Patch**: `patch.diff` — 6 new files under `lean/Kepler/Text/TaylorCert/`,
  **+1,246 lines**, headers `a/lean/... b/lean/...`.
- **Toolchain**: Lean 4.32.2 (`.lake` = 4.32.2 pool), single-file
  `nice -n 19 lean -o <main pool>/…` islands only. No `lake build`, no
  `auto_gate.sh`, no map instruments. One Lean process at a time.
- **Trust**: every delivered theorem is `[propext, Classical.choice,
  Quot.sound]` or a subset; **zero `sorryAx`** (verbatim `#print axioms` in
  `Evidence.md`). Kernel-decided checker theorems are `[propext]`.
- **Main repo tracked changes**: zero (`git status --porcelain` empty at
  delivery). The lane's new `.olean`s are written into the untracked build pool
  (new module names only; listed in §10).
- **Snapshot**: `~/c17_backup/lane_snapshots/taylor-cert-t11-generic-w1/`
  (0 symlinks).

## 0. Verdict (measured, 2026-12-02)

| item | result |
|---|---|
| Generic API (`NliCert`, `nliRule`, `nliCheck`, `nliCheck_sound`, `nliRootEncl`, `nliData`, `nliBox`, `mkCtx`, `nliValidA`) | **delivered**; n-generic; soundness proof contains no `r.J.e_mem` / `checkNLI_sound` / `hMulN` / `stepMulN` |
| C549 regression | `nliCheckC549 = true` ([propext]); `nliC549Valid_pilot` is the **same statement** as the landed `s1C549Valid_pilot` |
| T11 `1_1_1` (149 nodes) | `t11Check = true` ([propext]); `ValidA targetFun (nliBox cert) (nliData cert root)` with `h_mem` from the S1 chain; `t11RootFun_eq_target` identifies the root with the landed `targetFun` |
| T11 tag vocabulary | `{0,1,2,3,4,5,6,7(a=0 π, a=1 const1),10}`; **no 8/9/11**; the landed S1 π-only tag-7 rule was insufficient (node `a=1` is `const1`) — the API now takes a per-certificate tag-7 literal table |
| T11 cost | full re-check (hint fold + checker) **23.9 s typechecking / 27.35 s wall / 9.09 GB**; fold-only **7.81 s TC / 11.56 s wall / 7.00 GB**; **checker-only (derived) 16.1 s** ⇒ **3.74× over the 4.3 s target**; vs old exact `leafCheck` 17.3 s = 1.38× slower full / 0.93× checker-only; vs A2 2.3–2.8 s = 5.8–7.0× slower (A2 drops the Hessian) |
| T11 bottleneck | `coversJet` lower-triangular containment **≈9.8 s** (149 × 43 big-rational comparisons) + per-node `evalStep` recompute **≈6.3 s**; the 149-node fold itself 7.81 s |
| Negative controls | 5 kernel-decided T11 rejections (`narrowE`/`revV`/`shiftE`/index-forward/drop-hint) + landed `Toy.narrowHintA_notValid` re-export |
| OMKYNLT second instance | **adapter + gap report, no fabricated numbers**: `TaumD1Expr` is a **2,676-op expression tree** (898 const, 409 var, 928 mul, 218 add, 139 sub, 21 div, 8 sqrt, 37 neg, 18 atan), not a CSE'd DAG; a direct `NNode` translation is infeasible for the exact-rational NLI kit (denominator blowup through 928 muls; 8 sqrt nodes need `dSqrtOK` brackets that do not exist — the landed TM-hull's 5-tuples are not `dSqrtOK` data) |
| 3D instance | `NliToy3`: `x₀*x₀+1` on `[1,2]×[0,1]×[0,1]`, `toyCheck` [propext], `toyValid : ∃ root, ValidA toyFun (nliBox cert) (nliData cert root)` standard three |
| Trust base | no `axiom`/`sorry`/`admit`/`native_decide`; 0 symlinks; 0 main-repo tracked changes |

## 1. The generic API (what a new NLI sorry needs)

Modules: `NliKit.lean` (416 lines), `NliBridge.lean` (212), plus instances.

### 1.1 Data

- `NliCert n` = `{ kit : NLICert n, hints : List (Jet n) }`, where `kit` is the
  landed kit certificate (box `lo`/`hi`, centre `cq`, widths `wq`, node list
  `nodes` in evaluation order with absolute child indices), and `hints` is
  **one declared S1 hint per node in fold-accumulator order** (last node's hint
  first). The checker trace is `nodes.zip hints.reverse`; `nliCheck` also
  requires `hints.length = nodes.length`.
- An S1 hint is the landed `Jet n` table: point value `v`, point gradient
  `g : Fin n → QI`, full Hessian matrix `e : Fin n → Fin n → QI` (only the
  lower triangle is read).

### 1.2 Checker

- `nliRuleWith lit7 cert pre nd`: tag `7` is dispatched to the adapter's
  literal table `lit7`; tags `0`–`6`, `10` are the kit's `evalStep`; all other
  tags are rejected.
- `nliCheckNodeWith`/`nliCheckTraceWith`/`nliCheckWith`: forward walk over the
  reversed prefix; per node (1) `s1KidsOK` (every consumed index is strictly
  below the node's position — the acyclicity/arity guard), (2) the local
  recalculation from the **declared** child hints, (3) `coversJet Z R`
  (endpointwise containment on `v`, all `g`, lower-triangular `e`).
- `nliCheck` is the default (π-only tag 7: `a = 0` → `dCst jpiV`, everything
  else rejected).

### 1.3 Soundness (independent of the old `e_mem` chain)

- `nliCheckTrace_sound` / `nliCheck_soundWith` / `nliCheck_sound`: checker pass
  + a semantic `Fold sStep` ⇒ `S1Encl` for every produced (semantic jet,
  declared hint) pair; the declared-hint list is exactly `c.hints`. The only
  semantic input is the per-node `hstep`; the proof uses `S1Encl.mono`,
  `s1step_std`/`s1step_pi`, and the generic Taylor bounds only. **No**
  `r.J.e_mem`, **no** `checkNLI_sound`, **no** `hMulN`/`stepMulN` (grep in
  Evidence).
- `nliStep` (canonical step: tag 7 = π, else `stdStep`) + `nliStep_sound`
  discharge `hstep` with no extra proof obligation for the standard
  vocabulary (`nliCheck_sound_std`).
- `s1encl_constReal`: any real constant `v` with a rational bracket `I` gives
  `S1Encl (fun _ => v) (dCst I)` — used for `const1` (and available for `sol0`
  etc.).
- `nliRootEnclWith`/`nliRootEncl`: when the hints are `root :: rest` (fold
  order), the root semantic jet is S1-enclosed by `root`.
- `nliData cert root : AffineData n` = `{ c := kit.cq, w := kit.wq,
  fint := root.v, gint := root.g, Hint := root.e }`;
  `nliBox cert : Box n` = `⟨kit.lo, kit.hi⟩`;
  `mkCtx cert hlo hhi hwlo hwhi : NLCtx cert` (generic, same construction as
  the 6D `T11Pilot.mkCtx`).
- `nliValidAWith`/`nliValidA`: `ValidA f (nliBox cert) (nliData cert root)`
  from the root envelope, with the box-set equality (`ctx.D = (nliBox
  cert).toSet`, definitional for `mkCtx`).

### 1.4 Adapter checklist (documented here and in the module headers)

To certify a new NLI sorry, the adapter supplies **data + one semantic
bridge**:

1. **DAG**: a `NLICert n` — box `lo`/`hi`, centre `cq`, widths `wq`, and
   `nodes` in evaluation order with absolute child indices; tag vocabulary
   `0`–`6`, `10`, and tag `7` literals through `lit7` (reject everything else).
2. **Hints**: one `Jet n` per node in fold order; typically the generator's
   forward `evalStep` fold, or any declared table containing it. For tag-7
   literals the hint must contain the bracket returned by `lit7`.
3. **Box/point/width**: the four per-coordinate endpoint facts consumed by
   `mkCtx` (`lo ≤ cq ≤ hi`, `max(cq−lo, hi−cq) ≤ wq`).
4. **Function-semantics bridge**: a semantic step `sStep` whose `Fold` is the
   leaf's own function and a per-node `hstep` (`nliRule` pass + step success +
   containment ⇒ `S1Encl`). For the standard vocabulary this is
   `nliStep`/`nliStep_sound` (no work); for leaf-specific literal tables the
   adapter proves the π/const1/... branches (T11: `t11Step_holds`) and the
   function identity (T11: `t11RootFun_eq_target` via the landed shape
   alignment).
5. The **positivity terminal** is not part of this API: feed `nliValidA` into
   `tmCheckA_sound` (or an equivalent terminal) with the leaf's own data.

## 2. C549 regression (independence from `r.J.e_mem`)

`NliC549.lean` (107 lines):

- `cert : NliCert 6 := ⟨c549Cert, S1C549.s1Hints⟩`;
- `nliCheckC549 : nliCheck cert = true` — **one kernel decision**, axioms
  `[propext]`;
- `nliStepC_holds` reuses the landed `S1C549.s1stepC_holds` through
  `nliRule_s1rule`;
- `nliC549RootEncl` / `nliC549Hmem` / `nliC549Valid` /
  `nliC549Valid_pilot` — the last is **the same statement** as the landed
  `S1C549.s1C549Valid_pilot` (`ValidA r.f PilotC549.pilotBox
  (PilotC549.pilotData r)`), proved through the new generic API.
- Consumed: `c549Cert`, `S1C549.s1Hints` (the leaf's data fold),
  `PilotC549.dataFold`, `exists`-free `sStepC`; **not** `r.J.e_mem`,
  `checkNLI_sound`, `hMulN`, `stepMulN`.

Cost (this run, isolated probes): import floor 3.52 s wall; full re-check
(`nliCheck` + hint fold) 8.03 s typechecking / 11.50 s wall / 7.38 GB;
fold-only 3.74 s TC; checker-only **4.29 s** (derived). The landed S1 lane
reported 1.52 s checker-only by its own decomposition; the new number is the
same order (93 nodes; the difference is the measurement basis and machine
load — see §9).

## 3. T11 `1_1_1` (`7881254908 / Leaf0`, 149 nodes)

`NliT11.lean` (228 lines):

- `cert := Leaf0.cert`; `hints := (Fold (evalStep cert) cert.nodes
  []).getD []` (the leaf's own data fold, fold order);
- **Tag discovery**: the DAG uses `{0,1,2,3,4,5,6,7,10}` — 7 rational
  constants, 6 coordinates, 54 additions, 29 subtractions, 38
  multiplications, 4 reciprocals, 6 square roots, 3 `atan`s, **2 tag-7
  literals: `a = 0` (`π`, `piLit`) and `a = 1` (`const1`, `const1Lit`)**.
  The landed S1 rule treats every tag-7 node as π, which is unsound for the
  `a = 1` node; the generic API's literal table rejects it by default. The T11
  adapter supplies `t11Lit7` (`a = 0 → dCst jpiV`, `a = 1 → dCst const1V`).
  No tags 8/9/11.
- `t11Check : nliCheckWith t11Lit7 nliCert = true` — **one kernel decision**,
  axioms `[propext]`.
- `t11FoldExists`: the data fold succeeds and the semantic `Fold (sStepOf
  CTX)` succeeds on the same DAG (via the generic `fold_sound` + `hstepOf`;
  the data checker `Leaf0.leafCheck` is used only for DAG evaluation, not for
  any `e_mem`).
- `t11Step_holds`: `sStepOf` (tag 7 = π/const1) satisfies the generic per-node
  hypothesis; the const1 branch uses `s1encl_constReal const1 const1V
  const1Mem`.
- `t11RootEncl` / `t11Hmem`: the root hint's lower-triangular `e` encloses the
  whole-box Hessian of the semantic root.
- `t11RootFun_eq_target`: the semantic root is the landed `targetFun`
  (`sRoot_f_eq_shape` + `Fcert_eq_target`).
- `t11Hmem_target`, `t11Valid`, `t11ValidTarget`, `t11Exists`:
  `ValidA targetFun (nliBox cert) (nliData cert root)` with `h_mem` from the
  S1 chain.

### 3.1 Cost (same口径 as the baselines: `--profile` type checking + wall)

| measurement | typechecking | wall | RSS |
|---|---:|---:|---:|
| import floor (`import NliT11`) | — | 3.65 s | 5.56 GB |
| **hint fold only** (`(Fold (evalStep …)).isSome`) | **7.81 s** | 11.56 s | 7.00 GB |
| **full re-check** (`nliCheckWith t11Lit7 nliCert`) | **23.9 s** | 27.35 s | 9.09 GB |
| fold + `coversJet` on the hints | 17.6 s | 21.14 s | 7.76 GB |
| module build `NliT11` (all 10 theorems + one check) | — | 35.93 s | 10.20 GB |
| module build `NliT11Neg` (5 decisions) | — | 88.53 s | 9.51 GB |

**Derived decomposition** (checker-only = full − fold):

- checker-only **16.1 s** = `coversJet` increment **9.8 s** (17.6 − 7.81) +
  recompute payload increment **6.3 s** (23.9 − 17.6);
- **target ≤4.3 s/leaf is exceeded 3.74×** (full 5.6×).
- vs old exact `leafCheck` (same machine, `t11-deriv-cert-channel-w1`): 17.3 s
  kernel ⇒ full 1.38× slower, checker-only 0.93×.
- vs A2 (2.3–2.8 s kernel): checker-only 5.8–7.0× slower — A2 deliberately
  drops the Hessian (one-order certificate), so this is not the same object.
- The 149-node fold is 2.1× the C549 93-node fold (7.81 vs 3.74 s); the
  superlinear checker growth is the big-rational blow-up in
  `dMul`/`dVB`/`dPB` denominators passed through 38 multiplications and 4
  reciprocals.

## 4. Negative controls (all kernel-decided)

`NliT11Neg.lean` (115 lines), all `nliCheckWith t11Lit7 … = false`:

1. `negNarrowRootE` — root Hessian `e` narrowed to `[0,0]`;
2. `negRevRootV` — root value interval endpoints reversed;
3. `negShiftRootE` — root Hessian shifted to `[3,3]` (does not contain the
   recalculation; the "root e does not contain H" control);
4. `negIdxFwd` — node 5's operand index replaced by a forward index (the
   acyclicity/arity guard rejects it);
5. `negDropHint` — one hint short (length guard rejects it);
6. `negSemanticNarrow_notValid` — re-export of the landed
   `Toy.narrowHintA_check` / `narrowHintA_notValid`: a consistently narrowed
   `H_int` with positive slack passes `tmCheckA` but is not `ValidA`.

Plus the landed S1 structural controls (reference): `S1Neg.negInvZero`,
`negSqrtNeg`, `negIdxOor`, `negWeightCheck`/`negWeightNoBound`.

## 5. OMKYNLT second instance — adapter + gap (no fabricated numbers)

Target: `nliT11_OMKYNLT_3336871894` (`sharp-exact-pilot-w1`, TM-hull 144
leaves, ~1.0 CPU·h, 25 s/leaf). The object is
`TaumD1Expr : IExpr 3` (`TaumD1Base.lean`), `evalReal = taumDerivY1` on the
bank box.

**Op profile** (`probes/iexpr_count.lean`, `#eval`; Evidence §E6):
**2,676 nodes** = const 898, var 409, mul 928, add 218, sub 139, div 21,
sqrt 8, neg 37, `atan1K` 13, `arctanK` 5; **no `abs`/`ite`**.

**Adapter interface (what would be needed)**:

- `const (Dyadic ⟨m,e⟩)` → tag `0` with `QR = m·2^e` (exact; `m/(2^-e)` form for
  `e<0`); `var i` → tag `1`; `add`/`sub`/`mul` → tags `2`/`3`/`4`; `neg` →
  `0 − e` (tag `0` + tag `3`); `div a b _` → `mul a (inv b)` (tags `5`+`4`);
  `sqrt e _ _` → tag `6` with **generated** `dSqrtOK` brackets `(V1,V2)` for
  the point and whole-box value channels; `trans .arctanK/.atan1K e _ _` →
  tag `10` (`evalReal` maps both to `Real.arctan`); `abs`/`ite` would be
  unsupported (not present).
- Box: `kBoxTaumD1_i : Fin 3 → DInterval` (Dyadic endpoints) → `QR` box;
  `c` = midpoint, `w` = `max(c−lo, hi−c)`; `mkCtx` for the four endpoint
  facts.
- Hints: the `evalStep` fold (requires the sqrt brackets first);
  `nliCheck`/`nliRootEncl`/`nliData`/`ValidA` as in §1.
- Function bridge: an `IExpr.evalReal`-to-fold identity (structural induction
  over the translated AST) so that `ValidA taumDerivY1 …` is the leaf's
  statement; the terminal `tmCheckA_sound` would then give positivity.

**Gap (why no number)**:

1. **No CSE**: `TaumD1Expr` is a 2,676-op *tree* with 928 multiplications (the
   `taum` DAG itself is 149 nodes; the flat expression was emitted for the
   TM-hull evaluator). The NLI kit's exact `QR` denominators multiply through
   every `dMul`; a 928-mul chain is far outside anything measured (the
   149-node T11 fold already takes 7.81 s and its denominators are modest by
   comparison). Translating the tree as-is is not a realistic certificate;
   a constant-fold + CSE pass (new generator) is required first.
2. **`dSqrtOK` brackets**: 8 sqrt nodes need four exact rational brackets each
   for `lo² ≤ A.lo` and `A.hi ≤ hi²`; the landed TM-hull `TMParams.sqrtCerts`
   are 5-tuples for `checkPosTMHullC`'s evaluator, **not** `dSqrtOK` data.
   Generating them needs an exact-rational mirror of the NLI fold (new
   generator).
3. **Tags 8/9/11 are not the gap** (the expression needs only 0–6,7,10); the
   gap is scale/CSE + sqrt data + the semantics bridge.
4. Even with a CSE'd DAG, the plain NLI interval inflation may not reach the
   TM-hull's leaf margin (+1.37e-3 on a value ~0.2): the TM-hull uses tailored
   hulls; this is a tightness risk to measure, not a claim.

Per the work order, this is reported as an **adapter/gap** (no `checkPosTMHullC`
consumption, no fabricated cost/positivity numbers). The 3D toy (§6) exercises
the same adapter shape at `n = 3`.

## 6. 3D toy (dimension-generality)

`NliToy3.lean` (164 lines): `x₀*x₀ + 1` on `[1,2] × [0,1] × [0,1]`, centre
`(3/2,1/2,1/2)`, widths `1/2`; 4 nodes (`coord`, `mul`, `const 1`, `add`).

- `toyCheck : nliCheck nliCert = true` (kernel, `[propext]` — see Evidence);
- `toyFoldData`: the semantic fold succeeds and the hints are its `.X` column;
- `toyValid : ∃ root, ValidA toyFun (nliBox cert) (nliData cert root)`
  through `nliValidA` with the generic `mkCtx`.

## 7. Trust / independence

- Zero `axiom`/`sorry`/`admit`/`native_decide` in the 6 files; every
  `#print axioms` is standard three or `[propext]`.
- The S1 chain (`S1Encl`, `s1encl_*`, `s1step_std`, `s1step_pi`,
  `s1check_sound`-style induction) carries the Hessian content; the delivered
  proofs contain no `r.J.e_mem`, `checkNLI_sound`, `hMulN`, `stepMulN`
  (grep in Evidence).
- `set_option maxRecDepth`/`maxHeartbeats` are elaboration-only (large kernel
  decisions), as in the landed S1/C549 modules.

## 8. Deviations / limitations

1. **T11 tag-7 `const1`**: the task's initial tag analysis `{0..6,7,10}` is
   correct at the *tag* level, but the fixed-π S1 rule is not enough; the leaf
   has `a = 1` (`const1`). The generic API now takes a literal table, and the
   T11 adapter proves the `const1` branch. This is a generalization, not a
   statement change.
2. **Checker-only is derived**, not a second kernel decision: full − fold, with
   the fold measured independently. The 4.3 s target is still exceeded by the
   derived number by 3.74×.
3. **Timing noise**: the machine ran other lanes during parts of the
   measurement (single Lean process per lane; no orchestrated build). The
   C549 full-check probe measured 8.03 s TC here vs the S1 lane's 4.93 s wall
   increment earlier; ratios are indicative, absolute seconds may vary.
4. **OMKYNLT** is an adapter/gap report, not a certificate; see §5.
5. The main-repo build pool gained 6 new `.olean`s (untracked, new names);
   they can be removed without affecting the patch.

## 9. Artifacts

- `patch.diff` — 6 files, +1,246 lines, `git apply --check` OK.
- `src/Kepler/Text/TaylorCert/{NliKit,NliBridge,NliC549,NliT11,NliT11Neg,NliToy3}.lean`.
- `probes/` — `nli_floor`, `nli_fold`, `nli_full`, `nli_foldcovers`,
  `c549_floor`, `c549_full`, `c549_fold`, `iexpr_count`.
- `logs/` — compile + probe logs (`--profile`, `/usr/bin/time -l`).
- `Evidence.md` — verbatim axioms, commands, hashes.
- `SHA256SUMS` — all snapshot files.
