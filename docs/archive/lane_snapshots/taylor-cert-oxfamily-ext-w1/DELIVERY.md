# DELIVERY — `taylor-cert-oxfamily-ext-w1`

**Lane**: TaylorCert Ox-family extension — S1 tags 8/9/11, packed literal
hints, 8-leaf Ox slice. **Date**: 2026-12-02.
**开工 HEAD** `128d37343dca4122f718ba76222f5ee06fb22f14`; **收线 HEAD** at
measurement time `3ee338c895748b600b2b6c2587828412ea83d450` (another lane landed
`f1fd44734`/`3ee338c8` while this lane ran; no dependency conflict).

## Verdict

- **Tags 8/9/11: DELIVERED, sound, standard three.** The source audit found the
  kit table is `8 = matan`, `9 = matan` arm (`b = 1`), `11 = atan` wide — *not*
  `flat`/`mud`/`mudLs` (no such tags exist in `Jet6.lean`/`Sound.lean`). The Ox
  y4 AST uses only tags `0`–`5` after constant folding; tags 8/9/11 are generic
  bank extensions, not Ox-needed. Implemented in `S1Ox.lean` / `S1OxStep.lean`
  with local lemmas `s1encl_matan`, `s1encl_atanWide`, per-node steps, the
  extended checker `s1checkX`, and the total semantic step `sStepOx`
  (`sStepOx_sound` + `s1stepOx_holds`). All axioms standard three.
- **Packed literal hints: DELIVERED structurally, negative on cost at the exact
  encoding.** `S1LitC549.lean` carries the 93 literal `Jet 6` hints and proves
  `s1CheckC549Lit : s1check c549Cert [] c549TraceLit = true` — the proof does
  **not** reduce `PilotC549.dataFold`. `s1C549RootEnclLit` / `s1C549ValidLit`
  derive the root envelope and `ValidA` from the literal trace and
  `s1stepC_holds` alone (measured marginal checker-only 3.90 s; full file
  15.61 s / 7.24 GB). The landed dataFold path compiles in 8.66 s, so the exact
  2^-256 grid literal encoding is **1.69× more wall**, not cheaper; the cost
  moved from `dataFold` into literal elaboration. Coarse packed hints
  (2^-64) with a widened-chain re-evaluation are the next step (not delivered).
- **Ox slice: DELIVERED end-to-end on 8 leaves.** A reproducible 93-node
  `vol_t` subtree of the 736-node y4 AST, one shared literal hint stack, 8 leaf
  boxes, `s1check` PASS for all 8, `evalStep` fold-length PASS for all 8, and
  `ValidA` (`h_mem` from the S1 checker) for all 8. Checker-only 18.85 s/leaf,
  full 22.97 s/leaf (marginal), 24.39 s/leaf amortized. Extrapolated to the
  full 736-node DAG: ≈181.8 s/leaf (≈434.6 CPU·h/family) — still OVER-BAND
  vs HOL 3.606 s/pass leaf (≈50×) and vs the 3× line (10.8 s/leaf, ≈16.8×).
  The 3× **leaf-count** line is unchanged and inherited PASS (8,608/6,963 =
  1.24×; 378 families 2.03×).
- **Negative controls: 12/12 reject** (`S1OxNeg.lean`, all `[propext]`),
  plus the landed `S1Neg.negInvZero` / `negSqrtNeg` for inv/sqrt guards.
- **Trust**: zero `sorryAx` anywhere; no new `axiom`/`sorry`/`admit`/
  `native_decide`; main repo tracked files zero changes; 0 symlinks in the
  snapshot. `maxRecDepth`/`maxHeartbeats` are elaboration-only.

## Files (pure addition, 7 files, 2,378 Lean lines)

| file | lines | content |
|---|---:|---|
| `lean/Kepler/Text/TaylorCert/S1Ox.lean` | 398 | extended tag predicate/rule/checker `s1checkX`, fold soundness `s1checkX_sound`, `s1EvalTraceX`, local `s1encl_matan`/`s1encl_atanWide` |
| `lean/Kepler/Text/TaylorCert/S1OxStep.lean` | 322 | tag-8/9/11 per-node steps, `piSJetG`, `sStepOx`, `sStepOx_sound`, `s1stepOx_holds` |
| `lean/Kepler/Text/TaylorCert/S1OxNeg.lean` | 221 | 12 kernel negative controls |
| `lean/Kepler/Text/TaylorCert/S1LitC549.lean` | 215 | 93 packed literal hints, `s1CheckC549Lit`, `s1C549RootEnclLit`, `s1C549ValidLit` |
| `lean/Kepler/Text/TaylorCert/OxSlice.lean` | 404 | 93-node `vol_t` DAG, shared literal hints, 8 certs, 8 checks, 8 fold-length checks |
| `lean/Kepler/Text/TaylorCert/OxSliceValid0.lean` | 409 | generic glue + `ValidA` leaves 0–3 |
| `lean/Kepler/Text/TaylorCert/OxSliceValid1.lean` | 409 | generic glue + `ValidA` leaves 4–7 |

`patch.diff` is `git diff --cached` from a worktree at `128d3734`;
`git apply --check` PASS there and at `3ee338c8`.

## Tag table (audited, not guessed)

`NLI6.Sound.evalStep`: `0` rational, `1` coord, `2` add, `3` sub, `4` mul,
`5` inv, `6` sqrt, `7` literal, `8` matan (`dMatan`, `dMatanOK`), `9` matan
arm (`nd.b = 1`), `10` atan (`dAtan`), `11` atan wide (`dAtanWide`,
unconditional), `_` none. There is no `flat`/`mud`/`mudLs` tag. The Ox AST
op histogram (736 nodes): `mul 306, add 221, num 90, neg 79, sub 23, inv 7,
var 6, sqrt 2, pi 1, acs 1`; `sqrt`/`pi`/`acs` are variable-free constant
subterms folded by the generator. The `vol_t` subtree is 93 nodes
(`mul 33, add 30, sub 14, coord 12, rat 3, inv 1`), tags 0–5 only.

## Measurements (raw in `results.tsv`, logs in `logs/`)

Ox slice, 8 leaves, one shared 93-node literal trace (271,063 B text):

| phase | wall | RSS | olean |
|---|---:|---:|---:|
| data only | 11.36 s | 5.97 GB | — |
| + 8 `s1check` | 162.19 s | 7.92 GB | — |
| + 8 fold-length | 186.26 s | 8.63 GB | 12,069,688 B |
| + 8 `ValidA` (2 modules) | 4.41 + 4.44 s | 5.84 GB each | 1,689,400 / 1,678,104 B |

Marginal per leaf: checker-only **18.85 s**, fold **3.01 s**, ValidA glue
**1.11 s**, full **22.97 s** (24.39 s amortized including the shared data).

Data: shared hint text 271,063 B (33,883 B/leaf amortized); node list 5,541 B;
per-leaf cert 523 B text / 168 B packed; 56-bit packed hint estimate
4,557 B/leaf. The exact-Q JSONL CertA is 2,957 B/leaf but carries only the
root `v/g/H` data, not the DAG hints — not directly comparable.

C549 literal hints: 326,141 B (3,507 B/node). Data-only 10.89 s / 5.88 GB;
checker 14.79 s / 7.08 GB; full 15.61 s / 7.24 GB; olean 2,797,472 B.
Marginal dataFold-free checker 3.90 s. Landed S1C549 (dataFold path) compiles
in 8.66 s / 6.75 GB; the previous lane's checker-only 1.52 s figure is not
reproduced by this accounting.

## Negative controls (`S1OxNeg`, all `[propext]`)

`neg8NarrowE`, `neg8RevE`, `neg8ShiftE`, `neg8NarrowV`, `neg8Guard`,
`neg9ArmB`, `neg9NarrowE`, `neg11NarrowV`, `neg11Index`, `negTag12`,
`negMulWeight` (trace generated with `w=0`, checked with `w=1`), `negRootENotH`.
Plus landed `S1Neg.negInvZero`, `S1Neg.negSqrtNeg` (inv cross-zero, sqrt
negative domain). Positive `toyCheck` and the 8 `oxCheck{k}` are kernel
decisions.

## API / generality

- `NLICert n` / `NNode n` / `Jet n` are dimension-generic; the Ox slice fixes
  `n = 6` only in its data module. Swapping in an NLI sorry leaf requires only
  a new adapter module with a cert, literal/derived hints, and the leaf's
  `hfold`/context.
- `s1checkX` is the landed `s1check` extended by tags 8/9/11; on the landed tag
  set it agrees with `s1rule` (`s1ruleX_eq_s1rule`). `sStepOx` is the composite
  semantic step (`π` on 7, `sStepMN` on 8/9, `stdStep` otherwise).
- The slice uses the landed `s1check`/`s1check_sound`/`s1step_std` because its
  tags are 0–5; the tag-8/9/11 path is exercised by the toy positive/negative
  controls.

## Gaps / UNRESOLVED

1. **Tag-7 arbitrary interval constants**: the S1 rule for tag 7 is the fixed
   `π` bracket (`jpiV`); the full Ox DAG carries `A1 = 2·MM1/π`,
   `A2 = 8·MM2/π` as interval constants. A generic constant-literal step with a
   supplied real value and `mem` proof is not implemented. The `vol_t` slice
   avoids tag 7 by construction. (The T11 lane's tag-7 literal-table fix covers
   `piLit`/`const1Lit` but not arbitrary constants.)
2. **Full 736-node Ox DAG not run**: only a 93-node subtree. Per-node cost gives
   the extrapolation above; no full-leaf checker theorem exists.
3. **Exact literal hints are not a cost win** (C549): 15.61 s vs 8.66 s landed.
   Coarse packed hints (2^-64 outward, widened-chain re-evaluation) are the
   next experiment; not delivered.
4. **3× per-leaf cost line not met**: extrapolated 181.8 s/leaf vs 10.8 s/leaf
   (3× HOL 3.606). The checker's `coversJet`/big-rational arithmetic dominates.
5. The Ox slice's `ValidA` is for the `vol_t` subtree function, not the full
   `-f''/S` leaf; the analytic AST-to-`c2_mfuna` bridge remains the known P3 gap.

## Reproduce

```
# compile probes (single file, 4.32, nice -n 19; guard before each)
cd lean
lake env lean Kepler/Text/TaylorCert/S1Ox.lean
lake env lean Kepler/Text/TaylorCert/S1OxStep.lean
lake env lean Kepler/Text/TaylorCert/S1OxNeg.lean
lake env lean Kepler/Text/TaylorCert/S1LitC549.lean
lake env lean Kepler/Text/TaylorCert/OxSlice.lean
lake env lean Kepler/Text/TaylorCert/OxSliceValid0.lean
lake env lean Kepler/Text/TaylorCert/OxSliceValid1.lean
lake env lean <snapshot>/probes/AxiomAudit.lean
# regenerate data (read-only imports of the Ox snapshots)
python3 <snapshot>/gen/gen_ox_slice.py
python3 <snapshot>/gen/gen_c549_lit.py
```
