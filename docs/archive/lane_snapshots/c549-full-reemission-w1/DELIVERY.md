# DELIVERY — `c549-full-reemission-w1`

Lane: `c549-full-reemission-w1` (Lean, serial `nice -n 19 lake env lean -o <单文件>`,
one lane lean at a time; Lean 4.32.2 / Mathlib `fc4f59e577fe`, pool `.lake`).
Base HEAD: **`0d9a03f94`**. Main repo tracked files: **zero changes** — the whole
deliverable is `patch.diff` (1,983 file replacements) plus the new source tree in
this snapshot. Work dir `/tmp/c549-full-reemission-w1/`, snapshot
`~/c17_backup/lane_snapshots/c549-full-reemission-w1/` (no symlinks).

## 1. What was built

Replace the **1,983 landed C549 leaves**
(`lean/Kepler/Text/TaylorSecond/NLI6/C549/C549NLI0…1982.lean`, 298 lines each)
with a shared-DAG form, **keeping module path, namespace
(`Kepler.Text.TaylorSecond.NLI6.C549NLInnn`) and all 23 declaration names and
types/statements verbatim**, so `Kepler/Nli/Assembly/Nli.lean`, the 16
`C549G5/Shard*` modules and every other consumer need **no change**.

* **Shared structure reused (already landed, no new shared module):**
  `Kepler.Text.TaylorCert.C549Shared` (`fc70c23a6`): `c549Nodes s0 s1 s2 s3`
  (the 93-node DAG; only node 82, the single `sqrt`, carries per-leaf
  endpoints), `c549MkCert`, `c549Pre`, `c549Hstep`, `c549LeafPos`; and
  `NliKit.mkCtx` / `NliKit.nliPiSJet` / `NliKit.nliStep` (landed generic API).
* **Per-leaf source:** **94 lines** (was 298), −68.5% per file; total
  **186,402** vs **590,934** lines (−404,532).
* **All 23 landed declarations re-emitted** (same names, same types, same
  theorem statements): `c549Lo c549Hi c549Cq c549Wq piV piLit c549Cert preC
  boxC cC wC c549Cq_low c549Cq_high wC_ge_lo wC_ge_hi ctxC piMem piSJet
  sStepC hstepC c549Check c549LeafAux leaf_pos`.
* Proof bodies: `c549Check` is still **one `checkNLI6` kernel decision**
  (`decide +kernel`); `hstepC` is the shared `c549Hstep`; `leaf_pos` is the
  shared `c549LeafPos`; the four endpoint comparisons are the landed
  `fin_cases <;> norm_num` proofs. **No `axiom`/`sorry`/`admit`/`native_decide`
  is introduced** (grep over all 1,983 generated sources: 0 matches).
* **Definitional shape preserved** (this is what keeps every consumer `rfl`/
  `simp only` working): `preC` is textually the landed body, `sStepC` is the
  landed `if nd.op = 7 then some piSJet else stdStep c549Cert ctxC prev nd`,
  `piSJet.f = fun _ => Real.pi`, `piV = JetTrace.jpiV`, `piLit = dCst piV`,
  `ctxC.D = boxC`, `ctxC.c = cC`, `ctxC.wQ = wC` — all verified by `rfl` in the
  consumer probe (see Evidence E4).

## 2. Consumer audit (what must resolve after the re-emission)

Outside the leaf directory the consumers are the 16 `C549G5/Shard*` modules,
the nine direct modules below, and the landed `C549Pilot/*` snapshot modules
(pilot artifacts, not in the root cone); the referenced declarations are
exactly:

| consumer | referenced leaf declarations |
|---|---|
| `Text/TaylorSecond/NLI6/C549G5/Shard0000…1111` (16 shards, all 1,983 leaves) | `ctxC c549Cert sStepC preC hstepC c549Check piSJet piLit leaf_pos` |
| `Text/TaylorCert/S1C549.lean` | `c549Cert ctxC sStepC piSJet c549Cq c549Wq` |
| `Text/TaylorCert/NliC549.lean` | `c549Cert ctxC sStepC` |
| `Text/TaylorCert/JetTraceC549.lean` | `c549Lo c549Hi c549Cq c549Cert cC` |
| `Text/TaylorCert/S1LitC549.lean` | `c549Cert c549Cq c549Wq ctxC sStepC` |
| `Text/TaylorCert/PilotC549.lean` | `c549Lo c549Hi c549Cq c549Wq c549Cert ctxC sStepC preC c549Check hstepC cC` |
| `Text/TaylorCert/PackedAcceptC549.lean` | `c549Wq c549Cert ctxC sStepC preC c549Check` |
| `Text/TaylorCert/PackedBench(C549).lean` (leaf 1006) | `c549Wq c549Cert` |
| `Text/TaylorSecond/NLI6/C549W1/C549AlignP.lean` (leaf 1125) | `c549Cert ctxC sStepC preC piSJet c549Check hstepC` |
| `Text/TaylorSecond/NLI6/C549W1/AlignKit6.lean` (imports 1125) | (no leaf decl referenced; import face only) |
| `Text/TaylorCert/C549Shared.lean`, `JetTrace.lean` | comment references only |

No consumer requires any declaration beyond the 23 re-emitted, and no
consumer statement mentions a leaf declaration's *body*.  The 23-declaration
FQN table is in `Evidence.md` §E2.

## 3. Measurements

### 3.1 Source / olean (exact)

| metric | landed | re-emitted | ratio |
|---|---|---|---|
| source lines | 590,934 | **186,402** | **0.3154 (−68.46%)** |
| lines / leaf | 298 | **94** | 0.315 |
| olean / leaf (mean) | 1,313.0 KB | **467.5 KB** | 0.356 |
| olean total | 2,666.1 MB | **949.3 MB** | **0.356 (−64.4%)** |

The re-emitted form has 94 vs the pilot's 83 lines because the pilot form
declared only 12 names; this form must keep all 23 landed declarations.  The
11 extra ones (`piV piLit preC boxC cC wC piMem piSJet sStepC hstepC
c549LeafAux`) plus keeping the landed comparison-lemma names cost ~11 lines —
the G5 shards and the direct consumers reference them.

### 3.2 Compile cost

Fleet compile: one `checkNLI6` kernel decision per leaf (unchanged floor),
serial, one lane lean at a time. Sample (30 leaves, 2026-12-03): mean wall
**9.32 s**, user **7.77 s**, RSS **6.69 GB**. Full fleet (1,983/1,983 rc=0):

| metric | full fleet |
|---|---|
| wall total | **20,441.5 s = 5.68 h** (mean 10.31 s/leaf; machine shared with other lanes) |
| user CPU total | **16,610.1 s = 4.61 CPU·h** (mean 8.38 s/leaf) |
| peak RSS | 6.89 GB (mean 6.71 GB) |
| olean total | 949.3 MB (mean 467.5 KB) |

Paired interleaved A/B, 6 leaves (0, 506, 991, 1264, 1677, 1982; same window,
`logs/paired_final.tsv`): new wall **13.17 s** vs landed **13.46 s** (ratio
0.979), new user **10.60 s** vs landed **11.56 s** (ratio **0.916**, −8.3%;
5/6 pairs strictly faster on user CPU). The historical unloaded landed baseline
(pilot, 10-leaf paired mean) was 9.68 s wall / 8.79 s user per leaf; the full
fleet ran under other-lane load, so the paired ratios are the reliable figure.

## 4. Verification

* **Structural scan** (all 1,983 landed files): 298 lines each, identical
  93-node `(op,a,b)` skeleton, identical `preC`/`piV`, only node 82 differs —
  the pilot result reproduced (`Evidence.md` E1).
* **Statement audit** (1,983 × 23 declarations): declaration set, signature
  (type/statement, whitespace-normalised), per-leaf data RHS, node-82
  endpoints, and the `sStepC`/`preC` bodies all match the landed sources
  1,983/1,983 (`Evidence.md` E2).
* **30-leaf sample** (first/mid/last, depth-34 1263/1264, tightest slack 1264,
  max slack 988, 80/506/1677 plus a spread): 30/30 `rc=0`, every
  `#print axioms` standard three, zero `sorryAx` (`Evidence.md` E3).
* **Consumer probes**: `rfl` identities + G5 box-membership/`pnodes`/`hpre610`
  (`Evidence.md` E4); real modules **10/11 `rc=0`**: `S1C549`, `NliC549`,
  `JetTraceC549`, `S1LitC549`, `PilotC549`, `PackedBench(C549)`,
  `PackedAcceptC549`, `C549AlignP`, `C549G5/Shard1111` (75 leaves through
  `AlignGen.sRoot_f_eq_F549cert_gen`, `shard_leaves` standard three). The one
  failure, `C549W1/AlignKit6.lean` (line 290), **reproduces on the unmodified
  main pool** and is pre-existing source/olean drift, not a leaf-consumer
  regression (`Evidence.md` E5).
* **Full fleet**: **1,983/1,983 `rc=0`**, zero `sorryAx`, every
  `leaf_pos` standard three (`Evidence.md` E6).

Per-batch (`logs/fleet_0*.tsv`, all bad=0):

| batch | idx | n | wall s | mean s |
|---|---|---|---|---|
| 00 | 0–199 | 200 | 1,926.2 | 9.63 |
| 01 | 200–399 | 200 | 1,895.7 | 9.48 |
| 02 | 400–599 | 200 | 1,919.0 | 9.59 |
| 03 | 600–799 | 200 | 1,860.3 | 9.30 |
| 04 | 800–999 | 200 | 1,873.0 | 9.37 |
| 05 | 1000–1199 | 200 | 2,035.1 | 10.18 |
| 06 | 1200–1399 | 200 | 1,959.5 | 9.80 |
| 07 | 1400–1599 | 200 | 2,323.2 | 11.62 |
| 08 | 1600–1799 | 200 | 2,265.8 | 11.33 |
| 09 | 1800–1982 | 183 | 2,383.8 | 13.03 |

Operational note: the first background chain was stopped by the platform at
04:50 (batch 01 at 173/200); batch 01 was resumed from leaf 373 and batches
02–09 were run as individual background chunks. Every leaf has exactly one
`rc=0` row across the TSVs (no duplicate/missing index; aggregate `rows=1983`).
* **Patch**: `git apply --check` PASS at `0d9a03f94`; scratch-repo apply
  reproduces the generated tree byte-for-byte (`Evidence.md` E7).

## 5. Patch

`patch.diff` (32 MB): 1,983 unified diffs, headers `--- a/lean/… +++ b/lean/…`,
`git apply --check` PASS at the base `0d9a03f94` and at the current HEAD
(`a56891387`; the C549 files are byte-identical to the base — `git diff
0d9a03f94 -- <dir>` is empty),
only `lean/Kepler/Text/TaylorSecond/NLI6/C549/C549NLI*.lean`; every file is
replaced (deletion surface = the whole landed file, 298 lines; the new file
re-declares the same 23 names with the same types).  Landed files contain no
`sorry`, so nothing can be/has been silently dropped.  Generated by
`gen/make_patch.py` from the landed sources at `0d9a03f94` and `gen/gen_leaves.py`.

## 6. Root-face impact

`Kepler/Nli/Assembly/Nli.lean` is untouched; it imports
`C549G5.Close` (line 112) and uses `C549G5.Close.hleaf549` (line 5381).
`Close.hleaf549` composes the 16 shards, which import the 1,983 leaves only
through the preserved FQNs.  The re-emission adds **no axiom** and **no
`sorryAx`**: the root-face axiom list
`#print axioms Kepler.the_kepler_conjecture_e2e` must be **byte-identical** to
the base-HEAD capture.

Orchestrator post-landing check (after rebuilding the 1,983 leaves + the
affected consumers/shards in the real pool):

```bash
cd lean
# 1) root-face probe (the only acceptance language, AGENTS §1)
lake env lean scripts/AxiomAudit.lean > /tmp/axiomaudit_after.log 2>&1
# extract the e2e axiom list and compare with the 0d9a03f94 baseline capture:
awk '/the_kepler_conjecture_e2e.*depends on axioms/{f=1} f' /tmp/axiomaudit_after.log \
  | shasum -a 256
# expected: identical sha to the base-HEAD capture (585 native_decide axioms +
# propext, Classical.choice, Quot.sound + the current cone sorryAx; this lane
# adds none of either)
# 2) leaf-level spot check
lake env lean -o /tmp/C549NLI0.olean Kepler/Text/TaylorSecond/NLI6/C549/C549NLI0.lean
# 3) FQN smoke (any consumer)
lake env lean -o /tmp/S1C549.olean Kepler/Text/TaylorCert/S1C549.lean
```

## 7. UNRESOLVED / caveats

1. **Per-leaf kernel floor unchanged.** `checkNLI6` (~5.6 user s) dominates the
   per-leaf cost; the saving is source/olean and ~8% user CPU (paired), not the
   kernel decision (same conclusion as the pilot).
2. **Import face grows by one module:** each leaf now imports
   `Kepler.Text.TaylorCert.C549Shared` (landed `fc70c23a6`, zero axioms). This
   pulls that module (and its landed deps `NliBridge/NliKit/…`) into the NLI
   root closure if they were not already there; no statement/FQN/axiom changes.
3. **NLI6/C549 leaves keep `import …NLI6.AccKit`** (the landed checker import)
   in addition to `C549Shared`, so no consumer import face shrinks.
4. `piV`/`piLit` are definitional aliases of the landed literals
   (`c549PiV`/`c549PiLit` = the same `Int` literals as `JetTrace.jpiV`); their
   *values* are byte-identical rationals, verified by `rfl` in the probe.
5. `ctxC` is built by `NliKit.mkCtx` (the generic builder already used by the
   pilot): `ctxC.D = boxC`, `ctxC.c = cC`, `ctxC.wQ = wC` hold by `rfl`.
6. **Pre-existing consumer drift (not this lane):** `C549W1/AlignKit6.lean`
   does not compile in the current pool at `0d9a03f94` (line 290 `unsolved
   goals`); the identical failure occurs with the unmodified tracked source and
   the unmodified main pool. The pool olean (2026-11-30) is stale w.r.t. some
   upstream dependency. It is outside the C549 leaf surface and does not affect
   the FQN/type preservation; flag for the orchestrator (independent of this
   patch).

## 8. Reproduce

```bash
# sources + audit (zero Lean)
python3 -I gen/scan.py            # → gen/leafdata.tsv (1,983 leaves)
python3 -I gen/gen_leaves.py      # → new/Kepler/…/C549NLI*.lean (94 lines each)
python3 -I gen/verify_stmts.py    # → 23/23 declarations × 1,983 PASS

# one leaf (serial, ≤1 lean)
cd ~/repos/kepler-conjecture-lean4/lean
lake env lean -R /tmp/c549-full-reemission-w1/new \
  -o /tmp/c549-full-reemission-w1/isle/Kepler/Text/TaylorSecond/NLI6/C549/C549NLI0.olean \
  /tmp/c549-full-reemission-w1/new/Kepler/Text/TaylorSecond/NLI6/C549/C549NLI0.lean

# full fleet (10 batches, serial)
bash gen/run_fleet.sh
```
