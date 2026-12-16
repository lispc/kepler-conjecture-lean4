# DELIVERY — lane `taylor-cert-ox736-integration-w1`

Base HEAD: `1aae2aca6` (2026-12-02).  Main repo: **zero tracked changes**, zero
symlink.  All Lean work in `/tmp/taylor-cert-ox736-integration-w1/`; oleans
written only to the lane pool (`pool/`, copy-style, `find pool -type l` = 0).
Toolchain: Lean **4.32.2** (repo `lean-toolchain`), main-pool closure via
`LEAN_PATH` (island single-file `lean -o`, **no `lake build`**, ≤1 lean at a
time).

Patch `patch.diff`: **3 files, 1,334 added lines**, `git apply --check` PASS
against `1aae2aca6` (applied in a throwaway worktree) and against the current
HEAD `a657f607c` (all three files are new; no existing file touched).

## 1. What is delivered

| file | lines | content |
|---|---|---|
| `lean/Kepler/Text/TaylorCert/OxCse432Data.lean` | 538 | **data only**: the CSE + constant-folded Ox DAG (432 nodes, evaluation order, absolute child indices; 10 rat / 6 coord / 185 add / 57 sub / 169 mul / 3 inv / 2 literal), the per-certificate tag-7 table (`a2V = A2 = 8·MM2/π`, `twoA1V = TWO_A1 = 4·MM1/π`), the 8 sample leaf boxes, and the shape/invariant predicates `csePre` / `cseLitInv`. |
| `lean/Kepler/Text/TaylorCert/OxCse432.lean` | 720 | **semantics**: packed widths (`cseWP`, `packQRup` reuse), the packed/exact tag-7 tables (`cseLit7P` / `cseLit7E`), the literal guard + validity, the **A2/TWO_A1 membership theorems**, the semantic step `cseStep` (tag-7 literal, rest `stdStep`) + agreement + per-node soundness, the fold glue, and **8 `ValidA` theorems** `cse0Valid … cse7Valid`. |
| `lean/Kepler/Text/TaylorCert/OxCse432Neg.lean` | 76 | **4 negative controls**. |

## 2. The wiring

* **Certificate** = `{ lo, hi, cq, wq }` of leaf *k* (the same eight boxes as
  `OxSlice.oxCert0..7`, byte-identical after whitespace normalisation) +
  `nodes := cseNodes` (432 nodes).  **No per-node hints**: the packed checker
  recomputes the whole DAG in `2^-256` packed `Int` arithmetic.  The
  cse-hints lane's 169 KB/leaf wire stacks are **not needed** on this path.
* **tag-7** is the per-cert table, not a fixed `π`:
  `cseLitOf 1 = some a2V`, `cseLitOf 2 = some twoA1V`;
  `cseLit7P nd = packJet (dCst (cseLitOf nd.a))`, `cseLit7E nd = dCst (cseLitOf nd.a)`.
  `pCheck lit7P wp cert` and the exact `nliCheckWith lit7E` both consume it;
  `pCheck_nliCheck` turns a passing `pCheck` into a passing `nliCheckWith` on
  the packed fold's exact images (the declared hints are *computed*, not read).
* **Literal semantics (the `CSE_HINTS_SPEC` §3.3 gap) is closed.**  From the
  landed kit brackets (`FhbSeamKit6.mm1VMem/mm2VMem/piVMem`, i.e.
  `QitnpeaKit6.HOL26.mm1r/mm2r` — the same `MM1/MM2` expressions as
  `PackingAuto2.mm1/mm2`):
  * `a2V_mem : a2V.toQI.mem (8 * mm2r / π)`,
  * `twoA1V_mem : twoA1V.toQI.mem (4 * mm1r / π)`;
  both are exact rational interval containments (margins 1.2e-12 / 1.2e-12),
  proved by `norm_num` on the kit brackets + `div_le_div₀`.
* **Data normalisation (one line each, documented):** the snapshot's two
  tag-7 nodes carried `lit = ⟨V, zeros⟩` with `dZero`-record zeros; they are
  re-emitted as `dCst V`.  At `2^-256` the rounding is exact on both brackets
  (`roundQI a2V = a2V`, `roundQI twoA1V = twoA1V` as `QInterval`s — exact
  rational check, Evidence §4), so the interval (and hence the DAG's function)
  is unchanged.  This is what makes the node's inline literal and the table
  agree record-wise (`cseLitInv`, kernel `decide`).
* **Statement unchanged (same shape, same box)**: each leaf proves
  `ValidA r.f (nliBox cert) (nliData cert root)` — the same predicate used by
  the landed `PackedAcceptOx.ox{0..7}Valid` — with the box **byte-identical**
  to `OxSlice.oxCert0..7`.  The function is the 432-node DAG's root (the full
  `-f''/S` computation; the 93-node `vol_t` slice is a subtree of the same
  736-node AST).  No statement/definition was edited; nothing in the repo was
  changed.

## 3. Measurements (this machine, Lean 4.32.2, island `lean -o`, one lean)

| measurement | real s | peak RSS | olean |
|---|---:|---:|---:|
| `OxCse432Data` (data only) | 4.46 (warm; 7.2–8.5 cold) | 5.64 GB | 2.32 MB |
| `OxCse432` (8 leaves, full) | **80.70** | 8.53 GB | 2.94 MB |
| `OxCse432Neg` (4 negatives) | 4.07 | 5.74 GB | 51.9 KB |

Checker-only vs full, per leaf (8 leaves, 432 nodes):

| item | s/leaf |
|---|---:|
| checker-only `pCheck` decide, base subtracted (`BenchShared` + 8 × `pCheck`) | **2.43** |
| exact `evalStep` fold decide, base subtracted (1 × `cseFoldLen`) | **5.9** |
| full module per leaf (`OxCse432` 80.70 / 8; data/import/proofs/exact fold/pCheck) | **10.09** |

93-node same-machine baseline (landed `PackedBench`, 8 Ox leaves, checkpointed
in the same way): base 4.37 s, total 14.31 s ⇒ **1.24 s/leaf** (matches the
landed 1.20 s/leaf).

Comparisons:

| reference | s/leaf | our 432 actual | verdict |
|---|---:|---|---|
| 93-node packed (landed) | 1.20 | 2.43 | 2.0× the 93-node cost for 4.65× nodes |
| **432-node target** | **5.6** | **2.43 (0.43× target)** | **PASS, 2.3× better than target** |
| 3× HOL line | 10.8 | 2.43 (0.22×) | PASS |
| exact S1 (736-node projection) | 181.8 | 5.9 (exact fold) | packed ≈ 75× cheaper on the fold |

**736-node figure**: the original 736-node AST exists only as Python in the
`ox-s2a` kit; it was **not assembled in Lean** in this lane.  Two labelled
projections: (a) linear in nodes from the 432 actual ⇒ 2.43 × 736/432 =
**4.14 s/leaf [PROJECTION]**; (b) the task's own per-node rate from the
93-node 1.20 s/leaf ⇒ **9.50 s/leaf [PROJECTION]** (matches the task's 9.5).
Both are inside the 10.8 s 3× line; (b) is the conservative one.  432 is
**measured, not projected**.

## 4. `#print axioms` (all standard three, zero `sorryAx`)

`OxCse432.lean` prints 17 audit lines, all
`[propext, Classical.choice, Quot.sound]`, including all eight
`cse0Valid … cse7Valid` (see `logs/build_OxCse432.log`).  `OxCse432Neg`
prints `[propext]` / `[propext, Quot.sound]` only.  No `sorry` / `axiom` /
`admit` / `native_decide` anywhere; `maxRecDepth` / `maxHeartbeats` are
elaboration-only.

## 5. Negative controls (all kernel `decide`, all PASS)

1. `neg_tag7_swap` — per-cert table with `A2`/`TWO_A1` swapped: the literal
   data invariant `nd.lit = dCst (table nd.a)` fails (`= false`).
2. `neg_dag_node` — node 5's `mul` replaced by an out-of-range coordinate
   (`a = 7`): `pCheck = false`.
3. `neg_cycle` — node 5's second operand points at future node 400:
   `pCheck = false`.
4. `neg_box` — `lo_0 = 3 > hi_0 = 63/25`: `dBoxOK = false`.

Note: `pCheck` is the *recompute* checker (no declared hints), so a modified
constant **value** cannot by itself be rejected by `pCheck`; control 1
therefore targets the table/literal data invariant that the semantic reduction
consumes.  This is stated in the module header.

## 6. Tags `8/9/11`

The 432 DAG uses tags `0–5` + `7` only (no `sqrt`/`atan`/`matan`/wide-`atan`);
`pWfNeed` is therefore never consulted (`pjWfB` not used).  The lane's
UNRESOLVED note on tags `8/9/11` from `taylor-cert-packed-sound-w1` does not
apply here.

## 7. Status

* 432 nodes: **PASS**, 8/8 `ValidA` (`cse0Valid … cse7Valid`).
* 736 nodes: **not assembled** (UNRESOLVED, projections above).
* Patch: applies cleanly at `1aae2aca6`; no main-repo change.
