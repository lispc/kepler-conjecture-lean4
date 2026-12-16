# DELIVERY — `c549-taylorcert-pilot-w1`

Lane: `c549-taylorcert-pilot-w1` (Lean, ≤1 concurrent lean, Lean 4.32.2 / Mathlib
`fc4f59e577fe` pool `.lake`).
Base HEAD: `1aae2aca6` (task dispatch); HEAD at measurement: `084d102f0` (later
`b1ffe39a0`, docs only). The only commits in between add three *new* `OxCse432*`
files and touch none of the imports used here, so the evidence holds at the base too.
Main repo tracked files: **zero changes** (the 21 new `.lean` sources are untracked;
`patch.diff` adds them).

## 1. What was built

| area | files | lines |
|---|---|---|
| shared DAG + exact-S1 assembly | `lean/Kepler/Text/TaylorCert/C549Shared.lean` | 301 |
| packed layer (optional) | `lean/Kepler/Text/TaylorCert/C549SharedPacked.lean` | 157 |
| 10 pilot leaves (Path A) | `lean/Kepler/Text/TaylorCert/C549Pilot/Leaf{0,80,137,506,988,991,1263,1264,1677,1982}.lean` | 83 each |
| packed leaf (Path B, leaf 0) | `.../C549Pilot/Leaf0Packed.lean` | 94 |
| negatives | `.../C549Pilot/Neg.lean` | 114 |
| same-statement bridges | `.../C549Pilot/StmtBridge.lean`, `StmtBridgeAll.lean` | 55 / 143 |
| cost probes | `.../C549Pilot/Probe/Probe{Base,Check,Fold,P,PFold}.lean` | 21–35 |

`patch.diff`: 21 files, 1,841 insertions, 1,967 lines; `git apply --check` PASS.

### Shared DAG

A byte-level scan of **all 1,983** landed leaf sources
(`Kepler/Text/TaylorSecond/NLI6/C549/C549NLI*.lean`) proves:

* every leaf has **93 nodes**; the `(op, a, b)` skeleton is identical in all 1,983;
* the **only** node whose literal text differs is index **82**, the single `sqrt`
  (its four `QR` endpoints `p0..p3`);
* therefore the whole DAG is `c549Nodes (s0 s1 s2 s3)`; a leaf is
  `c549MkCert lo hi cq wq s0 s1 s2 s3`.

`c549Pre` is the landed `preC` verbatim (same `π` literal values as `C549NLI*` /
`JetTrace.jpiV`), and the canonical `nliStep` is **definitionally** the landed
`sStepC` (`sStep_eq : sStepC = nliStep cert ctx := rfl`).

## 2. Result: 10/10 leaves, same statement, PASS

* Each pilot leaf proves
  `∀ x ∈ ctxC.D, 0 < (sRoot c549Cert ctxC (nliStep c549Cert ctxC)).f x`
  with **one** `checkNLI6` kernel decision — the landed `leaf_pos` shape.
* `StmtBridgeAll.lean` additionally proves the **landed propositions verbatim**
  (`C549NLInnn.c549Cert / ctxC / sStepC`) for all 10 leaves through the shared
  assembly.
* Axioms: `[propext, Classical.choice, Quot.sound]` on every `leaf_pos`
  (also through the bridges); `c549Check` is `[propext]`. **Zero `sorryAx` anywhere**
  (grep over all logs).

Leaf selection (idx, depth, generator upper): 0 (12, −0.254), 991 (11, −0.463),
1982 (9, −0.094, last), **80 / 506 / 1677** (the three v1-removed, inv-sensitive
indices), 1263 (34, −0.0081), 1264 (34, −9.90e-05, deepest + tightest slack),
988 (12, −0.689, max |upper| = largest slack), 137 (10, −0.0045).

## 3. Measurements (paired, interleaved A/B, 10 leaves, same machine window)

| metric | shared (A) | landed (B) | ratio |
|---|---|---|---|
| source lines / leaf | 83 | 298 | 0.279 (−72.1%) |
| wall / leaf | 9.34 s | 9.68 s | 0.965 (−3.5%; 9/10 pairs strictly faster, 1 tie) |
| user CPU / leaf | 7.94 s | 8.79 s | 0.905 (−9.5%) |
| peak RSS / leaf | 6.76 GB | 6.78 GB | ~1.00 |
| olean / leaf | 426 KB | 1,314 KB | 0.324 (−67.6%) |

One-off shared modules: 301 lines (5.4 s, 712 KB olean) + 157 lines (5.7 s, 155 KB).

**Extrapolation to 1,983 leaves** (uniformity verified structurally):

* source: **164,589 lines** vs 590,934 → **−426,345 lines (−72.1%)**;
* compile: **5.15 CPU·h** vs 5.33 CPU·h (paired means); historical landed baseline
  was 5.96 CPU·h (median 10.47 s/leaf) — same order, the per-leaf floor is unchanged;
* oleans: **865 MB** vs 2,668 MB.

The saving is source/olean/elaboration, **not** the kernel decision: the per-leaf
cost is dominated by the exact 93-node interval fold (`checkNLI6`), which sharing
does not touch (see §4).

## 4. Packed vs exact S1: both paths' cost

Isolated decisions on leaf 0 (module time minus the 4.72 s / 2.46 user import base):

| decision | wall Δ | user Δ |
|---|---|---|
| `pCheck` (packed, 2^-96) | +1.40 s | +1.48 s |
| `pFoldWith` (packed fold) | +0.88 s | +1.06 s |
| `Fold evalStep` (exact data fold) | +3.52 s | +3.49 s |
| `checkNLI6` (exact checker) | +5.90 s | +5.59 s |

So the packed checker is **~3.8× cheaper than the exact checker** (matches the
landed lane's ~3.0×). **But for the same positivity statement it does not pay:**

* Paired 3-round measurement on leaf 0: Path A **8.46 s / 6.93 user**,
  Path B **10.47 s / 8.52 user**, landed **8.84 s / 7.71 user** → the packed
  full leaf costs **+2.01 s (+24% wall, +23% user)** over Path A.
* Reason (measured, not assumed): the packed route (`c549PackedValidA` via
  `pCheck_nliCheck` → `nliValidAWith` → `tmCheckA_sound`) still needs
  `Fold (nliStep …) nodes = some (r :: rs)` — the semantic root — and that is only
  available from the **exact data fold** (`fold_sound`). `checkNLI6` = exact fold
  + shape/box/slack, so the exact path is already the cheapest route to the leaf
  statement; adding `pCheck` is strictly extra.

## 5. Negative controls (7, all kernel-checked rejections)

`badBox` (lo>hi → `checkNLI6 = false`), `badSqrt` (empty `sqrt` value bracket →
`checkNLI6 = false`), `badSqrtPacked` (same under `pCheck` → false), `badPiNode`
(tag-7 with the zero literal → `c549Pre = false`), `badLit7A1` (packed tag-7 table
with `a ≠ 0` → `none`), `badCenter` (centre outside box → `tmCheckA = false`),
`badSlack` (forged negative `f_int` → `tmCheckA = false`).

## 6. UNRESOLVED / caveats

1. **Per-leaf kernel floor unchanged.** `checkNLI6` (≈5.6 user s decision) dominates;
   no refactor of source structure can remove it. A real fleet replacement saves
   ~72% source, ~68% olean, ~9.5% user time — not the CPU·h headline.
2. **Packed is not a replacement** for the same statement (see §4). It remains
   useful only where the deliverable is `ValidA`-shaped (as in the landed
   `PackedAcceptC549` / `OxCse432` lanes).
3. Wall-clock numbers are load-sensitive (batch drift ±10%); the paired interleaved
   ratios are the reliable figures. Absolute per-leaf times (9–10 s) are below the
   historical 10.47 s median because the machine was quieter.
4. Namespaces: the pilot modules live under
   `Kepler.Text.TaylorCert.C549Pilot.*`; a real replacement must either keep the
   landed `Kepler.Text.TaylorSecond.NLI6.C549NLInnn` names or add the bridge
   theorems (as `StmtBridgeAll` does). Both cannot coexist under one namespace.
5. `AffineData` per leaf is **derived** (`nliData cert root` from the leaf's own
   root jet, `PilotC549` pattern), not handwritten: 0 extra source lines, and the
   whole-box Hessian enclosure stays the leaf's `e_mem` (no new trust).
6. Tag 11 is unused by C549 (only tag 7 `π` and tag 10 `atan`); not exercised.

## 7. How to reproduce

```bash
cd lean
# shared (one-off)
lake env lean -o .lake/build/lib/lean/Kepler/Text/TaylorCert/C549Shared.olean \
  Kepler/Text/TaylorCert/C549Shared.lean
# a pilot leaf (one kernel decision, ~9-12 s, ~6.8 GB)
lake env lean -o /tmp/Leaf0.olean Kepler/Text/TaylorCert/C549Pilot/Leaf0.lean
# landed baseline leaf
lake env lean -o /tmp/C549NLI0.olean Kepler/Text/TaylorSecond/NLI6/C549/C549NLI0.lean
```
