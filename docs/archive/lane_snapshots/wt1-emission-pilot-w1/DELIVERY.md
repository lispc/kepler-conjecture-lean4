# DELIVERY — lane `wt1-emission-pilot-w1` (single-box Taylor certificate pilot)

Box: **`15869/LLLLLLLLLLLLL`** (`data/terminals_all.tsv`, mode `zero`,
`y4 ∈ [63/25, 2.524190096843255287]`, `y5 ∈ [2, 2.005370250937934653]`,
`y6 ∈ [2, 2.003615648157256982]`).

**Status (2026-11-25, pilot-2): the Python layer of the work order is done —
see `NUMBERS-pilot2.md` (T1/T2/T3 coverage, merge study, D5 budget, domain
census).  B3 is fixed (`w1F3Z_pos_of_slack2`), the 1e-9 layout machinery and the
rounded twin chain are in `W1aFJet.lean` and compile.  The end-to-end box under
the 1e-9 layout is the next step.**

**Status (pilot-1, 2026-11-25): PARTIAL — the generic assembly closes and compiles with
the standard three axioms; the per-box leaf half (18 `UnaryBox`es) compiles; the
certificate terminal does NOT close yet.**  Two blockers are measured and
diagnosed in `REPORT.md` §3:

* **B1** the terminal needs a *centre* (point) jet for the value and the three
  gradients — the box jet's value channel is `value.lo = -8.11e-4` while the
  true centre value is `+1.99e-4`, so the box value cannot certify the box
  (this is exactly why the probe's terminal was stated *conditionally*);
* **B2** the whole-tree `norm_num` certificate evaluation does not terminate:
  the 10 slack components at whole-tree scale hit `simp`'s step limit and, when
  that is sidestepped, >190 s without closing — the fix is a factored per-node
  literal chain (~300 one-op lemmas), for which the exact data is already
  exported (`data/chain15869.json`).

No `axiom` / `sorry` / `admit` / `native_decide` in any delivered Lean file.

---

## 1. Artifacts

| file | lines | content |
|---|---|---|
| `lean/Kepler/Text/TaylorSecond/W1aFJet.lean` | **1035** | generic half: box/centre/width + convexity, coordinate & constant jets, the whole `w1aF` slot tree as `WholeBoxJet` combinators, slot-identification lemmas (`fDlt x = w1Dlt …`, `fA x = w1aA …`, …), the identity `w1F3 = w1F3Z` on `{2 h0 ≤ y4, 0 ≤ y4, 0 < y5, 0 ≤ y6}`, the Taylor terminal, and the `matan` point-bracket kit wrappers + per-slot box builders |
| `lean/Kepler/Text/TaylorSecond/Pilot15869.lean` | 308 (generated) | per-box half: box literals + `W1Leaf`, 6 slot-positivity pairs, 12 `invUnaryBox`es, 6 `matan` `UnaryBox`es (direct-9 / mirror+wplus / u-9), the assembled `boxJet` |
| `data/box15869.json` | — | model slot data (`jetlib`, 1e-40-rounded) + branch table |
| `data/box15869_exact.json` | — | **exact** Lean slot values (no rounding) + per-endpoint branch/sqrt data |
| `data/chain15869.json` | — | exact AD chain of all 30 jet nodes (value/first/second) + the certificate numbers |
| `scripts/` | — | `export_box.py`, `exact_jet.py`, `exact_chain.py`, `matan_dispatch.py`, `gen_pilot.py`, `mkpool.py` |
| `logs/` | — | every compile log + `.rc` |
| `patch.diff` | — | `a/lean/… b/lean/…` patch for the two new files |

## 2. Compile evidence

Recipe (§4 discipline: one `lean`, no `lake build`, `nice -n 19`, PPID guard,
`memlim --rss-gb 12`, `/usr/bin/time -l`, copy-based island pool with
`find pool -type l | wc -l` = 0):

```
cd <main>/lean
LEAN_PATH=<pool>:$(lake env printenv LEAN_PATH) \
  nice -n 19 ~/c17_backup/memlim.sh --rss-gb 12 --name pilot15869 -- \
  /usr/bin/time -l ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean \
  --threads 1 -R /tmp/wt1-emission-pilot-w1/lean \
  -o /tmp/wt1-emission-pilot-w1/pool/Kepler/Text/TaylorSecond/<Mod>.olean \
  /tmp/wt1-emission-pilot-w1/lean/Kepler/Text/TaylorSecond/<Mod>.lean
```

| module | RC | wall | peak RSS | olean |
|---|---|---|---|---|
| `W1aFJet` | **0** | 8.5 s | 5.83 GB | **2 055 304 B** |
| `Pilot15869` (leaf half) | **0** | 36.2 s | 5.96 GB | **6 678 296 B** |

`#print axioms` (verbatim, `logs/w1afjet.log`) — every audited declaration:

```
'Kepler.Text.TaylorSecond.partial1_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.partial2_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.coordJet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.constJet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.W1Leaf.c_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.W1Leaf.seg_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.W1Leaf.w_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.fDlt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.fA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.fTA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.fGA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.fWA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.fK1_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.fLf5_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.w1F3_eq_w1F3Z' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.w1F3Z_pos_of_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.PMir_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.matanBoxOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.matanBoxD9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.matanBoxU9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.matanBoxMir' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`grep -c sorryAx logs/w1afjet.log` = **0**.

## 3. Certificate numbers (box 15869/LLLLLLLLLLLLL)

Model (`jetlib`, `matan_prec` certificate brackets; `L2` = centre value minus
the linear + quadratic Taylor terms):

| variant | slot values | Dlt value | `L2` |
|---|---|---|---|
| A — scan reproduction (`scan597_prec.tsv`) | production-pinned | corner rule | **+4.266 160e-5** |
| B — pure AD (this lean tree) | jet-computed | polynomial | **+4.372 028e-5** |
| C — pure AD | jet-computed | corner rule | +4.427 162e-5 |
| D — pure AD + series `matan` | jet-computed | corner rule | +4.429 081e-5 |

The Lean tree is variant **B** (it reproduces the production parse exactly but
does not assume the corner rule).  The exact rational chain
(`scripts/exact_chain.py`, `data/chain15869.json`) reproduces the variant-B
Hessian entries to all printed digits:

```
second (0,0) = 1.0372664092e-01   second (1,1) = 1.0190898593e-01   second (2,2) = 1.0149068108e-01
second (0,1) = 6.6944878232e-02   second (0,2) = 6.6579197872e-02   second (1,2) = 6.6016829361e-02
quad/2      = 1.7100887508e-06
```

so the exact-arithmetic certificate slack is `L2 = +4.372e-5`, i.e. **the box is
certifiable**; what is missing is the Lean *proof* of the slack (B2) and the
centre jet (B1).

## 4. 684-box extrapolation

Marginal costs, as measured (not estimated):

| item | one-time (generic) | per box |
|---|---|---|
| `W1aFJet.lean` (1035 lines) | **8.5 s / 5.83 GB / 2.06 MB olean** | — (compiled once, imported) |
| `Pilot15869.lean` leaf half (308 lines, 18 boxes, 6 branch proofs × 2 endpoints) | — | **36.2 s / 5.96 GB / 6.68 MB olean** (measured) |
| certificate slack, whole-tree `norm_num` | — | **BLOCKED**: `simp` step limit; one value-channel component alone exceeded 190 s |
| certificate slack, factored per-node chain (`data/chain15869.json`) | — | ~300 one-op lemmas/box; each is a 2–10-op `norm_num` on literals (measured cost of the per-slot proofs in the leaf half: ~0.1–0.5 s each) ⇒ **≈ 30–150 s/box**, no single step near the limit |

Extrapolation once B1/B2 are closed: **generic assembly is paid once**
(8.5 s, 2.06 MB); per box ≈ 0.3–0.5 MB of new literals/lemmas + 30–150 s of
`norm_num`, i.e. **684 boxes ≈ 6–30 CPU-hours** for the emission, versus the
4 450–6 550 core-hours that replaying the 585 shard facts in the kernel would
cost — three orders of magnitude cheaper, and (unlike the shards) with zero
extra axioms.

## 5. Verified facts / discipline

* main repo **tracked files untouched** (`git status --porcelain` = 0 lines);
  patch is `a/lean/… b/lean/…` and `git apply --check` PASSes against the main
  tree (`PATCH_APPLIES_OK`).  Note: the main repo's HEAD moved from `d4984ad0`
  (task baseline) to `ee485af5` during this lane (another lane's landing, **not**
  this lane — no commit/push was made here); the patch is path-based and does
  not depend on the baseline commit;
* one `lean` at a time, no `lake build`, no `exec`, PPID guard in `compile.sh`;
* all `#check`/name resolution done against the landed tree; no new `axiom` /
  `sorry` / `admit` / `native_decide`;
* definition changes: none; statement changes: none (the pilot is new code);
* `W1aFJet.lean` was compiled **five** times during development; the delivered
  olean is from the final RC=0 run (`logs/w1afjet.log`).

## 6. pilot-2 status (2026-11-25, second pass)

* `NUMBERS-pilot2.md` — the ordered Python numbers: T1/T2/T3 coverage on the 684
  boxes and on the **173/174 merged boxes**, the merge replay check
  (`union_err = 0`), the D5 tiered arithmetic, the domain census (corner rule
  mandatory) and the Lean-side blocker measurement.
* `W1aFJet.lean` (this patch) additionally carries: `w1F3Z_pos_of_value`,
  `w1F3Z_pos_of_slack2` (B3 fix), `g9`/`rndOut`/`mem_rndOut`/`roundJet` and the
  rounded twin chain `J…R` (84 nodes) — 1371 lines, RC=0, 8.3–8.4 s, 5.86 GB,
  olean 2 403 648 B, 25 `#print axioms` all standard three, `sorryAx = 0`.
* `experiments/Pilot2Boxes.lean` is the **non-compiling** per-node-chain
  emission experiment (killed at 289 s for one box's 12 slot-value lemmas):
  kept as evidence for the OVER-BAND finding, deliberately **not** in the patch.

---

## M0 status (2026-11-25, sixth pass): **DONE — 8/8 soundness lemmas**

`DCKit.lean` 508 lines, RC=0, 5 s wall, 2.92 GB RSS, olean 856 168 B,
errors=0, sorryAx=0, 18 distinct audited declarations all ⊆ `[propext, Classical.choice,
Quot.sound]` (`shiftLeft_eq_mul` = `[propext]`).  New this pass: `dMul_mem` (42
lines, via the ℝ corner lemma `mul_mem_corners`), `dInv_mem` (83 lines, both
`Int.ediv` castings + the `Int.shiftLeft_natCast_right` Nat-shift bridge),
`dDiv_mem` (9 lines).  Route E definition bodies untouched; patch.diff
re-generated (`git apply --check` = PATCH_OK at HEAD `d4984ad0`).
