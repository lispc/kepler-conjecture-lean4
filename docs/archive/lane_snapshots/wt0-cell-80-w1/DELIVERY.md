# DELIVERY — `wt0-cell-80-w1`

Lane `/tmp/wt0-cell-80-w1`; main repo **read-only** (tracked files untouched,
nothing committed). Toolchain: **Lean 4.32.2** for the 80-pass/79-glue
production, **Lean 4.36.0** for the Phase-0 leaf measurement and the bank
reduction (`TOOLCHAIN.md` explains the fallback). Serial, ≤1 Lean,
`guard_wait`, island `lean -o`, no `lake build` / `auto_gate.sh` / `exec` /
instruments. Snapshot `~/c17_backup/lane_snapshots/wt0-cell-80-w1/`.
`SORRIED −0`; no new `axiom` / `sorry` / `admit` / `native_decide` /
`set_option maxRecDepth|maxHeartbeats`; no statement or definition change.

## 0. Verdict

| asked | result |
|---|---|
| Phase 0 — cheap P3 leaf on 4.36 (`Wt0Instance`/`Leaf`/`sRoot_f263`) | **DONE** — `Wt0Instance` 20.99 s, `Leaf` 3.24 s, `Wt0AlignP` 71.88 s (two `dsimp only [ctx0]` hunks added to `hfP`); `wt0_leaf_e2e` = `[propext, Classical.choice, Quot.sound]`, zero `sorryAx` |
| Phase 0 — 4.36 D5 (leaf unit) | **20.99 s** vs the 4.32 lane's 23.38 s mean (**−10 %**) |
| Phase 1 — 80 pass leaves, per-pass `cQ/wQ` + 9 sqrt pairs, shared DAG/alignment | **79/80 unconditional** — 79 `hcheck` kernel decisions PASS; `P0leaf … P78leaf` standard three.  **Pass 79 (id 158, path `RRRR`) is BLOCKED**: its `checkNLI2` is *false* because `dMatanOK` rejects all six `matan` nodes (`dVB.lo` negative, R5); its leaf is delivered conditional on the check.  Python model validates all 80 folds (worst slack 3.544e−3, pass 6) |
| Phase 2 — 79 glue | **DONE** — 79/79 glue lemmas standard three; the cell0 tree is a 1-D bisection tree (80 leaves / 79 internal nodes), so every glue is a pure union-of-two-boxes lemma.  `cell0_root (h79) : ∀ x ∈ G0Box, 0 < f263 x` and `cell0_hcell0 (h79)` are standard three, conditional on pass 79 |
| Phase 2 — bank `nliCell3QZECFICwt0` | **PARTIAL / WIRED** — `nliCell3QZECFICwt0_of_cell0 (h79) (hbridge) (hrest) : bank_QZECFICwt0` is proved (`BankCell0_432.lean`, 4.32 flat-FQN build; the namespaces are the current repo's, so landing changes only imports) and `cell0_pc3` is standard three.  `h79` (R5), `hbridge` (R1) and `hrest` (R2, the seven sibling cells) are explicit hypotheses |
| 3/10 pass checkpoint | **DONE** — 3 pass 58.77 s, 10 pass 172.40 s, marginal **16.23 s/pass** (§3); 80-pass measured marginal **16.39 s/pass** |
| D5 / D3 / D4 | **D5 = 9.62×** (cell unit), **D3 = 3.62×** the 314,875 B baseline (scope caveat), **D4 = 30.2 MB** olean — `GATE.md` §4–5 |

## 1. What was built

### 1.1 `CellShare8.lean` — the tag-8 cell kit (hand-written, 497 lines)

The cell pilot's `CellShare` kit is built for *literal* `matan` oracles (tag 7
with six `MatanOracleG` hypotheses).  The cheap P3 representation has no
oracle: the six `matan` nodes are the real checker tag `8` (`sStepM`,
`dMatan`).  `CellShare8` ports the kit:

* reused verbatim: `PKey`/`pkey`/`pkey_*`, `FoldP_key_congr`, `pre0_key`,
  `SqrtTab`/`replaceSqrt`/`pkey_replace`/`hkeys_replace`, `posOk_key`,
  `all_pre_key`, the four proved literal constants (`lit52G`/`lit176G`/
  `lit179G`/`lit258G`), `seedG`;
* new/changed: `pkey` keys `p0` for every non-`sqrt` node (needed because
  Lean 4's stuck-`match` terms keep the unused fields in scope);
  `hypStepG` = the four literals; `sStepG` = tag 7 literals / tag 8 `sStepM` /
  tags 0–6 `stdStep`; `sStepG_sound` (transported from `Wt0Instance.hstep0`);
  `hfPG` (tags 0–6 via `stdStep_f`+`fStepPStd_eq_fStepStd`, tag 7 literals,
  tag 8 via `AlignKit2.fStepPStd8_f`); `sRoot_f263_share` (same as the pilot,
  no oracle arguments).

### 1.2 80 pass modules (`gen/gen_pass8.py`), 4 × 20

Per pass: box/centre/width (`P{i}LoR`/`P{i}HiR`/`P{i}cQ`/`P{i}wQ`), the real
box proofs (`hc0`/`hseg`/`hwid`), the nine `sqrt` literal pairs (`SqrtTab`),
`nodes := pnodes.map (replaceSqrt …)`, `cert`, `ctx`, one
`decide +kernel` (`hcheck`), `P{i}pass` (one `@checkNLI2_sound`),
`P{i}sRoot_f263` (shared `hfoldP263` through `FoldP_key_congr`), `P{i}leaf`
(`∀ x ∈ P{i}Box, 0 < f263 x`).

The nine per-pass `sqrt` pairs are computed by the exact Python fold mirror
(`gen/gen_pass8.py`, `gen/qr.py`, `gen/model.py`, `gen/sens.py`), rule
`V1 = outward sqrt(child value)`, `V2 = outward sqrt(child widened box)`; the
same mirror reproduces the lane's pass-0 slack 3.815766639793401367e−3
exactly.  It validates **all 80** passes' folds and slacks before emission
(worst 3.544096e−3, pass 6).

### 1.3 79 glue + root (`gen/gen_glue8.py`)

`cell0_tree80.json` is a full binary tree: 80 pass leaves, 79 glue nodes, every
glue a clean 1-D split of its parent box (verified: all 79 splits are a single
coordinate, hull = parent, volume sum = root box).  Hence each glue is

```
glue{i} (h1 : ∀ x ∈ Box_low, 0 < f263 x) (h2 : ∀ x ∈ Box_high, 0 < f263 x) :
    ∀ x ∈ G{i}Box, 0 < f263 x
```

by `by_cases x j ≤ cut` + coordinate membership transfer — **no arithmetic**.
`cell0_root` applies the whole tree bottom-up, one term.

### 1.4 Bank wiring (`BankCell0_436.lean`, 4.36, repo FQNs)

```
cell0_pc3 :
    (hcell0 : ∀ x, cell0x x → 0 < f263 x) →
    (hbridge : ∀ x, cell0x x → pc3 (√(x 0)) (√(x 1)) (√(x 2)) = f263 x) →
    ∀ y4 y5 y6, inCell0 y4 y5 y6 → 0 < pc3 y4 y5 y6

nliCell3QZECFICwt0_of_cell0 :
    (hcell0) (hbridge) (hrest : <bank box minus cell0> → 0 < pc3 y4 y5 y6) →
    Kepler.Text.bank_QZECFICwt0
```

with `pc3`/`nb18_indep` from `Kepler.Nli.Banks.Cell3.NliBanks18`, the bank
from `Kepler.Text.bank_QZECFICwt0`.  The geometry (`y1 = y2 = y3 = 1`,
`yOfX` → `pc3`, `√(y²) = y`) is proved; the cell0 tree, the formula bridge and
the seven sibling cells enter as explicit hypotheses.  No `sorry`/`axiom`.

## 2. Residuals

* **R1 (bridge, open)** — `pc3 (√x4) (√x5) (√x6) = f263 x` on the cell0 box:
  the DAG and `NliBanks18`'s explicit form differ inside `√`/`matan`
  arguments (the `wt0-emitter-v2-w1` residual; `ring` cannot rewrite function
  arguments; needs `congr` + per-atom `field_simp/ring`).  Not attempted here.
* **R2 (seven sibling cells, open)** — the bank box is covered by **eight**
  HOL cells (`azure` cases 13067–13074: `520 pass + 512 glue`); this lane
  proves cell0 (`80 + 79`) only.  `hrest` is exactly that complement.
  The cell0 root box covers `y4 ∈ [2.01, 2.46351]` but `y5,y6 ∈ [2.24376,
  2.46351]` only, so the `y5/y6 ∈ [2, 2.24376]` slab genuinely needs the other
  cells (no monotonicity shortcut is proved).
* **R3 (bank box upper edge)** — `nb17_two_hminus_bounds` gives
  `2·hminus ≤ 2.46352`, while the cell0 box tops out at `2.4635088…`; a
  `2·hminus ≤ 486351…`-grade bound (the `hminus.hl` interval is
  `[1.2317544220903043901, 1.2317544220903043906]`) is needed to place
  `2·hminus` inside cell0.  Not proved here.
* **R5 (pass 79, open/BLOCKED)** — pass 79 (`158`, path `RRRR`, the depth-4
  corner box) cannot be certified by the cheap-P3 representation: `dMatanOK`
  fails at **all six** `matan` nodes because the child's widened value box has
  a negative lower endpoint (`(dVB A).lo` = −1.591e−3, −1.607e−3, −1.591e−3,
  −1.662e−1, −1.637e−1, −1.637e−1 for nodes 68/122/172/206/229/253).  The
  checker rejects (`checkNLI2 = false`); the pass's leaf is delivered
  conditional on its `hcheck`.  This is a representation/certificate limit (the
  box's `w` is 4–16× wider than the deeper leaves), not a false statement; the
  fix would need a finer box (changes the tree) or a different `matan` step
  (DEF-FIX).  The cell pilot's pass-79 leaf was conditional on the six
  `MatanOracleG` hypotheses, so this was previously invisible.
* **R4 (D3/D4)** — packaging is far above the R1 card's estimate; the card
  assumed a cell-shared 264-node DAG, which the pilot refuted (`GATE.md` §5).

## 3. Cost (serial, `/usr/bin/time -l`)

| module | wall s | instr (G) | peak RSS (GB) |
|---|---:|---:|---:|
| `CellShare8` (4.32) | 27.28 | 72.7 | 5.79 |
| 3 pass (`CellP3Sample`) | 58.77 | 699.6 | 7.52 |
| 10 pass (`CellP3Ten`) | 172.40 | 2,037.5 | 8.17 |
| `Cell0Passes1..4` (20 passes each) | 339.62 / 338.90 / 317.85 / 318.31 | 4130.1 / 4146.4 / 3842.7 / 3919.0 | 9.34 / 9.25 / 9.15 / 9.13 |
| `Cell0Glue` (79 glue + root) | 19.13 | 749.4 | 6.57 |
| `Audit80` (161 `#print axioms`) | 3.59 | 44.9 | — |

Marginal: (172.40 − 58.77)/7 = **16.23 s/pass** (3-pass floor ≈ 3.4 s + 3 × 18.5).
The marginal is dominated by the six `dMatan` node evaluations inside each
`decide +kernel` (≈ 9 s/pass), which is exactly the price of replacing the
pilot's six `MatanOracleG` hypotheses by the real checker tag 8.

## 4. Reproduction

```bash
cd /tmp/wt0-cell-80-w1
python3 -I gen/gen_pass8.py check            # 80/80 folds + slack (no Lean)
python3 -I gen/gen_pass8.py emit src/<mod>.lean <ns> 0,1,2   # per-pass module
python3 -I gen/gen_glue8.py emit src/Cell0Glue.lean <mods>
./build432.sh Cell0Passes1 p80-1             # island build (4.32)
./build432.sh Cell0Glue gl
./build432.sh Audit80 aud
```

## 5. Files

| file | status |
|---|---|
| `lean/CellShare8.lean` | NEW — tag-8 cell kit (497 lines): key, fold congruence, sqrt table, literals, `sStepG`/`sStepG_sound`/`hfPG`/`sRoot_f263_share` |
| `lean/Cell0Passes1..4.lean` | NEW (generated, 4 × 20 passes): per-pass box/ctx/cert, `decide +kernel`, `@checkNLI2_sound`, shared `sRoot_f263`, `P{i}leaf : ∀ x ∈ Box, 0 < f263 x` |
| `lean/Cell0Glue.lean` | NEW (generated): 79 glue lemmas + `cell0_root` + `cell0_hcell0` |
| `lean/BankCell0_436.lean` | NEW — bank reduction on the current-repo FQNs (`bank_QZECFICwt0`, `pc3`) |
| `lean/Audit80.lean` | NEW — 162 `#print axioms` (80 leaves, 79 glue, root, bank shape) |
| `lean/Wt0Instance.lean`, `CellP3Sample/Ten/V2/V3.lean`, `CellP3Probe.lean`, `DiagP3.lean`, `BankCell0.lean` | 4.36 Phase-0 assembly (patched) + measurement probes |
| `gen/gen_pass8.py` | per-pass emitter + exact fold validation (`check` mode) + `per_pass.json` |
| `gen/gen_glue8.py` | glue/root emitter (post-order, 1-D splits) |
| `gen/{qr,model,sens}.py` | exact checker arithmetic mirror (P3 `dMatan`) |
| `gen/per_pass.json` | per-pass box, cQ/wQ, sqrt keys, exact root slack |
| `gen/{build,build432,env436,env432,run80,snapshot,measure,final_numbers}.sh/py` | island build/measurement |
| `logs/` | every compile (`*.out`, `/usr/bin/time -l` `*.time`), chain logs |
| `GATE.md`, `TOOLCHAIN.md`, `SHA256SUMS` | gate / toolchain decision / hashes |

## 6. Note on the two bank files

`lean/BankCell0_432.lean` is the **compiled** bank wiring (Lean 4.32; imports
`Kepler.NliBanks18` + `Kepler.Text.PackingAuto21`, the flat pre-2026-11 module
names).  Every constant it names lives in the same namespace as in the current
repo (`Kepler.NliBanks18.pc3`/`nb18_indep`, `Kepler.Text.bank_QZECFICwt0`), so
landing it unchanged only needs the two `import` lines rewritten to
`Kepler.Nli.Banks.Cell3.NliBanks18` / `Kepler.Text.PackingAuto21.Part01`.

`lean/BankCell0_436.lean` is the same reduction written against the current
repo FQNs; it is **source-only** (the 4.36 NLI olean chain `NliBanks18` is not
in the shared 4.36 pool — the NLI 4.36 lane covers only wt1/wt0, and building
that chain was out of scope).

## 7. Residual → gate mapping

| id | item | status |
|---|---|---|
| R1 | cell0 formula bridge `pc3 y = f263 ![y²]` | open (hypothesis) |
| R2 | seven sibling cells 13068–13074 | open (hypothesis) |
| R3 | tight `2·hminus ≤ 2.4635088…` | open (needed to place the bank box inside cell0) |
| R4 | D3/D4 over the R1 card | reported |
| R5 | pass 79 `checkNLI2 = false` (`dMatanOK`) | BLOCKED (hypothesis) |
