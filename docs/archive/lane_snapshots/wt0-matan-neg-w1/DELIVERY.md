# DELIVERY — `wt0-matan-neg-w1` (negative/cross-zero `matan` DEF-FIX)

Lane `/tmp/wt0-matan-neg-w1`; charter
`docs/def-fix-charters/matan-neg-branch/CHARTER.md`; snapshot
`~/c17_backup/lane_snapshots/wt0-matan-neg-w1/`.
Toolchain **Lean 4.32.2** (island `lean -o`, `env432.sh`, ≤1 Lean,
`nice -n 19`, `guard_wait`, serial). Main repo tracked files **unchanged**
(`git status --porcelain` empty). No `axiom` / `sorry` / `admit` /
`native_decide`; no statement or `matan`-math change.

**ERRATA (dispatch text)**: the repo path in the工单
(`~/repos/kepler-conjecture-lean`) does not exist; the repo is
`~/repos/kepler-conjecture-lean4`.

## 0. Verdict — **DONE, unconditional**

| gate | result |
|---|---|
| P79 six `matan` children pass `dMatanOK` | **YES** (three-branch gate `-1 < lo` on both slots) |
| `C16check_true : checkNLI2 pre0 C16cert = true` (decisive) | **PASS**, axioms `[propext, Quot.sound]`, 15.46 s |
| `L16check_true` (low-corner control) | **PASS** (unchanged true) |
| shipped `P79cert` `checkNLI2 = true` (`P79ncheck_true`) | **PASS**, axioms `[propext, Quot.sound]`, 15.36 s |
| `P79cert` **text** vs shipped | **byte-identical** (11,089-char block; no re-emission needed) |
| 79 positive pass sources | **byte-identical** to the shipped `Cell0Passes{1..4}` text (passes 0–78: 229,864 chars identical) |
| `Cell0Passes1..4` rebuild (all 80 `hcheck` kernel decisions) | **PASS** |
| `cell0_root` / `cell0_hcell0` | **unconditional** (no `h79`) |
| bank `nliCell3QZECFICwt0_of_cell0` | **`h79` removed**; R1 (`hbridge`) / R2 (`hrest`) kept |
| axioms of `cell0_root` / `cell0_hcell0` / bank | see `GATE.md` §2 |
| main repo | clean (`git status --porcelain` empty) |

## 1. What changed (definition-level, DEF-FIX)

### 1.1 `Wt0MatanData.lean` — three-branch tag-8 data step

Positive path (`0 ≤ slot.lo`) is **exactly** the shipped
`dP3`/`dB13 = [-1/3,0]`/`dB2 = [0,2/5]` data, so every shipped positive
certificate stays valid without re-emission.  Negative/cross-zero path:

* **value** `dVPt`: `0 < t` → `dP3` (`lk_matan_direct`, sound on all `t > 0`);
  `-1 < t ≤ 0` → `dNegP t = [1 + s/3 + s²/5 + s³/7 + s⁴/9,
  … + s⁵/(1−s)]`, `s = -t` — the **sqrt-free order-9 artanh bracket**
  (width `s⁵/(1−s)`: `9.9e−17` at the C16 corner, `1.5e−4` at the worst P79
  endpoint).  Slot hull `dGM (dVPt lo) (dVPt hi)` = `gM` (branch-agnostic
  `lkB_matan_transport`, `matan` strictly antitone on `(-1,∞)`).
* **first** `dFBr`: `0 ≤ slot.lo` → `dB13`; else the endpoint hull
  `[dPointMD lo.lo, dPointMD hi.hi]` (`matanDD > 0` ⇒ `matanD` strictly
  increasing on `(-1,∞)`, `lkB_matanD_strictMonoOn`); `dPointMD` is the
  landed `lkBMDpt` shape `(1/(1+t) − V)·(1/(2t))`, with the **value-zero**
  (`t.n = 0`, kernel-reducible — *not* `t = dZero`, since `⟨0,k⟩` also has
  value zero) special case `matanD 0 = -1/3`.
* **second** `dSBr`: `0 ≤ slot.lo` → `dB2`; else
  `⟨dPointDD hi.lo, dPointDD lo.hi⟩` (`matanDD` antitone on `(-1,∞)`,
  `lkB_matanDD_antitoneOn`); `dPointDD` is the landed `lkBDDpt` shape, with
  value zero → `matanDD 0 = 2/5`.
* **gate** `dMatanOK`: `-1 < A.v.lo ∧ A.v.lo ≤ A.v.hi ∧ -1 < (dVB A).lo ∧
  (dVB A).lo ≤ (dVB A).hi`.  The shipped `0 < A.v.lo ∧ 0 < (dVB A).lo` is the
  defect: a box containing a negative child value can never satisfy it
  (`wt0-pass79-fix-w1` §0–4).  No upper bound is needed (both branches sound
  on all of `(-1, ∞)`).

`dMatan` stores the same ten channels; `uB.value` is **not** stored, so the
widened-box value bracket (`gM (dVPt VB.lo) (dVPt VB.hi)`) is proof-only and
there is **no certificate-format change and no new node field/tag**.

### 1.2 `Wt0MatanNegSound.lean` (new) — the new math

Only one genuinely new inequality is needed; everything else re-uses landed
material: `dNegP_mem` (order-9 artanh ladder), `dVPt_mem`,
`dValue_hull` (`lkB_matan_transport`), `dPointMD_mem` (`lkB_matanD_pt`),
`dPointDD_mem` (`lkBDDpt_mem`), `dFBr_mem` (`lkB_matanD_transport`),
`dSBr_mem` (`lkB_matanDD_slot`), plus the missing **`C²` of `matan` on
`(-1,∞)`** (`contDiffOn_matan_gt2`, `deriv_deriv_matan_eq`) and the
general-domain `UnaryBox` constructor `matanUnaryBoxG` (the shipped
`matanUnaryBox` requires `0 < I.lo`).

### 1.3 `Wt0MatanSound.lean` — step layer

`stepMatanBox` / `matanSJet` / `sStepM` / `stepMatan_sound` keep their
statements; the `UnaryBox`es become the three-branch boxes above and
`matanUnaryBoxG`.  `dMatanOK_facts` now yields the four domain facts.

### 1.4 `Cell0Passes4.lean` — pass 79 unconditional

Only the P79 block changes: the conditional
`P79pass (hcheck …)` / `P79sRoot_f263 (hcheck …)` / `P79leaf (hcheck …)` become
`P79hcheck : checkNLI2 pre0 P79cert = true := by decide +kernel` and
unconditional `P79pass` / `P79sRoot_f263` / `P79leaf`.  The certificate text
(`P79IQ*`, `P79cert*`, `P79sqtab`, `P79nodes`, `P79cert`, `P79ctx`) is
**byte-identical** (verified: 11,089-char block equality against
`wt0-cell-80-w1/src/Cell0Passes4.lean`); passes 0–78 text identical.

### 1.5 `Cell0Glue.lean` / `BankCell0_432.lean` / `Audit80.lean`

`cell0_root` / `cell0_hcell0` lose `h79` (the tree term uses `P79leaf`);
`cell0_pc3` / `nliCell3QZECFICwt0_of_cell0` lose `h79` (keep `hbridge`,
`hrest`); `Audit80` docstring updated.

## 2. Model (Phase 0) and its exact predictions

`gen/neg_model.py` (exact `Fraction` QR/QI mirror of the checker, the same
emulator that reproduces the lane baseline slack
`3.815766639793401367e−3` verbatim).  Predictions vs kernel:

| quantity | model | kernel |
|---|---|---|
| pass 79 root slack | `+1.202725008023472313e−2` | `checkNLI2 = true` ✔ |
| C16 corner slack | `+1.658395e−2`, gate OK on all six nodes | `true` ✔ |
| low-corner L16 | unchanged true | `true` ✔ |
| passes 0–78 | all 264-node jets **identical** to the shipped step | rebuilt `hcheck` all true ✔ |
| worst pass | pass 6 `+3.544096e−3` (unchanged) | rebuilt true ✔ |

Six `matan` children at the P79 box: `A.v` positive (`2.29e−3`, `1.30e−1`),
**`dVB` cross zero** (`[-1.59e−3, +6.17e−3]`, `[-1.66e−1, +4.26e−1]`); at the
C16 corner `A.v` negative (`-6.29e−4`, `-3.49e−2`) and `dVB` fully negative
(`[-8.20e−4, -4.38e−4]`, `[-4.55e−2, -2.43e−2]`).  All arguments in
`(-1.67e−1, +4.26e−1) ⊂ (-1,1)`; corner values match the prior lane's
`−8.191444713e−4` / `−4.539610125e−2`.  Details: `DESIGN.md`,
`logs/neg_model.out`.

**ERRATA (my first design draft)**: the cross-zero first-channel upper bound
is *not* the constant `-1/3` — `matanDD > 0` everywhere, so `matanD` is
increasing and `matanD t > -1/3` for `t > 0`.  The sound bracket is the
upper endpoint point bracket.  The model was re-run with the corrected
(sound) bracket; the P79/C16 numbers are unchanged to 7 digits, and the
unsound variant is used nowhere.

## 3. Costs (measured, `/usr/bin/time -l`, serial)

| module | wall s | peak RSS GB |
|---|---|---|
| `Wt0MatanData` (new step) | 4.14 | 5.76 |
| `Wt0MatanNegSound` (new math) | 4.07 | 5.78 |
| `GenericSound` | 4.04 | 5.76 |
| `Wt0MatanSound` | 3.82 | 5.75 |
| `Wt0Instance` | 22.11 | 7.33 |
| `Wt0AlignP` | 57.54 | 8.43 |
| `CellShare8` | 4.19 | 5.79 |
| `ProbeC16Neg` (`C16check_true`) | 15.46 | 7.23 |
| `ProbeL16Neg` | 13.99 | 7.20 |
| `ProbeP79Neg` (shipped cert) | 15.36 | 7.28 |
| `Cell0Passes1` | 337.98 | 8.65 |
| `Cell0Passes2` | 343.88 | 8.69 |
| `Cell0Passes3` | 321.28 | 8.52 |
| `Cell0Passes4` (P79 unconditional) | 330.84 | 8.69 |
| `Cell0Glue` | 20.03 | 6.11 |
| `BankCell0_432` | 3.79 | 5.34 |
| `Audit80` | 3.80 | 5.21 |
| `Phase3Sample` (spot check) | 3.49 | 5.20 |
| `Phase1Audit` | 3.61 | 5.18 |

Pass modules total **1,333.98 s** (baseline lane 1,314.68 s, +1.5 %);
pass-79 marginal = the `P79ncheck_true` decision **15.36 s** (baseline
per-pass marginal 16.39 s → no regression; the negative branch costs nothing
measurable because the positive passes take the shipped constants).

## 4. D5 / D3 / D4

**D5 = 9.60×** (pass modules 1,333.98 + glue 20.03 + `CellShare8` 4.19 +
`Wt0AlignP` 57.54 = 1,415.74 s over HOL cell0 = 147.508340 s; baseline
**9.62×**) — unchanged within noise, still OVER-BAND under AGENTS §7.3.
`GATE.md` §4.

## 5. Files

| file | status |
|---|---|
| `lean/Wt0MatanData.lean` | REWRITTEN (three-branch step + gate; positive data identical) |
| `lean/Wt0MatanNegSound.lean` | **NEW** (bracket soundness, `C²`, `matanUnaryBoxG`) |
| `lean/Wt0MatanSound.lean` | REWRITTEN (same statements, new boxes) |
| `lean/Cell0Passes4.lean` | P79 block → unconditional (cert text unchanged) |
| `lean/Cell0Glue.lean` | `h79` removed |
| `lean/BankCell0_432.lean` | `h79` removed |
| `lean/Audit80.lean` | docstring only |
| `probes/ProbeC16Neg.lean` | decisive gate (`checkNLI2 = true`, corner box) |
| `probes/ProbeL16Neg.lean` | control |
| `probes/ProbeP79Neg.lean` | shipped `P79cert` re-check |
| `base/Wt0MatanData.baseline.lean`, `base/Wt0MatanSound.baseline.lean` | pre-DEF-FIX sources (`wt0-cell-80-w1`) |
| `gen/neg_model.py` + lane copies | Phase-0 exact model |
| `logs/` | every build + `/usr/bin/time -l` |
| `DESIGN.md`, `GATE.md`, `SHA256SUMS` | this lane |

The lane baseline for the patch is the `wt0-cell-80-w1` source set (lane
assets, not main-repo tracked files); the `patch` unit is therefore
"changed files vs `wt0-cell-80-w1/src`" with byte-identity checks in `GATE.md`
§5.
