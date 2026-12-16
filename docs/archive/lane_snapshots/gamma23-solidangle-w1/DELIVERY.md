# DELIVERY — lane `gamma23-solidangle-w1`

**Date:** 2026-11-30.  **Toolchain:** Lean 4.36.0 (`leanprover--lean4---v4.36.0`),
Mathlib `fc4f59e577fe`.  **Workdir:** `/tmp/gamma23-solidangle-w1`.
**Snapshot:** `~/c17_backup/lane_snapshots/gamma23-solidangle-w1/`.
**Main repo tracked files: zero changes** (`git status --porcelain` = 0 entries;
HEAD `26add78a`, patch base `a88dadbf`).  **Not landed, not pushed.**

## 1. Verdict

* **GO — Phase-1 kit delivered** (not landed): a *parametric* dihedral /
  solid-angle enclosure kit (`Atn2Kit`), the **3-cell reduction** of `gamma3X`
  to six dihedrals on a single quartic `D6` (`Cell3.gamma3X_000_eq`), and the
  explicit **12-dihedral normal form** of the pocket object
  (`Pocket.pocketYOfX_eq`).  816 lines, **standard three, 0 `sorryAx`,
  0 `error`**.
* **ERRATA — `txqtpvc-6d-w1`'s `txqtpvcPocket` is FALSE** (rational
  counterexample, §2.1).  The leaf must carry the bank's dihedral window.
* **NO-GO, pinned to one method:** *independent per-dihedral rational
  enclosures on the pocket box* cannot prove the γ23 leaf — measured loss
  `4.19` vs the leaf's true margin `0.0135` (≈ 310×), and subdivision makes it
  no better than `sub^{−0.7}` (§3).  This is a statement about that method and
  that box only; the leaf is true (§2.2), and the bank is untouched.

## 2. Machine evidence

### 2.1 `pocketG23` without the dih window is false

`Kepler/Nli/Txqtpvc/Gate.lean:36-41` asserts
`3·0.0057 < yOfX (gamma23Full8X (h0cut y1)) …` unconditionally on
`[2.4635,2.6508] × [2,2.4]⁴ × [2.79,√8]`.  With `gen/mirror.py` (faithful
transcription of `PackingAuto21/Part01.lean:379`, `IneqClosureDefs.lean:459`):

```
y = (2.60, 2.40, 2.38, 2.79, 2.40, 2.39)   →  γ23 = 0.012284  (< 0.0171)
sampled min over the box: 0.012573 at (2.60133, 2.34266, 2.37088, 2.79062, 2.35367, 2.38286),
   dih = 1.5716 (outside the bank window [1.946,2.089])
```

The bank is still true at that point (another disjunct carries it); only the
unconditional pocket `Prop` overclaims.

### 2.2 The corrected leaf is true (sampled, not proved)

`3·0.0057 < γ23` on the Gate box ∩ `{1.946 ≤ dih ≤ 2.089}`:

* 16,629 in-window samples: min `γ23 = 0.030633` (margin `+0.0135`);
* 18,387 samples on the measured hard-set box
  `[2.42,2.62] × [2,2.35]² × [2.74,√8] × [2,2.35]²`: min `0.030262`.

### 2.3 The reduction (kernel-checked)

`Cell3.gamma3X_000_eq`: on the 3-cell branch, all six `delta_x` of
`volX/solX/dihXf` collapse to one quartic
`D6 U V W = −2U²−2V²−2W²−UVW+4(UV+UW+VW)` and

```
gamma3X m 0 0 0 U V W = √(D6)/12 + 6mm1
  − (4mm1/π)(dihA+dihB+dihC) − (2mm1/π)(a1+a2+a3)
  + (8mm2/π)(λ_U m dihA + λ_V dihB + λ_W dihC)
```

so `gamma23Full8X` is 12 dihedrals + the `0.008` correction
(`Pocket.pocketYOfX_eq`).  `λ_T = lfun(√T/2)`.

### 2.4 HOL archaeology (AGENTS §8)

`reference/flyspeck/`: `TXQTPVC` (`ineq.hl:1241`) is a `Merge_ineq` **bank
entry** — no analytic proof exists.  The original certificate is the nonlinear
interval engine with two `y1` splits (`prep.hl:18584/18624`, at
`y1 = 2.52` and `2.6508`; exactly the `h0cut` transition and `2h⁺`), and the
`y4 ≥ √8` companion `IXPOTPA` (`ineq.hl:1266`) replaces the dih window by the
rational `tan²` criteria `3.07 = tan²(π−2.089)` / `6.45 = tan²(π−1.946)`.
The only `gamma3f` lower bound in the whole reference is
`cell3_from_ineq` (`merge_ineq.hl:2869-3470`), itself fed by **seven** banks
(`QZECFIC wt0/wt1/wt2A`, `CIHTIUM`, `CJFZZDW`, …).  ⇒ the workorder's
"T5/G1-G2 solid-angle terminal (est. 800–1200 lines)" **does not exist** in
the original; there is no cheap analytic lemma to port.

## 3. The obstruction (quantified)

`Cell3.gamma3X_000_lb` + `Pocket.pocket_g23_of_data` give the sound assembly:
12 rational `dihXf` enclosures + 2 `D6` bounds + the window ⇒ the leaf.
With the **exact per-dihedral extremes over the box** (`gen/cert_g1.py`,
`gen/loss_g1.py`), the assembly yields

| subdivision/dim | cells | per-cell `γ3` lb | `γ23` lb |
|---|---:|---:|---:|
| 1 | 1 | −2.088 | **−4.178** |
| 2 | 8 | −1.296 | −2.594 |
| 4 | 64 | −0.787 | −1.576 |
| 8 | 512 | −0.446 | −0.895 |

versus a required `+0.0171` and a true margin of `+0.0135`.  Cause: the dihedrals
range over `0.6–1.1 rad` on the box while the target window is `0.0135`; the
γ3-minimizer sits far from all six individual extremes
(`Σ_ABC = 2.12` vs `2.52`; `Σ_a = 5.65` vs `7.90`), so independent enclosing
destroys the correlations.  Even `512` cells leave `−0.895`.

## 4. Delivered (verified; standard three, zero `sorryAx`)

| module | lines | decls | contents |
|---|---:|---:|---|
| `Kepler/Nli/Gamma23/Atn2Kit.lean` | 315 | 12 | `atn2_eq_arctan`, `atn2_le/arctan_le_atn2_iff`, `arctan_le/le_arctan_iff_tan`, `abs_le_sqrt_of_sq_le`, `dihXf_abs_le_of_sq`, `dihXf_le_of_sq_ge`, `dihXf_ge_of_sq_le`, `dihXf_lt_of_sq_gt`, `dihXf_gt_of_sq_lt`, `dihRadicand_pos` |
| `Kepler/Nli/Gamma23/Cell3.lean` | 283 | 18 | `D6` + 10 `Δ`/`Δ4` slot identities + 3 `dihXf` congruences + **`gamma3X_000_eq`** + `gamma23X_eq` + `gamma3X_000_lb` + `gamma23X_lb` |
| `Kepler/Nli/Gamma23/Pocket.lean` | 218 | 4 | **`pocketYOfX_eq`** (12-dih normal form), `pocketG23` (corrected leaf), `pocket_disjunct_of_pocketG23`, `pocket_g23_of_data` |
| **total** | **816** | **34** | all `[propext, Classical.choice, Quot.sound]` |

`patch.diff` — 3 new modules, both sides `a/lean/… b/lean/…`,
`git apply --check` PASS at `a88dadbf` **and** `26add78a`.

## 5. Account (D1 / D5 / not touched)

* **D1 (blocker, pinned):** the γ23 leaf.  Est. remaining: a **joint**
  certificate.  The cheapest unexplored route (measured on the 3-var box
  `[2.477,2.544] × [2,2.33]²`, `gen/mono_g1.py`):
  for all six slots the ratio `R = −Δ4/√(4·x1·D6)` is monotone in **two** of
  `{U,V,W}` (the non-monotone direction is the slot's "own" variable:
  `A↔U`, `B↔V`, `C↔W`, `a1↔U`, `a3↔U`; only `a2` is monotone in all three), so
  each slot's extremum is a **one-variable** quartic problem — the only route
  that can plausibly reach a `0.0135` window without `10¹²` cells.
* **D5 (unchanged):** the dih/rad2/eta **cover** of the rest of the bank box
  (`txqtpvc-6d-w1` DELIVERY §5).
* Not touched: `Nli.lean`, any statement/definition, certtm / D-layer, the
  585/589 trust base.  `nliRestTXQTPVC` stays `sorry` (SORRIED unchanged).

## 6. Costs (`/usr/bin/time -l`, one `lean` at a time, `nice -n 19`, guard-sourced)

| module | rc | wall | peak RSS | errors | log |
|---|---|---|---:|---:|---|
| `Atn2Kit` | 0 | 3.86 s | 5.87 GB | 0 | `logs/kit3.out` |
| `Cell3` | 0 | 9.01 s | 5.91 GB | 0 | `logs/cell3.out` |
| `Pocket` | 0 | 4.13 s | 5.89 GB | 0 | `logs/pk2.out` |

17.0 s total, ≤ 5.9 GB.  No `lake`, no `auto_gate.sh`, no `exec`, no
`maxRecDepth`; island `lean -o` into the lane pool (583 MB copy of the
`txqtpvc-6d-w1` pool, **0 symlinks**), `LEAN_PATH` = pool → repo `.lake` (4.36)
→ mathlib deps → core.

## 7. Files

| path | what |
|---|---|
| `PLAN.md` | Phase-0: object/method/original-proof-object, the `D6` reduction, numerics, the obstruction, line account |
| `DELIVERY.md` | this file |
| `GATE.md` | verbatim `#print axioms`, per-module costs, main-repo status, snapshot hashes |
| `patch.diff` | 3 new modules (both sides `a/lean/… b/lean/…`) |
| `src/Kepler/Nli/Gamma23/*.lean` | the three modules (byte-identical to `patch.diff`) |
| `gen/` | `mirror.py` (faithful transcription), `sym_g1/g2` (the slot algebra), `struct/opt/feas/mono/cert/loss/leaf/gate/recon` (the numerics of §2/§3) |
| `logs/` | `kit3/cell3/pk2.{out,time}` (authoritative clean builds), numeric outputs |
| `env.sh`, `build.sh` | lane harness (island `lean -o`, guard, no `exec`, no `lake`) |
