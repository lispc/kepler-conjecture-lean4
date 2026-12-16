# Delivery Report — Lane `slim-tskxll-w1`

**Target:** Replace the #1 single-theorem bloat monster in the repository — **`TSKAJXY-XLLIPLS`** (`Kepler.Text.bank_TSKAJXYXLLIPLS`, HOL `ineq.hl:304`, previously 6,512 TM-hull leaves across 6,814 files / 638,909 lines / 66.03 MiB source / 1.655 GiB `.olean`/`.ilean`) — with a tiny, compact, **pure Standard Three** proof (`Kepler.Text.packIneqTskXLLIPLS_slim : Kepler.Text.bank_TSKAJXYXLLIPLS`) with **ZERO imports** from `Kepler.Interval.Cases.TskXLL*`.  
**Base HEAD:** `730778aa5f932cc27a25275e95264ab3658b0b5c` (main repo strictly untouched: `git status --short` empty, `git diff --stat` empty).  
**Status:** **CLOSED — PURE STANDARD THREE (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero warnings, zero errors).**

---

## 1. Mathematical & Certificate Architecture (**52 K2T Leaves Total!**)

| Step | Module | Space & Target | DAG Nodes | Certified Leaves | Atan Tags | Min K2T Slack |
|---|---|---|---:|---:|---|---:|
| **Algebraic Prelims** | `SlimXLL.Bridge` | `deltaY > 0` (exact expansion around `x_i = 4`), `deltaX4_2 > 0` (`⇒ d2 < π/2`), face `upsX > 0`, exact $V_4$ symmetry (`σ1: 2↔3,5↔6`, `σ2: 2↔5,3↔6`, `σ3 = σ1∘σ2`) | — | **0** | — | — |
| **Step 1 (`∂γ4/∂y2 > 0`)** | `SlimXLL.DerivCert` | 6D y-box `[2.6508, 1767767/625000] × [2, 2.01]² × [2.6508, 2.8] × [2, 2.01]²`, atan-free lower bound on `√Δ · ∂γ4/∂y2` (`d2 < π/2` eliminates the sole `atan` term!) | 190 | **7** | none (0 atan, 1 dynamic `sqrt`) | `+0.018361` |
| **Step 2 (2D slice `γ4 > 0`)** | `SlimXLL.Slice2DCert` | 2D y-box `[2.6508, 1767767/625000] × [2.6508, 2.8]` at `y2 = y3 = y5 = y6 = 2` (`d2 = d3 = d5 = d6 = atan(4√Δ/(x1·x4))`, rationalized `halfatn` for `d1, d4` removes `√(1 + a²)`) | 75 | **45** | `(11, 11, 11)` on all 45 leaves | `+0.000645` |
| **Total** | **3 core files** (+ 1 audit) | Full 6D `bank_TSKAJXYXLLIPLS` | 265 | **52** | Single tag combo | strictly `> 0` |

Key mathematical reductions that crushed the leaf count from **6,512 → 52** (**125× fewer leaves**):
1. **Pure-algebraic `deltaY > 0` (0 leaves)**: Expanding `deltaX(x1, 4+e2, 4+e3, x4, 4+e5, 4+e6)` around `e_i = 0` yields `x1·x4·(16 - x1 - x4 + e2 + e3 + e5 + e6) + O(0.06) ≥ 7.8 > 0`.
2. **Atan-free 6D derivative (`DerivCert`, 7 leaves)**: Since `y1, y4 ≥ 2·hplus > 2·h0`, `lmfun(y1/2) = lmfun(y4/2) = 0`. Replacing the single remaining `atan` term `d2` by its strict upper bound `π/2` (proved algebraically via `deltaX4_2 > 0`) yields an atan-free algebraic lower bound on `√Δ · ∂γ4/∂y2` with only ONE dynamic `sqrt(Δ)`, certified in **7 leaves**.
3. **$V_4$ symmetry + single-axis MVT (0 leaves)**: Applying `monotoneOn_of_deriv_nonneg` once in `y2` and transporting via `σ1, σ2, σ3` pins all four short edges `y2 = y3 = y5 = y6 = 2`.
4. **2D slice rationalized `halfatn` + reciprocal `d2` (`Slice2DCert`, 45 leaves)**: At `y2 = y3 = y5 = y6 = 2`, `d2 = d3 = d5 = d6 = arctan(4√Δ/(x1·x4))`, and for `d1, d4` the identity `1 + a₁² = (y₁(16 - y₁²)/(2√Δ))²` rationalizes `halfatn(a₁)` to `y₁(y₁² + 2y₄² - 16) / (y₁(16 - y₁²) + 2√Δ)` — eliminating `√(1 + a²)` and keeping all three `atan` arguments strictly inside `(-1, 1)` (single tag combo `(11, 11, 11)`, **45 leaves** covering 100% of the 2D box without symmetry pruning).

---

## 2. File Sizes, `.olean` Sizes, Compile Times & Peak RSS

All compilations ran sequentially (1 Lean process at a time) through `/tmp/slim-tskxll-w1/run_lean.sh` with `noncomputable def` on all pure data definitions, Lean 4.32.2, zero symlinks in `olean/`.

| File | Lines | Source Size | `.olean` Size | Wall Time | Peak RSS | Peak Footprint | Warnings / Errors |
|---|---:|---:|---:|---:|---:|---:|---|
| `SlimXLL/DerivCert.lean` | 1,858 | 124.8 KiB | 970.5 KiB (0.95 MiB) | 49.37 s | 6.90 GiB | 2.35 GiB | 0 / 0 |
| `SlimXLL/Slice2DCert.lean` | 975 | 126.9 KiB | 626.0 KiB (0.61 MiB) | 77.55 s | 9.53 GiB | 4.99 GiB | 0 / 0 |
| `SlimXLL/Bridge.lean` | 859 | 49.4 KiB | 8,481.7 KiB (8.28 MiB) | 52.71 s | 5.78 GiB | 1.21 GiB | 0 / 0 |
| `SlimXLL/AxiomAudit.lean` | 28 | 1.3 KiB | (check-only) | 5.04 s | 5.22 GiB | 0.81 GiB | 0 / 0 |
| **Total (3 core + audit)** | **3,720** *(3,692 core)* | **302.3 KiB** *(0.295 MiB)* | **9.84 MiB** *(10,320,056 B)* | **184.67 s** *(3m 05s)* | **9.53 GiB max** | **4.99 GiB max** | **0 / 0** |

---

## 3. Negative Control Confirmation

Both K2T certificate modules contain kernel-checked (`by decide +kernel`) full-box negative controls proving that `pCheckFuseSymK2T` rejects the unsplit root box (evaluating to `false` with valid `dSqrtOK` brackets):
- `Kepler.Nli.Banks.Tsk.SlimXLL.DerivCert.full_box_neg_ctrl`: unsplit 6D root box `= false` (`by decide +kernel`, axioms: `[propext]`).
- `Kepler.Nli.Banks.Tsk.SlimXLL.Slice2DCert.full_box_neg_ctrl`: unsplit 2D root box `= false` (`by decide +kernel`, axioms: `[propext]`).

---

## 4. Verbatim `#print axioms` & Type Check Output

From `/tmp/slim-tskxll-w1/logs/AxiomAudit.out`:
```text
Text.packIneqTskXLLIPLS_slim : Text.bank_TSKAJXYXLLIPLS
'Kepler.Text.packIneqTskXLLIPLS_slim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Banks.Tsk.SlimXLL.DerivCert.full_box_neg_ctrl' depends on axioms: [propext]
'Kepler.Nli.Banks.Tsk.SlimXLL.DerivCert.deriv_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Banks.Tsk.SlimXLL.Slice2DCert.full_box_neg_ctrl' depends on axioms: [propext]
'Kepler.Nli.Banks.Tsk.SlimXLL.Slice2DCert.slice2D_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Importer Audit & Obsolete File Deletion Savings

### Exact Drop-In Integration Plan
In `lean/Kepler/Nli/Banks/Tsk/PackIneqTskXLLIPLSClose.lean`:
- Replace `import Kepler.Interval.Cases.TskXLLIPLS` with:
  - `import Kepler.Interval.Cases.TskXLLIPLSAtan1Base` (kept for `tsk_atan1_eval`, which is used by `IysSlotsCond.lean` and `RcysFaceSlot.lean`)
  - `import Kepler.Nli.Banks.Tsk.SlimXLL.Bridge`
- Replace `theorem packIneqTskXLLIPLS : bank_TSKAJXYXLLIPLS := packIneqTskXLLIPLS_slim`.
- Remove unused `tsk_box_eq` (zero external references in `lean/`).

### Shared Files That Must Be Kept (Used by `IysClose` / `IysSlotsCond` / `RcysFaceSlot`)
- `lean/Kepler/Interval/Cases/TskXLLIPLSBase.lean` (imported by `PackIneqTskXLLIPLS.lean`)
- `lean/Kepler/Interval/Cases/TskXLLIPLSAtan1Base.lean` (imported by 24 `IysL1LeavesN*` / `RcysFaceLeavesN*` modules)
- `lean/Kepler/Nli/Banks/Tsk/PackIneqTskXLLIPLS.lean` (`tsk_eval` used by `IysClose.lean`, `IysSlotsCond.lean`)
- `lean/Kepler/Nli/Kernels/Tsk/TskXLLIPLSLemmas.lean` (used by `IysClose.lean`, `TaumD1Base.lean`)
- *(Total kept in `TskXLL*`: **2 files, 44 lines, 0.32 MiB source, 6 `.olean`/`.ilean` files = 3.52 MiB**.)*

### Cleanly Deletable Obsolete Files (Zero External Importers Once `PackIneqTskXLLIPLSClose` Switches)
- **All other `lean/Kepler/Interval/Cases/TskXLL*.lean`** (i.e., `TskXLLIPLS.lean` + all 6,811 `TskXLLIPLS*Leaf*` / `TskXLLIPLSAtan1*` / `TskXLLIPLSShard*` / `TskXLLIPLS*PFam*` files):
  - **`.lean` source removed:** **6,812 files / 638,865 lines / 65.71 MiB**
  - **`.olean`/`.ilean` removed:** **13,625 files / 1.651 GiB (`1,690.7 MiB`)**

### Net Savings Comparison

| Metric | Old (`TskXLL*` deletable) | New (`SlimXLL/*` 3 core + audit) | Reduction Factor |
|---|---:|---:|---:|
| Leaves | 6,512 | **52** (7 + 45) | **125×** |
| `.lean` files | 6,812 | **4** (3 core + 1 audit) | **1,703×** |
| Lines of Lean | 638,865 | **3,720** (3,692 core) | **172×** |
| Source size | 65.71 MiB | **0.295 MiB** (302.3 KiB) | **223×** |
| `.olean`/`.ilean` size | 1,690.7 MiB (1.651 GiB) | **9.84 MiB** | **172×** |

---

## 6. Deliverable Paths in `/tmp/slim-tskxll-w1/`

- Source modules:
  - `/tmp/slim-tskxll-w1/src/Kepler/Nli/Banks/Tsk/SlimXLL/DerivCert.lean`
  - `/tmp/slim-tskxll-w1/src/Kepler/Nli/Banks/Tsk/SlimXLL/Slice2DCert.lean`
  - `/tmp/slim-tskxll-w1/src/Kepler/Nli/Banks/Tsk/SlimXLL/Bridge.lean`
  - `/tmp/slim-tskxll-w1/src/Kepler/Nli/Banks/Tsk/SlimXLL/AxiomAudit.lean`
- Compiled `.olean` artifacts:
  - `/tmp/slim-tskxll-w1/olean/Kepler/Nli/Banks/Tsk/SlimXLL/DerivCert.olean`
  - `/tmp/slim-tskxll-w1/olean/Kepler/Nli/Banks/Tsk/SlimXLL/Slice2DCert.olean`
  - `/tmp/slim-tskxll-w1/olean/Kepler/Nli/Banks/Tsk/SlimXLL/Bridge.olean`
- Scripts & Guard:
  - `/tmp/slim-tskxll-w1/run_lean.sh`
  - `/tmp/slim-tskxll-w1/scripts/emit_certs.py`
  - `/tmp/slim-tskxll-w1/scripts/verify_formulas.py`
  - `/tmp/slim-tskxll-w1/scripts/check_algebra.py`
- Logs & Delivery Report:
  - `/tmp/slim-tskxll-w1/logs/{DerivCert,Slice2DCert,Bridge,AxiomAudit}.{out,err}`
  - `/tmp/slim-tskxll-w1/DELIVERY.md`
