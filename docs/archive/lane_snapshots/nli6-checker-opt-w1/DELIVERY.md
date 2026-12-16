# Lane `nli6-checker-opt-w1` — DELIVERY

**Date**: 2026-12-01
**Toolchain**: Lean 4.32.2 (`.lake-432` copy-only island pool, 0 symlinks)
**Trust**: Standard 3 axioms (`[propext, Classical.choice, Quot.sound]`); zero `sorryAx`, zero `native_decide`, zero new axioms; main repo tracked files zero changes.

## Executive Summary

We ran a bounded A/B pilot for **Optimization #1** (fixed-point grid bitwidth reduction `2^-256` → `2^-64`) and **Optimization #3** (`let`-caching `dVB` across guard + op in `evalStep`) on real NLI6 leaf certificates:

1. **Phase 0 (Python precision sweep, 10 real leaves: 5 C549 incl. sensitive 80/506/1677 + 5 T11 `7881254908`)**:
   - **`2^-64` is the exact minimal safe bitwidth**: **10/10 PASS** with **100.00% slack retention** (identical to `2^-96`, `2^-128`, `2^-256`).
   - `2^-48` and `2^-32` fail **0/10** on `sqrt_v1`/`sqrt_v2` guards because the emitted `10^12` (~40-bit) sqrt witnesses are tighter than `2^-48` outward rounding.

2. **Phase 1 (Lean 4.32.2 kernel `decide +kernel` A/B on `C549NLI80`, 93 nodes, all std-3 axioms)**:

| Arm | Config | Wall (s) | Net-of-import Wall (s) | Wall Speedup (Net) | Instructions | Net Instructions | Instr Speedup (Net) | Peak RSS (GB) | Axioms |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| Import-only | `SegKit` | 3.75 | 0.00 | — | 37.40B | 0.00B | — | 5.56 | — |
| **Baseline** | `2^-256` | 9.83 | 6.08 | 1.00× | 94.91B | 57.51B | 1.000× | 6.64 | std-3 |
| **Arm 1 (#1)** | `2^-64` | 9.27 | 5.52 | **1.10×** | 92.18B | 54.79B | **1.050×** | 6.57 | std-3 |
| **Arm 2 (#1+#3)** | `2^-64` + `let VB` | 11.23 | 7.48 | 0.81× | 93.49B | 56.09B | 1.025× | 6.57 | std-3 |

## Root-Cause Diagnosis & Recommendation

- **Why #1 (`2^-256` → `2^-64`) only yields 1.05× net instructions (1.10× net wall)**:
  GMP big-integer arithmetic on 64-bit vs 256-bit integers is only **~5%** of the kernel's work. The remaining **~95%** is symbolic term reduction in Lean's kernel WHNF reducer (`List.finRange 6`, `List.foldl`, `Fin 6 → QI` closures, `Jet.eL` dispatch, `idxGetG` list traversal).
- **Why #3 (`let VB := dVB cert.wq A` in `evalStep`) did not help (regressed +1.30B instructions vs Arm 1)**:
  Lean 4's kernel WHNF reducer is **call-by-name** and zeta-reduces `let`-bindings by substitution without memoization; adding `dInvVB`/`dSqrtVB`/`dAtanVB` wrappers adds delta-reduction overhead without avoiding the second `dVB` evaluation.
- **Landing recommendation**: **Do NOT land `patch.diff`** for #1/#3 alone — a 1.05×–1.10× gain does not meaningfully close the ~54× HOL gap and is not worth maintaining a second `roundB` or `NLI6Fast` fork. To get a multi-× kernel speedup, the representation itself must eliminate symbolic `Fin 6` / `List.finRange` / `List.foldl` closures (e.g., flat 28-field concrete `Jet6` struct with unrolled 6-way sums and direct integer/fixed-point representation without `QR` denominator normalization).
