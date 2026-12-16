# Delivery Report — Lane `slim-c549-c257-w1`

Replaces two massive legacy NLI6 certificate trees (`C549` / `5490182221` and `C2570626711`) with pure Standard Three drop-in proofs powered by a tiny kernel-reflected multivariate integer Bernstein positivity engine (`BernPoly.lean`) and a 9th-order alternating Taylor upper bound for `Real.arctan`.

- **Main repository status**: ZERO tracked files modified (`git status --short` empty); `.lake` strictly read-only.
- **Trust**: Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide` (`Lean.ofReduceBool`). Every exported theorem and downstream bridge depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Olean island**: Zero symlinks in `/tmp/slim-c549-c257-w1/olean/`.

---

## 1. New / Replacement Files

| Module | Path in `/tmp/slim-c549-c257-w1/src/` | Lines | Source Size | Compile Time (real / user) | Peak RSS / Footprint | `.olean` Size |
|---|---|---:|---:|---:|---:|---:|
| `Kepler.Text.TaylorSecond.NLI6.BernPoly` *(new shared helper)* | `Kepler/Text/TaylorSecond/NLI6/BernPoly.lean` | 514 | 19.9 KiB | 4.84 s / 3.43 s | 3.00 GB / 518 MB | 1,459,320 B (1.39 MiB) |
| `Kepler.Text.TaylorSecond.NLI6.C549G5.Close` *(replaces 108-line 16-shard assembly)* | `Kepler/Text/TaylorSecond/NLI6/C549G5/Close.lean` | 686 | 36.5 KiB | 27.19 s / 22.25 s | 6.50 GB / 1.68 GB | 4,349,168 B (4.15 MiB) |
| `Kepler.Text.TaylorSecond.NLI6.C2570626711.Root257` *(replaces 3,425-line 646-leaf assembly)* | `Kepler/Text/TaylorSecond/NLI6/C2570626711/Root257.lean` | 208 | 9.6 KiB | 14.04 s / 11.33 s | 6.03 GB / 1.16 GB | 1,291,400 B (1.23 MiB) |
| **Total (3 files)** | | **1,408** | **66.0 KiB** | **46.07 s** | **≤ 6.50 GB RSS** | **7,099,888 B (6.77 MiB)** |

### Proof Architecture

1. **`BernPoly.lean`** (imports only `Kepler.Nli.Core.Monotone` and `Mathlib.Analysis.Real.Pi.Bounds`):
   - Represents `n`-variate integer polynomials in recursive Horner form (`Poly 0 = ℤ`, `Poly (n + 1) = List (Poly n)`).
   - Converts power-basis polynomials into unnormalized Bernstein form (`∑ c_i t^i (1 - t)^(d - i)`) via exact degree elevation (`ubElevateStep` / `ubAdd` / `polyToUB`) using pure GMP-backed `ℤ` arithmetic (no `ℚ` GCD overhead).
   - `evalPoly_pos_of_bern`: if `allPos (polyToUB (pTrim p)) = true` (discharged by a single kernel `decide`), then `0 < evalPoly p x` for all `x ∈ [0, 1]^n`.
   - `arctan_le_poly9`: for all `x ≥ 0`, `Real.arctan x ≤ x - x^3/3 + x^5/5 - x^7/7 + x^9/9` (via MVT, derivative `x^10 / (1 + x^2) ≥ 0`).
2. **`C549G5/Close.lean`** (imports only `C549StmtBridge` and `BernPoly`; zero `Gamma4Deriv2` dependency):
   - Works directly on `qArg x = -deltaX4 / √(4 * x0 * deltaX)` inside `dihAtn x = π/2 + arctan (qArg x)`.
   - **Step 1 (`6D → 5D`)**: pins `x3 ↑ 6.3504` (`∂qArg/∂x3 > 0`, numerator `4 * x0 * (deltaX4^2 + 4 * x0 * deltaX) > 0`).
   - **Step 2 (`5D → 4D`)**: pins `x0 ↑ 6.3504` on `x3 = 6.3504` via `poly549_bern_pos : allPos (polyToUB (pTrim poly549)) = true := by decide` (1,280 integer Bernstein terms, minimum `388,768,698,318,975,849 > 0`, zero subdivision leaves).
   - **Step 3 (`4D → 0D`)**: pins `x1, x2, x4, x5 ↓ 4` on `x0 = x3 = 6.3504` using the exact algebraic factorization `2*c*(H - a) + (H - b)*(H - d) + c*(b + d - c) > 0` for all four cross-partials (`dx2, dx3, deltaX5, dx6`), zero subdivision leaves.
   - **Step 4 (`0D`)**: proves `qArg(6.3504, 4, 4, 6.3504, 4, 4) < 667/2000` by `norm_num` and `π/2 + arctan(667/2000) < 1893/1000` via `arctan_le_poly9` + `Real.pi_lt_d6`.
3. **`C2570626711/Root257.lean`** (imports only `StmtBridge257` and `BernPoly`; zero derivatives needed):
   - Uses `s0 = 179/400` (`arctan(179/400) < π/2 - 23/20` via `arctan_le_poly9` + `Real.pi_gt_d6`).
   - Certifies `32041 * X1 * deltaX(X) - 40000 * deltaX4(X)^2 > 0` directly on the full 5D pinned box `[4, 6.3504]^3 × {6.3504} × [4, 6.3504]^2` via `poly257_bern_pos : allPos (polyToUB (pTrim poly257)) = true := by decide` (405 integer Bernstein terms, minimum `83,883,048,143,750,000 > 0`, zero subdivision leaves).
   - Dividing by `40000 * 625^4` gives `deltaX4^2 < s0^2 * (4 * x0 * deltaX)` and hence `0 < targetFun257 x`.

---

## 2. Verbatim `#print axioms` & Downstream Compatibility

### Standalone Module Builds
- `BernPoly.lean` (`RC=0`, 4.84 s, 0 warnings):
  ```
  'Kepler.Text.TaylorSecond.NLI6.BernPoly.evalPoly_pos_of_bern' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.TaylorSecond.NLI6.BernPoly.arctan_le_poly9' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- `C549G5/Close.lean` (`RC=0`, 27.19 s, 0 warnings):
  ```
  'Kepler.Text.TaylorSecond.NLI6.C549G5.Close.hleaf549' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- `C2570626711/Root257.lean` (`RC=0`, 14.04 s, 0 warnings):
  ```
  'Kepler.Text.TaylorSecond.NLI6.C2570626711.hleaf257' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

### Downstream Compatibility Probes
1. **`DownstreamProbe.lean`** (imports ONLY `C549G5.Close` and `C2570626711.Root257`, matching `Nli.lean:120,126`, verifying transitive visibility of `C549StmtBridge.c549_bank_bridge_089` and `C2570626711.bank_bridge_123`; `RC=0`, 4.57 s, 0 warnings):
   ```
   'Kepler.Text.TaylorSecond.NLI6.C549G5.Close.hleaf549' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Kepler.Text.TaylorSecond.NLI6.C2570626711.hleaf257' depends on axioms: [propext, Classical.choice, Quot.sound]
   'SlimC549C257Probe.check_089' depends on axioms: [propext, Classical.choice, Quot.sound]
   'SlimC549C257Probe.check_123' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```
2. **Unmodified `Kepler/Nli/Kc/AzimBridge.lean`** compiled directly against the new `C549G5/Close.olean` and `C2570626711/Root257.olean` (verifying `AzimBridge.lean:274-275` and `:421-422` with zero edits):
   - **`RC=0`**, **9.40 s real** (6.37 s user, 6.03 GB peak RSS / 952 MB footprint), **0 warnings**.

---

## 3. Obsolete File Deletion Audit & Savings Summary

### Retained Files (DO NOT DELETE)
- `lean/Kepler/Text/TaylorSecond/NLI6/C549StmtBridge.lean` (unchanged)
- `lean/Kepler/Text/TaylorSecond/NLI6/C2570626711/StmtBridge257.lean` (unchanged)
- `lean/Kepler/Text/TaylorSecond/NLI6/C2570626711/F2570626711.lean` (unchanged; imported by `StmtBridge257.lean`)
- Replaced in-place: `C549G5/Close.lean` and `C2570626711/Root257.lean`

### Strictly Unreferenced Obsolete Files (`delete_list.txt`: 0 external references anywhere in repo)

| Directory | `.lean` Files | Lines | Source Size | `.olean` Files | `.olean` Size |
|---|---:|---:|---:|---:|---:|
| `lean/Kepler/Text/TaylorSecond/NLI6/C2570626711/` (`Leaf0..645`, `AlignP257`, `CoverTree257`) | 648 | 106,742 | 6.25 MiB | 648 | 560.63 MiB |
| `lean/Kepler/Text/TaylorSecond/NLI6/C549/` (1,971 of 1,983 leaves) | 1,971 | 185,274 | 8.67 MiB | 1,971 | 2,527.36 MiB |
| `lean/Kepler/Text/TaylorSecond/NLI6/C549G5/` (`Shard*.lean` + `AlignGen.lean`) | 17 | 40,013 | 2.61 MiB | 17 | 18.78 MiB |
| `lean/Kepler/Text/TaylorSecond/NLI6/C549W1/` (`AlignKit6`, `C549AlignP`, `C549F549`) | 3 | 1,398 | 0.17 MiB | 2 | 1.86 MiB |
| `lean/Kepler/Text/TaylorSecond/NLI6/CoverTree1983/` (all 18 files) | 18 | 5,918 | 0.63 MiB | 18 | 29.75 MiB |
| **Total strictly unreferenced (`delete_list.txt`)** | **2,657** | **339,345** | **18.32 MiB** | **2,656** | **3,138.38 MiB (3.065 GiB)** |

Including the replaced bodies of old `Close.lean` (108 lines, 0.21 MiB `.olean`) and old `Root257.lean` (3,425 lines, 13.29 MiB `.olean`), minus the 3 new/replacement files (1,408 lines, 6.77 MiB `.olean`):
- **Net file reduction**: **−2,656 `.lean` files** (2,657 deleted, 1 added: `BernPoly.lean`)
- **Net line reduction**: **−341,470 lines** (342,878 removed → 1,408 added)
- **Net source reduction**: **−18.39 MiB**
- **Net `.olean` reduction**: **−3,145.11 MiB (−3.071 GiB)** (3,151.88 MiB → 6.77 MiB, **~466× smaller**)

### Held-Back Note: 12 `C549NLI*.lean` Files Referenced Only by Offline `TaylorCert` Pilots
Twelve files in `lean/Kepler/Text/TaylorSecond/NLI6/C549/` (`C549NLI{0,55,80,137,506,988,991,1006,1263,1264,1677,1982}.lean`, totaling **1,128 lines**, **0.05 MiB** source, **12.76 MiB** `.olean`) are still imported by offline benchmark/pilot modules under `lean/Kepler/Text/TaylorCert/` (`PilotC549`, `JetTraceC549`, `S1C549`, `PackedBench`, `PackedBenchC549`, `C549Pilot/StmtBridge`, `C549Pilot/StmtBridgeAll`). None of those `TaylorCert` files are reachable from `Kepler.Final` or `Kepler.TextCapstone`. They are excluded from `delete_list.txt` and listed separately in `delete_list_taylorcert_held.txt` so landing `delete_list.txt` breaks ZERO files anywhere in the repo.

---

## 4. Deliverable Paths in `/tmp/slim-c549-c257-w1/`

- `/tmp/slim-c549-c257-w1/DELIVERY.md` (this report)
- `/tmp/slim-c549-c257-w1/delete_list.txt` (exact 2,657 strictly unreferenced files, repo-root-relative)
- `/tmp/slim-c549-c257-w1/delete_list_taylorcert_held.txt` (the 12 `C549NLI*` files referenced only by `TaylorCert/` pilots)
- `/tmp/slim-c549-c257-w1/src/Kepler/Text/TaylorSecond/NLI6/BernPoly.lean`
- `/tmp/slim-c549-c257-w1/src/Kepler/Text/TaylorSecond/NLI6/C549G5/Close.lean`
- `/tmp/slim-c549-c257-w1/src/Kepler/Text/TaylorSecond/NLI6/C2570626711/Root257.lean`
- `/tmp/slim-c549-c257-w1/src/DownstreamProbe.lean`
- `/tmp/slim-c549-c257-w1/olean/Kepler/Text/TaylorSecond/NLI6/BernPoly.olean`
- `/tmp/slim-c549-c257-w1/olean/Kepler/Text/TaylorSecond/NLI6/C549G5/Close.olean`
- `/tmp/slim-c549-c257-w1/olean/Kepler/Text/TaylorSecond/NLI6/C2570626711/Root257.olean`
- `/tmp/slim-c549-c257-w1/run_lean.sh`
- `/tmp/slim-c549-c257-w1/logs/{BernPoly,Close,Root257,DownstreamProbe,AzimBridge}.log`
