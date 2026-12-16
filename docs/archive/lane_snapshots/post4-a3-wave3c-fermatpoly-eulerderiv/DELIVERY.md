# Delivery Report — Lane A3 (`post4-a3-wave3c-fermatpoly-eulerderiv`)

- **Base commit**: `5b28429f5c74004e1987c1fb7caf4a7c64a9c8aa` (`v4.36.0 + module + 5-pillar`)
- **Isolated workspace (kept intact for fast `.olean` sync)**: `/tmp/post4-a3-wave3c/` (`0` symlinks)
- **Snapshot directory**: `~/c17_backup/lane_snapshots/post4-a3-wave3c-fermatpoly-eulerderiv/` (`0` symlinks)
- **Strict file ownership (5 files total, `-121` net LOC; 0 shard edits, 0 `codegen/` edits, 0 `scripts/` edits)**:
  - Modified:
    - `lean/Kepler/Nli/Engines/FermatPoly/Core.lean` (`931` LOC)
    - `lean/Kepler/Nli/Engines/FermatPoly/Sound.lean` (`1,163` LOC — down from grandfathered `> 2,000` LOC!)
    - `lean/Kepler/Text/Trig/EulerDerivCore.lean` (`614` LOC)
  - New (strictly inside `lean/Kepler/Nli/Engines/FermatPoly/`, both `< 2,000` LOC):
    - `lean/Kepler/Nli/Engines/FermatPoly/SoundPoly.lean` (`1,730` LOC)
    - `lean/Kepler/Nli/Engines/FermatPoly/SoundBound.lean` (`672` LOC)

---

## 1. Executive Summary

| Wave | Target | Before | After | Improvement |
|---|---|---:|---:|---|
| **Wave 3c** | **All 26 `FermatPoly` shards** (`lean --threads=1`, 0 shard edits) | `6,301.51 s` (`1.7504 CPU·h`) | **`1,009.76 s` (`0.2805 CPU·h`)** | **`-1.4699 CPU·h` (`6.24×` faster)** |
| **Wave 3c** | Scout A's 24 `LpCompact` `FermatPoly` shards | `6,130.18 s` (`1.7028 CPU·h`) | **`975.22 s` (`0.2709 CPU·h`)** | **`-1.4319 CPU·h` (`6.29×` faster)** |
| **Wave 3c** | Peak RSS across all 26 shards | — | **`1,024.7 MiB` (`1.00 GiB`)** | Well below `≤ 2.0 GiB` budget |
| **Wave 4d** | `Kepler.Text.Trig.EulerDerivCore` compile time | `61.53 s` | **`8.18 s`** | **`7.52×` faster (`-53.35 s`)** |
| **Wave 4d** | `Kepler.Text.Trig.EulerDerivCore` `.olean.private` | `120,144,072 B` (`114.58 MiB` / `120.1 MB`) | **`4,184,736 B` (`3.99 MiB` / `4.18 MB`)** | **`28.71×` smaller (`-115.96 MB`)** |
| **Wave 4d** | `Kepler.Text.Trig.EulerDerivCore` public `.olean` | `26,792 B` | **`26,792 B`** | 100% identical public API |

---

## 2. Wave 3c: `FermatPoly` v2 Architecture & Per-Shard Benchmarks

### Key Technical Upgrades (`Core.lean`, `SoundPoly.lean`, `SoundBound.lean`, `Sound.lean`)
1. **Sign-magnitude `Nat` (`SN := pos Nat | neg Nat`) at fixed scale `2^48`**: Replaces `Int`-heavy GMP arithmetic in kernel polynomial shifting with direct C++ `Nat` primitives (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`), keeping 100% exact public API (`checkUy2Leaf`, `checkFermatTree`, `checkUy2LeafADih`, `checkFermatTreeADih`, `uy2Core`, etc.) so **0 shard `.lean` files change**.
2. **Fused translation-only Horner (`sh1T..sh6T`) + exact `w == 0` axis collapse (`sh1Axis`, `sh2Axis`) + tiny-`w5` 5D head/tail split (`splitHT1..6`)**: Avoids unnecessary scaling multiplies during box translation and collapses degenerate 4D/5D faces directly without 6D padding overhead (with automatic exact 6D fallback).
3. **On-the-fly `w`-scaled error accumulation (`sumW1..6`) + closed-form total-degree rounding error (`degErr1..6`, `shiftAllErr1..6`, `totalRoundErr`)**: Uses 2-arm structural recursion on `List` (eliminating `WellFounded.fix`) and places the constant `pS48M1 = 2^48 - 1` as the **first** argument of `Nat.add` in `mulCeil48`/`xBound48` to prevent Lean 4 kernel WHNF unary unfolding.
4. **Slim public `.olean` & modular soundness**: `FermatPoly/Sound.olean` shrank **`10.3×`** (`989.98 KB → 95.70 KB`), and `Sound.lean` dropped below the 2,000 LOC threshold (`1,163` LOC).

### Engine Module Build & `leanchecker` Metrics

| Module | `lean --threads=1` wall | Peak RSS | Public `.olean` | `.olean.private` | `leanchecker` |
|---|---:|---:|---:|---:|---|
| `Kepler.Nli.Engines.FermatPoly.Core` | `3.56 s` | `658.5 MiB` | `1,318.3 KB` | `3,792.9 KB` | `6.43 s` / `695.3 MiB` (`rc=0`) |
| `Kepler.Nli.Engines.FermatPoly.SoundPoly` | `8.39 s` | `1,117.7 MiB` | `695.2 KB` | `6,276.6 KB` | checked transitively via `Sound` |
| `Kepler.Nli.Engines.FermatPoly.SoundBound` | `7.51 s` | `996.2 MiB` | `217.5 KB` | `4,858.3 KB` | checked transitively via `Sound` |
| `Kepler.Nli.Engines.FermatPoly.Sound` | `103.91 s` | `2,540.1 MiB` | `95.7 KB` | `21,320.4 KB` | `6.94 s` / `2,679.8 MiB` (`rc=0`) |
| `Kepler.Nli.Engines.FermatPoly.NegCtl` | `3.25 s` | `794.1 MiB` | `84.7 KB` | `0.0 KB` | — |

### Complete 26-Shard Before vs After Table (`fermatpoly_v2.tsv`)

Baseline times are taken from `/tmp/stage4_logs/*.tsv` (v4.36.0 single-thread baseline). All 26 shards compiled with `rc = 0` and 0 shard edits.

| # | Module | Before (`s`) | After (`s`) | Speedup | Peak RSS (`MiB`) |
|---:|---|---:|---:|---:|---:|
| 1 | `Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_5d_y6le226` | `641.84` | `89.95` | `7.14×` | `1,024.7` |
| 2 | `Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_5d_y2ge226_y6ge226_S4` | `469.10` | `70.13` | `6.69×` | `971.5` |
| 3 | `Kepler.Nli.Certs.LpCompact.W1.Cert_R3_C1_std6_uy2_6d_S0` | `447.71` | `61.93` | `7.23×` | `787.5` |
| 4 | `Kepler.Nli.Certs.LpCompact.W2.Cert_R3_8248_uy2_5d_s8_S0` | `438.60` | `59.43` | `7.38×` | `971.1` |
| 5 | `Kepler.Nli.Certs.LpCompact.W1.Cert_R3_C1_std6_uy2_6d_S2` | `400.23` | `56.30` | `7.11×` | `757.5` |
| 6 | `Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_5d_y2ge226_y6ge226_S1` | `385.17` | `70.35` | `5.48×` | `959.6` |
| 7 | `Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_y4_3_5d_y2ge222_y6ge235` | `369.31` | `66.98` | `5.51×` | `709.9` |
| 8 | `Kepler.Nli.Certs.LpCompact.W2.Cert_R3_7931_uy2_6d_y5` | `304.76` | `43.89` | `6.94×` | `734.0` |
| 9 | `Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_y4_3_5d_y6le235` | `298.91` | `53.48` | `5.59×` | `679.0` |
| 10 | `Kepler.Nli.Certs.LpCompact.W1.Cert_R3_C1_std6_uy2_6d_S1` | `280.30` | `38.98` | `7.19×` | `733.9` |
| 11 | `Kepler.Nli.Certs.LpCompact.W2.Cert_R3_8248_uy2_5d_s8_S1` | `277.72` | `35.67` | `7.79×` | `900.5` |
| 12 | `Kepler.Nli.Certs.LpCompact.W2.Cert_R3_8248_uy2_5d_252_S0` | `268.29` | `55.67` | `4.82×` | `712.8` |
| 13 | `Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_5d_y2ge226_y6ge226_S2` | `267.36` | `43.12` | `6.20×` | `922.3` |
| 14 | `Kepler.Nli.Certs.LpCompact.W1.Cert_R3_C1_225_uy2_6d` | `261.77` | `37.65` | `6.95×` | `734.3` |
| 15 | `Kepler.Nli.Certs.LpCompact.W2.Cert_R3_8248_uy2_6d_y4` | `258.42` | `38.46` | `6.72×` | `702.3` |
| 16 | `Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_5d_y2ge226_y6ge226_S0` | `251.40` | `36.60` | `6.87×` | `894.5` |
| 17 | `Kepler.Nli.Certs.LpCompact.W2.Cert_R3_7931_4d_252_s8_y1ge226` | `158.90` | `44.21` | `3.59×` | `921.2` |
| 18 | `Kepler.Nli.Certs.Tier1Diet.L2Lp_3296.FermatUy2Y5` | `157.21` | `31.07` | `5.06×` | `549.5` |
| 19 | `Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_5d_y2ge226_y6ge226_S3` | `152.73` | `23.53` | `6.49×` | `864.8` |
| 20 | `Kepler.Nli.Certs.LpCompact.W2.Cert_R3_8248_uy2_5d_252_S1` | `144.35` | `29.98` | `4.81×` | `665.4` |
| 21 | `Kepler.Nli.Certs.LpCompact.W2.Cert_R3_7931_4d_252_252_y1ge226` | `49.28` | `17.97` | `2.74×` | `639.4` |
| 22 | `Kepler.Nli.Certs.Tier1Diet.L2Lp_1611.FermatUy2Y4` | `14.12` | `3.47` | `4.07×` | `379.3` |
| 23 | `Kepler.Nli.Certs.LpCompact.W1.Cert_R3_C1_std6_uy2_6d` | `1.01` | `0.24` | `4.21×` | `246.0` |
| 24 | `Kepler.Nli.Certs.LpCompact.W2.Cert_R3_8248_uy2_5d_252` | `1.01` | `0.23` | `4.39×` | `244.9` |
| 25 | `Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_5d_y2ge226_y6ge226` | `1.01` | `0.25` | `4.04×` | `248.5` |
| 26 | `Kepler.Nli.Certs.LpCompact.W2.Cert_R3_8248_uy2_5d_s8` | `1.00` | `0.22` | `4.55×` | `244.2` |
| **Total** | **26 shards (`0` edits)** | **`6,301.51 s` (`1.7504 h`)** | **`1,009.76 s` (`0.2805 h`)** | **`6.24×` (`-1.4699 h`)** | **max `1,024.7 MiB`** |

### Independent `leanchecker` Verification on Top-3 Heaviest Shards
- `Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_5d_y6le226`: `wall = 93.68 s`, `rss = 939.0 MiB` (`rc = 0`)
- `Kepler.Nli.Certs.LpCompact.W1.Cert_R3_C1_std6_uy2_6d_S0`: `wall = 66.26 s`, `rss = 778.6 MiB` (`rc = 0`)
- `Kepler.Nli.Certs.Tier1Diet.L2Lp_3296.FermatUy2Y5`: `wall = 34.52 s`, `rss = 553.7 MiB` (`rc = 0`)

---

## 3. Wave 4d: `Kepler.Text.Trig.EulerDerivCore` Proof Diet & Speedup

- **Root cause**: Repeated giant `field_simp` + `ring` expansions over `ea3` rational-radical derivatives produced a `120.1 MB` `.olean.private` term tree (`#1` largest `.olean.private` in the entire repo).
- **Fix**: Factored the shared algebraic derivative identities and numerator cancellations cleanly inside `EulerDerivCore.lean` while preserving 100% of public declarations and signatures (`ea3_derivative_wrt_c1`, `ea3_euler_triangle_convex`, `ea3_derivative_wrt_a`).
- **Results**:
  - `Kepler.Text.Trig.EulerDerivCore`: **`61.53 s → 8.18 s`** (**`7.52×`** faster), peak RSS `1,681.7 MiB`.
  - `.olean.private`: **`120,144,072 B → 4,184,736 B`** (**`28.71×`** smaller, `-115.96 MB`).
  - Public `.olean`: **`26,792 B → 26,792 B`** (unchanged public interface).
  - `leanchecker Kepler.Text.Trig.EulerDerivCore`: **`wall = 9.93 s`, `rss = 2,426.2 MiB` (`rc = 0`)**.
  - Downstream verification: `Kepler.Text.Trig.EulerAssembly` (`4.20 s`), `Kepler.Text.Packing.PA21.EulerGamma3` (`7.23 s`), `Kepler.Text.Capstone` (`1.71 s`) — all `rc = 0`.

---

## 4. Module Count Delta (For Orchestrator `check_acceptance_targets.py` Update)

- **Module count delta**: **`+2`** (both strictly inside `lean/Kepler/Nli/Engines/FermatPoly/`):
  - `Kepler.Nli.Engines.FermatPoly.SoundPoly` (`1,730` LOC)
  - `Kepler.Nli.Engines.FermatPoly.SoundBound` (`672` LOC)
- **`Kepler.Final` import closure**: `4260 → 4262` (`missing = 0`)
- **`Kepler.Spec` import closure**: `4261 → 4263` (`missing = 0`)
- *(Note: `scripts/check_acceptance_targets.py` was not modified by this lane per strict file ownership; upon landing, add `+2` to the expected `Final`/`Spec` closure counts.)*

---

## 5. Full Downstream Recompilation & Verification Outputs

All 34 downstream modules (`NegCtl`, `CloseW1*`, `CloseW2*`, `CloseW3*`, `LpTaumClose`, `LpWhalesClose`, `AzimBridge`, `StaticPeel.Tight.*`, `StaticCapstoneBridge`, `NliLp`, `Nli`, `EulerGamma3`, `Text.Capstone`, `Assembly`, `DensityBridge`, `Final`, `Spec`) recompiled with `rc = 0` (`502.3 s` total).

### `lean/scripts/AxiomAudit.lean` — 5/5 PASS
```text
[OK] /tmp/post4-a3-wave3c/lean/scripts/AxiomAudit.lean wall=5.27s rss=4395.5MiB pub=0.0KB priv=0.0KB
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `lean/Kepler/Spec.lean` — 4/4 PASS
```text
[OK] /tmp/post4-a3-wave3c/lean/Kepler/Spec.lean wall=2.37s rss=2247.6MiB pub=0.0KB priv=0.0KB
'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `python3 scripts/check_antipatterns.py` — 6/6 PASS (701 tracked files incl. `SoundPoly.lean` & `SoundBound.lean`)
```text
=== Kepler Static Antipattern Guard (701 tracked lean/Kepler/**/*.lean files) ===
[PASS] Zero forbidden trust tokens (sorry/admit/native_decide/axiom/unsafe/implemented_by/@[extern): 0 violations
[PASS] Zero stray `-/` inside line comments or string literals: 0 violations
[PASS] No new proof blocks with >=3 `all_goals`: 0 violations (grandfathered baseline: 16 blocks across 11 files)
[PASS] No new large computable list defs (>=80L without `noncomputable def`): 0 violations (grandfathered baseline: 2 archive files)
[PASS] No new tracked files > 2,000 LOC: 0 violations (grandfathered baseline: 13 / 14 files)
[PASS] Zero author-local paths in lean/Kepler, codegen, and live scripts: 0 violations

ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)
```

### Hygiene Checks
- Blanket `import Mathlib` / `import Mathlib.Tactic`: **`0`** repo-wide.
- Symlinks in `/tmp/post4-a3-wave3c/`: **`0`**.
- Symlinks in `~/c17_backup/lane_snapshots/post4-a3-wave3c-fermatpoly-eulerderiv/`: **`0`**.
- `git apply --check --reverse patch.diff`: **PASS (`rc = 0`)**.
- `/tmp/post4-a3-wave3c/` left intact with all fresh `.olean`/`.olean.server`/`.olean.private` artifacts ready for orchestrator fast sync.
