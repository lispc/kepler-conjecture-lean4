# Delivery Report — Lane `t11-direct-20-close-w1`

**Date**: 2026-12-10  
**Base HEAD**: `945f4bc30` (`Kepler.Nli.Assembly.Nli` rebased cleanly onto current main HEAD)  
**Target**: Close **ALL 20 remaining `T11-direct` open sorry declarations** (`−20 SORRIED` → **0 remaining `nliT11_*` sorrys in the entire repository**, taking the `T11` family `109/109` to **100% pure Standard Three**).  
**Status**: **COMPLETE — 20/20 `[propext, Classical.choice, Quot.sound]` + 5/5 kernel-verified negative controls `[propext]` + `Nli.lean` `[OK]` + `git apply --check` `rc=0`**.

---

## 1. All 20 Closed Declarations

| # | Batch | Declaration (`Kepler.Assembly.*`) | Strategy & Certs | Axioms |
|---|---|---|---|---|
| 1 | A2c (`taudD1numX`) | `nliT11_1347067436` | Direct-binomial 4D `BernBoxCore` (9 leaves, `CertTaud134S0..S4`, ≤2 leaves/shard) | Standard Three |
| 2 | A2c (`taudD1numX`) | `nliT11_6877738680` | Direct-binomial 4D `BernBoxCore` (26 leaves, `CertTaud687S0..S12`, ≤2 leaves/shard, max peakFP `4.95 GB` vs historical `25 GB` OOM) | Standard Three |
| 3 | A2a (`tauResidualX`) | `nliT11_7796879304` | Global Padé1 `matan` sandwich (`PadeMatan`), zero-atan/zero-`√Δ` pure-poly monotonicity (`Cert7796Poly1V2`, `Cert7796Poly2V2`, tags `{0,2}`), 3D lower strip (`Cert7796StripB`, tag `{0}`) | Standard Three |
| 4 | A2a (`tauResidualX`) | `nliT11_5202826650_a` | **0-leaf** algebraic corollary of `7796879304` (`0 ≤ Δ ≤ 80`) + `2314572187` (`Δ > 80`) + `taum_eq_sqrt_mul_tauResidualX_252` | Standard Three |
| 5 | A2b-G2 (`TAUMCOMBO`) | `nliT11_4010906068` | `num1_pos_S2` pins `y4,y5,y6 → 2.52` + 3D `ord123` (`Cert4010`) | Standard Three |
| 6 | A2b-G2 (`TAUMCOMBO`) | `nliT11_5026777310a` | `S1` pins `y6 → 2`, `S3` pins `y4,y5 → 2.8284` + 3D `ord12` (`Cert5026`) | Standard Three |
| 7 | A2b-G2 (`TAUMCOMBO`) | `nliT11_5541487347` | `S1` pins `y4,y5 → 2`, `swap13` + airtight 4D `ord23` (`Cert5541D4`) | Standard Three |
| 8 | A2b-G2 (`TAUMCOMBO`) | `nliT11_4680581274_2x` | `taumX_t11_eq_taum` + `S4` pins `y4 → 3.01` + 3D `ord12` (`Cert4680`) | Standard Three |
| 9 | A2b-G2 (`TAUMCOMBO`) | `nliT11_9563139965_f` | `S1` pins `y5,y6 → 2` + 3D Möbius `ord23` (`Cert9563f`) | Standard Three |
| 10 | A2b-G2 (`TAUMCOMBO`) | `nliT11_3603097872` | `S1` pins `y5,y6 → 2` + airtight 4D Möbius `ord23` (`Cert3603D4`) | Standard Three |
| 11 | A2b-G2 (`TAUMCOMBO`) | `nliT11_6833979866` | `S1` pins `y4 → 2`, `swap23` + Case A (`u ≤ 2.90`: `S5` + `Cert6833`) / Case B (`u ≥ 2.90`: `S6` + `Cert6833B`) | Standard Three |
| 12 | A2b-G2 (`TAUMCOMBO`) | `nliT11_9563139965_e` | `S1` pins `y5 → 2.467, y6 → 2` + 3D (`Cert9563e`) | Standard Three |
| 13 | A2b-G2 (`TAUMCOMBO`) | `nliT11_2445657182` | `S1` pins `y4,y5 → 2` + 3D Möbius (`Cert2445`) | Standard Three |
| 14 | A2b-G2 (`TAUMCOMBO`) | `nliT11_9096461391` | `S1` pins `y4 → 2`, `S3` pins `y5 → 2.52` + 3D (`Cert9096S0..S3` + `Cert9096`) | Standard Three |
| 15 | A2b-BoxB (`TAUMCOMBO`) | `nliT11_5708641738` | `boxB_d126_hull` + `boxB_taum_mono_y5` (`y5 → 3.01`) + `S7` (`y6 → L126_20`) + 3D (`Cert5708`) | Standard Three |
| 16 | A2b-BoxB (`TAUMCOMBO`) | `nliT11_1586903463` | `boxB_d126_hull` + `boxB_taum_sub_lin_anti_y5` (`y5 → 3.237`) + `boxB_1586_flatTerm2_lb` + `S7` + 3D (`Cert1586V2`) | Standard Three |
| 17 | A2b-BoxB (`TAUMCOMBO`) | `nliT11_5429238960` | `boxB_d126_hull` + `box126_taum_lower_y5_229` + `boxB_5429_linear_lb` + `S7` + 3D (`Cert5429`) | Standard Three |
| 18 | A2b-G4 (`TAUMCOMBO`) | `nliT11_5405130650` | `S3` pins `y5 → 2.52`, `S1` pins `y6 → 2` + 4D (`Cert5405S0..S4` + `Cert5405`) | Standard Three |
| 19 | A2b-G4 (`TAUMCOMBO`) | `nliT11_9563139965_d` | 9× 5D zero-atan `K2DerivDag` derivative certs + MVT interior-point pinning (`taum_sub_half_pin_y5/y6`) + `Cert9563dC1` + 70 guillotine-partitioned 3D rects (`Cert9563dV2B0..B12`) | Standard Three |
| 20 | A2b-G4 (`TAUMCOMBO`) | `nliT11_2314572187` | Exact quadratic `Δ` upper hull `y4 ≤ u4_2314` + 4D Möbius `ord23` (`Cert2314S0..S25` + `Cert2314`) | Standard Three |

---

## 2. Verbatim `#print axioms` & Negative Controls (`logs/verify_axioms.txt`)

Run on rebased `Kepler.Nli.Assembly.Nli` (HEAD `945f4bc30` + our patch), exit code `0`:

```text
'Kepler.Assembly.nliT11_1347067436' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_6877738680' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7796879304' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_5202826650_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_4010906068' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_5026777310a' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_5541487347' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_4680581274_2x' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_9563139965_f' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_3603097872' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_6833979866' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_9563139965_e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_2445657182' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_9096461391' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_5708641738' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_1586903463' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_5429238960' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_5405130650' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_9563139965_d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_2314572187' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.T11Direct.CloseA2c.nc_a2c_neg_taud134' depends on axioms: [propext]
'Kepler.Nli.T11Direct.MonoPolyCerts.nc_mono_neg_7796L4' depends on axioms: [propext]
'Kepler.Nli.T11Direct.CloseA2b1.nc_a2b1_bad_thresh_4010' depends on axioms: [propext]
'Kepler.Nli.T11Direct.CloseA2b2.nc_a2b2_bad_5405' depends on axioms: [propext]
'Kepler.Nli.T11Direct.CloseA2a.nc_a2a_bad_7796' depends on axioms: [propext]
```

**5 kernel-verified negative controls (`decide +kernel`, `[propext]` only, covering all 3 batches + MonoPolyCerts)**:
1. `CloseA2c.nc_a2c_neg_taud134`: bogus 1-leaf witness on unsplit root box for `1347067436` rejected (`= false`).
2. `MonoPolyCerts.nc_mono_neg_7796L4`: negated `7796` `l4` polynomial rejected (`= false`).
3. `CloseA2b1.nc_a2b1_bad_thresh_4010`: `Cert4010` with threshold bumped `0.476 → 0.600` rejected (`= false`).
4. `CloseA2b2.nc_a2b2_bad_5405`: impossible threshold `10` on `5405` rejected (`= false`).
5. `CloseA2a.nc_a2a_bad_7796`: impossible RHS `10` on `7796StripB` rejected (`= false`).

---

## 3. Compile Time & Memory Profile (All 140 Modules, 5-Slot Guarded `--threads=1`)

All 139 modules under `Kepler.Nli.T11Direct.*` + `Kepler.Nli.Assembly.Nli` compiled cleanly with `rc=0` under `/tmp/lean_slot{1..5}.d`, `nice -n 19`, `--threads=1`:

| Group | Modules | Wall Time | Max Peak Footprint (`peakFP`) | Max Resident (`maxRSS`) |
|---|---:|---:|---:|---:|
| Shared Core / MonoKit (`K2Core`, `K2Align`, `K2DerivDag`, `K2DerivAlign`, `MonoPolyCerts`, `T11MonoKit`) | 6 | 213.3s (3.6m) | 2,190.0 MB (`K2Align`) | 6,889.5 MB |
| Batch A2c (`taudD1numX`, 2 debts: `BernBoxCore`, `BernBoxSound`, `Taud*Polys`, `CertTaud*`, `CloseA2c`) | 25 | 1,540.6s (25.7m) | **5,073.0 MB / 4.95 GB** (`CertTaud687S6`) | 5,614.3 MB |
| Batch A2a (`tauResidualX`, 2 debts: `PadeMatan`, `Cert7796*`, `CloseA2a`) | 19 | 1,499.4s (25.0m) | 3,681.7 MB | 6,081.2 MB |
| Batch A2b (`TAUMCOMBO`, 16 debts: all `Cert*`, `CloseA2b1`, `Close9563d`, `CloseA2b2`) | 88 | 11,516.3s (191.9m) | 5,017.4 MB | 7,396.8 MB (`Close9563d`) |
| `CloseAll` | 1 | 3.8s | 841.6 MB | 5,500.5 MB |
| **Subtotal `Kepler.Nli.T11Direct.*`** | **139** | **14,773.5s (4.10 CPU-h)** | **4.95 GB (`< 5 GB`)** | **7.22 GB** |
| `Kepler.Nli.Assembly.Nli` (rebased on `945f4bc30`) | 1 | 306.4s (5.1m) | 3,142.4 MB | 11,285.7 MB |
| **Grand Total** | **140** | **15,079.9s (4.19 CPU-h)** | **4.95 GB** (T11Direct) | **11.02 GB** (`Nli`) |

- Longest single `T11Direct` module: `Cert2314S10` (`431.3s`).
- Historical Wave P1b `6877738680` memory bottleneck (`25 GB` OOM under `ubElevateN` + 26 leaves in one file) completely eliminated via direct binomial-coefficient expansion (`ubBoxCombFast`) + `noncomputable def` + ≤2 leaves/shard (`CertTaud687S0..S12`), holding `peakFP ≤ 4.95 GB` across every shard.

---

## 4. Codegen Governance (ADR-10) & File Inventory

- **Tracked files in `patch.diff`**: **27 files** (`808.5 KB`), verified `git apply --check` `rc=0` against HEAD `945f4bc30`:
  - **3 modified**: `.gitignore`, `codegen/REGISTRY.tsv`, `lean/Kepler/Nli/Assembly/Nli.lean`
  - **10 new codegen files** under `codegen/nli_t11_direct/`: `gen_all.py`, `gen_a2c.py`, `gen_a2a.py`, `gen_a2b.py`, `gen_a2b_extra.py`, `gen_mono_certs.py`, `k2_emit.py`, `k2_mirror.py`, `c2_c3_v2_meta.json`, `manifest_t11_direct.sha256`
  - **14 new tracked Lean modules** (`9,665` lines total) under `lean/Kepler/Nli/T11Direct/`: `BernBoxCore.lean`, `BernBoxSound.lean`, `K2Core.lean`, `PadeMatan.lean`, `K2Align.lean`, `K2DerivDag.lean`, `K2DerivAlign.lean`, `T11MonoKit.lean`, `CloseA2c.lean`, `CloseA2b1.lean`, `Close9563d.lean`, `CloseA2b2.lean`, `CloseA2a.lean`, `CloseAll.lean`
- **`.gitignore`d generated certificate files**: **125 files** (`Cert*.lean`, `Taud*Polys.lean`, `MonoPolyCerts.lean`), all emitted via `codegen/lib/emit.py` (3-line provenance header, `noncomputable def`, `forbid_heavy_imports=True`), 100% SHA-256 verified against `codegen/nli_t11_direct/manifest_t11_direct.sha256`, and bundled in `generated_certs_125.tar.gz` (`0.49 MB`) for instant reproducible drop-in.
- **Static audits**:
  - `sorry` / `admit` / `axiom` / `native_decide` in non-comment code across all 139 `T11Direct` modules: **`0`**
  - Unbalanced `/-` / `-/` or stray `-/` literals: **`0`**
  - Symlinks in `/tmp/t11-direct-20-close-w1/` and snapshot directory: **`0`**
  - Main repo `~/repos/kepler-conjecture-lean4` `git status --short`: **empty (0 changes)**

---

## 5. Snapshot Contents (`~/c17_backup/lane_snapshots/t11-direct-20-close-w1/`)

- `patch.diff` — full double-sided (`a/... b/...`) patch against HEAD `945f4bc30` (`git apply --check` `rc=0`)
- `nli_lean.diff` — standalone diff for `lean/Kepler/Nli/Assembly/Nli.lean` (`git apply --check` `rc=0`)
- `registry_gitignore.diff` — standalone diff for `.gitignore` + `codegen/REGISTRY.tsv` (`git apply --check` `rc=0`)
- `generated_certs_125.tar.gz` — exact 125 `.gitignore`d generated `.lean` files matching `manifest_t11_direct.sha256`
- `manifest_t11_direct.sha256` — SHA-256 manifest for all 125 generated files
- `DELIVERY.md` — this report
- `logs/` — all 140 module compile logs + verbatim `verify_axioms.txt`

### Landing Recipe (for Orchestrator)

1. Apply `patch.diff` (or apply codegen + tracked `T11Direct` + standalone `registry_gitignore.diff` & `nli_lean.diff` if HEAD moved).
2. Unpack `tar -xzf generated_certs_125.tar.gz` at repo root (or regenerate via `python3 codegen/nli_t11_direct/gen_all.py`) and verify `sha256sum -c codegen/nli_t11_direct/manifest_t11_direct.sha256`.
3. Compile in topological order under 5-slot guard (`--threads=1`, `nice -n 19`):
   - Layer 0: `BernBoxCore`, `K2Core`, `K2DerivDag`
   - Layer 1: `BernBoxSound`, `PadeMatan`, `K2Align`, `K2DerivAlign`, `Taud134Polys`, `Taud687Polys`, `MonoPolyCerts`
   - Layer 2: `T11MonoKit`, all `Cert*.lean` shards (leaf shards before parent aggregators `CertTaud134All`, `CertTaud687All`, `Cert9096`, `Cert3603D4`, `Cert5541D4`, `Cert5405`, `Cert2314`, `Cert7796StripB`, `Cert7796Poly1V2`, `Cert7796Poly2V2`)
   - Layer 3: `CloseA2c`, `CloseA2b1`, `Close9563d` → `CloseA2b2` → `CloseA2a` → `CloseAll` → `Kepler.Nli.Assembly.Nli` → `Kepler.Assembly` → `Kepler.Final`
4. Run `#print axioms` on all 20 `Kepler.Assembly.nliT11_*` theorems and `Kepler.the_kepler_conjecture_e2e`.

---

## 6. Independent Diffs (`registry_gitignore.diff` & `nli_lean.diff`)

### `registry_gitignore.diff`

```diff
diff --git a/.gitignore b/.gitignore
index b4e16d799..6c84f9e83 100644
--- a/.gitignore
+++ b/.gitignore
@@ -76,3 +76,9 @@ lean/Kepler/Text/LP/M25/Fleet/Waves/
 lean/Kepler/Nli/OxCompact/WaveA/*
 !lean/Kepler/Nli/OxCompact/WaveA/ExtCore.lean
 !lean/Kepler/Nli/OxCompact/WaveA/ExtBridge.lean
+
+# T11Direct 零-Mathlib 证书生成物（125 文件 / >5k 行门槛，ADR-10）：
+# 生成器与 sha256 清单在 codegen/nli_t11_direct/；14 个 Core/Sound/Align/MonoKit/Close* 保留 tracked。
+lean/Kepler/Nli/T11Direct/Cert*.lean
+lean/Kepler/Nli/T11Direct/Taud*Polys.lean
+lean/Kepler/Nli/T11Direct/MonoPolyCerts.lean
diff --git a/codegen/REGISTRY.tsv b/codegen/REGISTRY.tsv
index a70528823..7f93a3519 100644
--- a/codegen/REGISTRY.tsv
+++ b/codegen/REGISTRY.tsv
@@ -29,3 +29,4 @@ nli_has140_has1	ACTIVE	IGNORED_WITH_MANIFEST	codegen/nli_has140/emit_has140_has1
 lp_m25_fleet	ACTIVE	IGNORED_WITH_MANIFEST	codegen/lp_m25/gen_m25_fleet.py	lean/Kepler/Text/LP/M25/Fleet/{Core,Waves}/*	codegen/lp_m25/manifest_m25_462.sha256	Unconditional 462-graph M2.5 face-only fleet (4,222 terminals = 4,181 bound + 41 infeas, 865 splits; 275 zero-Mathlib Core + 10 Sound waves, 2.805 CPU-h)
 nli_lp_compact	ACTIVE	TRACKED	codegen/nli_lp_compact/emit_lp_compact.py	lean/Kepler/Nli/LpCompact/W0/*	-	Zero-Mathlib LpCompact Core/Sound emitter (Wave W0: 10f/4714L tracked, closes 5 W0 LP debts incl. Kc Q4 unblockers & 181212899_1 CosElim)
 nli_ox_waveA	ACTIVE	IGNORED_WITH_MANIFEST	codegen/nli_ox_compact/emit_ox_waveA.py	lean/Kepler/Nli/OxCompact/WaveA/*	codegen/nli_ox_compact/manifest_ox_waveA.sha256	OX-WING7-SCHLAFLI + d4Lm + SharedDeriv Wave A (54 Ox debts = 49 W3_F2F1 + 5 L0, 3,807 leaves, ~4.13 CPU-h, 0 sorryAx)
+nli_t11_direct	ACTIVE	IGNORED_WITH_MANIFEST	codegen/nli_t11_direct/gen_all.py	lean/Kepler/Nli/T11Direct/{Cert*,Taud*Polys,MonoPolyCerts}.lean	codegen/nli_t11_direct/manifest_t11_direct.sha256	Zero-Mathlib BernPoly/Padé1/K2 certs closing ALL 20 remaining T11-direct open sorry debts (2 Wave P1b + 2 tauResidualX + 16 TAUMCOMBO; Standard Three)
```

### `nli_lean.diff` (summary: +1 import + 20 one-line delegations, −20 `sorry`s, 0 remaining `nliT11_*` sorrys)

- Adds `import Kepler.Nli.T11Direct.CloseAll`
- Delegates all 20 remaining `nliT11_*` theorems (`2445657182`, `9096461391`, `5541487347`, `6833979866`, `4010906068`, `5026777310a`, `5405130650`, `3603097872`, `4680581274_2x`, `5202826650_a`, `6877738680`, `1586903463`, `5708641738`, `5429238960`, `1347067436`, `2314572187`, `7796879304`, `9563139965_f`, `9563139965_e`, `9563139965_d`) to `Kepler.Nli.T11Direct.CloseAll.mainEstimate_<id>_proved`.
- Exact unified diff saved in `nli_lean.diff`.
