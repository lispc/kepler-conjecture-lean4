# Lean + Mathlib v4.37.0 Full Cold-Build Telemetry & Pareto Report

- **Toolchain**: `leanprover/lean4:v4.37.0`
- **Mathlib**: `v4.37.0` (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, prebuilt cache)
- **Repo Base**: `d8c55db5e` + 6 minimal `v4.37.0` compat fixes (0 theorem/shard changes)
- **Target Closure**: `Kepler.Spec` (all `2,848` modules compiled 100% cold from scratch, `rc = 0`, single-threaded `lean --threads=1` wrapped in `/usr/bin/time -l`)
- **Concurrency**: 5-slot guarded parallelism (`nice -n 19`, soft RAM cap 18 GiB, hard RAM cap 22 GiB, `vm_pressure < 2`)

## 1. Grand Total Summary

| Metric | Value |
|---|---:|
| Total modules (`Kepler.Spec` closure, `rc = 0`) | **2,848** |
| Sum of per-module `wall_s` | **48,640.78 s** (**13.511 CPU·h**) |
| Sum of `user_s + sys_s` | **49,460.90 s** (**13.739 CPU·h**: `13.101 h` user + `0.638 h` sys) |
| Actual 5-slot wall-clock time (sum of 5 incremental phases) | **10,260.9 s** (**2.850 h** = `2h 51m 01s`; avg efficiency `4.74×` on 5 slots) |
| Global peak single-file RSS | **6,841.00 MiB** (**6.681 GiB**) — `Kepler.Nli.Certs.Tier1Diet.Lp989Shard02` |
| Total public `.olean` | **530.05 MiB** (**0.518 GiB**) |
| Total `.olean.private` | **2,714.67 MiB** (**2.651 GiB**) |
| Total `.olean` + `.olean.private` | **3,244.72 MiB** (**3.169 GiB**) |

## 2. Per-Pillar Breakdown

| Pillar | Mods | `wall` CPU·h | Share % | `user+sys` CPU·h | Max RSS (MiB) | `.olean` (MiB) | `.private` (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Nli` | 1203 | 7.293 | 54.0% | 7.312 | 6,841.0 | 132.14 | 1,230.69 |
| `Graphs` | 612 | 3.423 | 25.3% | 3.634 | 3,075.8 | 157.78 | 387.54 |
| `Text` | 616 | 1.720 | 12.7% | 1.724 | 2,126.6 | 57.73 | 527.37 |
| `LP` | 402 | 1.062 | 7.9% | 1.057 | 2,031.9 | 181.54 | 555.63 |
| `Geom` | 10 | 0.009 | 0.1% | 0.009 | 1,348.0 | 0.56 | 10.62 |
| `TopLevel` | 5 | 0.003 | 0.0% | 0.003 | 1,520.7 | 0.30 | 2.81 |

## 3. Complete Per-Family Breakdown (Sorted Descending by `CPU·h`)

| # | `family` | `mods` | `cpu_h` (`wall`) | `share_%` | `cum_%` | `max_rss_mib` | `olean_mib` | `priv_mib` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | `Nli.Certs.LpCompact` | 249 | 1.9227 | 14.23% | 14.23% | 3,112.9 | 17.58 | 181.83 |
| 2 | `Graphs.StaticCert.Pent` | 240 | 1.6486 | 12.20% | 26.43% | 1,226.6 | 67.13 | 104.96 |
| 3 | `Nli.Certs.RestCompact` | 197 | 1.0744 | 7.95% | 34.38% | 3,165.2 | 17.04 | 111.47 |
| 4 | `Graphs.StaticCert.Quad` | 165 | 0.9509 | 7.04% | 41.42% | 1,004.5 | 25.89 | 57.51 |
| 5 | `Text.Local.PentHexDirect` | 338 | 0.9468 | 7.01% | 48.43% | 2,126.6 | 30.83 | 169.45 |
| 6 | `Nli.Certs.T11Direct` | 138 | 0.9276 | 6.87% | 55.29% | 2,832.8 | 26.32 | 105.49 |
| 7 | `LP.DenseCore.Fleet` | 282 | 0.8163 | 6.04% | 61.34% | 1,854.3 | 129.09 | 258.42 |
| 8 | `Nli.Certs.OxCompact` | 166 | 0.8057 | 5.96% | 67.30% | 2,857.3 | 9.95 | 59.35 |
| 9 | `Graphs.StaticCert.Hex` | 119 | 0.6517 | 4.82% | 72.12% | 1,809.1 | 32.26 | 48.62 |
| 10 | `Nli.Masters.Shards` | 83 | 0.6095 | 4.51% | 76.63% | 2,629.9 | 5.95 | 5.43 |
| 11 | `Nli.Certs.Tier1Diet` | 134 | 0.5337 | 3.95% | 80.58% | 6,841.0 | 13.54 | 131.44 |
| 12 | `Text.Local.QuadDirect` | 99 | 0.4940 | 3.66% | 84.24% | 1,810.2 | 14.49 | 36.01 |
| 13 | `Nli.Certs.Has140` | 47 | 0.3914 | 2.90% | 87.14% | 3,162.4 | 8.29 | 41.88 |
| 14 | `Nli.Certs.Backport3` | 23 | 0.3091 | 2.29% | 89.42% | 2,623.6 | 2.15 | 41.36 |
| 15 | `Nli.Engines` | 58 | 0.2342 | 1.73% | 91.16% | 4,199.0 | 24.43 | 294.19 |
| 16 | `Text.Packing` | 100 | 0.1782 | 1.32% | 92.48% | 1,671.6 | 6.29 | 202.59 |
| 17 | `Nli.Certs.TskCell3` | 33 | 0.1483 | 1.10% | 93.57% | 4,913.3 | 1.50 | 25.40 |
| 18 | `Nli.Banks` | 15 | 0.1211 | 0.90% | 94.47% | 2,117.5 | 0.36 | 76.27 |
| 19 | `Nli.Masters` | 24 | 0.1164 | 0.86% | 95.33% | 2,966.2 | 2.71 | 72.72 |
| 20 | `LP.GeoCore` | 57 | 0.0610 | 0.45% | 95.78% | 1,637.1 | 17.16 | 54.07 |
| 21 | `LP.DenseCore.Core` | 17 | 0.0588 | 0.44% | 96.22% | 2,031.9 | 6.75 | 140.19 |
| 22 | `LP.Tables` | 5 | 0.0519 | 0.38% | 96.60% | 1,401.5 | 4.94 | 45.15 |
| 23 | `Graphs.GoodList` | 23 | 0.0487 | 0.36% | 96.96% | 715.7 | 0.25 | 1.04 |
| 24 | `LP.StaticBridge` | 10 | 0.0452 | 0.33% | 97.30% | 1,793.8 | 1.20 | 7.04 |
| 25 | `Graphs.StaticPeel` | 24 | 0.0447 | 0.33% | 97.63% | 3,075.8 | 3.72 | 66.04 |
| 26 | `Text.Local.Theory` | 35 | 0.0430 | 0.32% | 97.95% | 1,607.0 | 3.04 | 48.36 |
| 27 | `Text.Fan` | 24 | 0.0427 | 0.32% | 98.26% | 1,668.4 | 1.57 | 45.20 |
| 28 | `Nli.Certs.Slim` | 6 | 0.0381 | 0.28% | 98.55% | 2,162.7 | 0.33 | 33.18 |
| 29 | `Graphs.ArchiveData` | 20 | 0.0371 | 0.27% | 98.82% | 1,624.3 | 13.61 | 70.90 |
| 30 | `Nli.Assembly` | 7 | 0.0308 | 0.23% | 99.05% | 1,886.3 | 0.51 | 14.08 |
| 31 | `Graphs.StaticCert.Tri` | 5 | 0.0237 | 0.18% | 99.22% | 1,029.4 | 0.87 | 1.67 |
| 32 | `Graphs.StaticCert.Core` | 10 | 0.0168 | 0.12% | 99.35% | 1,669.5 | 13.22 | 34.13 |
| 33 | `LP.M25` | 12 | 0.0153 | 0.11% | 99.46% | 1,648.4 | 2.80 | 21.55 |
| 34 | `Nli.Certs.DihT2` | 2 | 0.0115 | 0.08% | 99.55% | 1,609.8 | 0.06 | 15.38 |
| 35 | `Geom` | 10 | 0.0093 | 0.07% | 99.61% | 1,348.0 | 0.56 | 10.62 |
| 36 | `LP.Model` | 4 | 0.0070 | 0.05% | 99.67% | 1,396.2 | 10.82 | 15.96 |
| 37 | `Text.Trig` | 6 | 0.0068 | 0.05% | 99.72% | 1,404.8 | 0.27 | 11.36 |
| 38 | `Nli.Interval` | 6 | 0.0050 | 0.04% | 99.75% | 1,280.8 | 0.64 | 5.25 |
| 39 | `Nli.Certs.Kc` | 4 | 0.0046 | 0.03% | 99.79% | 1,378.9 | 0.24 | 4.95 |
| 40 | `Text.Hypermap` | 7 | 0.0041 | 0.03% | 99.82% | 901.3 | 1.05 | 8.71 |
| 41 | `LP.Core` | 9 | 0.0036 | 0.03% | 99.84% | 1,290.5 | 5.08 | 5.48 |
| 42 | `Text.Reduction` | 5 | 0.0036 | 0.03% | 99.87% | 1,411.0 | 0.09 | 5.55 |
| 43 | `Nli.Kernels` | 5 | 0.0035 | 0.03% | 99.90% | 1,328.0 | 0.32 | 5.24 |
| 44 | `TopLevel` | 5 | 0.0034 | 0.03% | 99.92% | 1,520.7 | 0.30 | 2.81 |
| 45 | `Nli.Certs.Rqwuddu` | 2 | 0.0025 | 0.02% | 99.94% | 1,272.0 | 0.04 | 1.83 |
| 46 | `Nli.Certs.Gamma23` | 2 | 0.0021 | 0.02% | 99.96% | 1,242.4 | 0.12 | 1.56 |
| 47 | `LP.M3` | 2 | 0.0017 | 0.01% | 99.97% | 1,457.7 | 2.90 | 5.75 |
| 48 | `LP.Farkas` | 4 | 0.0013 | 0.01% | 99.98% | 830.9 | 0.79 | 2.03 |
| 49 | `Nli.Core` | 2 | 0.0012 | 0.01% | 99.99% | 1,323.8 | 0.06 | 2.39 |
| 50 | `Graphs.Core` | 6 | 0.0011 | 0.01% | 100.00% | 802.2 | 0.82 | 2.68 |
| 51 | `Text.Core` | 2 | 0.0006 | 0.00% | 100.00% | 1,268.5 | 0.09 | 0.15 |

## 4. Top-30 Slowest Individual Modules

| # | Module | `wall_s` | `peak_rss_mib` | `family` | `olean_mib` | `priv_mib` |
|---:|---|---:|---:|---|---:|---:|
| 1 | `Kepler.Nli.Banks.Rest.Nli8673686234` | 229.44 | 2,117.5 | `Nli.Banks` | 0.02 | 18.44 |
| 2 | `Kepler.Nli.Engines.BernPoly.Taud969` | 190.19 | 4,199.0 | `Nli.Engines` | 0.14 | 2.10 |
| 3 | `Kepler.Nli.Masters.Shards.RM3b_Bands` | 186.65 | 1,635.5 | `Nli.Masters.Shards` | 0.10 | 0.64 |
| 4 | `Kepler.Nli.Masters.Shards.TM1_SecB` | 161.58 | 2,629.9 | `Nli.Masters.Shards` | 0.10 | 0.55 |
| 5 | `Kepler.Nli.Masters.RM2_RestHQB0` | 150.44 | 2,966.2 | `Nli.Masters` | 0.06 | 3.24 |
| 6 | `Kepler.Nli.Masters.Shards.TM1_Q5Slope_S00` | 145.72 | 1,831.5 | `Nli.Masters.Shards` | 0.27 | 0.15 |
| 7 | `Kepler.Nli.Certs.Backport3.W0.Cert181212899S4` | 138.49 | 743.2 | `Nli.Certs.Backport3` | 0.07 | 0.53 |
| 8 | `Kepler.Nli.Certs.Has140.Cert001` | 132.16 | 1,049.1 | `Nli.Certs.Has140` | 0.52 | 0.19 |
| 9 | `Kepler.Nli.Masters.Shards.TM1_Q5Slope_S01` | 130.03 | 1,798.5 | `Nli.Masters.Shards` | 0.24 | 0.13 |
| 10 | `Kepler.Nli.Certs.RestCompact.CloseW0B` | 127.35 | 2,601.2 | `Nli.Certs.RestCompact` | 0.12 | 9.23 |
| 11 | `Kepler.Nli.Masters.Shards.TM1_Q5Slope_S02` | 127.14 | 1,832.0 | `Nli.Masters.Shards` | 0.22 | 0.12 |
| 12 | `Kepler.Nli.Certs.Has140.Cert000` | 120.51 | 1,112.9 | `Nli.Certs.Has140` | 0.46 | 0.17 |
| 13 | `Kepler.Nli.Certs.Backport3.W0.Cert3862621143Side` | 119.28 | 873.2 | `Nli.Certs.Backport3` | 0.06 | 0.38 |
| 14 | `Kepler.Nli.Certs.Backport3.W0.Cert181212899S0` | 116.31 | 693.8 | `Nli.Certs.Backport3` | 0.07 | 0.51 |
| 15 | `Kepler.Nli.Masters.Shards.RM5_M1_D3_S00` | 115.60 | 1,604.8 | `Nli.Masters.Shards` | 0.25 | 0.16 |
| 16 | `Kepler.Nli.Certs.T11Direct.Close9563d` | 115.48 | 2,832.8 | `Nli.Certs.T11Direct` | 0.02 | 7.46 |
| 17 | `Kepler.Nli.Certs.Backport3.W0.Cert4667071578` | 113.42 | 735.4 | `Nli.Certs.Backport3` | 0.06 | 0.33 |
| 18 | `Kepler.Nli.Certs.Tier1Diet.IntervalPolyClose` | 108.21 | 2,063.1 | `Nli.Certs.Tier1Diet` | 0.11 | 9.50 |
| 19 | `Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7863247282_fermat_5d_y56_S11` | 100.59 | 1,196.7 | `Nli.Certs.LpCompact` | 0.44 | 0.21 |
| 20 | `Kepler.Nli.Masters.Shards.TM1_3D_P3D_S00` | 100.25 | 1,182.9 | `Nli.Masters.Shards` | 0.34 | 0.20 |
| 21 | `Kepler.Nli.Masters.Shards.RM2_5400b_G3fH` | 99.73 | 1,374.6 | `Nli.Masters.Shards` | 0.06 | 0.45 |
| 22 | `Kepler.Nli.Certs.Has140.Cert002` | 98.84 | 1,051.5 | `Nli.Certs.Has140` | 0.40 | 0.16 |
| 23 | `Kepler.Nli.Masters.RM1_RestQ6` | 97.82 | 2,914.5 | `Nli.Masters` | 0.03 | 2.19 |
| 24 | `Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_5d_y6le226` | 97.57 | 1,020.0 | `Nli.Certs.LpCompact` | 0.12 | 0.36 |
| 25 | `Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_1085358243_cos_elim_S4` | 95.57 | 1,045.0 | `Nli.Certs.LpCompact` | 0.08 | 0.74 |
| 26 | `Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_9414951439_cos_elim` | 94.06 | 1,052.0 | `Nli.Certs.LpCompact` | 0.12 | 1.06 |
| 27 | `Kepler.Nli.Engines.FermatPoly.Sound` | 89.53 | 2,279.0 | `Nli.Engines` | 0.10 | 20.34 |
| 28 | `Kepler.Nli.Engines.RestCompact.Gamma3fSound` | 88.45 | 2,963.2 | `Nli.Engines` | 0.23 | 9.04 |
| 29 | `Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_2763799127_cos_elim_S2` | 87.28 | 979.0 | `Nli.Certs.LpCompact` | 0.08 | 0.74 |
| 30 | `Kepler.Text.Local.PentHexDirect.CertSoundAnalytic56` | 83.72 | 2,126.6 | `Text.Local.PentHexDirect` | 0.14 | 14.06 |

## 5. Top-20 Highest-RSS Individual Modules

| # | Module | `peak_rss_mib` | `peak_rss_gib` | `wall_s` | `family` |
|---:|---|---:|---:|---:|---|
| 1 | `Kepler.Nli.Certs.Tier1Diet.Lp989Shard02` | 6,841.0 | 6.68 | 28.38 | `Nli.Certs.Tier1Diet` |
| 2 | `Kepler.Nli.Certs.Tier1Diet.Lp989Shard04` | 6,527.3 | 6.37 | 26.79 | `Nli.Certs.Tier1Diet` |
| 3 | `Kepler.Nli.Certs.TskCell3.Shards.Cell3Certs` | 4,913.3 | 4.80 | 81.09 | `Nli.Certs.TskCell3` |
| 4 | `Kepler.Nli.Certs.Tier1Diet.Lp989Shard01` | 4,635.0 | 4.53 | 17.82 | `Nli.Certs.Tier1Diet` |
| 5 | `Kepler.Nli.Engines.BernPoly.Taud969` | 4,199.0 | 4.10 | 190.19 | `Nli.Engines` |
| 6 | `Kepler.Nli.Certs.Tier1Diet.Lp989Shard00` | 3,702.4 | 3.62 | 14.89 | `Nli.Certs.Tier1Diet` |
| 7 | `Kepler.Nli.Certs.Tier1Diet.L2Omk.OmkCert` | 3,433.9 | 3.35 | 61.20 | `Nli.Certs.Tier1Diet` |
| 8 | `Kepler.Nli.Engines.BernPoly.Taud660` | 3,254.1 | 3.18 | 24.25 | `Nli.Engines` |
| 9 | `Kepler.Nli.Certs.RestCompact.CloseW0C1` | 3,165.2 | 3.09 | 73.90 | `Nli.Certs.RestCompact` |
| 10 | `Kepler.Nli.Certs.Has140.Has140Align` | 3,162.4 | 3.09 | 23.72 | `Nli.Certs.Has140` |
| 11 | `Kepler.Nli.Certs.LpCompact.CloseW1Tagged` | 3,112.9 | 3.04 | 18.36 | `Nli.Certs.LpCompact` |
| 12 | `Kepler.Graphs.StaticPeel.JordanPeel` | 3,075.8 | 3.00 | 75.43 | `Graphs.StaticPeel` |
| 13 | `Kepler.Nli.Certs.RestCompact.CloseW1A` | 2,974.8 | 2.91 | 83.25 | `Nli.Certs.RestCompact` |
| 14 | `Kepler.Nli.Masters.RM2_RestHQB0` | 2,966.2 | 2.90 | 150.44 | `Nli.Masters` |
| 15 | `Kepler.Nli.Engines.RestCompact.Gamma3fSound` | 2,963.2 | 2.89 | 88.45 | `Nli.Engines` |
| 16 | `Kepler.Nli.Masters.RM1_RestQ6` | 2,914.5 | 2.85 | 97.82 | `Nli.Masters` |
| 17 | `Kepler.Nli.Certs.RestCompact.CloseW1BPartE` | 2,914.4 | 2.85 | 60.73 | `Nli.Certs.RestCompact` |
| 18 | `Kepler.Nli.Engines.LpCompact.BridgesFold` | 2,897.6 | 2.83 | 13.85 | `Nli.Engines` |
| 19 | `Kepler.Nli.Engines.BernPoly.GroupALP` | 2,860.3 | 2.79 | 31.13 | `Nli.Engines` |
| 20 | `Kepler.Nli.Certs.OxCompact.Masters.MasterM4` | 2,857.3 | 2.79 | 27.74 | `Nli.Certs.OxCompact` |

## 6. Concrete Candidate Targets for an Optional Post-`v4.37.0` Micro-Optimization Round

Overall, `v4.37.0` cold-build performance is already remarkably fast (**13.51 CPU·h total**, **2h 51m wall clock** on 5 slots). However, the Pareto & RSS telemetry reveals **four high-ROI, surgical micro-optimization targets** if one more polish round is desired:

1. **Peak-RSS Outlier Regression (`> 3.5 GiB` under `v4.37.0` — 6 modules)**:
   - `Kepler.Nli.Certs.Tier1Diet.Lp989Shard{02,04,01,00}` (**6.68 / 6.37 / 4.53 / 3.62 GiB**), `Kepler.Nli.Certs.TskCell3.Shards.Cell3Certs` (**4.80 GiB**, 81s), and `Kepler.Nli.Engines.BernPoly.Taud969` (**4.10 GiB**, 190.2s).
   - These 6 modules are the ONLY files in the entire 2,848-module repo exceeding `3.5 GiB` RSS (every other module is `<= 3.35 GiB`, and 2,836/2,848 are `< 3.0 GiB`). Splitting `Lp989Shard{00..04}` into 2× finer shards (or switching their heavy `decide` blocks to kernel-compiled `of_decide_eq_true` with smaller batch sizes) and sharding `Cell3Certs` / `Taud969` would drop the global single-file RSS ceiling from **6.68 GiB back below 3.0 GiB**, making 16 GiB laptops completely safe at 4–5 concurrent workers.
2. **Single-File Wall-Time Tail (Top-6 slowest = `1,064 s` = `0.30 CPU·h` across just 6 files)**:
   - `Kepler.Nli.Banks.Rest.Nli8673686234` (**229.4s**, `18.44 MiB` `.private` — #1 slowest file in the repo).
   - `Kepler.Nli.Engines.BernPoly.Taud969` (**190.2s**, `4.10 GiB` RSS — #2 slowest & #5 RSS).
   - `Kepler.Nli.Masters.Shards.{RM3b_Bands, TM1_SecB, TM1_Q5Slope_S00..S02}` + `Kepler.Nli.Masters.RM2_RestHQB0` (**901.6 s = 0.250 CPU·h** combined across 6 files).
3. **Top Bulk-CPU Families (`Nli.Certs.LpCompact` 1.923 CPU·h + `Graphs.StaticCert.{Pent,Quad,Hex}` 3.252 CPU·h)**:
   - `Graphs.StaticCert.{Pent,Quad,Hex}` (`524` modules, `3.252 CPU·h` = `24.1%` of total build): pure-kernel graph peel replay; already heavily optimized in A2 Wave 1, further speedup would require algorithmic kernel change (e.g. bitset/packed-array adjacency or `UInt64` hash-consing).
   - `Nli.Certs.LpCompact` (`249` modules, `1.923 CPU·h` = `14.2%`): dominated by `cos_elim` & `fermat_5d` shards (`W1`/`W3`); medium effort for ~0.5–0.8 CPU·h gain.
   - `Nli.Certs.{RestCompact, T11Direct, OxCompact}` (`501` modules, `2.808 CPU·h` = `20.8%`): already migrated to `FlatCoreV2` / compact kernels; well balanced.
4. **Recommendation**:
   - **CPU·h** (`13.51 CPU·h`, `2h51m` on 5 slots) is already at the point of diminishing returns across 51 well-balanced families — no large refactor is needed.
   - **Only targeted RSS hygiene** on the 6 modules `> 3.5 GiB` (`Lp989Shard{00,01,02,04}`, `Cell3Certs`, `Taud969`) plus optional split/speedup of `Nli8673686234` (229s) offers high ROI with minimal churn.
