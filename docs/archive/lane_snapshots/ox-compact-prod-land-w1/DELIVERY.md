# `ox-compact-prod-land-w1` — Production Zero-Mathlib `OxCompact` Engine + `Oxn2_i44` Replacement Delivery

- **Lane**: `ox-compact-prod-land-w1`
- **Date**: 2026-12-10
- **Toolchain**: Lean 4.32.2 (`--threads=1`, strict 5-slot `/tmp/lean_slot{1..5}.d` guard, `lean ≤ 5 ∧ RSS ≤ 24 GB ∧ pressure < 2`)
- **Trust Status**: **Pure Standard Three** (`[propext, Classical.choice, Quot.sound]`), **0 `sorryAx`**, **0 `axiom`**, **0 `admit`**, **0 `native_decide`**, **0 symlinks**, **0 edits** to `~/repos/kepler-conjecture-lean4`.

---

## 1. Executive Summary & Apples-to-Apples Benchmarks

### 1.1 Zero-Mathlib `Core / Sound` Split vs Prototype (`ox-compact-emitter-w1`) & Legacy (`Kepler.Text.Oxn2_i44`)

| Metric | Legacy `Kepler.Text.Oxn2_i44` | Prototype `Oxn2_i44Compact` (Mathlib shards) | **Production Zero-Mathlib `Oxn2_i44`** | Improvement vs Prototype / Legacy |
|---|---:|---:|---:|---|
| **Per-debt files** | 197 | 17 | **17** (`Cfg`, `NegCtl`, `Shard00..13`, `Main`) | Same / **11.6× fewer (−180 files)** |
| **Per-debt source lines** | 178,456 | 1,849 | **1,889** *(incl. 4-line codegen headers)* | **94.5× fewer (−176,567 L)** |
| **Per-debt source size** | 14.957 MiB | 0.407 MiB | **0.409 MiB** (428,820 B) | **36.6× smaller** |
| **Per-debt `.olean` size** | 794.723 MiB (833.3 MB) | 2.352 MiB | **2.327 MiB** (2,439,560 B) | **341.5× smaller (−792.4 MiB)** |
| **Shard max RSS (50 L/shard)** | 9.23 GiB | 9.55 GiB | **4.97 GiB** (`4.47–4.97 GiB`; `Shard13` 3.34 GiB) | **−4.58 GiB (−48% RSS!)** |
| **Shard compile time (665 leaves)** | 8,182.4 s (12.30 s/L) | 3,145.36 s real / 2,926.32 s user | **2,574.82 s real / 2,528.54 s user** (**3.87 s/L real, 3.80 s/L user**) | **18.1% faster real / 3.18× faster than legacy** |
| **`Cfg` startup (0 proofs)** | *(part of fixed)* | 5.41 s / 5.21 GiB RSS | **0.26 s real / 0.373 GiB RSS** (0.082 GiB FP) | **20.8× faster, 14.0× lower RSS** |
| **`NegCtl` (5 neg controls)** | 117.5 s (30 files) | 6.06 s / 5.37 GiB RSS | **0.36 s real / 0.400 GiB RSS** (0.107 GiB FP) | **16.8× faster, 13.4× lower RSS** |
| **Fixed non-leaf overhead** | 6,271.2 s (1.742 h) | 55.00 s | **24.73 s real** (`Cfg` 0.26 + `NegCtl` 0.36 + `Main` 24.11) | **2.22× faster / 253.6× faster than legacy** |
| **Total per-debt compile** | 14,453.6 s (**4.015 CPU·h**) | 3,200.36 s (0.889 h) | **2,599.55 s real (0.722 CPU·h) / 2,549.63 s user (0.708 CPU·h)** | **18.8% faster / 5.56× faster than legacy** |
| **Fleet concurrency under 24 GiB** | 2 slots (18.5 GiB) | 2 slots (19.1 GiB) | **4–5 slots (`4 × 4.97 = 19.9 GiB`, `5 × 4.7 = 23.5 GiB`)** | **2×–2.5× fleet throughput unlock** |

### 1.2 Shared One-Time Engine (`lean/Kepler/Nli/Engines/OxCompact/`, compiled ONCE for all 103 debts)

| Module | Heavy Imports? | Lines | `.olean` | Real (s) | User (s) | Max RSS (GiB) | Peak FP (GiB) |
|---|---|---:|---:|---:|---:|---:|---:|
| `Kepler.Nli.Engines.OxCompact.Core` | **NO** (`OxIsland.PackedFastDefs` only; `forbid_heavy_imports=True` PASS) | 601 | 1,154.8 KiB | 1.22 | 0.77 | 0.416 | 0.112 |
| `Kepler.Nli.Engines.OxCompact.CoreSound` | Yes (compiled once) | 1,209 | 5,845.9 KiB | 144.21 | 50.06 | 3.905 | 1.060 |
| `Kepler.Nli.Engines.OxCompact.ShapeBank` | Yes (compiled once) | 1,302 | 6,250.1 KiB | 83.37 | 18.77 | 4.260 | 1.304 |
| **Shared Engine Total** | — | **3,112** | **12.940 MiB** | **228.80** | **69.60** | **4.260 max** | **1.304 max** |

> **Net repository savings on landing `Oxn2_i44` replacement**:
> - Per-debt replacement (`Oxn2_i44` only): **−180 files**, **−176,567 lines**, **−792.40 MiB `.olean`**.
> - Even charging the entire one-time shared 3-file engine to this single landing: **−177 files**, **−173,455 lines**, **−779.46 MiB `.olean`**.

---

## 2. Complete Per-Module Measurements (`Kepler.Nli.OxCompact.Oxn2_i44`)

| Module | Leaves | Lines | `.olean` (KiB) | Real (s) | User (s) | Sys (s) | Max RSS (GiB) | Peak FP (GiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Oxn2_i44.Cfg` *(zero-Mathlib)* | — | 21 | 10.1 | 0.26 | 0.13 | 0.12 | 0.373 | 0.082 |
| `Oxn2_i44.NegCtl` *(zero-Mathlib)* | 5 neg | 49 | 27.3 | 0.36 | 0.23 | 0.13 | 0.400 | 0.107 |
| `Oxn2_i44.Shard00` *(zero-Mathlib)* | 50 | 124 | 117.2 | 196.23 | 192.47 | 2.37 | 4.840 | 4.542 |
| `Oxn2_i44.Shard01` *(zero-Mathlib)* | 50 | 124 | 112.2 | 199.42 | 195.96 | 2.19 | 4.658 | 4.668 |
| `Oxn2_i44.Shard02` *(zero-Mathlib)* | 50 | 124 | 110.5 | 200.92 | 197.53 | 2.17 | 4.836 | 4.693 |
| `Oxn2_i44.Shard03` *(zero-Mathlib)* | 50 | 124 | 114.0 | 204.75 | 200.77 | 2.24 | 4.747 | 4.546 |
| `Oxn2_i44.Shard04` *(zero-Mathlib)* | 50 | 124 | 117.7 | 201.60 | 198.62 | 1.94 | 4.850 | 4.552 |
| `Oxn2_i44.Shard05` *(zero-Mathlib)* | 50 | 124 | 117.7 | 204.29 | 200.25 | 2.18 | 4.930 | 4.632 |
| `Oxn2_i44.Shard06` *(zero-Mathlib)* | 50 | 124 | 117.9 | 202.56 | 199.41 | 1.93 | 4.970 | 4.671 |
| `Oxn2_i44.Shard07` *(zero-Mathlib)* | 50 | 124 | 116.5 | 179.63 | 177.51 | 1.56 | 4.822 | 4.525 |
| `Oxn2_i44.Shard08` *(zero-Mathlib)* | 50 | 124 | 118.8 | 186.24 | 183.42 | 1.74 | 4.698 | 4.399 |
| `Oxn2_i44.Shard09` *(zero-Mathlib)* | 50 | 124 | 118.1 | 191.54 | 187.47 | 2.27 | 4.800 | 4.502 |
| `Oxn2_i44.Shard10` *(zero-Mathlib)* | 50 | 124 | 117.9 | 192.23 | 188.60 | 2.06 | 4.659 | 4.361 |
| `Oxn2_i44.Shard11` *(zero-Mathlib)* | 50 | 124 | 116.2 | 183.31 | 179.86 | 1.98 | 4.572 | 4.274 |
| `Oxn2_i44.Shard12` *(zero-Mathlib)* | 50 | 124 | 112.2 | 177.34 | 173.27 | 2.38 | 4.471 | 4.240 |
| `Oxn2_i44.Shard13` *(zero-Mathlib)* | 15 | 54 | 45.4 | 54.76 | 53.40 | 0.81 | 3.341 | 3.043 |
| `Oxn2_i44.Main` *(imports ShapeBank)* | 925 tree | 153 | 792.7 | 24.11 | 20.73 | 2.67 | 9.444 | 4.889 |
| **Total (`Oxn2_i44`)** | **665c + 260m** | **1,889** | **2,382.4 (2.327 MiB)** | **2,599.55** | **2,549.63** | **30.74** | **4.970 shards / 9.444 Main** | **4.693 shards / 4.889 Main** |

---

## 3. Verbatim `#print axioms` & Governance Gate Output

### 3.1 `logs/verify_axioms.log` (run with legacy `Kepler/Text/Oxn2_i44` deleted from isolated pool, RC=0)
```
'nliOx3q1h_n2_i44_verbatim_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn2_i44.Main.covers_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn2_i44.Main.nliOx3q1h_n2_i44_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Engines.OxCompact.oxDebt_pos_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Engines.OxCompact.pCheckFuseSymK2S_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Engines.OxCompact.oxRootCond_of_checkOxRootB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn2_i44.NegCtl.neg_bad_sqrt' depends on axioms: [propext]
'Kepler.Nli.OxCompact.Oxn2_i44.NegCtl.neg_bad_box' depends on axioms: [propext]
'Kepler.Nli.OxCompact.Oxn2_i44.NegCtl.neg_bad_tree_cut' depends on axioms: [propext]
'Kepler.Nli.OxCompact.Oxn2_i44.NegCtl.neg_bad_mirror_perm' depends on axioms: [propext]
'Kepler.Nli.OxCompact.Oxn2_i44.NegCtl.neg_bad_root' depends on axioms: [propext]
```
`nliOx3q1h_n2_i44_verbatim_check` matches `lean/Kepler/Nli/Assembly/Nli.lean:2865` byte-for-byte.

### 3.2 `logs/check_codegen.log` (`python3 scripts/check_codegen.py`, RC=0)
```
[PASS] codegen/REGISTRY.tsv exists
[PASS] REGISTRY.tsv header schema valid —— 22 families
[PASS] REGISTRY.tsv rows well-formed & unique
[PASS] All registered entry_script paths exist
[PASS] codegen/lib/emit.py static guard selftests
CHECK-CODEGEN PASS (0 failures, 22 families registered)
```
Additionally, `codegen/nli_ox_compact/emit_ox_compact.py` parses all **184/184** `nliOx3q1h_n*` theorems directly from `lean/Kepler/Nli/Assembly/Nli.lean` with zero external `~/c17_backup/` dependencies, and enforces `emit.write_lean_file(..., forbid_heavy_imports=True)` on `Cfg.lean`, `NegCtl.lean`, and all `Shard*.lean`.

---

## 4. Orchestrator Landing Procedure

1. Apply clean additions + 2-line `Nli.lean` rewire + 1-line `REGISTRY.tsv` registration:
   ```bash
   git apply ~/c17_backup/lane_snapshots/ox-compact-prod-land-w1/patch.diff
   ```
   (Verified `git apply --check`: PASS; modifies only `codegen/REGISTRY.tsv` and `lean/Kepler/Nli/Assembly/Nli.lean` lines 174 & 2865; adds `codegen/nli_ox_compact/emit_ox_compact.py`, `lean/Kepler/Nli/Engines/OxCompact/{Core,CoreSound,ShapeBank}.lean`, and `lean/Kepler/Nli/OxCompact/Oxn2_i44/{Cfg,NegCtl,Shard00..13,Main}.lean`.)
2. Remove the 197 legacy `Kepler.Text.Oxn2_i44` files (verified zero remaining references anywhere in `lean/`):
   ```bash
   xargs git rm -q < ~/c17_backup/lane_snapshots/ox-compact-prod-land-w1/obsolete_files.txt
   rm -rf lean/.lake/build/lib/lean/Kepler/Text/Oxn2_i44
   ```
3. Compile under the 5-slot guard in topological order (or copy verified `.olean`s and re-verify):
   `Core` → `CoreSound` → `ShapeBank` → `Oxn2_i44/{Cfg,NegCtl,Shard00..13,Main}` → `Kepler.Nli.Assembly.Nli` → `Kepler.Assembly` → `Kepler.Final`.
4. Run `make check-codegen` and `#print axioms Kepler.the_kepler_conjecture_e2e` (verify identical axiom baseline).

---

## 5. Snapshot Contents (`~/c17_backup/lane_snapshots/ox-compact-prod-land-w1/`, 0 symlinks)

- `DELIVERY.md`: this delivery report
- `patch.diff`: clean unified diff (581.2 KiB, 5,892 lines, dual-sided `a/... b/...` headers, `git apply --check` PASS)
- `obsolete_files.txt`: exact sorted list of 197 legacy `lean/Kepler/Text/Oxn2_i44/*.lean` files to `git rm`
- `logs/`: all 20 per-module `/usr/bin/time -l` compile logs + `verify_axioms.log` + `check_codegen.log`
- `SHA256SUMS`: deterministic SHA-256 checksums of all snapshot files
