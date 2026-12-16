# Delivery Report — `kepler2-b3-hexpent-noncomputable-w1`

**Mission**: Apply `B3` `noncomputable def` Certificate Diet to `StaticCert` **Hex (`417` files)** + **Pent (`947` files)** on base `HEAD = b3aebeddf` (strictly disjoint from `TriCert*`, `QuadCert*`, `DenseCore/`, `ArchiveData/`, `Kepler/Nli/`, and `Kepler/Text/`).

---

## 1. Executive Summary

- **STATUS: COMPLETE — 100% TRUE STANDARD THREE (`[propext, Classical.choice, Quot.sound]`), 0 ERRORS, 0 WARNINGS.**
- **Total `.olean` Diet (`HexCert + PentCert`, 1,364 files)**:
  - **Before**: `6,157.53 MiB` (**`6.013 GiB`**)
  - **After**: `434.87 MiB` (**`0.425 GiB`**)
  - **Net Savings**: **`−5,722.66 MiB` (`−5.589 GiB`, `14.16×` smaller)**
    - `HexCert` (`417` files): `1,759.65 MiB` (`1.718 GiB`) → **`132.27 MiB` (`0.129 GiB`)** (`−1.589 GiB`, **`13.30×` smaller**)
    - `PentCert` (`947` files): `4,397.89 MiB` (`4.295 GiB`) → **`302.60 MiB` (`0.296 GiB`)** (`−3.999 GiB`, **`14.53×` smaller**)
- **Generator Change (`codegen/static_peel/gen_static_peel_cert.cc`)**: Exact 3-line `+3/-3` `B3` change (`noncomputable def r<i>`, `noncomputable def seeds_<i>`, `private noncomputable def words_<i>`). `codegen/static_peel/gen_arch_trees.py` already emitted `noncomputable def` (`HexCertArchTree.olean = 1.42 MiB`, `PentCertArchTreeSub0..7.olean = 1.4 MiB` each) and was left untouched.
- **Exact Reproducibility**: Diffing all `1,364` regenerated `.lean` files against `HEAD = b3aebeddf` confirmed **0 unexpected diffs** (`HexCert`: 15 identical + 402 `noncomputable`-only diffs; `PentCert`: 36 identical + 911 `noncomputable`-only diffs).
  - Exact generator flags reproduced:
    - Hex: `--family hex --archive lean/Kepler/Graphs/ArchiveData/Hex.lean --max-thm-words 500 --max-shard-words 4000`
    - Pent: `--family pent --archive lean/Kepler/Graphs/ArchiveData/Pent.lean --max-thm-words 500 --max-shard-words 4500`

---

## 2. Before vs After `.olean` Size Table

### 2.1 `HexCert` (`417` files)

| Category | Files | Before (MiB) | After (MiB) | Saved (MiB) | Ratio |
|---|---:|---:|---:|---:|---:|
| `HexCertArchToList` | 1 | 0.01 | 0.01 | 0.00 | 1.00× |
| `HexCertArchTree` | 1 | 1.42 | 1.42 | 0.00 | 1.00× |
| `HexCertChain*` | 13 | 19.92 | 19.92 | 0.00 | 1.00× |
| `HexCertRoots*` | 22 | 139.89 | 9.61 | 130.28 | **14.55×** |
| `HexCertShard*` | 380 | 1,598.41 | 101.31 | 1,497.10 | **15.78×** |
| **`HexCert` Total** | **417** | **1,759.65 (1.718 GiB)** | **132.27 (0.129 GiB)** | **1,627.38 (1.589 GiB)** | **13.30×** |

### 2.2 `PentCert` (`947` files)

| Category | Files | Before (MiB) | After (MiB) | Saved (MiB) | Ratio |
|---|---:|---:|---:|---:|---:|
| `PentCertArchToList` | 1 | 0.01 | 0.01 | 0.00 | 1.00× |
| `PentCertArchTree*` | 9 | 11.14 | 11.14 | 0.00 | 1.00× |
| `PentCertChain*` | 26 | 39.45 | 39.45 | 0.00 | 1.00× |
| `PentCertRoots*` | 43 | 276.36 | 18.91 | 257.45 | **14.61×** |
| `PentCertShard*` | 868 | 4,070.93 | 233.09 | 3,837.84 | **17.47×** |
| **`PentCert` Total** | **947** | **4,397.89 (4.295 GiB)** | **302.60 (0.296 GiB)** | **4,095.29 (3.999 GiB)** | **14.53×** |

### 2.3 Combined Total (`HexCert + PentCert`)

| Family | Files | Before | After | Saved | Shrink Ratio |
|---|---:|---:|---:|---:|---:|
| `HexCert` | 417 | 1,759.65 MiB (1.718 GiB) | 132.27 MiB (0.129 GiB) | 1,627.38 MiB (1.589 GiB) | 13.30× |
| `PentCert` | 947 | 4,397.89 MiB (4.295 GiB) | 302.60 MiB (0.296 GiB) | 4,095.29 MiB (3.999 GiB) | 14.53× |
| **TOTAL** | **1,364** | **6,157.53 MiB (6.013 GiB)** | **434.87 MiB (0.425 GiB)** | **5,722.66 MiB (5.589 GiB)** | **14.16×** |

---

## 3. Compilation Metrics (CPU Time, Peak RSS, Downstream Bridges)

All compilations used single-file `nice -n 19 lean --threads=1` guarded by atomic `/tmp/lean_slot{1..5}.d` locks, `kern.memorystatus_vm_pressure_level < 2`, and zero-Mathlib `core_pool` for all Roots & Shards.

| Phase | Compiled Modules | Errors | Warnings | Total CPU (`user+sys`) | Peak RSS |
|---|---:|---:|---:|---:|---:|
| `HexCert` (`22 Roots + 380 Shards + 13 Chains`) | 415 | 0 | 0 | `7,439.1 s` (**`2.066 CPU·h`**) | `4.783 GiB` |
| `PentCert` (`43 Roots + 868 Shards + 26 Chains`) | 937 | 0 | 0 | `18,172.1 s` (**`5.048 CPU·h`**) | `4.863 GiB` |
| Downstream Bridges (`HexClassification`, `PentClassification`, `AllClassification`, `StaticCapstoneBridge`, `Assembly`, `Final`) | 6 | 0 | 0 | `24.7 s` (`0.007 CPU·h`) | `7.302 GiB` (`Assembly`) |
| **Grand Total** | **1,358** | **0** | **0** | **`25,635.9 s` (`7.121 CPU·h`)** | **`4.863 GiB` (certs) / `7.302 GiB` (`Assembly`)** |

Downstream build breakdown (`logs/downstream_metrics.tsv`):
- `Kepler.Text.Tame.Static.HexClassification`: `1.77s` real, `rc=0`, `0` warnings, `52,536 B` `.olean`
- `Kepler.Text.Tame.Static.PentClassification`: `1.49s` real, `rc=0`, `0` warnings, `42,072 B` `.olean`
- `Kepler.Text.Tame.Static.AllClassification`: `3.15s` real, `rc=0`, `0` warnings, `106,904 B` `.olean`
- `Kepler.Graphs.StaticPeel.StaticCapstoneBridge`: `16.96s` real, `rc=0`, `0` warnings, `1,080,632 B` `.olean`
- `Kepler.Assembly`: `7.58s` real, `rc=0`, `0` warnings, `71,640 B` `.olean`
- `Kepler.Final`: `5.30s` real, `rc=0`, `0` warnings, `25,880 B` `.olean`

---

## 4. Verbatim `#print axioms` Verification

### 4.1 `lean/scripts/AxiomAudit.lean` (`5/5` True Standard Three)

```text
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.2 Direct `HexCert` / `PentCert` / `AllClassification` Probe (`5/5` True Standard Three)

```text
'Kepler.Graphs.StaticCert.HexCert.certified_hex_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Graphs.StaticCert.PentCert.certified_pent_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Tame.Static.static_tame_classification_hex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Tame.Static.static_tame_classification_pent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Tame.Static.static_tame_classification_all_archive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 5. Static Gates & Hygiene Audits

- `shasum -a 256 -c codegen/static_peel/manifest_hex_static_s7.sha256`: **417 / 417 OK**
- `shasum -a 256 -c codegen/static_peel/manifest_pent_static_s7.sha256`: **947 / 947 OK**
- `python3 scripts/check_codegen.py`: **CHECK-CODEGEN PASS (0 failures, 48 families registered)**
- `python3 scripts/check_acceptance_targets.py`: **CHECK PASS (0 FAIL)**
- `git apply --check patch.diff` against main repo: **PASS**
- Anti-cheat & hygiene audit across all `1,364` `.lean` files + `gen_static_peel_cert.cc`: **0 violations** (`0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0` stray `-/`, `0` hardcoded local paths)
- Symlinks in workspace & snapshot: **0**
- Main repo `git status --short`: **empty (100% read-only untouched)**

---

## 6. Snapshot Contents & Landing Notes

Archived in `~/c17_backup/lane_snapshots/kepler2-b3-hexpent-noncomputable-w1/`:
- `DELIVERY.md` — this report
- `patch.diff` — clean unified diff (`a/... b/...`) covering `codegen/static_peel/gen_static_peel_cert.cc` (+3/-3 lines), `manifest_hex_static_s7.sha256`, and `manifest_pent_static_s7.sha256`
- `generated_lean.tar.gz` (`8.3 MiB`) — all `1,364` regenerated gitignored `lean/Kepler/Graphs/StaticCert/{HexCert,PentCert}*.lean` files
- `oleans.tar.gz` (`128 MiB`) — ONLY `Kepler/Graphs/StaticCert/{HexCert,PentCert}*.olean` (`1,364`), `Kepler/Text/Tame/Static/{Hex,Pent,All}Classification.olean` (`3`), and `Kepler/Graphs/StaticPeel/*.olean` (`3`) — strictly excludes `Assembly.olean`, `Final.olean`, `TextCapstone.olean`, `TriCert*`, `QuadCert*`, `DenseCore`, `Nli`
- `logs/` — `Hex_metrics.tsv`, `Pent_metrics.tsv`, `downstream_metrics.tsv`, `smoke_test.tsv`, `axiom_audit.log`, `probe_hexpent_axioms.log`, `manifest_hex_check.log`, `manifest_pent_check.log`, `check_codegen.log`, `check_acceptance_targets.log`
- `SHA256SUMS` — full checksum manifest (`0` symlinks)

> **Landing Note with Companion Lane `kepler2-b3-noncomputable-diet-w1`**: Both lanes make the exact same 3-line edit to `codegen/static_peel/gen_static_peel_cert.cc` (byte-for-byte identical) and touch strictly disjoint manifest/shard files (`HexCert*` + `PentCert*` here vs `TriCert*` + `QuadCert*` there). After applying both patches and unpacking both `generated_lean.tar.gz` + `oleans.tar.gz` archives into the main repo, recompile `Kepler.Text.Tame.Static.AllClassification`, `Kepler.Graphs.StaticPeel.StaticCapstoneBridge`, `Kepler.Assembly`, and `Kepler.Final` (~30s total) and re-run `lean/scripts/AxiomAudit.lean`.
