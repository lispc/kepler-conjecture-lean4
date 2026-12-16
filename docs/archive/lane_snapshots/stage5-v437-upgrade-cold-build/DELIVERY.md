# Delivery — Stage 5 Formal `Lean + Mathlib v4.37.0` Upgrade & Full Cold-Build Telemetry (`stage5-v437-upgrade-cold-build`)

- **Base Commit**: `d8c55db5e17c2c075104b0042e41f21d1a35d524` (main repo untouched, 100% read-only)
- **Isolated Workspace (kept intact for orchestrator fast-sync)**: `/tmp/stage5-v437-upgrade/` (`0` symlinks; full freshly built `v4.37.0` `lean/.lake` ready)
- **Snapshot Directory**: `~/c17_backup/lane_snapshots/stage5-v437-upgrade-cold-build/` (`0` symlinks)
  - `patch.diff` (`git apply --check` on main `HEAD` = `rc 0`; `git apply --check --reverse` on isolated workspace = `rc 0`)
  - `v437_cold_build.tsv` (exact `2,848` deduplicated `rc = 0` rows in `Kepler.Spec` closure)
  - `v437_pareto_report.md` (complete grand total, pillar & 51-family breakdown, Top-30 slowest, Top-20 peak RSS, candidate micro-optimization targets)
  - `DELIVERY.md` (this file)

---

## 1. `v4.37.0` Toolchain & Compatibility Delta Summary

Only **9 files changed (`+45 / -65` lines)** across the entire repository — **3 manifest/toolchain files** and **6 minimal Lean source files (`+10 / -10` lines total)**, with **zero theorem statement changes**, **zero shard/codegen edits**, **zero new trust tokens**, and **zero closure delta (`2,847` Final / `2,848` Spec)**:

1. `lean/lean-toolchain`: `leanprover/lean4:v4.36.0` → `leanprover/lean4:v4.37.0`.
2. `lean/lakefile.toml`: `mathlib` `rev = "v4.36.0"` → `rev = "v4.37.0"`.
3. `lean/lake-manifest.json`: refreshed via `lake update` (`mathlib` pinned to `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`; prebuilt `v4.37.0` cache hydrated cleanly with 9,211 files after purging stale `v4.36.0` package `.lake/build` directories).
4. `lean/Kepler/LP/Model/RealSem.lean` (`+1/-1`): `Mathlib.Data.Real.Archimedean` → `Mathlib.Algebra.Order.Archimedean.Real.Basic` (only moved Mathlib import across all 2,848 modules).
5. `lean/Kepler/Text/Hypermap/Quotient.lean` (`+1/-1`): `mul_inv_rev _ _` → `(mul_inv_rev _ _).symm` at line 823.
6. `lean/Kepler/Nli/Engines/OxCompact/Partial2.lean` (`+3/-3`): `ContinuousLinearMap.add_apply` / `ContinuousLinearMap.smul_apply` → `add_apply` / `smul_apply` (unified `IsAddApply` / `IsSMulApply` lemmas in Mathlib `v4.37.0`).
7. `lean/Kepler/Nli/Certs/T11Direct/K2Flat56Arith.lean` (`+3/-3`): same `add_apply` / `smul_apply` update.
8. `lean/Kepler/Text/Local/TameLp/ListHypermap.lean` (`+1/-1`): `List.find?_congr hpred` → `List.find?_congr rfl hpred` (Lean `v4.37.0` `List.find?_congr` takes an explicit list equality argument).
9. `lean/Kepler/LP/M25/Fleet/M25PathStateSound.lean` (`+1/-1`): `List.find?_congr (fun l _ => ?_)` → `List.find?_congr rfl (fun l _ => ?_)`.

---

## 2. Full Cold-Build Summary (`v4.37.0`, `2,848 / 2,848` Modules `rc = 0`)

- **Sum of per-module `wall_s`**: `48,640.78 s` = **`13.511 CPU·h`**
- **Sum of `user_s + sys_s`**: `49,460.90 s` = **`13.739 CPU·h`** (`13.101 h` user + `0.638 h` sys)
- **Actual 5-slot wall-clock time**: `10,260.9 s` = **`2.850 h` (`2h 51m 01s`)** across incremental phases (`4.74×` average efficiency on 5 slots)
- **Global Peak Single-File RSS**: **`6,841.00 MiB` (`6.681 GiB`)** on `Kepler.Nli.Certs.Tier1Diet.Lp989Shard02` (only 6/2,848 modules exceed 3.5 GiB; 2,836/2,848 are `< 3.0 GiB`)
- **Total `.olean`**: **`530.05 MiB`** (`0.518 GiB`); **Total `.olean.private`**: **`2,714.67 MiB`** (`2.651 GiB`)
- Full breakdown, Top-30 slowest, Top-20 peak RSS, and micro-opt candidates are in `v437_pareto_report.md` and `v437_cold_build.tsv`.

---

## 3. Verbatim Verification Outputs (`Lean + Mathlib v4.37.0`)

### 3.1 `lean/scripts/AxiomAudit.lean` (5/5 True Standard Three, `rc = 0`)
```text
=== AxiomAudit rc=0 ===
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.2 `lean/Kepler/Spec.lean` (4/4 True Standard Three, `rc = 0`)
```text
=== Kepler.Spec rc=0 ===
'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.3 `v4.37.0` Bare C++ `leanchecker` 5-Root Smoke Test (5/5 `rc = 0`)
```text
Kepler.Text.Capstone         rc=0 wall=3.86s user=0.54s sys=2.24s peak_rss=1381.20MiB
Kepler.Nli.Assembly.Nli      rc=0 wall=3.00s user=0.76s sys=2.22s peak_rss=1664.50MiB
Kepler.Assembly              rc=0 wall=2.97s user=0.60s sys=2.36s peak_rss=1753.91MiB
Kepler.Final                 rc=0 wall=2.99s user=0.59s sys=2.39s peak_rss=1750.92MiB
Kepler.Spec                  rc=0 wall=3.00s user=0.59s sys=2.40s peak_rss=1750.98MiB
```

### 3.4 `python3 scripts/check_antipatterns.py` (`rc = 0`, 0 violations)
```text
=== Kepler Static Antipattern Guard (708 tracked lean/Kepler/**/*.lean files) ===
[PASS] Zero forbidden trust tokens (sorry/admit/native_decide/axiom/unsafe/implemented_by/@[extern): 0 violations
[PASS] Zero stray `-/` inside line comments or string literals: 0 violations
[PASS] No new proof blocks with >=3 `all_goals`: 0 violations (grandfathered baseline: 15 blocks across 10 files)
[PASS] No new large computable list defs (>=80L without `noncomputable def`): 0 violations (grandfathered baseline: 2 archive files)
[PASS] No new tracked files > 2,000 LOC: 0 violations (grandfathered baseline: 6 / 6 files)
[PASS] Zero author-local paths in lean/Kepler, codegen, and live scripts: 0 violations

ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)
rc=0
```

### 3.5 `python3 scripts/check_acceptance_targets.py` (`rc = 0`, 0 FAIL)
```text
[PASS] lakefile 存在 roots 含 Kepler.Final 的 lean_lib（KeplerAcceptance） —— KeplerAcceptance
[PASS] defaultTargets == ["KeplerText"]（4.36 Text-only 默认） —— 当前 = ['KeplerText']
[PASS] Text-only target 名为 KeplerText 且 roots = [Kepler.Text.Capstone] —— 当前 = [{'name': 'KeplerText', 'roots': ['Kepler.Text.Capstone']}]
[PASS] 验收 target 名为 KeplerAcceptance —— 当前 = ['KeplerAcceptance']
[PASS] Spec target 名为 KeplerSpec 且 roots = [Kepler.Spec] —— 当前 = [{'name': 'KeplerSpec', 'roots': ['Kepler.Spec']}]
[PASS] KeplerLegacyRoots 与 Kepler/LP/Legacy/ 已完全退役（零 legacy 根） —— legacy_lib=0, legacy_dir_exists=False
[PASS] lean/Kepler/Final.lean 存在
[PASS] Final.lean 含根定理 #print axioms 探针 —— the_kepler_conjecture_e2e
[PASS] AGENTS.md §5 注明验收 root = Kepler.Final
[PASS] docs/tools.md §4 注明验收 root = Kepler.Final
[PASS] Makefile 注明验收 root = Kepler.Final
[PASS] Makefile build/check/reprove 为闸门（exit 1）
[PASS] Makefile 保留 legacy-unsafe 考古入口且含「禁止全树构建」
[PASS] Makefile 不再含 rm -rf（禁止清空 .lake/build）
[PASS] Makefile 已删除 reprove-legacy-unsafe 目标
[PASS] build-legacy-unsafe 明示只构建 defaultTargets（非 legacy 全树）
[PASS] Makefile 仅允许一条裸 lake build（legacy-unsafe 的 defaultTargets 语义） —— 当前 = ['cd lean && lake build']
[PASS] Makefile 无显式 lake build <target>（不得点名 legacy/验收 lib）
[PASS] ci.yml 不再包含 lake build
[PASS] ci.yml 仅 workflow_dispatch 触发
[PASS] AxiomAudit.lean 含根面探针 —— /tmp/stage5-v437-upgrade/lean/scripts/AxiomAudit.lean
[PASS] import 图中存在模块 Kepler.Final
[PASS] import 图中存在模块 Kepler.Spec
[PASS] Kepler.Final import 闭包规模 == 2847 模块（v4.36.0 + 5-pillar） —— closure = 2847, missing = 0
[PASS] Kepler.Spec import 闭包规模 == 2848 模块（v4.36.0 + 5-pillar） —— closure = 2848, missing = 0
[PASS] Kepler.Final 闭包零顶层裸模块（0 legacy root） —— bare = []
[PASS] Kepler.Final 不在 defaultTargets（KeplerText/Kepler.Text.Capstone）闭包内 —— default build ≠ 验收 —— default closure = 685, Final closure = 2847
CHECK PASS（0 条 FAIL）
rc=0
```

### 3.6 `python3 scripts/materialize_certs.py --all --verify-only` (`rc = 0`, 100% SHA-256 OK)
```text
=== SHA-256 Manifest Verification (24 families, scope: ALL manifest entries) ===
[PASS] graphs_static_peel_s7        170/170 OK  (codegen/static_peel/manifest_tri_quad_static_s7.sha256)
[PASS] graphs_static_peel_hex_s7    119/119 OK  (codegen/static_peel/manifest_hex_static_s7.sha256)
[PASS] graphs_static_peel_pent_s7   240/240 OK  (codegen/static_peel/manifest_pent_static_s7.sha256)
[PASS] lp_densecore_s7              282/282 OK  (codegen/lp_densecore/manifest_dense_s7.sha256)
[PASS] nli_has140                   18/18 OK  (codegen/nli_has140/manifest_has140.sha256)
[PASS] nli_has140_has1              15/15 OK  (codegen/nli_has140/manifest_has140_has1.sha256)
[PASS] nli_t11_direct               122/122 OK  (codegen/nli_t11_direct/manifest_t11_direct.sha256)
[PASS] nli_ox_4masters              151/151 OK  (codegen/nli_ox_4masters/manifest_ox_4masters.sha256)
[PASS] nli_tier1_diet               72/72 OK  (codegen/nli_tier1_diet/manifest_tier1_diet.sha256)
[PASS] nli_tier1_w64b5b             47/47 OK  (codegen/nli_tier1_w64b5b/manifest_tier1_w64b5b.sha256)
[PASS] nli_masters_rest_t11         83/83 OK  (codegen/nli_masters/manifest_nli_masters.sha256)
[PASS] nli_backport3                17/17 OK  (codegen/nli_backport3/manifest_backport3.sha256)
[PASS] nli_tsk_cell3                26/26 OK  (codegen/nli_tsk_cell3/manifest_tsk_cell3.sha256)
[PASS] nli_lp_w1                    52/52 OK  (codegen/nli_lp_compact/manifest_lp_w1.sha256)
[PASS] nli_lp_w2                    78/78 OK  (codegen/nli_lp_compact/manifest_lp_w2.sha256)
[PASS] nli_lp_w3                    49/49 OK  (codegen/nli_lp_compact/manifest_lp_w3.sha256)
[PASS] nli_lp_fermat_r3             21/21 OK  (codegen/nli_lp_compact/manifest_lp_r3.sha256)
[PASS] nli_lp_fermat_nextwave       3/3 OK  (codegen/nli_lp_compact/manifest_lp_nextwave.sha256)
[PASS] nli_lp_w3_7863_fermat        2/2 OK  (codegen/nli_lp_compact/manifest_lp_w3_7863_fermat.sha256)
[PASS] nli_lp_w3_7863_flat56        19/19 OK  (codegen/nli_lp_compact/manifest_lp_w3_7863_flat56.sha256)
[PASS] nli_rest_compact             153/153 OK  (codegen/nli_rest_compact/manifest_rest_all36.sha256)
[PASS] nli_rest_fhb_m0              26/26 OK  (codegen/nli_rest_compact/manifest_fhb_m0.sha256)
[PASS] local_quad_direct            90/90 OK  (codegen/quad_direct/manifest_quad_direct.sha256)
[PASS] penthex_direct               315/315 OK  (codegen/penthex_direct/manifest_penthex_direct.sha256)

MATERIALIZE/VERIFY PASS: 2170/2170 files verified 100% SHA-256 OK across 24 families (0 skipped, 0.1s)
rc=0
```

### 3.7 Symlink & Patch Hygiene Checks
- `find /tmp/stage5-v437-upgrade -type l | wc -l` = **`0`**
- `find /tmp/stage5-v437-upgrade/lean/.lake -type l | wc -l` = **`0`**
- `find ~/c17_backup/lane_snapshots/stage5-v437-upgrade-cold-build -type l | wc -l` = **`0`**
- `git -C ~/repos/kepler-conjecture-lean4 apply --check patch.diff` = **`rc 0`**
- `git -C /tmp/stage5-v437-upgrade apply --check --reverse patch.diff` = **`rc 0`**
- Main repo `~/repos/kepler-conjecture-lean4` remained 100% untouched.
