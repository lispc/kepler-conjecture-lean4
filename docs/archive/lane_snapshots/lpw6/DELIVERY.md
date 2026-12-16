# DELIVERY — W6 LP 覆盖桥（侦察 + 接口骨架）

日期：2026-10-23。HEAD：`4053ef5a`。工作区：`/tmp/p4p12`。
快照：`~/c17_backup/lane_snapshots/lpw6/`。

## 1. 交付物

| 文件 | 说明 |
|---|---|
| `LPCoverage.lean` | 唯一新增 Lean 文件（267 行）；与 repo 盘上文件逐字节同 |
| `W6_SCOUT.md` | 侦察主报告：(a) 签名对照 (b) S0–S11 子引理表 (c) 第一波 (d) 复用/新定义 (e) 43k/189 边界 (f) 未做声明 |
| `PROGRESS.md` | 时间线（必读材料 → 接口盘点 → 树引理 → 落盘构建 → 探针 → 快照） |
| `build_LPCoverage.log` | `lake build Kepler.Text.LP.LPCoverage` 全量日志 |
| `build_summary.log` | 构建尾部摘要（EXIT=0） |
| `env_lean_LPCoverage.log` | `lake env lean` 迭代日志（1 条 sorry warning） |
| `signature_axioms_probe.log` | `#check`/`#print axioms` 输出 |
| `probe_tree_lemmas.lean` | 树组合引理的独立原型（可独立编译） |
| `scan_git.log` | 禁词扫描 + `git status` + 行数 |
| `MD5SUMS` | 快照全部文件 MD5 |

Repo 内只新增：
`/tmp/p4p12/lean/Kepler/Text/LP/LPCoverage.lean`
（`git status --short` = `?? lean/Kepler/Text/LP/LPCoverage.lean`）。

## 2. 构建与验收

```
cd /tmp/p4p12/lean
export PATH="$HOME/.elan/bin:$PATH"
nice -n 19 lake build Kepler.Text.LP.LPCoverage
# EXIT=0
# ⚠ [10414/10414] Built Kepler.Text.LP.LPCoverage (4.6s)
# Build completed successfully (10414 jobs).
# warning: Kepler/Text/LP/LPCoverage.lean:44:8: declaration uses `sorry`
```

- 单目标、`nice -n 19`、无 `-j`/`-K`；`.lake` 暖，只有本模块重编。
- 新增行禁词扫描（`admit|native_decide|axiom`）：**零命中**。
- `sorry`：**1 处**，位于 `LPCoverage.lean:47`，同一行带
  `-- NEEDS: ...`（顶层债点的三项缺口）。
- 无 `axiom`/`opaque`/`native_decide`；无新增默认闭包/根 import。

## 3. `LPCoverage.lean` 内容清单

### §0 顶层债点（1 处开放占位）

- `lpArchiveCertificatesDebt`：与 `Kepler.Assembly.lpArchiveCertificatesDebt`
  **逐字同陈述**（`#check` 对照见 `signature_axioms_probe.log`），仅
  命名空间不同；带 `-- NEEDS` 记账（HOL `verify_lp_case` 移植 +
  树数据对齐 + id 敏感语义）。

### §1 DFS 终端枚举（真证明，无占位）

- `go_map_fst_aux`（private；`Nat` 强归纳，`sizeOf` 上界）
- `dfsTerminals_map_fst`：`dfsTerminals` 的 `ti` 分量恰为 `0..count-1`
- `dfsTerminals_length`
- `dfsTerminals_fst_nodup`
- `fst_lt_of_mem`
- `exists_mem_of_lt`
- `recordIdAt_dfs`

### §2 注册表覆盖（真证明）

- `LpTreeTerminalCovered` / `LpTreeTerminalCertified` / `LpGraphTreeCertified`
- `lpTreeTerminalCertified_of_coverage`：每树 id 覆盖 + `lpAllInfeas`/
  `lpTerminalBoundAll` ⟹ 每树终端认证
- `lpGraphTreeCertified_of_coverage`
- `mem_lpTerminalBoundIds_of_segments`
- `mem_lpTerminalIds`

### §3 顶层真归约 + 装配（真证明）

- `linearProgrammingResultsOn_iff_perList`（HOL `tame_result_lemma` 镜像）
- `lpArchiveCertificatesDebt_of_coverage`：结论与债点逐字相同，显式前提
  `CertOf`/`hdata`/`hcov`/`hsem`；不弱化结论
- `linearProgrammingResults_of_debt`
- `linearProgrammingResults_of_coverage`

## 4. 公理探针（节选，完整见 `signature_axioms_probe.log`）

```
dfsTerminals_map_fst
  depends on axioms: [propext, Quot.sound]

linearProgrammingResults_of_debt
  depends on axioms: [propext, Classical.choice, Quot.sound]

lpTreeTerminalCertified_of_coverage
  depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]

lpArchiveCertificatesDebt_of_coverage
  depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

说明：后两者的 `sorryAx` **传递自既有 42,889 枚未闭合 bound 叶**
（`lpTerminalBoundAll`）/189 infeas 总量，不是本文件新增占位。纯组合
引理与 `linearProgrammingResults_of_debt` 不含 `sorryAx`。

## 5. 关键结论

1. **W6 可在本机继续**：覆盖组合层已真证；剩余是语义移植，构建面小
   （不需要 20 GB 级单模块构建），但工作量大（~5k–10k Lean 行，
   多波项目）。
2. **覆盖组合层不是瓶颈**：`dfsTerminals` 的 `ti` 枚举、每树 id 覆盖、
   全局 42,889/189 登记表的路由均已真证，且与 43k 叶数据正交。
3. **真正瓶颈是终端 LP 语义**：HOL `prove_flyspeck_lp_step1` +
   `compute_all`/`get_ineqs` + 127 族不等式数据库 + LP 数据对齐；
   详见 `W6_SCOUT.md` S5–S11 与附录 B（~8,898 行 HOL 证明机器）。
4. **第一波**：W6-A light 证书树数据 + archive 对齐（机械）；
   W6-B `lp_fan`/`lp_cond`/`lp_tau` 定义 + `contravening_lp_fan`（最小
   语义核）；W6-C `yeList`/`ynList` + split 算术引理（纯实证明）。
5. **必须先裁决的定义对齐**：`GoodListNodes` 仍是 `True` 占位；
   `LpTerminalCertified` id 不敏感；`LpIneqs` 空清单；
   `hypermapOfList` 构造（P6-C）未落地。

## 6. 未做 / 未声称

- 未改 `Assembly.lean`/`LPAll.lean`/`LPLeaf*`/`LPSchema`/`LPCert`/
  `LPIds`；`lpArchiveCertificatesDebt` 原样。
- 未填任何叶、未生成证书数据、未重跑 LP、未做 43k 灌装。
- 未证明 `hsem`（终端语义桥）；未声称 `lpArchiveCertificatesDebt`
  已闭合，未声称 LP 已入 e2e。
- 未做 git/auto_gate/commit；工作区仅新增
  `lean/Kepler/Text/LP/LPCoverage.lean`。
- 未引入 `axiom`/`opaque`/`native_decide`。

## 7. 复现命令

```sh
cd /tmp/p4p12/lean
export PATH="$HOME/.elan/bin:$PATH"
nice -n 19 lake build Kepler.Text.LP.LPCoverage
# expected: EXIT=0, one `declaration uses sorry` warning at LPCoverage.lean:44
grep -nE 'admit|native_decide|axiom' Kepler/Text/LP/LPCoverage.lean   # empty
grep -n 'sorry' Kepler/Text/LP/LPCoverage.lean                         # 1 line, with -- NEEDS
cd /tmp/p4p12 && git status --short                                    # only ??: LPCoverage.lean
```
