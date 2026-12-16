# DELIVERY — `ox-island-batch-w1`

> 车道 2026-12-05（编排者派发，用户明批「发」）。目标：把 `BatchTerm` 补成可编译的
> **生产批量终端**，用 N=10/50/100 个真实 n1_i30 叶实测「岛叶 + 批量终端」的摊薄成本
> 与 RSS，确定 per-leaf 口径。**不判数学。**
> 工作目录 `/tmp/ox-island-batch-w1/`；主仓 tracked 零改动（patch 不落、不 commit；
> 只新增 olean 到主池 `lean/.lake/build/lib/lean/Kepler/OxIsland/Batch/`）。
> 基线 `8fd393c6f`（patch 相对该 HEAD；车道期间编排者又落了若干 commit，
> 收线时 HEAD `1699719a5`；patch 为纯新增，对当前 HEAD `git apply --check` 亦 PASS）。
> 快照 `~/c17_backup/lane_snapshots/ox-island-batch-w1/`（0 symlink、`SHA256SUMS`）。
> Lean 4.32.2、`nice -n 19 lake env lean` 单文件、单 lean、无 `lake build` /
> `auto_gate.sh` / 地图仪器；未设 agent 超时；未动 certtm / TM3 / Mono\* / D / 585 基座。

## §0 判词：**BATCH-OK**（value check + `ValidA` terminal；不含 hfold）

| 验收条件 | 结果 |
|---|---|
| N=100 叶在岛 `pCheckFuseTPS` 下全 PASS | **100/100**（`= true`，`[propext]`） |
| `Term100` 摊薄 ≤0.5 s/叶 | **0.054 s/叶**（5.41 s / 100；地板 4.16 s + 100×0.0125 s） |
| 每叶 `#print axioms` | 岛叶 `[propext]`；`batch_*` 全 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx` |
| 数据逐叶真实 | 660 叶重放与 `ox-hol-split-parity-w1` b2 census **多重集逐位相等**（§2） |

**口径（编排者 2026-12-05 semantic-terminal-wall 提示）**：`island_validA`
（`Terminal.lean:52`）以 `hfold : Fold (sStepX …)` 为**前提**，本车道交付的是
**「`ValidA` given hfold」**。三栏分开，**不**把 (a)+(c) 当 per-leaf 总成本：

- **(a) 岛 check**：`Data<tag>` + `Leaf<tag>` 编译（kernel `decide`，449 节点 value check）；
- **(b) hfold**：`sStepX` 精确 fold（独立探针，§3.3）；
- **(c) 批量应用**：`Facts<N>`（landed data/facts）+ `Term<N>`（`island_validA` 应用）。

## §1 交付物

| # | path | 内容 |
|---|---|---|
| 1 | `patch.diff` | 纯新增 `lean/Kepler/OxIsland/Batch/{Support,DataX*,LeafX*,Facts10/50/100,Term10/50/100}.lean` + 生成器 `lean/scripts/ox_island_batch_emit.py`（208 文件）；`a/lean/... b/lean/...`；`git apply --check` PASS |
| 2 | `DELIVERY.md` | 本文件 |
| 3 | `Evidence.md` | 命令/原始输出/axioms/失败统计 |
| 4 | `SHA256SUMS` | 快照全量校验（0 symlink） |

主池新增 olean **215 个 / 193 MB**（`Batch/` 全部新文件，无覆盖；
清单见 `logs/pool_oleans.sha256`）。其中 100×Data 各 ~1.6 MB 是体积主体。

生成物机械可复跑（§6）：`tree → analyze → select → emit` 四段。`Support.lean` 是
`ox-leaf-share-pilot-w1` 的 `OxShareData` 胶水（`wOf`/`L`/`lit7P_guardL`/
`lit7P_wfQ`）逐字搬入 `Kepler.OxIslandBatch`（无陈述改动；标准三）。

## §2 数据集：n1_i30 660 叶重放与 449 类资格

- 重放 `hol_split.py` 的 HOL 规则 + best2 判据（widest x axis midpoint，`max_depth`
  200），PASS 叶 **660**；与 `ox-hol-split-parity-w1/out/tree_n1_i30_b2.leaves.tsv`
  的 `(depth, slack)` **多重集逐位相等**（660/660）。
- `c00` 盒（depth 23、slack `+7.68416e-4`）与 `c01` 盒（depth 30、slack
  `+8.54856e-6`，全树最紧）逐位复现；c00 的 449 节点 pi4 DAG 由本车道生成器重建后与
  `FastData.lean` **0/449 mismatch**（op/a/b、9 个 `mks` 盒常数、19 个 `mkc` 字面量
  逐项相等；kit slack 逐位相同）。逐叶「只换盒」的精确含义：op/a/b 与 mkc 字面量
  全树相同，**盒相关数据** = `lo/hi/cq/wq` + 9 个 `mks`（各 `sqrt` 节点的外向区间界
  `U.lo/U.hi/UB.lo/UB.hi`，由盒唯一决定）。
- **资格（uniform 449-node pilot 表）** = `nodes=449 ∧ structure==c00 ∧ slack>0`：
  **609/660（92.3%）**。depth ≥12 的 223 叶 **全部**合格；不合格 51 叶全部在
  depth 7–11（宽盒）：13 build-guard、16×441、6×457、11×464、5×449(pilot slack≤0)。
  这 51 叶的 census slack 0.0034–0.12（「容易叶」），**不是数学失败**，只是需要
  `auto` 表示/逐叶节点表；对 660 叶计划的口径：深叶统一表 100% 覆盖，宽叶需换表。
- 选择：N=10 ⊂ N=50 ⊂ N=100 **嵌套**，均含最紧叶（idx 651, slack 8.55e-6）与最浅叶
  （idx 0, depth 7）；N=100 覆盖 depth 7–31、slack 8.55e-6–0.199，100 个互不相同的盒。

## §3 实测（单 lean；`/usr/bin/time -l`；real / maxrss）

原始 `logs/*.time`、汇总 `out/bench.tsv`。GB = 10^9 字节。

### §3.1 (a) 岛 check —— `Data` + `Leaf`

| N | Data mean s | Data RSS GB | Leaf mean s | Leaf RSS GB | axioms |
|---:|---:|---:|---:|---:|---|
| 10 | 0.96 | 0.67 | 10.90 | 2.41 | 全 10 `[propext]` |
| 50 | 0.89 | 0.67 | 10.69 | 2.41 | 全 50 `[propext]` |
| 100 | 0.88 | 0.67 | 10.68 | 2.41 | 全 100 `[propext]` |

单叶区间：Leaf 10.50–11.29 s、RSS 2.38–2.41 GB；Data 0.83–1.11 s、0.67 GB
（100 叶逐个 `lake env lean` 单文件，`logs/LeafX*.time` 全量）。

### §3.2 (c) 批量终端 —— `Facts<N>` / `Term<N>`

| module | real s | RSS GB | olean B | per-leaf s |
|---|---:|---:|---:|---:|
| `Support`（import 地板：`Terminal` 闭包 + 胶水） | 4.91 | 5.74 | 83,784 | — |
| `Facts10` | 6.19 | 6.15 | 2,231,848 | 0.619 |
| `Term10` | 4.37 | 5.74 | 61,664 | **0.437** |
| `Facts50` | 14.99 | 7.76 | 10,643,576 | 0.300 |
| `Term50` | 4.63 | 5.78 | 242,256 | 0.093 |
| `Facts100` | 30.50 | 9.75 | 21,150,272 | 0.305 |
| `Term100` | 5.41 | 5.81 | 471,464 | **0.054** |
| `ProbeFactsImports100`（仅 import，零 fact） | 4.09 | 5.60 | 12,816 | — |
| `ProbeTermImports100`（仅 import，零定理） | 4.16 | 5.63 | 12,928 | — |

`Term<N>` 只 import `Support + Facts<N> + N × Leaf`；每叶一条 `island_validA` 应用
（`refine … leaf_<tag> hfold hD`），无额外 kernel 计算。

### §3.3 (b) hfold —— `sStepX` 精确 fold（独立列，不并入 (a)/(c)）

真实 449 节点叶；c00 盒 = n1_i30 车道 `PilotL1261.lean` 的同一 lo/hi：

| 探针 | real s | RSS GB | 来源 |
|---|---:|---:|---|
| `Fold (sStepX L cert ctx) nodes []).isSome = true`（T000 = c00 盒） | **50.25** | **8.79** | 本车道 |
| 同一命题（L1261，`semFoldSome`） | 54.83 | 8.83 | n1_i30 车道 |
| packed 完整到正性（其 `PilotPacked1261` 单文件） | 52.15 | 8.98 | n1_i30 车道 |
| exact `checkNLI6` | 253.60 | 12.33 | n1_i30 车道 |

两车道的 `isSome` 探针差 9%（50.25 vs 54.83 s），交叉验证通过。
完整 `hfold`（等式到具体 `some (r :: rs)`）本车道无法由 `decide` 给出（`SJet` 无
`DecidableEq`），以 n1_i30 车道的 packed 完整链 52.15 s 为参考。

## §4 摊薄与分解（N=100）

- **`Term100`** = 5.41 s = import 地板 4.16 s（`ProbeTermImports100`，含 100 个
  Leaf olean 与 Facts100/data 闭包）+ **100 × 0.0125 s** batch 定理边际
  ⇒ 摊薄 **0.054 s/叶**（目标 ≤0.5，余量 9.2×）。地板占 77%。
- **`Facts100`** = 30.50 s = 数据 import 地板 4.09 s + **100 × 0.264 s** fact 块
  （4 端点不等式 + `wq` 非负 + 449 节点 vocab `decide` + `mkCtx`）。每债一份，
  660 叶时摊薄 0.046 s/叶；N=100 时 0.305 s/叶。
- **per-leaf value 路径（(a)+(c)，N=100）** = Leaf 10.68 + Data 0.88 +
  Term100/100 0.054 = **11.61 s/叶**（RSS 峰值 2.41 GB；Facts 每债一次性 9.75 GB 峰值）。
  对照：landed 单叶 15.59 s / 7.70 GB、分块 10.2 s（派单给定）⇒ 岛 value 路径比
  landed 单叶省 26%、峰值 RSS 低 3.2×；比「分块 10.2」高 1.14×（差在 data+终端，
  分块口径未含 449 节点 DAG 的独立 data 模块）。
- **(b) 不并入**：`hfold` 是另一个数量级的成本（≥50 s/叶，§3.3）。

## §5 生产建议

1. **per-debt data/facts 模块**：每债一个 `Facts<debt>`（本车道 100 叶的 Facts100 即
   模板），不要每叶一个 landed 模块（重复付 import 地板）。
2. **chunk 终端大小**：`Term` 每叶边际 0.0125 s（§4），N=100 摊薄 0.054 s/叶；
   建议每 chunk 100–200 叶（Term100 olean 471 KB）。data olean 1.6 MB/叶、
   leaf olean 7.3 KB/叶；100 叶 data 合计 160 MB，import 地板 4.1 s。
3. **data 体积可再压**：100 叶的 449 节点结构完全相同，只有 9 个 `mks` 盒常数 +
   lo/hi/cq/wq 不同。改为「共享结构 + 每叶常数表」预计可把 data 从 1.6 MB/叶显著
   降到 ~0.2–0.4 MB/叶（**估算，未实测**），直接降低 Term 的 import 成本。
4. **宽叶（depth ≤11）**：51/660 需 `auto` 表示表（441/457/464 节点）；不要硬套 449 表。
5. **成本口径**：value check (a) ≈10.7 s/叶（N=100 均值）、terminal (c) 0.054 s/叶
   （N=100；N=10 时 0.437）；语义 fold (b) 是主成本（≥50 s/叶，exact 253.6 s/叶）。
   三者分栏，不得相加当单一总成本。

## §6 复现

```
# 1) 树重放（n1_i30，660 叶，~5 min，3 workers）
python3 lean/scripts/ox_island_batch_emit.py tree --kit <kit> --debt n1_i30 \
    --max-leaves 660 --workers 3 --out leaves.json
# 2) 逐叶资格分析（4 workers）
python3 lean/scripts/ox_island_batch_emit.py analyze --kit <kit> --leaves leaves.json \
    --workers 4 --out leaf_analysis.json
# 3) 资格 + 嵌套选择
python3 lean/scripts/ox_island_batch_emit.py select --kit <kit> --leaves leaves.json \
    --analysis leaf_analysis.json --out selection.json
# 4) 生成 Data/Leaf/Facts/Term
python3 lean/scripts/ox_island_batch_emit.py emit --kit <kit> --leaves leaves.json \
    --selection selection.json --outdir lean/Kepler/OxIsland/Batch --n 10 50 100
# 5) 编译（单文件；单 lean；先 Data 后 Leaf，最后 Facts/Term）
cd lean && nice -n 19 lake env lean -R . \
    -o .lake/build/lib/lean/Kepler/OxIsland/Batch/<M>.olean Kepler/OxIsland/Batch/<M>.lean
```
`<kit>` = `ox-leaf-checker-cost-w1` 快照 `probe/`（`emit_generic.py` / `emit_ox_leaf.py` /
`kit/`；只读）。

## §7 UNRESOLVED / 不外推

1. 只测 n1_i30 一债（660 叶）；其余 106 条 open 债的盒/表示分布未测，资格率不可外推。
2. (b) 只测 `isSome` 下界（50.25 s）；完整 `hfold` 无本车道测量（以 n1_i30 车道 52.15 s
   完整 packed 链为参考）。
3. 51 叶的 `auto` 表示节点表未生成（本车道只测 uniform 449 类）。
4. `Term<N>` 的 `hfold`/`hD` 仍是前提；不声称已闭合语义正性。
5. `Term100` 的 import 地板可能随 data 体积线性增长；共享结构压缩（§5.3）未实测。
