# DELIVERY — refactor-b5：零引用死叶迁入 `lean/legacy/`

- 车道：`refactor-b5`
- worktree：`/tmp/refactor-b5`（detached at `004237b6`，任务指定）
- 基线：`004237b6`（`Docs: 4.36 Text cone closed`）
- 日期：2026-11-28
- patch：`patch.diff`（相对 `004237b6`；已在干净 worktree 上 `git apply --check` 与实应用复验，
  重放后 tree hash 与车道 tree **完全一致**：`85b09867…`）

> **注意**：复验时主仓 HEAD 已前进到 `42812b30`（Refactor A3）。本 patch 在 `42812b30` 上
> `git apply --check` 也 **RC=0**（A3 只动 Makefile，无冲突）。下文所有 `file:line` 均按
> `004237b6` 计（A3 后 Makefile 行号已整体位移）。

## 0. 结论

把 **95 个零引用死叶模块（111,483 行）** 以 `git mv` 迁入
`lean/legacy/`（保留原目录层次，**文件内容零改动**：95 个 rename 全部 `R100`，
diff 为 “96 files changed, 281 insertions(+)” —— 281 行全是新增 README，
**0 删除、0 修改**）。另新增 `lean/legacy/README.md`（映射表 + 生成器来源 + 复活规则）。

静态 import 闭包**逐元素不变**：`Kepler.TextCapstone` = 868（迁入前后 sha256 相同），
`Kepler.Final` = 8,905（同）。`python3 scripts/check_acceptance_targets.py` → **CHECK PASS（0 FAIL）**；
`python3 scripts/sorry_census.py --check --no-tsv` → **CHECK PASS**。

## 1. 独立重算（不直接信 TSV）

做法（脚本 `/tmp/b5_scripts/deadleaf.py`、`closure.py`、`mention.py`）：

1. 扫描 `/tmp/refactor-b5/lean` 下全部 **11,176** 个 `.lean`（递归排除 `.lake*`、`.git`、`_distfiles`），
   模块名 = 相对 `lean/` 的路径去 `.lean` 后 `/`→`.`；根 `Kepler.lean` → 模块 `Kepler`（聚合器在 importer 集合内）。
2. 只认**行首** `import`（`^import\s+<mod>`）；全树无 `public import`，缩进的 “import …” 全是注释散文。
3. 建反向图（谁 import 我）。importer 集合含：根 `Kepler.lean`、`Wt1Check/*`、`scripts/*.lean`（9 个）、全部 Kepler 树。
4. olean 集合 = 主仓 `lean/.lake/build/lib/lean` 的 **868** 个 `.olean` 的模块名（worktree 无 `.lake`，用主仓）。
5. 死叶 = **无 importer ∧ 模块名不在 868 集合**。

**首轮结果：111 个 / 115,773 行。** 后续分三类修正（详见 §3），最终搬 95 个 / 111,483 行。

## 2. 与候选表 `/tmp/refactor-b5-candidates.tsv` 的差异

| 口径 | 模块数 | 行数 |
|---|---:|---:|
| 候选表 TSV（含 9 个 `scripts/*.lean`） | 108 | 114,912 |
| 本车道首轮重算（含 9 个 scripts） | 111 | 115,773 |
| 本车道重算 − scripts（待搬候选） | 102 | 114,294 |
| **最终搬入 legacy** | **95** | **111,483** |

### 2.1 「重算有、TSV 没有」= 3 个（全部**不搬**）

| 模块 | 行数 | 不搬原因 |
|---|---:|---|
| `Kepler.Text.TaylorSecond.MatanC1` | 158 | lean/scripts/wt1emit/gen_m9.py:554 发射 import（`make gen-wt1` 的 221 个 W1DC 生成物） |
| `Kepler.Text.TaylorSecond.DCMatanMono` | 635 | lean/scripts/wt1emit/gen_m9.py:553 同上 |
| `Kepler.Text.TaylorSecond.DltCornerWide` | 68 | lean/scripts/wt1emit/gen_m9.py:552 同上 |

原因：它们的 importer 是 **`make gen-wt1` 的生成物（221 个 `W1DC_*.lean`，干净 checkout 里不存在）**，
静态 import 图看不到这条边；但 `lean/scripts/wt1emit/gen_m9.py:552-554` 会把这些 `import` 发进每个
生成的 W1DC 模块。搬走 = 破坏重生成 → 判**活依赖**。**TSV 原来的排除是对的**（这是本轮唯一的方向性修正）。

### 2.2 「TSV 有、最终不搬」= 13 个

- **9 个 `scripts/*.lean`**：见 §4.3（是入口/根，不是叶；其中 `scripts/AxiomAudit.lean` 被
  `scripts/check_acceptance_targets.py` 按路径读取并断言，搬走则验收自检必 FAIL）。
- **4 个 Kepler 模块**：`Kepler.Interval.MonoTree`、`Kepler.Graphs.WorklistSplit`、
  `Kepler.Text.LP.LPSchemaFarkas`（生成器发射 import 的依赖）、`Kepler.Text.LocalBridge`（闸门根）。

### 2.3 关于「Kepler.lean 聚合器漏算」

本轮**没有**复现该漏算：聚合器 `lean/Kepler.lean` 在扫描/重算/闭包的所有环节都作为 importer，
`Kepler.LP.W6AlignRoots`（42,855 行）不在任何一份死叶名单里（它被 `Kepler.lean` 直接 import）。

## 3. 为什么最后只搬 95 个：判据补强

首轮 102 个（非 script）里，有 7 个是**静态图的假阳性**，全部已 `git mv` 回原位：

| 模块 | 行数 | 类别 | 机械证据 |
|---|---:|---|---|
| `Kepler.Interval.MonoTree` | 1330 | 生成器发射 import 的依赖 | pipeline/interval/emit_lean.py:3290 发射 `import Kepler.Interval.MonoTree`（--mono-tree 证书模块） |
| `Kepler.Graphs.WorklistSplit` | 85 | 生成器发射 import 的依赖 | pipeline/graphs/childsplitgen.py:52 发射 `import Kepler.Graphs.WorklistSplit` |
| `Kepler.Text.LP.LPSchemaFarkas` | 294 | 生成器发射 import 的依赖 | pipeline/lp/socert.py:901 与 pipeline/lp/gen_farkas.py:982 发射 `import Kepler.Text.LP.LPSchemaFarkas` |
| `Kepler.Text.TaylorSecond.MatanC1` | 158 | 生成器发射 import 的依赖 | lean/scripts/wt1emit/gen_m9.py:554 发射 import（`make gen-wt1` 的 221 个 W1DC 生成物） |
| `Kepler.Text.TaylorSecond.DCMatanMono` | 635 | 生成器发射 import 的依赖 | lean/scripts/wt1emit/gen_m9.py:553 同上 |
| `Kepler.Text.TaylorSecond.DltCornerWide` | 68 | 生成器发射 import 的依赖 | lean/scripts/wt1emit/gen_m9.py:552 同上 |
| `Kepler.Text.LocalBridge` | 241 | 配置里的根 | lean/scripts/auto_gate.sh 的 ROOTS（七根之一）：搬走会让闸的 roots 步 `lake build Kepler.Text.LocalBridge` 失败 |

补强后的判据（本轮采用）：「零引用」必须把 **① 生成器将要发射的 importer**、
**② 配置/脚本里硬编码的根**、**③ standalone 工具入口** 算进来；否则搬动会破坏 `make gen-wt1`、
`auto_gate.sh` 或验收自检。

## 4. 排除清单（16 个 = 静态死叶但判活）

### 4.1 生成器发射 import 的依赖（6）

- `Kepler.Interval.MonoTree`（1330 行）—— pipeline/interval/emit_lean.py:3290 发射 `import Kepler.Interval.MonoTree`（--mono-tree 证书模块）
- `Kepler.Graphs.WorklistSplit`（85 行）—— pipeline/graphs/childsplitgen.py:52 发射 `import Kepler.Graphs.WorklistSplit`
- `Kepler.Text.LP.LPSchemaFarkas`（294 行）—— pipeline/lp/socert.py:901 与 pipeline/lp/gen_farkas.py:982 发射 `import Kepler.Text.LP.LPSchemaFarkas`
- `Kepler.Text.TaylorSecond.MatanC1`（158 行）—— lean/scripts/wt1emit/gen_m9.py:554 发射 import（`make gen-wt1` 的 221 个 W1DC 生成物）
- `Kepler.Text.TaylorSecond.DCMatanMono`（635 行）—— lean/scripts/wt1emit/gen_m9.py:553 同上
- `Kepler.Text.TaylorSecond.DltCornerWide`（68 行）—— lean/scripts/wt1emit/gen_m9.py:552 同上

### 4.2 配置里的根（1）

- `Kepler.Text.LocalBridge`（241 行）—— lean/scripts/auto_gate.sh 的 ROOTS（七根之一）：搬走会让闸的 roots 步 `lake build Kepler.Text.LocalBridge` 失败

### 4.3 独立工具入口（9）

| 模块 | 行数 | 硬引用证据 |
|---|---:|---|
| `scripts.AxiomAudit` | 26 | Makefile `check-legacy-unsafe` 运行；scripts/check_acceptance_targets.py 读该路径断言根面探针（搬走则 check 必 FAIL）；AGENTS §5 明文路径 |
| `scripts.dep_scan_snippet` | 47 | lean/scripts/dep_sweep.sh 拼接该文件（硬路径） |
| `scripts.e2e_reach_map` | 288 | AGENTS §3 地图仪器（编排者跑）；docs 多处给出调用命令 |
| `scripts.global_reach_map` | 272 | AGENTS §3 地图仪器；docs/global-reachability-map.md 给出调用命令 |
| `scripts.orphan_histogram` | 359 | AGENTS §3 地图仪器；standalone（mainRun） |
| `scripts.export_e2e_tree` | 120 | docs/e2e-tree-visualization.md 给出 `lean scripts/export_e2e_tree.lean` 命令 |
| `scripts.shadow_map` | 254 | standalone 地图工具（mainRun） |
| `scripts.reachable_census` | 39 | standalone 普查工具 |
| `scripts.CoImportProbe` | 74 | standalone 共导入探针 |

## 5. 最终移动清单（95）

| # | 原模块名 | 行数 | 原路径 → 新路径 |
|---:|---|---:|---|
| 1 | `Kepler.Graphs.Cert` | 32 | `lean/Kepler/Graphs/Cert.lean` → `lean/legacy/Kepler/Graphs/Cert.lean` |
| 2 | `Kepler.Interval.Cases.C1965189142_34` | 45 | `lean/Kepler/Interval/Cases/C1965189142_34.lean` → `lean/legacy/Kepler/Interval/Cases/C1965189142_34.lean` |
| 3 | `Kepler.Interval.Cases.C1965189142x34` | 43 | `lean/Kepler/Interval/Cases/C1965189142x34.lean` → `lean/legacy/Kepler/Interval/Cases/C1965189142x34.lean` |
| 4 | `Kepler.Interval.Cases.C2570626711p200` | 56 | `lean/Kepler/Interval/Cases/C2570626711p200.lean` → `lean/legacy/Kepler/Interval/Cases/C2570626711p200.lean` |
| 5 | `Kepler.Interval.Cases.C2570626711p200Fill` | 298 | `lean/Kepler/Interval/Cases/C2570626711p200Fill.lean` → `lean/legacy/Kepler/Interval/Cases/C2570626711p200Fill.lean` |
| 6 | `Kepler.Interval.Cases.C6096597438a` | 45 | `lean/Kepler/Interval/Cases/C6096597438a.lean` → `lean/legacy/Kepler/Interval/Cases/C6096597438a.lean` |
| 7 | `Kepler.Interval.Cases.C6170936724` | 44 | `lean/Kepler/Interval/Cases/C6170936724.lean` → `lean/legacy/Kepler/Interval/Cases/C6170936724.lean` |
| 8 | `Kepler.Interval.Cases.CJNTEFVP_1` | 77 | `lean/Kepler/Interval/Cases/CJNTEFVP_1.lean` → `lean/legacy/Kepler/Interval/Cases/CJNTEFVP_1.lean` |
| 9 | `Kepler.Interval.Cases.CSYNTHxDISJx3` | 54 | `lean/Kepler/Interval/Cases/CSYNTHxDISJx3.lean` → `lean/legacy/Kepler/Interval/Cases/CSYNTHxDISJx3.lean` |
| 10 | `Kepler.Interval.Cases.CTSKAJXY_delta_x4` | 45 | `lean/Kepler/Interval/Cases/CTSKAJXY_delta_x4.lean` → `lean/legacy/Kepler/Interval/Cases/CTSKAJXY_delta_x4.lean` |
| 11 | `Kepler.Interval.Cases.GiFactorization` | 370 | `lean/Kepler/Interval/Cases/GiFactorization.lean` → `lean/legacy/Kepler/Interval/Cases/GiFactorization.lean` |
| 12 | `Kepler.Interval.Cases.IysClose` | 229 | `lean/Kepler/Interval/Cases/IysClose.lean` → `lean/legacy/Kepler/Interval/Cases/IysClose.lean` |
| 13 | `Kepler.Interval.Cases.IysD1Tree` | 33 | `lean/Kepler/Interval/Cases/IysD1Tree.lean` → `lean/legacy/Kepler/Interval/Cases/IysD1Tree.lean` |
| 14 | `Kepler.Interval.Cases.IysD2Tree` | 34 | `lean/Kepler/Interval/Cases/IysD2Tree.lean` → `lean/legacy/Kepler/Interval/Cases/IysD2Tree.lean` |
| 15 | `Kepler.Interval.Cases.IysD3Tree` | 34 | `lean/Kepler/Interval/Cases/IysD3Tree.lean` → `lean/legacy/Kepler/Interval/Cases/IysD3Tree.lean` |
| 16 | `Kepler.Interval.Cases.IysD4Tree` | 33 | `lean/Kepler/Interval/Cases/IysD4Tree.lean` → `lean/legacy/Kepler/Interval/Cases/IysD4Tree.lean` |
| 17 | `Kepler.Interval.Cases.IysD5Tree` | 34 | `lean/Kepler/Interval/Cases/IysD5Tree.lean` → `lean/legacy/Kepler/Interval/Cases/IysD5Tree.lean` |
| 18 | `Kepler.Interval.Cases.IysD6Tree` | 34 | `lean/Kepler/Interval/Cases/IysD6Tree.lean` → `lean/legacy/Kepler/Interval/Cases/IysD6Tree.lean` |
| 19 | `Kepler.Interval.Cases.IysL1LeavesA` | 765 | `lean/Kepler/Interval/Cases/IysL1LeavesA.lean` → `lean/legacy/Kepler/Interval/Cases/IysL1LeavesA.lean` |
| 20 | `Kepler.Interval.Cases.IysL1LeavesB` | 765 | `lean/Kepler/Interval/Cases/IysL1LeavesB.lean` → `lean/legacy/Kepler/Interval/Cases/IysL1LeavesB.lean` |
| 21 | `Kepler.Interval.Cases.IysL1LeavesC` | 765 | `lean/Kepler/Interval/Cases/IysL1LeavesC.lean` → `lean/legacy/Kepler/Interval/Cases/IysL1LeavesC.lean` |
| 22 | `Kepler.Interval.Cases.IysL1LeavesD` | 765 | `lean/Kepler/Interval/Cases/IysL1LeavesD.lean` → `lean/legacy/Kepler/Interval/Cases/IysL1LeavesD.lean` |
| 23 | `Kepler.Interval.Cases.IysL1LeavesE` | 765 | `lean/Kepler/Interval/Cases/IysL1LeavesE.lean` → `lean/legacy/Kepler/Interval/Cases/IysL1LeavesE.lean` |
| 24 | `Kepler.Interval.Cases.IysL1LeavesF` | 83 | `lean/Kepler/Interval/Cases/IysL1LeavesF.lean` → `lean/legacy/Kepler/Interval/Cases/IysL1LeavesF.lean` |
| 25 | `Kepler.Interval.Cases.IysL1Tree` | 39 | `lean/Kepler/Interval/Cases/IysL1Tree.lean` → `lean/legacy/Kepler/Interval/Cases/IysL1Tree.lean` |
| 26 | `Kepler.Interval.Cases.TskXLLIPLSAtan1Leaf0` | 95 | `lean/Kepler/Interval/Cases/TskXLLIPLSAtan1Leaf0.lean` → `lean/legacy/Kepler/Interval/Cases/TskXLLIPLSAtan1Leaf0.lean` |
| 27 | `Kepler.Interval.Cases.TskXLLIPLSAtan1Leaf657` | 95 | `lean/Kepler/Interval/Cases/TskXLLIPLSAtan1Leaf657.lean` → `lean/legacy/Kepler/Interval/Cases/TskXLLIPLSAtan1Leaf657.lean` |
| 28 | `Kepler.Interval.HullProbe` | 123 | `lean/Kepler/Interval/HullProbe.lean` → `lean/legacy/Kepler/Interval/HullProbe.lean` |
| 29 | `Kepler.Interval.HullTree` | 135 | `lean/Kepler/Interval/HullTree.lean` → `lean/legacy/Kepler/Interval/HullTree.lean` |
| 30 | `Kepler.LP.CertHello` | 38 | `lean/Kepler/LP/CertHello.lean` → `lean/legacy/Kepler/LP/CertHello.lean` |
| 31 | `Kepler.LP.CertHelloFrac` | 38 | `lean/Kepler/LP/CertHelloFrac.lean` → `lean/legacy/Kepler/LP/CertHelloFrac.lean` |
| 32 | `Kepler.LP.CertPilot204880136538` | 3,922 | `lean/Kepler/LP/CertPilot204880136538.lean` → `lean/legacy/Kepler/LP/CertPilot204880136538.lean` |
| 33 | `Kepler.LP.CertRand12x20` | 48 | `lean/Kepler/LP/CertRand12x20.lean` → `lean/legacy/Kepler/LP/CertRand12x20.lean` |
| 34 | `Kepler.LP.CertRand30x40` | 66 | `lean/Kepler/LP/CertRand30x40.lean` → `lean/legacy/Kepler/LP/CertRand30x40.lean` |
| 35 | `Kepler.LP.LpVocabW6B` | 205 | `lean/Kepler/LP/LpVocabW6B.lean` → `lean/legacy/Kepler/LP/LpVocabW6B.lean` |
| 36 | `Kepler.LP.Pilot204880136538.Assembly` | 3,710 | `lean/Kepler/LP/Pilot204880136538/Assembly.lean` → `lean/legacy/Kepler/LP/Pilot204880136538/Assembly.lean` |
| 37 | `Kepler.LP.PilotCM204880136538.Assembly` | 58 | `lean/Kepler/LP/PilotCM204880136538/Assembly.lean` → `lean/legacy/Kepler/LP/PilotCM204880136538/Assembly.lean` |
| 38 | `Kepler.LP.PilotCM204880136538.Bench` | 201 | `lean/Kepler/LP/PilotCM204880136538/Bench.lean` → `lean/legacy/Kepler/LP/PilotCM204880136538/Bench.lean` |
| 39 | `Kepler.LP.RandShard12x20.Assembly` | 70 | `lean/Kepler/LP/RandShard12x20/Assembly.lean` → `lean/legacy/Kepler/LP/RandShard12x20/Assembly.lean` |
| 40 | `Kepler.NliBanks14` | 432 | `lean/Kepler/NliBanks14.lean` → `lean/legacy/Kepler/NliBanks14.lean` |
| 41 | `Kepler.NliBanksZTGIJCF4G4Residual` | 522 | `lean/Kepler/NliBanksZTGIJCF4G4Residual.lean` → `lean/legacy/Kepler/NliBanksZTGIJCF4G4Residual.lean` |
| 42 | `Kepler.NliKit.BoxTreeR3Probe` | 144 | `lean/Kepler/NliKit/BoxTreeR3Probe.lean` → `lean/legacy/Kepler/NliKit/BoxTreeR3Probe.lean` |
| 43 | `Kepler.NliKit.BoxTreeSqrt8Replay` | 202 | `lean/Kepler/NliKit/BoxTreeSqrt8Replay.lean` → `lean/legacy/Kepler/NliKit/BoxTreeSqrt8Replay.lean` |
| 44 | `Kepler.NliKit.BoxTreeWt2AReplay` | 330 | `lean/Kepler/NliKit/BoxTreeWt2AReplay.lean` → `lean/legacy/Kepler/NliKit/BoxTreeWt2AReplay.lean` |
| 45 | `Kepler.NliWt0Corner` | 449 | `lean/Kepler/NliWt0Corner.lean` → `lean/legacy/Kepler/NliWt0Corner.lean` |
| 46 | `Kepler.NliWt0LogKit` | 56 | `lean/Kepler/NliWt0LogKit.lean` → `lean/legacy/Kepler/NliWt0LogKit.lean` |
| 47 | `Kepler.T11Glue` | 814 | `lean/Kepler/T11Glue.lean` → `lean/legacy/Kepler/T11Glue.lean` |
| 48 | `Kepler.T11Proofs` | 176 | `lean/Kepler/T11Proofs.lean` → `lean/legacy/Kepler/T11Proofs.lean` |
| 49 | `Kepler.Text.BernsteinRoot1100` | 22,527 | `lean/Kepler/Text/BernsteinRoot1100.lean` → `lean/legacy/Kepler/Text/BernsteinRoot1100.lean` |
| 50 | `Kepler.Text.FhbFloorMono` | 166 | `lean/Kepler/Text/FhbFloorMono.lean` → `lean/legacy/Kepler/Text/FhbFloorMono.lean` |
| 51 | `Kepler.Text.FhbG3posEndpoint` | 979 | `lean/Kepler/Text/FhbG3posEndpoint.lean` → `lean/legacy/Kepler/Text/FhbG3posEndpoint.lean` |
| 52 | `Kepler.Text.Gamma4ParamD` | 287 | `lean/Kepler/Text/Gamma4ParamD.lean` → `lean/legacy/Kepler/Text/Gamma4ParamD.lean` |
| 53 | `Kepler.Text.IyouSharpV2` | 762 | `lean/Kepler/Text/IyouSharpV2.lean` → `lean/legacy/Kepler/Text/IyouSharpV2.lean` |
| 54 | `Kepler.Text.LP.LPAll` | 565 | `lean/Kepler/Text/LP/LPAll.lean` → `lean/legacy/Kepler/Text/LP/LPAll.lean` |
| 55 | `Kepler.Text.LP.LPPilot` | 668 | `lean/Kepler/Text/LP/LPPilot.lean` → `lean/legacy/Kepler/Text/LP/LPPilot.lean` |
| 56 | `Kepler.Text.LP.LpSemantics` | 1,377 | `lean/Kepler/Text/LP/LpSemantics.lean` → `lean/legacy/Kepler/Text/LP/LpSemantics.lean` |
| 57 | `Kepler.Text.LocalAnchors` | 139 | `lean/Kepler/Text/LocalAnchors.lean` → `lean/legacy/Kepler/Text/LocalAnchors.lean` |
| 58 | `Kepler.Text.LocalAuto7W22dB` | 39 | `lean/Kepler/Text/LocalAuto7W22dB.lean` → `lean/legacy/Kepler/Text/LocalAuto7W22dB.lean` |
| 59 | `Kepler.Text.LocalFanPerimeterCond` | 59 | `lean/Kepler/Text/LocalFanPerimeterCond.lean` → `lean/legacy/Kepler/Text/LocalFanPerimeterCond.lean` |
| 60 | `Kepler.Text.LocalFanStepBW4b` | 49 | `lean/Kepler/Text/LocalFanStepBW4b.lean` → `lean/legacy/Kepler/Text/LocalFanStepBW4b.lean` |
| 61 | `Kepler.Text.LocalFanStepW36` | 140 | `lean/Kepler/Text/LocalFanStepW36.lean` → `lean/legacy/Kepler/Text/LocalFanStepW36.lean` |
| 62 | `Kepler.Text.LocalFanStepW40` | 263 | `lean/Kepler/Text/LocalFanStepW40.lean` → `lean/legacy/Kepler/Text/LocalFanStepW40.lean` |
| 63 | `Kepler.Text.LocalFanStepW5W6` | 49 | `lean/Kepler/Text/LocalFanStepW5W6.lean` → `lean/legacy/Kepler/Text/LocalFanStepW5W6.lean` |
| 64 | `Kepler.Text.MoreLemma2ChainUniqC` | 137 | `lean/Kepler/Text/MoreLemma2ChainUniqC.lean` → `lean/legacy/Kepler/Text/MoreLemma2ChainUniqC.lean` |
| 65 | `Kepler.Text.Ox3q1hCornerPilot` | 1,787 | `lean/Kepler/Text/Ox3q1hCornerPilot.lean` → `lean/legacy/Kepler/Text/Ox3q1hCornerPilot.lean` |
| 66 | `Kepler.Text.Ox3q1hGateBatchA` | 2,514 | `lean/Kepler/Text/Ox3q1hGateBatchA.lean` → `lean/legacy/Kepler/Text/Ox3q1hGateBatchA.lean` |
| 67 | `Kepler.Text.Ox3q1hGateBatchB` | 2,863 | `lean/Kepler/Text/Ox3q1hGateBatchB.lean` → `lean/legacy/Kepler/Text/Ox3q1hGateBatchB.lean` |
| 68 | `Kepler.Text.Ox3q1hGateBatchC` | 2,930 | `lean/Kepler/Text/Ox3q1hGateBatchC.lean` → `lean/legacy/Kepler/Text/Ox3q1hGateBatchC.lean` |
| 69 | `Kepler.Text.Ox3q1hGateBatchD` | 2,418 | `lean/Kepler/Text/Ox3q1hGateBatchD.lean` → `lean/legacy/Kepler/Text/Ox3q1hGateBatchD.lean` |
| 70 | `Kepler.Text.Ox3q1hS2aConsumerKit` | 64 | `lean/Kepler/Text/Ox3q1hS2aConsumerKit.lean` → `lean/legacy/Kepler/Text/Ox3q1hS2aConsumerKit.lean` |
| 71 | `Kepler.Text.Ox3q1hS2aDomainKit` | 75 | `lean/Kepler/Text/Ox3q1hS2aDomainKit.lean` → `lean/legacy/Kepler/Text/Ox3q1hS2aDomainKit.lean` |
| 72 | `Kepler.Text.Ox3q1hS2aSupplyKit` | 482 | `lean/Kepler/Text/Ox3q1hS2aSupplyKit.lean` → `lean/legacy/Kepler/Text/Ox3q1hS2aSupplyKit.lean` |
| 73 | `Kepler.Text.Ox3q1hS2bBox5CornersA` | 10,786 | `lean/Kepler/Text/Ox3q1hS2bBox5CornersA.lean` → `lean/legacy/Kepler/Text/Ox3q1hS2bBox5CornersA.lean` |
| 74 | `Kepler.Text.Ox3q1hS2bBox5CornersB` | 10,886 | `lean/Kepler/Text/Ox3q1hS2bBox5CornersB.lean` → `lean/legacy/Kepler/Text/Ox3q1hS2bBox5CornersB.lean` |
| 75 | `Kepler.Text.Ox3q1hS2bBox5CornersC` | 10,956 | `lean/Kepler/Text/Ox3q1hS2bBox5CornersC.lean` → `lean/legacy/Kepler/Text/Ox3q1hS2bBox5CornersC.lean` |
| 76 | `Kepler.Text.Ox3q1hS2bBox5CornersD` | 10,254 | `lean/Kepler/Text/Ox3q1hS2bBox5CornersD.lean` → `lean/legacy/Kepler/Text/Ox3q1hS2bBox5CornersD.lean` |
| 77 | `Kepler.Text.PackingAuto1` | 1,505 | `lean/Kepler/Text/PackingAuto1.lean` → `lean/legacy/Kepler/Text/PackingAuto1.lean` |
| 78 | `Kepler.Text.Reduction1W1c` | 40 | `lean/Kepler/Text/Reduction1W1c.lean` → `lean/legacy/Kepler/Text/Reduction1W1c.lean` |
| 79 | `Kepler.Text.Reduction5IndexfArc` | 60 | `lean/Kepler/Text/Reduction5IndexfArc.lean` → `lean/legacy/Kepler/Text/Reduction5IndexfArc.lean` |
| 80 | `Kepler.Text.Reduction5J5IndexfYltSizelPre` | 291 | `lean/Kepler/Text/Reduction5J5IndexfYltSizelPre.lean` → `lean/legacy/Kepler/Text/Reduction5J5IndexfYltSizelPre.lean` |
| 81 | `Kepler.Text.TameSpine.JcajyduAqLeaf13W4a2c2` | 66 | `lean/Kepler/Text/TameSpine/JcajyduAqLeaf13W4a2c2.lean` → `lean/legacy/Kepler/Text/TameSpine/JcajyduAqLeaf13W4a2c2.lean` |
| 82 | `Kepler.Text.TameSpine.Reduction3J5IndexfPreRpow` | 43 | `lean/Kepler/Text/TameSpine/Reduction3J5IndexfPreRpow.lean` → `lean/legacy/Kepler/Text/TameSpine/Reduction3J5IndexfPreRpow.lean` |
| 83 | `Kepler.Text.TameSpine.Reduction3J5PartsRot` | 58 | `lean/Kepler/Text/TameSpine/Reduction3J5PartsRot.lean` → `lean/legacy/Kepler/Text/TameSpine/Reduction3J5PartsRot.lean` |
| 84 | `Kepler.Text.TameSpine.Reduction3MarkRtrans` | 23 | `lean/Kepler/Text/TameSpine/Reduction3MarkRtrans.lean` → `lean/legacy/Kepler/Text/TameSpine/Reduction3MarkRtrans.lean` |
| 85 | `Kepler.Text.TaylorSecond.Pq1KinkZero` | 101 | `lean/Kepler/Text/TaylorSecond/Pq1KinkZero.lean` → `lean/legacy/Kepler/Text/TaylorSecond/Pq1KinkZero.lean` |
| 86 | `Kepler.Text.TaylorSecond.Probe1` | 36 | `lean/Kepler/Text/TaylorSecond/Probe1.lean` → `lean/legacy/Kepler/Text/TaylorSecond/Probe1.lean` |
| 87 | `Kepler.Text.TaylorSecond.W1DCBridge` | 366 | `lean/Kepler/Text/TaylorSecond/W1DCBridge.lean` → `lean/legacy/Kepler/Text/TaylorSecond/W1DCBridge.lean` |
| 88 | `Kepler.Text.TaylorSecond.W1DCTermPilot` | 603 | `lean/Kepler/Text/TaylorSecond/W1DCTermPilot.lean` → `lean/legacy/Kepler/Text/TaylorSecond/W1DCTermPilot.lean` |
| 89 | `Kepler.Text.Wt1Edges` | 605 | `lean/Kepler/Text/Wt1Edges.lean` → `lean/legacy/Kepler/Text/Wt1Edges.lean` |
| 90 | `Kepler.Text.Wt1P1RepPilot` | 120 | `lean/Kepler/Text/Wt1P1RepPilot.lean` → `lean/legacy/Kepler/Text/Wt1P1RepPilot.lean` |
| 91 | `Kepler.Text.ZTGJoint0000FinalWIP` | 40 | `lean/Kepler/Text/ZTGJoint0000FinalWIP.lean` → `lean/legacy/Kepler/Text/ZTGJoint0000FinalWIP.lean` |
| 92 | `Kepler.Text.ZTGJoint0000SignPilot` | 149 | `lean/Kepler/Text/ZTGJoint0000SignPilot.lean` → `lean/legacy/Kepler/Text/ZTGJoint0000SignPilot.lean` |
| 93 | `Kepler.Text.ZTGPruneGlue0011` | 350 | `lean/Kepler/Text/ZTGPruneGlue0011.lean` → `lean/legacy/Kepler/Text/ZTGPruneGlue0011.lean` |
| 94 | `Kepler.Text.ZTGTrioCorners` | 4,871 | `lean/Kepler/Text/ZTGTrioCorners.lean` → `lean/legacy/Kepler/Text/ZTGTrioCorners.lean` |
| 95 | `Wt1Check.D11Plan` | 519 | `lean/Wt1Check/D11Plan.lean` → `lean/legacy/Wt1Check/D11Plan.lean` |

## 6. 生成式来源（95 个文件头扫描）

口径：文件头 **40 行**匹配 `机器生成|Machine-generated|generated by|不要手改|DO NOT EDIT|auto-generated`
（命中 43 个）；标记不在 40 行内时放宽到 **前 120 行** 取生成器名（另计入 0 个新生成器，
合计可读到生成器 43 个，`unknown` 52 个）。原 lane/日期取自文件头注释。

| 生成器/来源 | 文件数 |
|---|---:|
| `unknown` | 53 |
| `pipeline/interval/emit_lean.py` | 9 |
| `pipeline/lp/socert.py` | 9 |
| `iyou-sharpv2-slots-w1/tools/emit_modules.py` | 6 |
| `scripts/g4cert.py` | 5 |
| `scripts/emit_gate.py` | 4 |
| `lean/scripts/gen_lp_skeleton.py` | 1 |
| `pipeline/lp/parse_lpcert.py` | 1 |
| `scripts/gen_kit_prod.py` | 1 |
| `scripts/model.py` | 1 |
| `study/y4study.py` | 1 |
| `tools/mono.py` | 1 |
| `trio_gen_corners.py` | 1 |
| `work/emit_gen.py` | 1 |
| `work/verify_glue.py` | 1 |

生成物注意：重跑生成器会在**原路径**重建同名模块（与 legacy 副本并存），
典型如 `pipeline/lp/socert.py` 的 pilot 产物、`pipeline/interval/emit_lean.py` 的 Cases 产物、
`lean/scripts/gen_lp_skeleton.py` 的 LP 骨架。逐文件「文件 → 生成器 → lane → 日期 → 40 行内标记」
见 `lean/legacy/README.md` 的 provenance 表。

## 7. 验证记录（全部在 `/tmp/refactor-b5` 内、零 lean 进程）

| 检查 | 命令/口径 | 结果 |
|---|---|---|
| 死叶复检：被搬集合是否消失 | 重跑 `deadleaf.py`（同口径） | **0 个原名残留**（95 个模块全部只剩 `legacy.*` 形态，属预期） |
| 残留死叶 | 同上 | 16 个 = §4 的 7 个 Kepler 模块 + 9 个 scripts（均为判活例外） |
| 悬空 import | 全 `lean/`（排除 `legacy/`）行首 `import` 命中被搬模块名 | **0 处**（检查 11,081 个文件） |
| EXT 目标（无源文件的 import） | 迁入前 vs 后 | **完全相同**（238 条，其中 **221 条 = `gen-wt1` 的
`W1DC_*.lean` 生成物**，另 17 条是注释散文里的 “import cycle” 类误命中；均预先存在，与本次移动无关） |
| `Kepler.TextCapstone` 闭包 | 迁入前 / 后 | **868 / 868**，sha256 `55c04e66…` 相同，逐元素 `diff` 空 |
| `Kepler.Final` 闭包 | 迁入前 / 后 | **8,905 / 8,905**，sha256 `daa995a5…` 相同，逐元素 `diff` 空 |
| 验收静态自检 | `python3 scripts/check_acceptance_targets.py` | **CHECK PASS（0 条 FAIL）** |
| sorry 普查 | `python3 scripts/sorry_census.py --check --no-tsv` | **CHECK PASS**（SORRIED=48、cone-decl=496 不变） |
| rename 保真 | `git diff --cached -M --raw` | **95 个全 `R100`**（0 行内容改动） |
| 工作区形状 | `git status --porcelain` | **95 R + 1 新增**（`lean/legacy/README.md`） |
| patch 可重放 | 干净 worktree `004237b6` 上 `git apply` + `git write-tree` | tree `85b0986759bb…` = 车道 tree |
| patch 对最新主仓 | 干净 worktree `42812b30` 上 `git apply --check` | **RC=0** |

> 说明：`#print axioms` 类验收**未跑**——本车道规则禁止起 lean 进程；且本次是纯文件移动，
> 移动的 95 个模块都不在任何验收根（Final/TextCapstone）闭包内（§7 两行闭包为证）。

## 8. 文档 / 注释里的被搬模块名（**只列不改**）

### 8.1 任务点名的四份文档

`docs/tools.md` / `docs/module-map.md` / `docs/local-manifest.md` / `docs/packing-manifest.md`：
**0 处**引用被搬模块（按模块名边界 + 原路径双查）。

### 8.2 其他文档（42 处，均未改；建议按层处理）

账本层/入口层（AGENTS §6.1：先改这里，或按 §6 口径加注）：

- `docs/e2e-reachability-map.md:348` → `Kepler/T11Glue.lean`：已在账本叙事里描述「新模块…未 import 进
  `Kepler.lean` → 不入宇宙/锥」。**建议**：补一句「2026-11-28 已迁 `lean/legacy/Kepler/T11Glue.lean`，
  消费接线时从 legacy 取回」；或直接在下一轮刷新基线时并入 e2e 地图叙事。
- `docs/wrapup/INTERFACES-LP.md:48` / `:67` → `Kepler.Text.LP.LPAll`（接口表）：**建议**在表内加「位置」列
  或备注「已归档 legacy（B5）」，避免读者按原路径找文件。
- `DECISIONS.md:124` / `:130` → `Kepler/T11Glue.lean` / `Kepler/T11Proofs.lean`：DECISIONS 是**追加式**，
  **建议**追加一条「B5 归档」而不改原文。

pipeline 生成器 README（操作指令仍按原路径写，重跑生成器后会复原，**建议保留**）：

- `pipeline/lp/README.md:41,45,46,145,148,164,167,242,244` → `CertHello` / `CertRand12x20` /
  `CertPilot204880136538` / `PilotCM…Assembly`：这些是「`socert.py` 生成 → `lake build`」的操作说明，
  生成器会在原路径重建，**无需改**；若要严谨可加一行「旧产物已被 B5 移入 `lean/legacy/`」。
- `pipeline/lp/PILOTCM_PERF_NOTES.md:52,53` → 同族 benchmark 命令：属历史测量记录，建议加注不改。

历史层/归档（`docs/history/`、`docs/archive/`：**只增不改**，建议一律加 `ERRATA` 行）：

- `docs/history/changelog-archive-2.md:140`（T11Glue）、`:1054`（HullProbe）、
  `docs/history/lanes-landed.md:24`（T11Glue）、`docs/history/changelog-archive-3.md:807`（D11Plan）
- `docs/archive/priority-queue-2026-11-18-pre-nli-math.md:2674`（LPAll）、
  `docs/archive/lane-archives/hf-proof-map-EVIDENCE.md:264,271,273`、
  `docs/archive/lane-archives/island-deassembly-scout/EVIDENCE.md:402`（LpVocabW6B）、
  `docs/archive/lane-archives/mnt11-rolling/README.md:8`、
  `docs/archive/lane-archives/mnt11-rolling/M1/DELIVERY.md:9,26,44,48,66`（T11Proofs）、
  `docs/archive/lane-archives/reduction5-w0/Evidence.md:101`（LPPilot）、
  `docs/archive/scouts/case-format.md:4`（CTSKAJXY_delta_x4）、
  `docs/archive/scouts/fidelity-audit-v1.md:87,91,95,99` 与 `v2.md:164,165`（LocalAnchors）、
  `docs/archive/scouts/formal-lp-verify-scout.md:310`（LPAll）、
  `docs/archive/scouts/jgxzygw-scout.md:155`（PackingAuto1）
- `strategy/nil-math-20261118-glm53.md:36`（Ox3q1hS2bBox5CornersA）：strategy 快照，建议加注。
- `docs/assets/pa2-duu-work.lean.txt:68`（PackingAuto1）：资产引文，建议不改。

### 8.3 lean 源码注释里出现的被搬模块名（8 处，未改）

- `Kepler/TextCapstone.lean:6181` → `Kepler.Text.LP.LPAll`：`├─ lpTerminalBoundAll（Kepler.Text.LP.LPAll ✅内核真证装配）`
- `Kepler/Text/FhbG3posCurve.lean:32` → `Kepler.Text.FhbG3posEndpoint`：``g3c_endpoint_gamma4` is proven in `Kepler.Text.FhbG3posEndpoint`.`
- `Kepler/Text/LocalAuto1.lean:63` → `Kepler.Text.LocalAnchors`：`- `Kepler.Text.LocalAnchors` (bridge lane) deliberately does NOT import this`
- `Kepler/Text/LocalAuto38.lean:57` → `Kepler.Text.LocalAnchors`：`merge by deleting twins. `Kepler.Text.LocalAnchors` is NOT imported`
- `Kepler/Text/LocalConcl.lean:443` → `Kepler.Text.LocalAnchors`：`IMPORT CAVEATS.  (1) `Kepler.Text.LocalAnchors` cannot be co-imported with`
- `Kepler/Text/PackingAuto2.lean:68` → `Kepler.Text.PackingAuto1`：``fcc_compatible`): we do NOT import `Kepler.Text.PackingAuto1` (parallel`
- `Kepler/Text/PackingAuto21.lean:448` → `Kepler.Interval.Cases.C1965189142x34`：`G4 证书在库（`Kepler.Interval.Cases.C1965189142x34`），粘合待量产接线波. -/`
- `Kepler/Text/PackingAuto4.lean:56` → `Kepler.Text.PackingAuto1`：`-- NOTE: `Kepler.Text.PackingAuto1` is NOT imported: it and PackingAuto2`

说明：这些全是注释散文，**不是 import**；`PackingAuto2/4`、`LocalAuto1/38`、`LocalConcl` 的四处
本来就在说「我们**不** import 它」，与归档一致。需要提醒的是两处**证明资产**指涉：

- `lean/Kepler/Text/FhbG3posCurve.lean:32` 说 `g3c_endpoint_gamma4` 证在 `Kepler.Text.FhbG3posEndpoint`
  ——该模块现已入 legacy；若后续要直接引用该引理，需 `git mv` 取回（或确认是重复证明）。
- `lean/Kepler/Text/PackingAuto21.lean:448` 说 G4 证书在库（`Kepler.Interval.Cases.C1965189142x34`）
  「粘合待量产接线」——该证书现已入 legacy；接线车道需先取回。

## 9. 额外编辑（允许范围内的路径修正）

**无**。没有任何 `lean/` 下非 legacy 的 tracked 脚本/配置硬编码了被搬文件的**路径**；
扫描覆盖 `lean/**` 的 `*.py|*.sh|*.toml|*.json|*.yml|*.md`。唯一硬引用是模块名前缀
（`gen_m9.py` / `emit_lean.py` / `socert.py` / `childsplitgen.py`）与 `auto_gate.sh` 的 ROOTS，
两者都导致「不搬」而不是「改脚本」（改生成器输出语义超出本车道允许范围）。

## 10. 未解决项 / 风险

1. **生成物会回落原路径**（不是缺陷，但要知道）：重跑 `socert.py` / `emit_lean.py` /
   `gen_lp_skeleton.py` 等会在原路径重建同名模块，形成「legacy 副本 + 原路径新产物」并存。
   复活/清理由后续车道决定，README 已写明。
2. **替代装配根已归档**：`Kepler.Text.LocalAnchors`（注释明说「cannot be co-imported」，
   是一种备选桥根）、`Kepler.Text.PackingAuto1`（被 PA2/PA4 明确弃用的重复件）、
   `Kepler.Text.LP.LPAll`（LP 装配根，`Kepler/TextCapstone.lean:6181` 注释仍引用它）。
   三者都无 importer、无配置引用，机械上安全；但若有车道计划复用，需先 `git mv` 取回。
3. **`Wt1Check/D11Plan.lean`（519 行，2026-11-25 落库的 D11 生产 checker kit）已入 legacy**：
   它无 importer、生成器 `scripts/gen_kit_prod.py` **不在 git**（无法一键重建），
   但 kit 的同目录伙伴（`ZPlan.lean` 等）仍在 `Wt1Check/`。若 D11 接线启动，取回即可（import 目标未动）。
4. **注释漂移**：§8.3 的 8 处注释仍按原模块名叙述（含 2 处证明资产指涉）。本车道规则禁止改
   lean 源码内容，故只记录。
5. **行号时效**：本件所有 `file:line` 按 `004237b6`；主仓已前进到 `42812b30`（A3 改 Makefile），
   Makefile 相关行号已位移（`AxiomAudit` 目标 41 → 59）。README 内已改为不写行号。
6. **名字前缀误报风险（已处理但值得记录）**：`Kepler.Graphs.Cert` 会被 `Kepler.Graphs.Cert*`
   这类**族通配**文本命中（DECISIONS/PLAN 的 `native_decide` 例外条款），扫描已用词边界排除；
   反向的坑是 `PackingAuto1` 被 `PackingAuto15` 之类包含——也已用边界排除。
