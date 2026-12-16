# DELIVERY — precompile-integration-w1

日期：2026-11-23（开工 06:58，收线 ~07:20 local；计算/建池 <10 min，全车道约 20 min，预算 4 h 内）。
主仓 HEAD 开工 `c310df80`；本车道**零主仓写入、零 `.lake` 写入、零 commit/apply、零 `lake`、
零新增公理**。安装主池需用户另行明批。

## 0. 判词

| 项 | 判词 |
|---|---|
| Phase 1 — 300 shard + HexTop 只读可安装性 | **GO（可安装）**：300/300 逐件 import + 公理集 + 陈述哈希 MATCH；301 件依赖 0 blocker |
| Phase 2a — shadow 池 580/580 shard 审计 | **PASS**：580/580 MATCH（Quad 92 / Pent 198 / Hex 290） |
| Phase 2b — 根面 replay | **BLOCKED**：`Kepler.Graphs` 首缺；安装 301 后仍剩 1,028（Final 闭包）/1,031（重扫口径）非 shard 模块 |
| 安装 | **未安装**（提案 `INSTALL_PROPOSAL.md`；目标 301 文件，主池当前 0 existing） |

## 1. Phase 1 明细

- 清单：`data/missing300.txt` = HexR **219** / Hex **66** / PentR3 **10** / HexR2 **5**
  （与 `rescan_missing_2026-11-22.txt` 精确一致）。
- Shadow 池：主池 Kepler 树 `cp -Rc` + 300 shard olean + HexTop；olean 8,005、
  **symlink 0**、non-regular 0；`evidence/shadow_pool.txt`。
- 逐件审计（plain lean，无 dylib，串行 300 次）：
  - import **300/300 rc=0**（零失败，故无 error 原文可报）；
  - 公理集恰 `{propext, Classical.choice, Quot.sound, <shard>._native.native_decide.ax_1_1}` **300/300**；
  - 陈述哈希对 `docs/trust-base.tsv` **300/300 MATCH**；
  - 源 SHA island==主仓 300/300；olean SHA island==phaseD 归档 300/300；字节==measurements 300/300；
  - 峰值 RSS 1.45 GB，总 wall 286.5 s。
- 依赖闭包：340 模块；主池缺 301（= 300 + HexTop）；island 全部具备；**0 blocker**；
  非 CertShards 缺件（Graphs 298 / Text / Interval）不被 shard 依赖。
- **偏差（UNRESOLVED-口径）**：`PROD_MANIFEST.tsv` 没有 CertShards 行（986 行 = 985 依赖 + bundle），
  任务书要求的"olean SHA = manifest 对应行"不可用；改用 `phaseD/olean` 归档 SHA + measurements
  字节双表，300/300 一致；HexTop 有 manifest 行（`d8172187…`）且一致。

## 2. Phase 2 明细

- 580/580：`logs/audit580/{Quad,Pent,Hex}.log`，`data/audit580_checked.tsv`；
  单族 1.1–1.4 s，峰值 1.58 GB；覆盖"主池构建的 280 + Phase D 的 300"混载组合。
- 根面：shadow 与主池均 rc=1，原文
  `object file '<POOL>/Kepler/Graphs.olean' of module Kepler.Graphs does not exist`；
  `Final.olean`/`Assembly.olean` 在主池存在；5 条 tri 公理所在 `CertTri.olean` 在主池存在。
- 缺口（详见 `ROOT_REPLAY_GAP.md`）：
  - Final 源闭包 8,849；主池缺 **1,329**（CertShards 300 + Graphs 非 shard 298 + Text 446
    + TameSpine 267 + Interval 18）；
  - shadow 安装 301 后剩 **1,028**（Graphs 297 + Text 446 + TameSpine 267 + Interval 18）；
  - 重扫口径 missing 1,332；安装 301 后剩 **1,031**；两口径差 3 件已逐件定位（NliBanks27 种子）。
  - 不给 ETA：剩余 1,028 件需常规定向编译。
- Harness：`prod/run_acceptance_replay.sh`（585 名单读 trust-base，不手抄；0 PASS / 2 BLOCKED /
  3 FAIL / 4 CONFIG）；shadow 实测 **BLOCKED rc=2**；PASS/FAIL 解析器用合成数据三组单测通过。

## 3. 安装提案摘要

- **301 文件 / 300,299,752 B（≈286.4 MiB）**：300 shard olean（5,303,640 B）+ HexTop
  （294,996,112 B）；逐文件 relpath/bytes/sha256 见 `data/install301.tsv`。
- 依赖：340 模块闭包内、主池仅缺这 301；无额外依赖需补。
- 回滚：301 个目标在主池**当前全部不存在**，删除即回滚；不涉及 tracked 文件/git。
- 风险：主池 40/41 个依赖 olean 与 Phase D 构建字节不同（源 SHA 全同），属混载；
  shadow 300/300 加载与哈希验证未发现漂移；不装 dylib（olean 加载不需要）；安装不解除根面 BLOCKED。

## 4. 预算

- 计算：300 件审计 286.5 s + 580 审计 3.8 s + 根面/harness 数次 ~1–2 s + 建池 1.8 s；
  总计 < 10 min CPU 墙钟，加读证据/写文档全车道约 20 min，**4 h 预算内**。
- guard：1 lean、最大 RSS 1.58 GB、pressure 1；未触发等待/止损。

## 5. UNRESOLVED 清单

1. `PROD_MANIFEST.tsv` 无 shard 行（口径偏差，已用替代证据链，见 §1）。
2. 重扫 1,332 与 Final 闭包 1,329 的 3 件差（已定位，非数据损坏）。
3. 依赖 olean 混载的全库共存证据仅限 340 模块闭包（禁 `lake build`，不做全树验证）。
4. 根面 PASS 未达成（缺 1,028 件非 shard 模块；`Kepler.Graphs` 首缺）。

## 6. 下一步建议

1. 用户明批后按 `INSTALL_PROPOSAL.md` 安装 301 件，并用 `run_acceptance_replay.sh`
   确认仍为 BLOCKED（防假 PASS）+ 主池重跑 580/580。
2. 池恢复的下一步是 1,028/1,031 件非 shard 常规定向编译，优先 `Kepler.Graphs` umbrella
   与 Text/TameSpine；本车道不排 ETA、不预支。
