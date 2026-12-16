# DELIVERY — `tsk-s2-study-w1`（T0：Tsk S2 数值研究 + straddle 拆解，零 Lean）

- 车道：`tsk-s2-study-w1`；工作区 `/tmp/tsk-s2-study-w1`；
  快照 `~/c17_backup/lane_snapshots/tsk-s2-study-w1/`。
- 主仓 `~/repos/kepler-conjecture-lean4` **tracked 零改动**
  （收线 `git status --short` 空）。零 Lean：未编译、未运行任何 `lean`；
  全部数值 = `tsk-opt-b-realize-w1` 快照镜像引擎的 Python sound 区间算术。
- 详细数据与方法：`STUDY.md`（本文件只给判词、偏差、UNRESOLVED）。

## 0. 判词

| # | 问题 | 结论 | 依据 |
|---|---|---|---|
| 1 | S2 三档怎么选 | **档 (ii) per-shard 包络（169 表 + 命名 Prop）**；档 (i) 核内 checkD2 NO-GO（7.25–10.74× HOL）；档 (iii) 全局界 NO-GO（86.9% flip + K 双轴判死） | STUDY §2，`envelope_summary.csv` / `d2ops.csv` / `rootbox_d2.csv` |
| 2 | 包络松多少 | **0 flip（5,212 clean 叶全保 lb>0）**；紧度 −1.20×（med）/−1.69×（max）；K 包络下 max 427 < 550；证书数据 5,212 表 → 169 表（33× ↓） | STUDY §2.1 [exact] |
| 3 | straddle 1,400 是什么 | **不是真分叉**：0 真 CROSS；全部守卫可证符号恒定（区间 + B&B + 守卫中心化二阶 C2，三级全收口，C2 min margin 1.53e-3）；细分不收敛（深度 8 仅缩 0.40×）⇒ 守卫分裂梯子定量判死 | STUDY §3.1 [exact] |
| 4 | 可直算多少 | **1,066/1,400（76.1%）转直算候选**（证书画像与 clean 叶相同）；**334（5.05%）thin**（守卫已证恒号但 lb≤0，全部在 30 个 all-straddle shard）⇒ p: 21.17% → 5.05% | STUDY §3.2 [exact mirror] |
| 5 | CPU·h 投影 | S0 现状 14.57 h = 2.31×（import-min 后 1.78× [EST]）；**T3a C2 消除 8.67–10.50 h = 1.37–1.66× [EST]**；T1 45.8–67.8 h；T4 26.6 h | STUDY §2.3 `projection.csv` |
| 6 | Design P 量产 | **GO-CONDITIONAL**，前置清单 7 条（N=16 全族核内重检、S1 闭合、S2=包络发射、import-min FG 重测、straddle 二选一、编译预算、验收红线） | STUDY §4.3 |

## 1. 与输入车道口径的偏差 / ERRATA

1. **m2b "+36.7 h / 8.2×"（档 i）**：结论成立，推导链修正——其 "20 s/表"
   来自 "python d2 0.24 s × 90×（FG 双通道 py→kernel 比）"。本车道两条独立
   模型给出 17–29 s/叶带（op-count 1.33M×12.6 µs = 16.7 s；py 比价 12.04×2.39
   = 28.8 s），20 s 落带内 ⇒ **判词不变、口径以本车道为准**（STUDY §2.0）。
2. **m2b "cell 级不可行 84.1% lb≤0"**：那是**根盒直接 d2 AD 的松表**的值正性
   失败率；本车道的**逐叶表包络**（不同构造，sound by construction）在全群体
   **0 flip**。工单里"注意值正性 ≠ 表有效性"的提醒已落实：两个构造都算了，
   严格分开入档（STUDY §2.1 表）。
3. **"`CurvTab.Valid` 核内检查 6,612→199 的成本收益"**：**不成立**，根因
   三条（64/199 根盒 AD D2-NONE [exact 重复核]；AD 成功处松表方向反了——
   核内只能证"包络 ≤ 松表"；逐叶证书核验 = 路线 C 字节爆炸）⇒ S2 在当前
   表示下任何形式都不能全核内闭合；档 (ii) 的真实收益是**数据面**（33×），
   不是核内义务面。STUDY §2.1"海市蜃楼"段。
4. **pilot "1.84× 只有 p→0 才可达"**：方向正确但机制更新——p→0 的可行路径
   是**守卫证书**（C2），不是叶分裂（m2 已判死守卫分裂，本车道给出定量
   版本：深度 8 仅缩 0.40×）也不是全局界（86.9% flip）。T3a 实现后
   p = 5.05%（334 thin），投影 1.37–1.66× [EST]。
5. **pilot D1 记账小修**：6,612 叶 + 169 表 = 6,781 单元（不是 +199）⇒
   0.874× HOL（原 0.877×，差异来自 30 个 all-straddle shard 无表）。

## 2. 本车道新增事实（全部可在快照复跑）

1. 全群体逐叶 sound 表与 lb（5,212 叶，min +5.311e-3）——pilot 的 169-shard
   抽样升级为全群体 [exact mirror]；kBox0/kBox410/kBox6485 与 pilot 逐位核对。
2. straddle 全拆解：6 个结构性守卫（ite #0,9,18,27,37,49，条件 223 节点，
   |A|−√(4xᵢ²B) 形）；C2 梯子全收口（B&B 在 C2-first 下从不需要）；
   1,066 转化 + 334 thin（thin ⊆ all-straddle shard，mixed shard 100% 转化）。
3. 包络三档 + tree-cell 中间粒度全表（d2–d5 全 0 flip）。
4. d2 通道 op-count（1.33M/叶）与根盒 AD 失败集（恰好 64/199，与 m2b p7 一致）。
5. T3 包络（clean∪converted）：199 表 / 13 flip（全转化叶）⇒ 13 叶逐表覆盖
   即回到 0 flip（`leaf_tables_conv.json` 已含其表）。
6. K 双锚：own 表 K∈[123,330]（n=214）；shard 包络 K∈[?,427]（n=169）。

## 3. UNRESOLVED（收线时点）

1. **J5（334 thin 叶分裂梯子）全量未产出**：进程在 ~220/334 处退出
   （多进程 resource-tracker 关停告警、无 traceback；行缓冲未落盘，
   `data/thin_split.csv` 0 行；按编排者指令不重启）。记账采信**单叶完整试点
   kBox6219**：64 子盒 45 OK / 19 bad，对 8 个 bad 二级细分 0 闭合、
   子盒 lb 反而更深（−3.8e-2）——**fy 向 0 下探吃掉分裂收益**。
   ⇒ thin 分裂梯子 **OPEN → 按不可行倾向记账**，残余 334 叶回落定格
   （`checkPosTMHullP`，0.78 s/叶摊销）。**消除计划 P1 不依赖 J5**；
   P2（thin 分裂）移出计划，重启需新反例证据。适用范围限定：当前表示
   （F16+FG S=64+逐叶曲率表）/当前 2⁶ 全轴分裂策略/当前预算。
2. C2 核内实现成本（+0.7–1.2 s/叶 [EST]）与 checker 分支/证明（[EST 300–500]
   行）未实现未测；C2 括号当前为 float+Fraction 口径（margin ≥1.53e-3），
   Lean 形态须换 FG-outward 证书（预期鲁棒，未核内验证）。
3. N=16 政策全族核内通过未证（继承 pilot UNRESOLVED-1，量产前置第 1 条）。
4. S=64 vs S=164 逐位等价仅 2 叶核内 + 169 shard 镜像（继承）；本车道全群体
   镜像用 S=64。
5. K 样本 n=214 可能含 m2/本车道少量重叠（不影响分布结论）。
6. import-min 后 FG 模块 ≈4.1 s 是 [EST]（empty 1.71 s + floor 2.39 的加法
   外推），需一次 Lean 探针钉死（量产前置第 4 条）。

## 4. 红线核对

- 主仓 tracked 零改动（`git status --short` 空，收线复核）。
- 零 Lean（无编译、无 `lean` 进程、无 olean 触碰）；主仓 `.lake` 只读未触碰。
- 无新 axiom/sorry/native_decide（本车道不产 Lean 产物）。
- 数值结论全部带 [exact]/[sampled]/[EST] 标注（STUDY.md）。
- 交付物 0 symlink（`SHA256SUMS` 已生成并核对）。

## 5. 收线附记（J5）

- J5（`gen/s7_split_thin.py`，334 thin 叶 × 2⁶ 子盒全管线）在本车道**未产出**：
  进程 ~220/334 处退出（平台/harness 侧进程组终止，无 Python traceback；
  csv 缓冲未落盘 ⇒ 0 行）。**不重启**（编排者指令）。
- 记账（STUDY §3.3）：thin 分裂 OPEN → 不可行倾向；残余 334 叶回落定格；
  消除计划 P1（C2 守卫证书通道）不受影响——其设计与投影自始不依赖 J5。
- 单叶试点 kBox6219 的完整数据点保留在收线报告与本附记（64 子盒 45 OK/19
  bad；8 bad 二级细分 0 闭合；子盒 lb −3.8e-2）。如需全量重试，脚本与
  复现命令在快照 `gen/`（属新车道工单，非本车道残余）。
