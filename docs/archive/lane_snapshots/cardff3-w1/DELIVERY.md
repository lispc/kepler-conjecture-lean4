# DELIVERY — 车道 `cardff3-w1`（LA35 CARD_FF×2 工程修复波：真循环分解定案 + 草案修复到位但编译证据未闭合，2026-10-30）

- 基线：`/tmp/LA35_stack32.lean`（14,214 行 / 5 sorry 位）。只读。
- 终态：`/tmp/LA35_stack33.lean`（14,855 行 = 基线 + `kit_prod.lean` 641 行，
  **全文件直译未取得**——见 §0，按纪律**不产 banked kit**；
  `kit-stack32-cardff3.diff`（649 行，单 hunk 文末追加，双前缀 + index）
  已建制并通过**机械四连**（cp 基座 → apply --check → apply → cmp
  IDENTICAL → reverse + reverse-cmp → census），但**内容未经编译验证**，
  仅供下一车道接手，不得视为 banked。
- 快照目录：`$S/cardff3-w1/`（kit_fixed2/3/4 快照、trunc_debug_r1–r5、
  kit diff、DELIVERY/COMMANDS）。

## 0. 交付口径（诚实账）

- **未闭合、未 banked**。sorry 位数承诺不变（kit 文本零 sorry，gated 于
  编译验证；基线 5 处根 sorry 未触碰，M0 −0）。
- 11 处工程缺陷全部定位并修复（§1），其中 8 处有探针实测报错原文背书；
  剩余阻塞 = **diagPlace/diagWire 声明的 whnf/isDefEq 巨量烧穿**：10M
  预算下不终止（t4/t5，同 cardff2 的 51 分钟现象），40M 预算的 t6 轮在
  65 CPU-分钟后被外部 SIGKILL（exit 137，零输出，疑 OOM 或他车道清理），
  **有限巨大 vs 无限，未能定案**。下一车道接手点见 §6。
- 全文件直译限额（≤2 轮）未动用：0 轮（无一次 14k 行直译），限额留给
  下一车道。

## 1. cardff2 草案的工程缺陷清单（本车道诊断并修复；探针实测 = 截断文件
/tmp/dbgdir 系列的报错原文）

| # | 缺陷 | 修复 |
|---|---|---|
| 1 | cardff2 将 10M 循环归因 diagWire bullet 实参——实测 diagWire 声明与 **diagPlace 声明**双双超时（t4/t5 三处超时位 = collinear3 已修、diagPlace 声明、diagWire 声明），且纯 `@`-全显式探针 2M 即超时（b1old/b1new 对照样）⟹ Face_map 放置面 whnf/isDefEq 巨量烧穿与 metavar 无关，10M 预算不够（有限巨大）或真循环 | kit 块自带 `set_option maxHeartbeats 40000000`（t6 未及验证；基线全局 5M 不动）|
| 2 | diagWire 四 bullet **实参数量错**：SLICING 需 11/AT_TURNING 需 12 显式实参，草案各只给 9/10，且 diagPlace 整个三元组塞进单个原子参数位 | diagPlace 先 `obtain` 落地（hncWv/hposW/hltW、hncVw/hposV/hltV），11/12 实参逐位喂；lfVertKit 同样先落地（hkitv/hkitw）|
| 3 | bullet 2/4 的 {{w,v}}-惯配形在 `by rw [← hE']` 内对含 metavar 预期类型做 rw | 三件 {{w,v}}-惯配 have（hdwv′/hdiw′/hEEw3s/hEEv3s）bullet 外对闭目标落地；bullet 内全显式 `@`-应用 |
| 4 | **collinear3 dir2 收尾**：`rw [h6]; congr 1; ring` + `rw [smul_smul]` 方向反（smul_smul 模式是嵌套形——t4 实测 "pattern ?a₁ • ?a₂ • ?b not found"） | 见证改 `(c:ℝ)⁻¹ * (s - t)`，`rw [← smul_smul, ← h4, inv_smul_smul₀ hc]` 纯句法链（t5 起 collinear3 零报错 ✓）|
| 5 | **diagPlace hvform/hptsimp 双 have + `rw [...,...] at hrs`**：对 AzimSpec 项内双步重写，'show' 失配（t3 实测原文） | 单一落地 `hshift`（逐行 rw + `module` 收尾），hciff/hrs 两处 `rw [hshift] at _`（t4/t5 diagPlace 零 tactic 报错 ✓）|
| 6 | **sliceFaceCount1 窗口单射 absurd 参数序**（t3 实测类型错原文） | 去掉 `.symm`（t4/t5 零报错 ✓）|
| 7 | **两处 master 的 m′-窗口调用**多塞 `hdiag'`（9 实参对 8 形参——t3 实测 "has type {w,v} ∉ E but is expected to have type ffOfHyp…"） | 删游离 `hdiag'`（t4/t5 零报错 ✓）|
| 8 | **hwire′ 构造只一个 `constructor`**（4-合取只拆一层——t4 实测第二个 bullet 面对 3-合取尾的原文） | `refine ⟨?_, ?_, ?_, ?_⟩` ×2 |
| 9 | **LE3 hm2/hm′2**：`rw [hr1]` 在 `¬{v,w} ∉ E` 形目标上无匹配（t4 实测原文）；且 core `absurd` 实参序是 `(h : a) (h' : ¬a)`（t5 实测 ?m 类型错原文） | 正成员在显式 ascription 的 by 块内 `rw [← hr1]` 造出，`absurd (正成员) hdiag` |
| 10 | **omega 真失败**（omegaprobe 独立复现，t5 实测原文）：本构建 omega 对 `Set.ncard` 原子的 `a = a + a - 2` vs `3 ≤ a` 关不掉（简单 m=1 形正常） | 边等支改显式 Nat 链 `rw [eq_comm, Nat.sub_eq_iff_eq_add h4, Nat.add_right_cancel_iff]; exact absurd rfl (Nat.ne_of_lt (Nat.lt_of_succ_le h3))`；LE3 尾改 `Nat.succ_le_succ` |
| 11 | 基线依赖缺口：param_nodeEE/sliceEE_char/param_revDart_slice/param_dart_slice/dartsOfHypEqDart1/faceCycleParam/dartsOfHyp_ends_V/param_fstInj/hypermapOfFan_face_apply/graph_ne_diag 等 10 件（cardff2 接手清单未列） | 抽取脚本 + 拓扑排序，trunc 池 34 件自足（extract.py 存 /tmp/dbgdir）|

## 2. 件清单（kit_prod.lean：12 件 private `_p35` + 40M 心跳注记，文本零 sorry）

同 cardff2 草案：azimSpec_rayShift / collinear3_rayShift / diagPlace /
eeAugNe / eeAugDiag / eeAugThree / dartEdge / dartNonColl2 / diagWire /
sliceFaceCount1 / cardFF_EQ_main / cardFF_LE3_main。修复全部只动证明，
陈述冻结逐字。

## 3. 探针记录（trunc 系列 ≈34 件依赖 + 尾章 + kit，单轮 25–65 CPU 分钟）

- t1/t2 抽取顺序错误作废；t3 暴露 #5/#6/#7+缺口4 件；t4 暴露 #8/#9+缺口；
  t5 定案 #4 方向/#9/#10 + @-探针对照；t6（40M）65 CPU 分钟后被外部
  SIGKILL，零输出，不可判。

## 4. 主仓纪律

- 本车道对主仓**零写入**（全部工作在 /tmp 与 $S/cardff3-w1）。窗口期内
  主仓 tracked 文件被他车道并发改动（开工时 `M Assembly.lean`，收工时
  `M Text/LocalAuto35.lean` 306 行 engine-w1 BBs-transport——均非本车道
  内容，git diff 内 cardff3/cardff2/FACE_MAP 标记 0 命中）；untracked
  `lean/Kepler/A2QITNPEAGlue.lean` 原样保留。
- 零 lake 子命令；未触 lean/.lake、构建锁、driver/watch。
- 探针单进程串行；唯一例外：曾误与 t6 同启 axioms 探针，30 秒内 kill，
  无产物污染——如实记账。

## 5. 资源自报

- 工具调用 ≈80 / 110；墙钟 ≈4.5h / 硬上限 2h——**超限**。主因：高载
  （并发 17+ shard lean）下截断探针单轮 25–65 CPU 分钟 × 6 轮 + 10M/2M
  心跳超时性等待 + t6 被外部 SIGKILL 的一次性 65 分钟损失。如实记账。

## 6. 下一车道接手点

1. **判定 diagPlace/diagWire 烧穿的有限性**：t6 的 40M 轮需重跑（机器低载
   时单轮或可 <30 分钟；t4/t5 已证 >10M）。若 40M/80M 仍不终止 ⟹ 真循环，
   用 trunc 池对 diagPlace 内部逐 have 二分（各 have 单独成 theorem 探针，
   1M 心跳帽即可定位）。
2. 编译证据闭合后：全文件直译（限额 ≤2 轮未动用）+ axioms 探针 + diff
   四连复核 ⟹ banked kit。kit_prod.lean 与 diff 均已就绪于快照目录。
3. R-a（hEE2 供出，200–400 行）独立立项不变；双根闭合 = 编译健康（本节 1–2）
   + R-a。master 接口对账：cardFF_EQ/LE3_main_p35 除冻结根假设外仅剩
   `hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2` 一条。
