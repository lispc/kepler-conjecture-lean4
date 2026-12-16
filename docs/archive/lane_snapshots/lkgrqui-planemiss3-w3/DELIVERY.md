# DELIVERY — lkgrqui-planemiss3-w3 (2026-10-28)

车道目标：终杀 `pmPlaneCrowding_p35`（TECOXBMv2 锥终端唯一残根）。**结论：
未全闭（残根 = 扇 σ-cycle winding + 平面度量挤压，超本车道预算）；交付
17 个新闭件（全标准三实测）组成终杀梯子的 rung 1–3：三重积代数基元、
传播二分引理（定理级）、annulus 弦–余弦桥（k=6 winding 常数）；残根
`pmPlaneCrowding_p35` 体保留原 sorry。基线 /tmp/LA35_stack15.lean（8,069 ln /
5 sorry 位）；草案 `drafts/LocalAuto35.lean`（8,429 ln / 5 sorry 位，零新增
sorry）；**全文件直译 exit 0**（/tmp/pm3_full2.log，8,441 ln 含 axcheck，
0 error）；kit apply-check PASS + roundtrip cmp 一致 + reverse-check PASS。

## ① 三步闭合度（任务书终杀路线）

- **步 (ii) 传播二分引理 — 已闭**：`pmPropDichCore_p35`（核心符号代数）+
  `pmPropDichotomyAt_p35`（BBs+fan 定理级条件化）：u 落镖 j 面平面 span
  ⟹ `(vv j × vv (j+1))·u⁺ = 0 ∨ (·)·u⁻ = 0`（u 的**至少一个**环邻进面）。
  精读 HOL 正本（TECOXBM.hl:311）证实：单步二分后纯三重积代数会停摆，
  HOL 原证是 **AFF_GT_INTER_AFF_SY 对自身沿 σ-cycle 的递归调用**
  （rho_node1/ivs_rho_node1 = 环后继/前驱）——完整传播须下一车道接
  azim_cycle 环理论。
- **步 (iii)-度量桥 — 已闭**：`pmDotNormDist_p35`（dot–norm–dist 恒等式）
  + `pmCosLe46_p35`（chord ≥ 2 ⟹ cos ∠ ≤ 2719/3969，即角 ≥ 2·arcsin(1/2.52)
  ≈ 46.74°）+ `pmCosGe78_p35`（chord ≤ 2.52 ⟹ cos ≥ 1031/5000，即角 ≤
  2·arcsin(2.52/4) ≈ 78.15°）——k=6 winding 挤压的两个精确常数。
- **步 (iii)-winding 收口 — 未闭（具名残留，下一车道输入见 ③）**：
  `pmPlaneCrowding_p35` 体原样保留。

## ② `#print axioms` 实测（/tmp/pm3_full2.log，全文件直译 exit 0）

| 件 | axioms |
|---|---|
| pmTripleCyc_p35 / pmCrossAddL/R_p35 / pmCrossSmulL/R_p35 / pmDotAddL/R_p35 / pmDotSmulL_p35 / pmDotNegL/R_p35 / pmSpanCoe_p35 / pmNormSqDot_p35 | [propext, Classical.choice, Quot.sound] |
| **pmDotNormDist_p35 / pmPropDichCore_p35 / pmPropDichotomyAt_p35 / pmCosLe46_p35 / pmCosGe78_p35** | **[propext, Classical.choice, Quot.sound] 全标准三（实测）** |
| pmPlaneCrowding_p35 | [propext, **sorryAx**, Classical.choice, Quot.sound]（唯一残根，未触碰） |
| sectorTriPlaneMiss_p35 / sectorTriCore_p35 / **TECOXBMv2_p35** | [propext, **sorryAx**, Classical.choice, Quot.sound]（根链不变，终端根仍 = pmPlaneCrowding） |

全文件 sorry 位 **5→5**（数量不变，逐根具名核对）：
`pmPlaneCrowding_p35`（draft :2690）、`EJRCFJD_p35`（:4840）、
`SUM_AZIM_EQ_ANGLE_EQ4_p35`（:6685）、`CARD_FF_EQ_CARD_SLICE_FF_p35`
（:6700）、`CARD_SLICE_FF_LE_3_p35`（:6714）——后四者基线既有。

## ③ 剩余与下一车道输入（终杀路线图，已数值核验）

1. **winding 骨架**（唯一结构性缺口）：环向方位序 = σ-cycle。
   `unique_azim0_point_fan` 要求邻居对不适用；需 `azim_cycle`/EE 特化
   （HOL：AZIM_CYCLE_EQ_SIGMA_FAN + sigma_fan_in_set_of_edge +
   FAN_IMP_EE_EQ_SET_OF_EDGE + LOFA_CARD_EE_V_1，TECOXBM.hl:311 递归段）。
   目标形态：「环点方位沿 σ 严格单调、步和 = 2π」的环特化件。
2. **k ∈ {4,5} 收口（纯计数，已验算）**：远对角 ∠(u,w) ≤ 2·arcsin(3.01/4)
   = 97.63°（cos 形式按 pmCosLe46 样版可封）；k=4：余 2 步 ≥ 262.4° 但
   每步 ≤ 97.63° ⟹ ≤ 195.3° 矛盾；k=5：余 3 步 ≥ 262.4°，至多 1 特殊边
   ⟹ ≤ 253.9° 矛盾。
3. **k=6 收口**：对角 3（对径）：余 3 步 ≤ 3×78.15° = 234.4° < 262.4°
   矛盾；**对角 2（硬核，已数值优化）**：设 u=x0, x1=x0⁺, w=x1⁺ ∈
   annulus [2,2.52]、邻 chord ∈ [2,2.52]，则 min dist(u,w) =
   2·2·sin(50.95°) ≈ **3.1065 > cstab**，在 (r_u,r_x1,r_w)=(2,2.52,2)、
   两邻 chord = 2 处达到。封闭路径：逐对 `sin²(δ/2) ≥ (4−(r−r')²)/(4rr')`
   （pmCosLe46 的 SOS 单调角分解样版）+ 远对 `sin²(S/2) ≤ (3.01/4)²`，
   耦合 S = δ1+δ2 全部 nlinarith/ring 可达。
4. 注意：任务书「非邻对 ≥ 120°」不成立（实为 ≥ 93.5° 且与半径耦合），
   必须走 3 的耦合挤压；本车道已在 PLAN.md ①.5 修正。

## ④ kit + apply-check + 闸 + commit 草案

- kit：`kit-planemiss3-incremental.diff`（371 ln，单一 hunk：基线 :2302
  pmC4AtDart_p35 之后**纯插入** 360 ln = 本车道 17 件；规范化
  `--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/…`）。
- apply-check：一次性 git 仓 /tmp/applycheck_repo_pm3 **PASS**；apply 后
  roundtrip `cmp` 与草案**逐字节一致**；reverse-check **PASS**（对最终
  8,429 ln 草案复测）。
- 闸命令（编排者执行）：`cd lean && bash scripts/auto_gate.sh
  Kepler/Text/LocalAuto35.lean TECOXBMv2_p35`
- commit 草案：`pmPlaneCrowding_p35 ladder rungs 1-3: triple-product
  algebra kit + propagation dichotomy (pmPropDichotomyAt_p35) + annulus
  chord-cosine bridge with exact k=6 winding constants (pmCosLe46/pmCosGe78),
  all standard-three; residual unchanged (lane lkgrqui-planemiss3-w3)`

## ⑤ 纪律

- 主仓 tracked 文件零改动；`git status --short` 原文：`??
  lean/Kepler/A2QITNPEAGlue.lean`（唯一 untracked，未触碰）；HEAD
  3f4c2939 未动；未跑 lake、未触 lean/.lake/（探针只读
  LEAN_PATH=$(cat /tmp/leanpath.txt)）；无 worktree/symlink。
- 探针单进程串行：probe1/2/3/4（mini，头部 2304 ln + 新件，错误迭代）+
  pm3_full / pm3_full2（全文件 + axcheck；final = /tmp/pm3_full2.log，
  exit 0 / 0 error）。
- 草案零新增 sorry/admit/native_decide；`pmPlaneCrowding_p35` 体原样；
  禁 `open Classical` 未违反；case split 全走 rcases/by_contra/omega/
  linarith/nlinarith；陈述冻结逐字（diff 为纯插入，无上下文改行）。
- 调用数/墙钟/token：见编排者计量（本车道约 75 次调用 / 墙钟 ≈ 2h，
  含 5 次 lean 探针 ≈ 35 min 编译）。
