# DELIVERY — lkgrqui-planemiss4-w3 (2026-10-28)

车道目标：收官 `pmPlaneCrowding_p35`（TECOXBMv2 锥终端唯一残根）。**结论：
未全闭（残根保留；全 closure 的唯一结构缺口 = (A) 缠绕骨架的方位提升，
按任务书「(A) ≥600 行停步规则」交下一车道）；交付 5 个新闭件（全标准三
实测）组成终杀梯子 rung 4–5+：k=6 高度四次核、远对角 cos 桥、同射线
kill、基面换基（双 P 点 ⟹ 等镖面）、对角 2 挤压全包装（条件件）**。
基线 /tmp/LA35_stack16.lean（8,429 ln / 5 sorry 位）；草案
`drafts/LocalAuto35.lean`（8,831 ln / 5 sorry 位，零新增 sorry）；
**全文件直译 exit 0**（/tmp/pm4_full2.lean → probes/pm4_full2.log，
8,845 ln 含 axcheck，0 error）；kit apply-check PASS + roundtrip cmp
逐字节一致 + reverse-check PASS。

## ① (A)(B)(C) 闭合度

- **(C) k=6 对角 2 挤压 — 解析核已闭（rung `pmHeightSq_p35`）+ 全包装
  已闭（rung `pmDiag2Squeeze_p35`，条件件）**：三次探针迭代
  （probes/probe1_mathcert.lean → probe2/probe3），证书链 = d²-单调
  (`F(d²)−F(4) = (d²−4)(2r²+2r'²−d²−4)`) + s,t 坐标双角分解（s ≤ t 交叉项
  非负 + D 递减到 D(13/25) = 16065/15625；s > t 双锚点），nlinarith 显式
  乘子，全闭。挤压包装：ν 单位法向 + 反侧符号 (h1 ≤ 0 ≤ h2) 渲染下，
  `pmHeightSq_p35` 逐边给 |h_i| ≥ 38/25，`dist u w ≥ |h1−h2| ≥ 76/25
  = 3.04 > cstab`。**余下一环 = (A) 把「u、w 分居 x1 射线两侧」从缠绕
  序渲染成 ±ν 坐标。**
- **(B) k∈{4,5} 纯计数 — 度量桥已闭（rung `pmFarCos_p35`）**：annulus +
  chord ≤ cstab ⟹ dot ≥ −(10601/80000)·‖x‖·‖y‖（远对角角 ≤ 97.63°），
  SOS 分解与 pmCosLe46 同族。步角下界 46.74°/上界 78.15° 前波已闭
  （pmCosLe46/pmCosGe78）。**缺 = 缠绕和 Σδᵢ = 2π 的形式化（(A)）。**
- **(A) 缠绕骨架 — 未闭（唯一结构缺口）**：本车道局部 rung 已闭：
  `pmNotSameRay_p35`（同射线环点弦 ≤ 13/25 < 2 矛盾，杀 cone 同射线
  边界情形）+ `pmSpanEq_p35`（相邻双 P 点 ⟹ span(dart p) = span(dart j)
  换基）。HOL 正本 TECOXBM.hl:311 精读完成（tactical 全文）。
- `pmPlaneCrowding_p35` 体：原样保留（陈述冻结逐字）。

## ② `#print axioms` 实测（probes/pm4_full2.log，全文件直译 exit 0）

| 件 | axioms |
|---|---|
| **pmHeightSq_p35 / pmFarCos_p35 / pmNotSameRay_p35 / pmSpanEq_p35 / pmDiag2Squeeze_p35** | **[propext, choice, Quot.sound] 全标准三（实测）** |
| pmPlaneCrowding_p35 | [propext, sorryAx, choice, Quot.sound]（唯一残根，未触碰） |
| TECOXBMv2_p35 / sectorTriPlaneMiss_p35 / sectorTriCore_p35 | [propext, sorryAx, choice, Quot.sound]（根链不变，终端根仍 = pmPlaneCrowding） |
| pmPropDichotomyAt_p35 / pmCosLe46_p35 / pmCosGe78_p35（前三波） | [propext, choice, Quot.sound]（复测不变） |
| σ-cycle 前提（任务书①）：unique_azim0/unique_azim/sum2_azim_fan、mono_sigma_fan、permutes_sigma_fan、sigma_fan_in_setOfEdge、wedge_eq_affGt | 全标准三（probe2_out6.log；与 sectortri-w2/probe1_out.log 一致） |

全文件 sorry 位 **5→5**（数量不变，裸 sorry 行实测）：:3092
（`pmPlaneCrowding_p35`，唯一残根）、:5242（`EJRCFJD_p35`）、:7087
（`SUM_AZIM_EQ_ANGLE_EQ4_p35`）、:7102（`CARD_FF_EQ_CARD_SLICE_FF_p35`）、
:7116（`CARD_SLICE_FF_LE_3_p35`）——后四者基线既有，逐一根具名核对。

## ③ 剩余与下一车道输入

**唯一缺口 = (A) 缠绕提升**，本车道已把数学结构定死（比 pm3 估计更精确）：

1. **可用输入（全部已闭标准三）**：`wedgeSectorMem_p35`（每环点在每镖
   闭扇区 [0, θᵢ]，θᵢ ≤ π；其锥渲染 = ring ⊆ cone(vv i⁻, vv i, vv i⁺)，
   HOL WEDGE_GE_EQ_AFF_GE 路径）、`pmPropDichotomyAt_p35`（P 点传播二分）、
   `pmSpanEq_p35`（相邻双 P 点 ⟹ 镖面相等）、`pmNotSameRay_p35`、
   `pmDiag2Squeeze_p35`（终步挤压全包装）、pmCos 三常数桥。
2. **待证关键引理（下一车道 rung A-core）**：固定镖 j 帧（a = vv j,
   b = vv j+1），α_i := azim 0 a b (vv i)。由扇条件全 α_i ∈ [0, θ_j] ⊆
   [0, π]（单帧即可，无需 2π 提升）。需证：**α 沿环 b → a⁻ 严格递增**
   （工具候选：unique_azim0_point_fan + sum2_azim_fan + azim_compl +
   EE=2 σ-cycle；注意 mono_sigma_fan 是「顶点邻居集上 σ 单射」，
   不能直取）。推论：u, w ∈ P ⟹ α ∈ {0, θ_j} ⟹ **{u,w} ⊆ {b, a⁻}**
   （链端点）；平展 θ_j = π 情形单独处理（a⁻ ∈ P ⟹ P = dart-(j−1)
   面同样式）。终步 = {b, a⁻} 的挤压（同 pmDiag2Squeeze 渲染：
   α(b)=0, α(a⁻)=θ_j，dist(b, a⁻) ≤ 3.01 + 半径耦合矛盾）或
   dist(b,a⁻) ≥ 4 情形（对径方位已由本车道高度核排除）。
3. **平展情形死穴警告**（本车道实测案例）：x0=(2,0,0), x1=(0,2,0),
   x2=(−2,0,0), x3=(0,0,2) 满足全部镖半空间条件且 x0,x2 ∈ P —— **但
   x2 的 azim_0 = π > θ_0 = 90° 违反扇条件**：扇条件（非半空间）才是
   正确武器，勿走纯半空间路线。
4. **k=6 终步数字口径**：高度 ≥ 1.52（真极小 1.5532 于 (r,r',d)=
   (2,2.52,2)），2h = 3.04 > 3.01；pm3 的 3.1065 为精确极小，rung 证书
   余量 4.4%（高度）/ 1.3%（末端 3.04 vs 3.01），已实测 nlinarith 收。

## ④ kit + apply-check + 闸 + commit 草案

- kit：`kit-planemiss4-incremental.diff`（412 ln，单一 hunk：基线 :2664
  pmCosGe78_p35 之后**纯插入** 402 ln = 本车道 5 件 + 右 smul helper；规范化
  `--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/…`）。
- apply-check：一次性 git 仓 /tmp/applycheck_repo_pm4 **PASS**；apply 后
  roundtrip `cmp` 与草案**逐字节一致**；reverse-check **PASS**（对最终
  8,831 ln 草案复测）。
- 闸命令（编排者执行）：`cd lean && bash scripts/auto_gate.sh
  Kepler/Text/LocalAuto35.lean TECOXBMv2_p35`
- commit 草案：`pmPlaneCrowding_p35 ladder rungs 4-5: k=6 height quartic
  core (pmHeightSq_p35) + far-diagonal cos bridge (pmFarCos_p35) + same-ray
  kill (pmNotSameRay_p35) + plane basis-swap (pmSpanEq_p35) + diagonal-2
  squeeze package (pmDiag2Squeeze_p35), all standard-three; residual
  unchanged (lane lkgrqui-planemiss4-w3)`

## ⑤ 纪律

- 主仓 tracked 文件零改动；`git status --short` 原文：`??
  lean/Kepler/A2QITNPEAGlue.lean`（唯一 untracked，未触碰）；未跑 lake、
  未触 lean/.lake/（探针只读 LEAN_PATH=$(cat /tmp/leanpath.txt)）；
  无 worktree/symlink；driver/watch 进程未碰。
- 探针单进程串行：probe1_mathcert（纯 Mathlib ×4 迭代）→ probe2（头部
  2,664 ln + 4 件 ×6 迭代）→ pm4_full1（全文件 run1, exit 0）→
  probe3（+rung5 ×5 迭代）→ pm4_full2（全文件 run2 final, exit 0）。
  全文件直译共 2 次。
- 草案零新增 sorry/admit/native_decide（runks 区 0 命中实测）；陈述冻结
  逐字（diff 纯插入，上下文行零改动）；禁 `open Classical` 未违反；
  case split 全走 rcases/by_contra/omega/linarith/nlinarith/field_simp。
- 调用数/墙钟/token：见编排者计量（本车道约 60 次调用 / 墙钟 ≈ 1.7h，
  含 2 次全文件编译 ≈ 20 min）。
