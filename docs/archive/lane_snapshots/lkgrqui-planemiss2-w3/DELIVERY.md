# DELIVERY — lkgrqui-planemiss2-w3 (2026-10-28)

车道目标：闭合 `sectorTriPlaneMiss_p35`（TECOXBMv2 锥最后残根）。**结论：
未全闭（残根本质为扇理论平面 winding + 度量挤压，超本车道预算）；C1–C4 四支
的渲染/归约全部闭合并收敛到单一具名残根 `pmPlaneCrowding_p35`（新），交付
5 个新闭件（全标准三实测）+ 残根统一 + kit/闸输入。** 基线
/tmp/LA35_stack14.lean（7,865 ln / 5 sorry 位）；草案
`drafts/LocalAuto35.lean`（**8,069 ln / 5 sorry 位**，其中 sectorTriPlaneMiss
原 sorry 位被四支归约替换，唯一新残根 = pmPlaneCrowding_p35）；全文件直译
**exit 0**（probes/full_pm2_ax.log，LEAN_PATH 探针单进程串行，0 error）。

## ① C1–C4 分支闭合度

`sectorTriPlaneMiss_p35` 陈述冻结逐字；体由 `sorry` 改为四支真归约（每支
`¬(A ∧ B)` ⟹ 消费对应 AtDart 条件化件 + `pmPlaneCrowding_p35`）：

- **C1**（φ_u = φ_w = 0）：`pmC1AtDart_p35`（wave-1 已闭）⟹ 两端点落镖面
  span + 全环闭半空间 ⟹ `pmPlaneCrowding_p35 @ dart j`。**归约闭；终杀开**。
- **C2**（φ_u = φ_w = θ）：`pmC2AtDart_p35`（wave-1）⟹ 两端点落 span 面
  `aff {0, vv j, vv (j+k−1)}`；该平面即 dart-(j+k−1) 面平面
  （`wedgeVvAddK_p35` 周期回写 `vv (j+k) = vv j`，omega 需 `hscs.2.1`）
  ⟹ `pmPlaneCrowding_p35 @ dart j+k−1`。**归约闭；终杀开**。
- **C3**（φ_u = 0 ∧ φ_w = π）：**新 `pmC3AtDart_p35` 闭**：π-渲染
  `pmRenderPi_p35`（azim = π ⟹ 面平面 span，`azim_frame_spec` +
  `rep_smul_of_zOf` + `Complex.exp_pi_mul_I` 逆方向）+ **θ_j = π 强制**
  （`wedgeSectorMem_p35`：φ_w = π ≤ θ_j ≤ π）⟹ `pmPlaneCrowding_p35 @ j`。
- **C4**（φ_u = π ∧ φ_w = 0）：**新 `pmC4AtDart_p35` 闭**（C3 镜像）。
- 注意：θ_j < π 时 C3/C4 由 sector bound 直接 killing（已并入 C3/C4
  渲染件的 θ = π 结论）；残根只剩平镖构型。

**残根统一（具名）**：`pmPlaneCrowding_p35`（:2330 区，唯一新 sorryAx 根）：
两端点同落镖 j 面平面 span + scsDiag + `dist u w ≤ cstab` + BBs 样板 ⟹
False。HOL 路线三步已写入其文档：*(i)* 全环闭半空间 = `pmCrossGeDart_p35`
（本车道已闭，恰为 HOL CROSS_DOT_POS_SY 的 sin 桥替代）；*(ii)* 面内点向
环邻传播：`(x×x⁺)·b = β·det(b,c,x⁺)`、`(x×x⁺)·c = −α·det(b,c,x⁺)` 对邻
镖半空间的符号代数（HOL TECOXBM.hl:311 末端 CROSS_TRIPLE/SKEW 段）；
*(iii)* 全环共面后的 planar winding + consecutive `b ≤ cstab` + pairwise
`2 ≤ a`（isScsV39 异残基）+ `ncard + k ≤ 6` + `dist u w ≤ cstab` 挤压。
**几何核查（新发现）**：全平面正五边形（半径 ∈ [2, 2.13]）满足 fan 全部
公理 + 全部可读度量数据，仅被 `_hdist`（非邻对 ≤ cstab，五边形对角
≥ 3.80 > 3.01）排除 —— 证实 wave-1 判断：终杀必须走 winding + 度量，
纯扇公理不可闭。

## ② `#print axioms` 实测（probes/full_pm2_ax.log + probe_pm2_out.log）

| 件 | axioms |
|---|---|
| **pmRenderPi_p35 / pmC3Render_p35 / pmC4Render_p35 / pmC3AtDart_p35 / pmC4AtDart_p35** | **[propext, Classical.choice, Quot.sound] 全标准三** |
| pmC1AtDart_p35 / pmC2AtDart_p35（wave-1，未触碰） | [propext, Classical.choice, Quot.sound] 复测不变 |
| pmPlaneCrowding_p35（新残根） | [propext, **sorryAx**, Classical.choice, Quot.sound] |
| sectorTriPlaneMiss_p35 | [propext, **sorryAx**, Classical.choice, Quot.sound]（单根 = pmPlaneCrowding，经四支归约） |
| sectorTriCore_p35 / **TECOXBMv2_p35** | [propext, **sorryAx**, Classical.choice, Quot.sound]（根链不变，终端根收敛为 pmPlaneCrowding） |

全文件 sorry 位 **5→5**（数不变、质收敛）：`pmPlaneCrowding_p35`（新具名
根）、`EJRCFJD_p35`、`SUM_AZIM_EQ_ANGLE_EQ4_p35`、
`CARD_FF_EQ_CARD_SLICE_FF_p35`、`CARD_SLICE_FF_LE_3_p35`（后四者基线既有）。
前提核实结论（详见 PLAN.md）：WEDGE_GE_EQ_AFF_GE / PGSQVBL 无 Lean 孪生；
CROSS_DOT_POS_SY 功能件已由 `pmCrossGeDart_p35` 覆盖；
`unique_azim0_point_fan` 要求邻居对，环点不适用（下一车道注意）。

## ③ 剩余与下一车道输入

1. **pmPlaneCrowding_p35 消证**（估 300–500 ln）：(ii) 传播件建议先立
   「二分引理」：`det(x,x⁺,b) = β·D`、`det(x,x⁺,c) = −α·D`（D =
   `det(b,c,x⁺)`）+ 邻镖半空间 ⟹ `D = 0（x⁺ 落面）∨ (α ≤ 0 ∧ β ≥ 0)
   ∨ (α ≥ 0 ∧ β ≤ 0)`；然后沿环 σ-cycle 迭代 + (iii) winding。需 cross
   线性/三重积循环恒等式（Azim.lean 的 crossAdd/crossSmul 是 private，
   须自证 ~10 ln/条 或用 Finset 展开，参照 pmDotSmul_p35）。
2. (iii) 的形态：k ∈ {4,5,6}（diagKGe4 + scsKLe6）；全共面时每环点方位
   ∈ {0, π}（azimPlanePlace），θ_j = π；consecutive chord ≤ b ≤ cstab 且
   半径 ≥ 2 ⟹ 步角 ≤ 2 arcsin(cstab/4) ≈ 97.6°；非邻对（scsDiag 双向禁邻）
   步距 ≥ 2·(2π/k) ≥ 120° ⟹ chord ≥ 2√3 > cstab，与 `_hdist` 矛盾；
   winding（步角和 = 2π、每步 ∈ (0, π)）是主要形式化缺口。
3. `ncard + k ≤ 6`（isScsV39 末合取）在 b i(i+1) > 2h0 计数上的挤压是
   (iii) 的备选收口。
4. 直接可复用：本车道 5 件 + wave-1 13 件（pmRender0/Span、pmCrossGe*、
   pmSameRay/RingRayKill、pmC1/C2 AtDart）全部闭、标准三。

## ④ kit + apply-check + 闸 + commit 草案

- kit：`kit-planemiss2-incremental.diff`（204 ln 变更：hunk1 @2150 纯插入
  kit 187 ln；hunk2 @2186 替换 sorry+DISCHARGES 块为四支归约 23 ln；
  规范化 `--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/…`）。
- apply-check：一次性 git 仓 /tmp/applycheck_repo_pm2 **PASS**；apply 后
  roundtrip `cmp` 与草案**逐字节一致**；reverse-check **PASS**。
- 闸命令（编排者执行）：`cd lean && bash scripts/auto_gate.sh
  Kepler/Text/LocalAuto35.lean TECOXBMv2_p35`
- commit 草案：`sectorTriPlaneMiss_p35: C1-C4 all four corners closed into
  single named residual pmPlaneCrowding_p35 — pi-rendering kit (pmRenderPi/
  pmC3Render/pmC4Render/pmC3AtDart/pmC4AtDart, all standard-three)
  (lane lkgrqui-planemiss2-w3)`

## ⑤ 纪律

- 主仓 tracked 文件零改动；`git status --short` 原文：
  `?? lean/Kepler/A2QITNPEAGlue.lean`（唯一 untracked，未触碰）；
  `git worktree list` 仅主工作树；HEAD bf38abe7 未动；未跑 lake、未触
  lean/.lake/（探针只读 LEAN_PATH=$(cat /tmp/leanpath.txt)）。
- 探针单进程串行 4 轮：probe_pm2 × 3（mini，头部 2152 行 + 新件）+
  full_pm2_ax（全文件 8,069 ln + axcheck，exit 0）。
- 草案零新增裸 sorry（唯一残根 pmPlaneCrowding_p35 具名 + DISCHARGES 路线
  注记）；零 admit/native_decide；禁 `open Classical` 未违反（沿用文件头
  既有 open）。
- 陈述冻结逐字：diff hunk2 的 sectorTriPlaneMiss 陈述行为纯上下文。
- 调用数/墙钟/token：见编排者计量（本车道约 36 次调用 / 墙钟 ≈ 1.7h，
  含 4 次 lean 探针 ≈ 24 min 编译）。
