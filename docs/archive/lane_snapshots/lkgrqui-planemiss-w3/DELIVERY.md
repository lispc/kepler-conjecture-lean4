# DELIVERY — lkgrqui-planemiss-w3 (2026-10-28)

车道目标：`sectorTriPlaneMiss_p35`（TECOXBMv2 锥最后残根）四角落 C1–C4，路线 (a)
扇理论链。**结论：未全闭；C1–C4 残根精化为具名 `planeCrowding` 核，交付 13 个
新闭件（全部标准三实测）+ 定尺 + 下一车道输入。** 基线 /tmp/LA35_stack13.lean
（7,548 ln / 5 sorry 位）；草案 `drafts/LocalAuto35.lean`（**7,865 ln / 5 sorry
位**）；全文件直译 **exit 0**（probes/full5.log，LEAN_PATH 探针单进程串行）。

## ① 闭合度（C1–C4 分件）

**C1–C4 全部保持 `sorry`（陈述冻结逐字，sorry 位 5→5：sectorTriPlaneMiss_p35、
EJRCFJD_p35、SUM_AZIM_EQ_ANGLE_EQ4_p35、CARD_FF×2，均基线既有）。** 推进内容：

- **共性核已闭**（新件，全部 `#print axioms` 标准三，见 ②）：
  - `pmRender0_p35`：φ_x(i) = 0 ⟹ x = s•vv i + t•vv (i+1)（镖面平面渲染；
    Kepler `azim` 在整条轴线（含反侧）上取 0，故渲染是平面 span 而非射线）。
  - `pmRenderSpan_p35`：φ_x(i) = θ_i ⟹ x = s•vv i + t•vv (i+k−1)（C2 渲染，
    `azim_eq_azim_iff` + 共线分支）。
  - `pmCrossGeAll_p35`/`pmCrossGe_p35`/`pmCrossAxisZero_p35`/`pmDotSmul_p35`：
    0 ≤ φ_x ≤ π ⟹ (vv i × vv (i+1))·x ≥ 0（sin 桥 `cross_dot_fully_surrounded_ge_fan`
    + 轴线共线兜底 = 0），即全环落在镖面闭半空间。
  - `pmSameRayKill_p35`/`pmRingRayKill_p35`：fan7 单点实例杀「同正射线双环点」。
  - `pmCrossGeDart_p35`：环级封装（wedgeSectorMem + sin 桥）。
  - `pmC1Render_p35`/`pmC2Render_p35`/`pmC1AtDart_p35`/`pmC2AtDart_p35`：
    **C1/C2 的闭条件化** —— 定理级样板（hscs/hdiag/hBB/hE/hFF，diagKGe4 取
    k ≥ 4 解 fan 析取）+ 角落等式 ⟹ 两端点落面平面 + 全环半空间（下一车道
    直接消费）。
- **C3/C4 未闭部分**：φ = π 侧的平面渲染（azim_master/标架路线 ~60 ln）未做，
  已列入下一车道输入。
- **残根精化（`planeCrowding`，具名）**：C1–C4 假设 ⟹ 两个互异、双向不邻
  （scsDiag）环点同落一镖面 z-侧半平面，全环在闭半空间，`_hdist : dist u w ≤
  cstab` **可用**（基线陈述中带下划线但仍为真假设）。本车道逐角尝试快捷反驳
  均被堵死：wedgeGe（纯方位三明治，PackingAuto2:271）含反侧射线点 ⟹
  WEDGE_GE_EQ_AFF_GE 的棱柱渲染 {s•y + a•z + b•σ} 不能升级为锥/射线；平面
  等距构型（菱形/五边形）在 fan+度量+ncard 下自洽，必须消费短对角 + HOL
  CROSS_DOT_POS_SY / σ-cycle-at-u 迭代。

## ② `#print axioms` 实测（probes/axcheck_pm35.log, axcheck_final_pm35.log）

| 件 | axioms |
|---|---|
| pmDotSmul / pmCrossAxisZero / pmCrossGe / pmCrossGeAll / pmRender0 / pmRenderSpan / pmSameRayKill / pmRingRayKill / pmCrossGeDart / pmC1Render / pmC2Render / **pmC1AtDart / pmC2AtDart** | **[propext, choice, Quot.sound] 全标准三** |
| sectorTriPlaneMiss_p35 | [propext, sorryAx, choice, Quot.sound]（具名残根，唯一根） |
| sectorTriCore_p35 | [propext, sorryAx, choice, Quot.sound]（经 PlaneMiss，单根不变） |
| TECOXBMv2_p35 | [propext, sorryAx, choice, Quot.sound]（轴面不变） |
| 既有锥（wedgeCyclic/wedgeSectorMem 等 14 件） | asm 车道实测全标准三，未触碰 |

前提核实（≤15 min，PLAN.md）：Fan 五孪生 + sigmaFan 系在闭包且标准三（w2
probe1 复用 + 本车道 #check）；HOL 八件 grep 定位（DETERMINE_WEDGE_IN_FAN
local_lemmas.hl:6173、PGSQVBL :3815、LOFA_DETERMINE_AZIM_IN_FA :6217、
AZIM_PI_WEDGE_GE_CROSS_DOT :3702、WEDGE_GE_EQ_AFF_GE :3498、
AZIM_CYCLE_EQ_SIGMA_FAN / FAN_IMP_EE_EQ_SET_OF_EDGE Wrgcvdr_cizmrrh、
LOFA_CARD_EE_V_1 :1967）；环特化已有基线件覆盖（wedgeCyclicSigma/wedgeSectorMem/
wedgeCyclicEE），需移植的只有 WEDGE_GE_EQ_AFF_GE 棱柱 + PGSQVBL 凸性 +
CROSS_DOT_POS_SY 迭代。关键结构事实：ballAnnulus = [2, 2h0]
（PackingAuto2:538）；scsDiag = 双向禁邻。

## ③ 剩余与下一车道输入

1. **planeCrowding 消证**（300–450 ln 估）：移植 WEDGE_GE_EQ_AFF_GE（棱柱渲染
   {s•y + a•z + b•σ : a,b ≥ 0}）+ PGSQVBL（wedge 凸性 ⟹ affGt{0}{u,w} ⊆ 各镖
   wedge， wedgeCyclic + 凸性即可环特化）+ HOL TECOXBM.hl:505-560 的 σ-cycle
   分支（rho_node1/ivs_rho_node1 = 环 {u⁺, u⁻}，CROSS_DOT_POS_SY）。
2. **C3/C4 π-渲染**：azim 0 y z x = π ⟹ x ∈ aff{0,y,z}（azim_frame_spec +
   exp_pos_mul_eq 值域钉，azimPlanePlace_p35 的逆方向，~60 ln）。
3. **直接可复用**：pmC1AtDart/pC2AtDart 给出定理级样板与渲染结论；同射线情形
   已由 pmRingRayKill 杀（fan7）。
4. 消耗面：`_hdist`（dist ≤ cstab）+ ncard ≤ 6−k + ballAnnulus [2, 2h0]。

## ④ kit + apply-check + 闸 + commit 草案

- kit：`kit-planemiss-incremental.diff`（328 ln；规范化 `--- a/lean/Kepler/Text/
  LocalAuto35.lean` / `+++ b/…`；唯插入块 @基线 :1833 后，零删除零移动）。
- apply-check：对基线 stack13 一次性 git 仓 /tmp/applycheck_repo_pm **PASS**；
  roundtrip `cmp` 与草案**逐字节一致**；reverse-check PASS。
- 闸命令（编排者执行）：`cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean TECOXBMv2_p35`
- commit 草案：`sectorTriPlaneMiss_p35: PlaneMiss corner kit — 13 closed pieces
  (C1/C2 renderings at theorem level, ring half-space, fan7 same-ray kill),
  residual refined to named planeCrowding core (lane lkgrqui-planemiss-w3)`

## ⑤ 纪律

- 主仓 tracked 文件零改动；`git status --short` 原文：
  `?? lean/Kepler/A2QITNPEAGlue.lean`（唯一 untracked，未触碰）；无
  worktree/symlink；未跑 lake、未触 lean/.lake/（探针只读 LEAN_PATH）。
- 探针全部 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 ~/.elan/toolchains/
  leanprover--lean4---v4.32.2/bin/lean <file>` 单进程串行；全文件直译 5 轮
  （full1-5.log）。
- 草案零新增 sorry/admit/native_decide（唯一 sorry = 冻结残根 sectorTriPlaneMiss_p35，
  共 5 处均基线既有，逐根列于 ①）。
- 陈述冻结逐字：diff 仅含插入块（新 private `_p35` 件），PlaneMiss 原文零改动。
- 调用数/墙钟/token：见编排者计量（约 68 次调用 / 墙钟 ≈ 2.1h）。
