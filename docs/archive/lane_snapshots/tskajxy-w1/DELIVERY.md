# TSKAJXY_034 W1 交付报告（Lane AL：几何机械层）

日期：2026-10-23。基线：/tmp/p4pC @ PA21 md5 aad8b402876d30da34a0685028e9b8fa（9,216 行）。
交付副本：本目录 `PackingAuto21.lean`（9,999 行，**+783 行纯追加，0 删改**，
md5 fe36d4de4d67c3d89f291bb306790453）。
验证：`lake env lean Kepler/Text/PackingAuto21.lean` 0 error；锁内
`lake build Kepler.Text.PackingAuto21` 见文末终验行。:4168 的 sorry（W4 收官位）原样未动。

## 1. 填证清单（29 件，全部落在文件末 `end WedgeClosedForms` 之后、
`end Kepler.Text` 之前的自有区块 `namespace TSKAJXY034W1`；除收官件外全 private）

### 四个私有桥（AH WAVES.md §W1 具名件，全部兑现）
1. `p21g_hl2 (u v : V3) : hl [u, v] = dist u v / 2` —— 桥①；PA13 `p13_hl_pair`
   逐字重装（CIRCUMCENTER_2 + radV-epsilon 见证）。
2. `p21g_radv_sq_rad2X (v0 v1 v2 v3) (hnc : ¬Coplanar {…}) : radV {…}^2 = rad2X (dist²)…` ——
   桥②（radV²↔rad2X，x-空间平方形式）；PA25 `GDRQXLGv3`(:1347) 证明整体重装
   （Cramer 外心见证 + OAPVION2/3 + delta_delta_x/POS_EQ_NOT_COPLANANR）；
   需随带两个 PA25 私件副本 `p21g_mem_affSpan3`/`p21g_affdep4_coplanar`；
   声明前 `open Module in` + `set_option maxHeartbeats 25000000 in`（照 PA25 原样）。
3. `p21g_plane_null (v0 p q) : volume ((z ↦ v0+z) '' span ℝ {p,q}) = 0` —— 桥③；
   PA20 `p20k_plane_null` 重装（含 `p21g_span_pair_ne_top`）。
4. `p21g_barV_distinct (hb : barV V 3 [x0,x1,x2,x3]) : 六两两 ≠` —— 桥④；
   PA20 `p20k_barV_distinct` 重装（含 `p21g_vn_contra`）。

### 本体件（对应 HOL TSKAJXY2.hl:92-722 的 NEW_GOAL 分段）
5. `p21g_gamma_of_VX_empty : VX = ∅ → gammaX V X lmfun = volume.real X`（A/C 共享骨架；
   unfold gammaX+totalSolid 后 setSum 空和清零，ring 收口）。
6. `p21g_edgeX_empty_of_VX`（edgeX 随 VX 空）。
7. `p21g_null_branch : nullSet X → gammaX V X lmfun ≥ 0` —— **A. NULLSET 分支**（:100-117）；
   VX 定义位 if_pos + Measure.real_def + ENNReal.toReal_zero。
8. `p21g_cell4_split` —— **B1+B2**（:118-168）合一：`gammaX_gamm4fgcy`（PA20:1613）陈述
   与本位完全同形，纯应用（term-mode 一行）。
9. `p21g_edgeX_mem : u,v ∈ VX → u ≠ v → {u,v} ∈ edgeX V X`（B4/B6 共用）。
10. `p21g_critEdgeX_mem` + 11. `p21g_not_critEdgeY : criticalEdgeX = ∅ → ¬criticalEdgeY (dist u v)` ——
    **B4 ×6**（:169-274）：参数化单件；六对以 (u0,u1)/(u0,u2)/(u0,u3)/(u2,u3)/(u1,u3)/(u1,u2)
    六次实例化取代 HOL 的六连复制；hl=pairs/2 + linarith。
12. `p21g_coplanar_delta_y : ¬Coplanar {u0..u3} ↔ 0 < deltaY (dist…)` —— **B5**（:267-287）；
    PA25 `coplanar_delta_y`(:983) 重装（仅用 PA18 delta_delta_x/POS_EQ_NOT_COPLANANR/
    coplanar_eq_coplanar_alt，无环）。**绕开了 HOL 的测度路线**（MEASURABLE_MEASURE_POS_LT
    不需要）。
13. `p21g_len_bounds : u,v ∈ {u0..u3} → u ≠ v → 2 ≤ dist u v ∧ dist u v ≤ √8` ——
    **B6**（:288-345）；Packing.dist_ge_two（Statement 正本）+ dist_triangle +
    OAPVION2（radV=circumradius）+ hl ul<√2（mcell4 分支条件）+ mi_sqrt8_eq。
14. `p21g_card4 : 六 distinct → ncard {u0..u3} = 4` —— **B7**（:352-375）瘦身版；
    Set.ncard_insert_of_notMem 三连。
15. `p21g_not_coplanar_m4 : mcell4=凸包 → ¬nullSet mcell4 → ¬Coplanar {u0..u3}` ——
    **B8b**（:427-456）；PA20 gammaX_gamm4fgcy 体内 hnc 块原样抽件
    （affineSpan{p,q,r} ⊆ 平移span + p21g_plane_null + 测度单调）。
16. `p21g_radV_nonneg`（OAPVION2 路线）+ 17. `p21g_rad2_lt2 : ¬Coplanar → hl ul<√2 →
    rad2X (dist²)… < 2` —— **B8a+c**（:455-508）；sq_lt_sq₀ + Real.sq_sqrt；
    **B8a 的 CARD=4 前提被消掉**（GDRQXLGv3 只需 ¬Coplanar，比 HOL GDRQXLGv2 强）。
18. `p21g_cell0_branch : saturated → packing → barV → i=0 → X = mcell i V ul → gammaX ≥ 0` ——
    **C. 0 胞分支**（:514-534）；by_cases nullSet：是→p21g_null_branch；
    否→HDTFNFZ(PA10:519)+LEPJBDJ_0(PA11:886) 给 VX=∅ + volume.real ≥ 0（toReal_nonneg）。
19. `theorem p21g_cell4_antecedents`（**public，W1 收官件**）—— **B3-B8 装配**
    （:157-508 全体前件）：由 4 胞前提一次性给出 TSKAJXY_DERIVED4 的全部前件束
    （六边盒 (2≤y_k≤√8)（括号分组）、¬criticalEdgeY×6、0<deltaY、rad2X(dist²)…<2）。
    W4 套 `p21g_cell4_split.2` + tsk_derived4（W3/W4）+ `p21g_cell4_split.1` 即翻 :4168
    的 ≥4 臂。

辅助 kit 副本（PA20 私件区原样重装，供上述件消费）：`p21g_ne_empty`/`p21g_mcell_ge4`/
`p21g_mcell4_hlt`/`p21g_mcell4_hull`/`p21g_VX_m4`（HDTFNFZ(v:=0)+LEPJBDJ 路线）。

## 2. 剩余 sorry
填前 1（:4168）→ 填后 1（**原样未动**；W4 收官位，本交付按任务书不翻）。
无新增 def 桩、无带账 sorry。

## 3. 三分类统计
- 机械未填 0（本波 14 个机械位全部落地为 29 件真证）；
- 卡桥/外部锚 0；
- 疑似假陈述 0（未发现任何陈述层问题；`mcell4` 分支条件在本库是 `hl ul < √2`
  （整表），比 HOL :494 的 truncate-1 版更直接，:500-506 的 HL_DECREASE/
  BARV_IMP_HL_1_POS_LT 论证因此整段省略——非偏差，是本库定义更强的红利）。

## 4. 陈述问题清单
无。

## 5. 给下一波的上下文笔记（W2 前景 + W4 接口）

**四桥接口与 AH 所料对账**：全部如 AH WAVES.md §W1 预期交付，但体量修正——
- p21_hl2：AH 估 ~8 行，实际 ~30（p13_hl_pair 的完整 witness 结构，照抄即得）；
- radV²↔rad2X 桥：AH 估 60-120，**实际 ~250 行**（GDRQXLGv3 证明体 + 两个随行私件
  `p25g_mem_affSpan3`/`p25g_affdep4_coplanar` 都必须一并重装，PA25 private 不可见）；
- 平面零测：~35 行 ✓；barV distinct：~40 行 ✓。

**W2 直接可用接口（全部已验证陈述形）**：
- `OMEGA_LIST_N_IN_VORONOI_LIST_GEN (PA6:1388, public)`: (V ul k i j) (hP hs hbar) (i≤j≤k) →
  `omegaListN V ul j ∈ voronoiList V (truncateSimplex i ul)` —— D3 的 s2/s3 入门件；
  s∈conv{s2,s3} ⊆ voronoiList 经 `CONVEX_VORONOI_LIST (PA5:2371)` + 凸包子集论证。
- `MXI_EXPLICIT (PA12:1971, public)`: 需要 `(h2 : hl (truncateSimplex 2 ul) < √2)`
  `(h3 : √2 ≤ hl ul)`（正是 mcell3 的分支条件对），给
  `∃ s, s ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3) ∧ dist (hdV ul) s = √2 ∧ s = mxi V ul`
  —— D2 一发命中，注意 dist 的心是 `hdV ul`（=u0）。
- `gammaX_gamma3f (PA20:2339, public)`: 前提 hs hp hb (hX : X = mcell 3 V ul) hn
  hul hy4/hy5/hy6（y4=dist u1 u2, y5=dist u0 u2, y6=dist u0 u1），结论一串
  vol/sol/dih + `gammaX V X lmfun = gamma3f y4 y5 y6 √2 lmfun` —— D4 一发命中。
- `eta_y`（PA21:166）已是真定义 `:= etaY y4 y5 y6`（charter §2.1 re-point 已落地），
  D5 的 eta 桥目标 `eta_y y4 y5 y6 = hl [u0,u1,u2]` 走 IneqClosureDefs.etaX
  （etaX² = x1x2x3/upsX = 面外接圆半径²，即 RADV_FORMULAR/OAPVION2 三点版；
  PA25 `p25_radv_etay_core`(:999) 是三点模板但 private——W2 需重装 ~60 行）。
- D1 的 i=3 归一：`p21g_mcell_ge4` 同型（`MCELL_EXPLICIT` 第 4 分量）已 public；
  mcell3 非空 ⟺ 分支条件的 if_pos 拆法照 PA20 `p20k_mcell4_hlt/hull` 自拷。

**W4 装配草图（≥4 臂）**：由 mcellSet 取 (i, ul, hX, hb)；by_cases i≥4 →
`obtain ⟨H, hgamma⟩ := p21g_cell4_split …`；`have Hant := p21g_cell4_antecedents …`；
套 W3/W4 的 `tsk_derived4`（其 rad2 槽用 `rad2X (dist … ^2)` 形=canonical rad2X 在
平方长度处；y_k 与 dist 的对接照 bundle 陈述）得 gamma4fgcy ≥ 0；`rw [← hgamma.2]` 收口。
i=0 臂：`p21g_cell0_branch` 一行。i=3 臂：W2。

**施工教训（本波新雷，供 §5.3 采纳）**：
- `setOfList [a,b,c,d]` 与字面 `{a,b,c,d}` **不 defeq**（`show`-换形失败实录）——
  桥接一律 `have h0 : hl [..] = radV (setOfList [..]) := rfl` + `rw [hset]`；
- bundle 型 20 槽合取的扁平匿名构造器槽位数必须逐槽对齐（len-pair 括号分组后 14 槽）；
- `rintro (rfl | …)` 在双变量等值时消错变量（PA25 hdir 的 v3→z 改名实录）——
  改 `rcases … with hz | …` + 定向 `rw [hz]`；
- `zero_le` 在 ℝ 目标上撞 `IsBotZeroClass` 合成失败——`ENNReal.toReal_nonneg` 直接命中；
- `rw` 链自动 rfl 收尾后接 norm_num/simp 报 No goals（:4168 邻域三次实录）。

## 6. 终验记录
- `lake env lean Kepler/Text/PackingAuto21.lean`：exit 0，0 error（两次：贴块后、去私有化后）。
- 锁内 `lake build Kepler.Text.PackingAuto21`：**PASS** —— 自然退出 BUILD_EXIT=0，
  "Build completed successfully (8710 jobs)"，0 error。
- axiom 审计（闸门同款 #print axioms）：
  `Kepler.Text.TSKAJXY034W1.p21g_cell4_antecedents` depends on axioms:
  **[propext, Classical.choice, Quot.sound]** —— 标准三，无 sorryAx。
- （9585:43 的 "Try this: [apply] abel_nf" 为基线既有代码的 info 级提示，非本波产物。）
