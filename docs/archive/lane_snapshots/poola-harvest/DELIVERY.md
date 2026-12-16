# Pool A harvest lane — DELIVERY (2026-10-23)

Lane: `lean/Kepler/Text/PackingAuto25.lean`(池A 机械收割:PA25 e2e 直源四批)。
Work copy: `/tmp/p4pF`(APFS 克隆,主仓 HEAD 起点 290afd48 后继)。
**工作区基线**:克隆后第一步即按任务书落位——PA25 = 池B W5 快照
(MD5 `666389dd42ae7085621f415b91637074`,对照 290afd48 +323/−14);
PA18 = 池B W4 快照(MD5 `e3a1c4238787258f5fe22a7efc768fa8`,BDXKHTW/EWYBJUA
双闭,标准三),两侧 md5 逐一核对一致。lane 文件唯一:PackingAuto25.lean;
PA18 只读消费、零编辑(其 diff 属 poolb-w4 交付,非本 lane)。
交付文件 MD5 `91e0538140a36f9bd327d89296e7af68`(对照 W5 基线 +484/−24)。

## 0. 结论摘要

- **四件原位闭合,全部 `#print axioms` = 标准三**(字面级,零陈述污染,见
  `print_axioms_final.log`):
  1. `MCELL4_AZIM_LT_PI`(e2e map:93,parent `c_4_azim_mcell_dih_y`)−1;
  2. `LEAF_RANK4_CHI_MSB`(不在册,任务书"若在册"项;实为 K4/CFFONNL 链件);
  3. `LEAF_RANK4_CHI_MSB_ALT`(同上);
  4. `CC_CELL_WEDGE_MATCH_UH`(e2e map:87,parent `cc_4_UL`)−1。
- **e2e 直源 −2**(在册者);另 +2 枚不在册真闭合。文件裸 sorry 面 79 → 75(−4,
  恰为本 lane 闭合数;同口径下对照 W5 交付的 93 计 89)。
- **两件目标停源、如实记账**(见 §3):`LEAF_RANK_REUHADY`(map:92)与
  `MCELL4_FULL_WEDGE`(map:94)各有具名外部锚,未为其立任何 sorry。
- 终验:闸门同款 `source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.PackingAuto25` **自然退出 EXIT=0、0 error、
  Build completed successfully (8714 jobs)**(日志 `build_final_gate.log`)。
  env-lean 迭代自查 22 轮收敛,终查双格式 grep 0 命中。

## 1. 填证清单(按文件内顺序)

### 原位填证(陈述冻结未动;删除行 = 恰 4 行 bare `  sorry` + 20 行紧邻 NEEDS 纯注释)

| 定理 | HOL | 证法摘要 |
|---|---|---|
| `MCELL4_AZIM_LT_PI`(:3630 起) | OXLZLEZ3.hl:2576-2655 | MCELL4_FI(原 W5 波已真,pa18_ccCell_swap 阻塞随 SF-50 退役)把 4-胞改写为凸包;azim=π 支:AZIM_EQ_0_PI_IMP_COPLANAR + 共面凸包零测(`p25h4_coplanar_hull_null`,PA25:6279 件的前置副本,依赖 `p25_affineSpan_three_ne_top`:909 在前)撞 hnn;azim>π 支:AZIM_POS_IMP_SUM_2PI_ALT 得反向楔角∈(0,π),CONVEX_HULL_4_SUBSET_AFF_GE_2_2(PA12,经 PA13/PA21 入闭包)+ Kit A 副本把凸包拖进反向闭楔,再由**新证** `p25h4_wedge_ge_almost_disjoint` 得胞⊆两闭半平面之并(零测,`measure_union_null`+NULLSET_AFF_2_1)撞 hnn |
| `LEAF_RANK4_CHI_MSB` | OXLZLEZ3.hl:3266-3306 | MCELL4_AZIM_LT_PI 给 azim<π;零性由 LEAF_RANK_AZIM_INJ(azim=0 ↔ i%n=(i+1)%n;hi+hn 排除 i+1=n∧i=0 退化);azim_sub_self 平移到原点标架 + JBDNJJB(Planarity:2702,在闭包)把 chiMsb 表成 sin(azim)/t(t>0),Real.sin_pos_of_pos_of_lt_pi 收口。依赖 `p25h4_collinear3_zero_sub`(Planarity:2822 私件副本,7 行) |
| `LEAF_RANK4_CHI_MSB_ALT` | OXLZLEZ3.hl:3308-3321 | PERIODIC_REDUCE_MOD 取 j<n(f i=f j ∧ f(i+1)=f(j+1))归约到上一件 |
| `CC_CELL_WEDGE_MATCH_UH`(:4471 起) | OXLZLEZ3.hl:3333-3452 | 关键观察:MCELL4_EDGE_FIRST 以 (elV ul 0, elV ul 1) 为边端实例化(边集相等 {u0,u1}={el0,el1},双支共用),vl 前两元恒为 ul 茎**原序**,hr/hnc 零分支转移——彻底绕开 HOL 的 stem-二择。链:cc 胞→mcell4(ccUh)(ccKe=4 的 show/rw 模式)+STEM_EDGEX+EL_CC_UH;MCELL4_FI/FI_EL/Card4 在 vl 上给 {f i, f(i+1)} 尾对;CC_CELL4 与 MCELL4_FI 两凸包相等,双侧仿射无关(p25g_affdep4_coplanar:1269 私件 + p25h4_coplanar_hull_null 撞 hnn/CC_CELL_NOT_NULLSET)经 CONVEX_HULL_EQ_EQ_SET_EQ(PA5)得四点集相等,CARD4_IN_PAIRS 收口 |

### 追加私件(p25h4_* 前缀,7 件全自证零债)

| 私件 | 来源 | 备注 |
|---|---|---|
| `p25h4_azim0_of_affGe` | PA25 `p25rpi_azim0_of_affGe`(:4779)带前缀副本 | 文件尾 Kit A 前置回声(Lean 禁同文件前向引用,w5/p25_dihV_ne_zero 先例);canonical 原件保留 |
| `p25h4_affGe22_coeffs` | PA25 `p25rpi_affGe22_coeffs`(:4802)同上副本 | 同上 |
| `p25h4_mem_affGt22` | PA25 `p25rpi_mem_affGt22`(:4824)同上副本 | 同上 |
| `p25h4_affGe22_subset_wedgeGe` | PA25 `p25rpi_affGe22_subset_wedgeGe`(:4870)同上副本 | 内部引用已换 p25h4_ 前缀;wedge_eq_affGt/WEDGE_SUBSET_WEDGE_GE 公开件不动 |
| `p25h4_coplanar_hull_null` | PA25 `p25m_coplanar_hull_null`(:6279)带前缀副本 | 依赖 p25_affineSpan_three_ne_top(:909)在前,故只需复制本件 |
| `p25h4_collinear3_zero_sub` | Planarity:2822 私件副本(7 行) | collinear3_zero_sub 双文件皆 private,自备 |
| `p25h4_wedge_ge_almost_disjoint` | **新证(本波)** | leaf_cell.hl:154-208 `WEDGE_GE_ALMOST_DISJOINT` 的 Lean 首个真证:sum4_azim_fan(TopologyFan:1105,在闭包)+ azim_compl 的扇形加法二择,φ/ψ ≠0 支各自推出非负方位角≤0 矛盾——**零 exp 机器**,替代 PA18:2095 ported-sorry 孪生与 PA24:8013 真件(不在 PA25 闭包)的移植(后者 exp-乘法链 ~300 行) |

## 2. 剩余 sorry

- PA25 文件裸 sorry 行:79 → 75(−4,恰 4 枚目标件;其余原位未动)。
- 新增 484 行禁词机检:`diff | grep '^>' | grep -inE "sorry|admit|native_decide"` → **0 命中**
  (两条 docstring 提及"ported sorry"字样已改写为"open port")。
- 消费债面:零新增债。消费 PA18 BDXKHTW/EWYBJUA(池B W4,标准三)、
  PA12 CONVEX_HULL_4_SUBSET_AFF_GE_2_2、Planarity JBDNJJB/azim_sub_self、
  TopologyFan sum4_azim_fan、PA5 CONVEX_HULL_EQ_EQ_SET_EQ——全在闭包且真证。

## 3. 停源记录(三分类:卡具名外部锚,非机械、非假陈述)

### 3.1 `LEAF_RANK_REUHADY`(map:92;含上游 `REUHADY` PA25:1797)— 停
- 唯一债 = `REUHADY`(本文件),其 HOL 证明(OXLZLEZ3:820-884)= Reuhady.REUHADY1
  (巨型测度和)+ EWYBJUA 二择 + FCHKUGT 型 azim≠0 三段。
- **外部锚 1(致命)**:巨型 REUHADY1 在 PackingAuto24(PA25 不 import;且
  **实测已探**):克隆内 `probe_id : REUHADY_concl1_new → REUHADY_concl1_new :=
  fun h => h` 干净 ⇒ REUHADY1 的 sorryAx 是**证明污染非陈述污染**,污染源在
  PA24 的 import 闭包(PA24 无裸 sorry 行;债经 PA12 ← PA2 `XNHPWAB1_concl`:
  5405 / `MXI_EXISTS_concl`:5484 等在册 sorry 流入)。pa25leaf(10-22)同判。
  导入 PA24 = 引入新 sorry 债,违禁,不做。
- **外部锚 2**:`FCHKUGT`(PA18:6685,leaf-cell 链 GIANT,leaf_cell.hl:3432-3528)
  仍 sorry——azim≠0 与 EWYBJUA 二择前提都要它。EWYBJUA(池B W4)真证只解
  二择支,不解 azim≠0 支;任务书"最大阻塞已清"对 REUHADY 本体不成立。
- `LEAF_RANK_REUHADY` 本体=纯装配(NEEDS 注属实),REUHADY 通即闭合。

### 3.2 `MCELL4_FULL_WEDGE`(map:94)— 停
- 四重债(wim 复评属实):(i) MCELL4_FI ✅ 本波前已真;(ii) MCELL2/3_EDGE_FIRST
  (PA18:5405/5445)**仍 sorry**(leaf_cell.hl:3114-3374 GIANT,本轮复核);(iii)
  LEAF_RANK_REUHADY → REUHADY(见 3.1,停);(iv) MCELL2/3_DIHX_POS。任一独立
  债即可停,今有两条。
- 下游 `MCELL4_DIHX_AZIM`(:3921)卡 AZIM_LE_PI_EQ_DIHV/DIHV_EQ_DIH_Y_4PT
  (LocalAuto5/38,均不在 import 闭包)——下一波若加 import 需无环核查。
- `:4377` 两支互斥件(NOT-both-subset)卡 FUEIMOV_4(PA18)+ MCELL4_FULL_WEDGE,停。

## 4. 三分类统计

- 机械未填:0(可机械者全闭合)。
- 卡具名桥/外部锚:`REUHADY`+`LEAF_RANK_REUHADY`(PA24 污染闭包 + FCHKUGT)、
  `MCELL4_FULL_WEDGE`(MCELL2/3_EDGE_FIRST GIANT + REUHADY)、
  `MCELL4_DIHX_AZIM`(LocalAuto5/38 两桥)、:4377(FUEIMOV_4)——共 5 处,逐枚具名。
- 疑似假陈述:0(未发现;四件陈述与 HOL 逐前提一致)。

## 5. 给下一波的上下文笔记

1. **`p25h4_wedge_ge_almost_disjoint` 是新公共资产**(private 于 PA25):
   一般 θ 的 wedgeGe∩wedgeGe⊆affGe∪affGe,**不需要** PA24 的 exp-乘法链。
   PA18:2095 的 sorried 孪生可照此 45 行收口(扇形加法 sum4_azim_fan + 
   azim_compl + LEAF_RANK_AZIM_INJ 式零方位角引理),建议 PA18 车道照抄。
2. **REUHADY 真路线**:PA24 巨型链要先把 PA2 的 XNHPWAB1_concl(:5405)/
   MXI_EXISTS_concl(:5484)清了才可能标准三;或编排者裁决 PA24 以"消费在册
   sorry"口径落地 PA25(需闸门规则明示)。FCHKUGT(PA18 GIANT,97 行 HOL)
   仍是 azim≠0 支的独立前置,两条都在 REUHADY 临界路径上。
3. **Kit A/Kit B 已前置于 :4471 之前**:后续 :4471 之前的楔 kit 消费者
   (如 MCELL4_DIHX_AZIM 若要 LocalAuto5 桥)可复用 p25h4_*;文件尾 Kit A 
   canonical 件(:4779+)可考虑改引 p25h4_ 去重(非本波动作)。
4. **PA25:4592 的 show/rw 模式**(`ccCell = mcell4 (ccUh)` 经 ccKe=4)与
   :4471 波的 MCELL4_EDGE_FIRST 以边端=(elV ul 0, elV ul 1) 实例化的技巧,
   是绕开 stem-二择分支的关键——凡"对 [u0,u1,f j] 与 [el0,el1,f j] 双构"
   的件都可用此法消支。
5. **e2e 地图刷新**:map:87、map:93 可销;map:90(K3_CC_WI_ALT)/map:91
   (K4_CC_WI_ALT)的 CFFONNL 链支(LEAF_RANK4_CHI_MSB_ALT +
   CC_CELL_WEDGE_MATCH_UH)本波已清,K4_CC_WI_ALT 只欠 CC_CELL_SUBSET_WEDGE
   ✅(W5 已闭)+ MCELL4_REPARAM/K4_CHI_MSB_POS(已在树)——**K4_CC_WI_ALT
   (:4650 区)下一波应可机械填**;K3_CC_WI_ALT 另欠池C MCELL4_FULL_WEDGE +
   池D FUEIMOV_4。
6. 本波同时喂活 `c_4_azim_mcell_dih_y`(:6644)的 MCELL4_AZIM_LT_PI 支
   (该装配件另有 LEAF_RANK_REUHADY 支未通,勿提前动)。
