# DELIVERY.md — lane scsgeneric-w5cB（W5c-B 第一波：LA37 MHAEYJN 形变塔）

**一句话结论**：本波闭合 **1 件**——`EDGE_FORM_IN_LOCAL_FAN_p37`（标准三，公理面零漂移）；
`SUB_LUNAR_DEFORM_LEMMA_p37` / `MHAEYJN_CONVEX_LOCAL_FAN_p37` / `MHAEYJN_p37` 三者保持
sorry（公理面零漂移，仍 sorried）；另产出 15 件 w5cB_ 私助件草稿（其中 4 件已编译干净，
11 件逐条定位到具体 API/证明坑，全部入 Kit-draft-w5cB.lean 供下一波按表收敛）。
整文件 RC=0、零 error、零新 import、LA37 tracked 陈述一字未改（diff 只有 EDGE_FORM 体替换），
`git apply --check` PASS @49962e93，主仓零改动零 untracked。

## 1. LA37 27 件 sorried 消费图（依赖序）

| # | 件 | 被谁消费 | 外部 NEEDS（不在 LA37 闭包 46 模块内） | 本波状态 |
|---|---|---|---|---|
| 1 | AFF_GT_SUBSET_AFFINE_HULL21_p37 | SUB_LUNAR 塔体 | —（纯 affsign→affineSpan） | 体已写，卡 affine3 助件（见 §C-1）→ 下波 |
| 2 | EDGE_FORM_IN_LOCAL_FAN_p37 | EDGE_IN_LOCAL_FAN_DET_RHO_NODE、LOCAL_FAN_SET_E | **无**（LocalFan→FAN→Graph E 已是忠实编码） | ✓ **闭合（标准三）** |
| 3 | EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37 | SUB_LUNAR 塔体 | LOFA_IN_E_IMP_IN_FF + DETER_RHO_NODE（LA5） | 未动（下波，hypermapOfFan-face 物质） |
| 4 | TOW_POINTS_IN_IMP_AFF_GT_SUBSET_p37 | SUB_LUNAR 塔体 | —（AFF_GT_2_1/1_2 kit） | 体已写（w5cB_affGt_1_2_mp/mpr 等），差最后收敛 → 下波 |
| 5 | COLL_IN_AFF_GT_INTER_EMPTY_p37 | AZIM_PI_LEMMA、SUB_LUNAR | COLL_IN_AFF_GT_TOO 重制件 | 体已写（w5cB_nc_second_coeff_zero 等）→ 下波 |
| 6 | HKIRPEP_ALT_p37 | LUNAR_IMP_IN_TWO_HAFLS、SUB_LUNAR | Local_lemmas.HKIRPEP + CARD_V_TWO_HAFL_CIRCLE（LA6） | 未动（重活） |
| 7 | LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37 | LOCAL_CONVEX_NOT_COLLINEAR、SUB_LUNAR | HKIRPEP_ALT + CVX_LO_IMP_LO | 未动 |
| 8 | AZIM_PI_LEMMA_p37 | SUB_LUNAR、AZIM_PI_ITER_LOCAL_FAN | azim kit + COLL_IN_AFF_GT_TOO | 体已写（w5cB_azim_eq_pi_of_affLt，经 azim_master/frame_spec+zOf 复数坐标推出 π）→ 下波 |
| 9 | **SUB_LUNAR_DEFORM_LEMMA_p37** | MHAEYJN_CONVEX_LOCAL_FAN、MHAEYJN | ↑ 全套 kit + DISJTINCT_PROPERTY（净） | **未闭**（HOL 528-1830 ≈1300 行巨证；下波主菜） |
| 10-14 | LOCAL_FAN_SET_E/FACE_FF、BIJ_AND_MAP_COMM、NODE_EDGE_COMM、HYP_ISO_LEMMAA | MHAEYJN_CONVEX_LOCAL_FAN | ELMS_OF_HYPERMAP_HYP（Wrgcvdr）+ fan-rho 物质 | 未动 |
| 15 | XRECQNS_UPDATE_p37 | MHAEYJN_CONVEX_LOCAL_FAN | Deformation.XRECQNS（deformation.hl） | 未动 |
| 16 | CONT_ATREAL_INJ_PRESERVED_p37 | SUB_LUNAR | —（自含拓扑：有限对逐对窗口+min'） | 体已写（收尾窗口细节）→ 下波 |
| 17 | CONTINUOUS_POS_PRES_p37 | SUB_LUNAR | —（自含：¬Collinear→线性无关→Gram 提取泛函连续） | 体已写（dotProduct 展开链）→ 下波 |
| 18 | IVS_RHO_NODE_V_IN_FF_p37 | SUB_LUNAR | LOCAL_FAN_RHO_NODE_PROS2（LA5） | 未动 |
| 19 | IN_AFF_GT_IMP_AZIMEQ_p37 | IN_AFF_GT_IMP_AZIMEQ2（已净）、AZIM_PI_ITER | —（azim_eq_azim_iff_alt + 共线传递） | 体已写（w5cB_collinear3_affGt_transfer）→ 下波 |
| 20 | CROSS_IN_SAME_DIRECTION_p37 | ITER_CROSS_SAME | RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT（LA5） | 未动 |
| 21 | ITER_CROSS_SAME_DIRECTION_p37 | SUB_LUNAR | ← 20 | 未动（20 闭后即 division-algebra） |
| 22 | ITER_IN_AFF_GT_2_1_p37 | AZIM_PI_ITER_LOCAL_FAN | LOCAL_FAN_CHARACTER_OF_RHO_NODE3（LA5） | 未动 |
| 23 | AZIM_PI_ITER_LOCAL_FAN_p37 | SUB_LUNAR | ← 22 + 8（8 本波已出体） | 未动 |
| 24 | LOCAL_CONVEX_NOT_COLLINEAR_p37 | —（本波清单外：w5b3 已在 LA26 重制） | LUNAR_IMP_IN_TWO_HAFLS + CVX_LO_IMP_LO | 未动（清单外） |
| 25 | LOCAL_FAN_RHO_NODE_PROS2_p37 | MHAEYJN_CONVEX_LOCAL_FAN | fan-rho 物质 | 未动 |
| 26 | **MHAEYJN_CONVEX_LOCAL_FAN_p37** | MHAEYJN | SUB_LUNAR + XRECQNS kit | **未闭**（组合层：min 窗口 + fan-transfer） |
| 27 | **MHAEYJN_p37** | （registry 出口 → NUXCOEA wrapper） | ← 9 + 26 | **未闭**（两层 min-窗口组合，HOL 4985） |

## 2. HOL 步骤 × 落点表（本波涉及件）

| 件 | HOL 原文（lunar_deform.hl） | 树内落点 | 本波产出 |
|---|---|---|---|
| EDGE_FORM_IN_LOCAL_FAN | :175-183（`local_fan→FAN→graph→HAS_SIZE_2_EXISTS2`） | 体：`hfan.2.1 x hx`（Graph E）+ `Finset.card_eq_two` + `Set.Finite.coe_toFinset` | ✓ 闭合（6 行体） |
| AFF_GT_SUBSET_AFFINE_HULL21 | :127（ISPECL `AFF_GT_SUBSET_AFFINE_HULL`） | w5cB_finset3_sum（三槽拆分）+ w5cB_affine3_mem_affineSpan（lineMap 三分支） | 助件草稿（§C-1） |
| TOW_POINTS_IN_IMP_AFF_GT_SUBSET | :209-248（AFF_GT_2_1 ×2 + 系数复合） | w5cB_affGt_1_2_mp/mpr + 2_1_mp/mpr + 系数复合 module | 助件+体草稿（§C-2） |
| COLL_IN_AFF_GT_INTER_EMPTY | :259-315（COLL_IN_AFF_GT_TOO + 表示唯一性 + REAL_LT_MUL12） | w5cB_nc_second_coeff_zero + w5cB_coll_in_aff_gt_too + 双表示相减 | 助件+体草稿（§C-3） |
| AZIM_PI_LEMMA | :459-527（AFF_LT_MONO_LEFT + COLL_IN_AFF_GT_AFF_GT_EQ + AZIM_EQ_PI_ALT + AZIM_EQ_SYM + AZIM_EQ_IMP） | w5cB_azim_eq_pi_of_affLt（azim_frame_spec+zOf 复数坐标→sin=0,cos<0→θ=π）+ w5cB_coll_in_aff_gt_too + azim_compl 两次；AZIM_EQ_SYM 用 iff_alt+compl 链绕开 | 助件+体草稿（§C-4） |
| IN_AFF_GT_IMP_AZIMEQ | :3348-3384（AZIM_DEGENERATE + 射线不变性） | azim_eq_azim_iff_alt（树内 AzimLemmas ✓）+ w5cB_collinear3_affGt_transfer（共线传递） | 助件+体草稿（§C-5） |
| CONT_ATREAL_INJ_PRESERVED | :3043-3066 | 逐对 dist-窗口（Metric.continuousAt_iff）+ choose + Finset.min' | 体草稿（§C-6） |
| CONTINUOUS_POS_PRES | :3288-3334 | ¬Collinear→D≠0（Gram/projection）+ 提取泛函 g 连续 + 连续性窗口 | 体草稿（§C-7） |
| SUB_LUNAR / MHAEYJN_CONVEX_LOCAL_FAN / MHAEYJN | :528-1830 / :3644-4985 / :4985 | —（下波：kit 闭后按 HOL 逐段移植） | 未动 |

## 3. 新件清单（kit-w5cB.diff，单 body 替换 + 零语句改动）
- 闭合：`EDGE_FORM_IN_LOCAL_FAN_p37`（体 6 行；`hfan.2.1` Graph + `Finset.card_eq_two` +
  `Set.Finite.coe_toFinset`；无 sorryAx）。
- 助件草稿（Kit-draft-w5cB.lean，**不进本波 kit**）：`w5cB_smul_left_cancel`、
  `w5cB_evsub`/`w5cB_evadd`、`w5cB_finset3_sum`、`w5cB_lineMap_pair_smul`、
  `w5cB_lineMap_decomp`、`w5cB_affine3_mem_affineSpan`、`w5cB_affGt_{1_2,2_1,single}_{mp,mpr}`、
  `w5cB_affLt_{1_1,2_1}_{mp,mpr}`、`w5cB_nc_second_coeff_zero`、`w5cB_coll_in_aff_gt_too`、
  `w5cB_collinear3_affGt_transfer`、`w5cB_azim_eq_pi_of_affLt`。

## 4. 下一波工单（W5c-B 第二波）
1. **先修 11 件助件**（预计 0.3 波，坑已逐条定位，见 Evidence.md）：
   affine3 的 `module` 数字字面量环选择（改 `abel`/显式 rw 或变量化标量）、
   `AffineSubspace.mem_coe` 改名/绕行、`Set.mem_union` 显式参数、mpr- witness 的
   beta-归约 + if_pos 实例化、TOW/COLL/IN_AFF 的 distinctness 引导。
2. **闭 6 件体**：AFF_GT_SUBSET / TOW_POINTS / COLL_IN_AFF_GT_INTER_EMPTY /
   IN_AFF_GT_IMP_AZIMEQ / AZIM_PI_LEMMA / CONT_ATREAL_INJ_PRESERVED / CONTINUOUS_POS_PRES
   （助件闭后基本直落；0.3-0.5 波）。LA37 own-sorry 26→19。
3. **SUB_LUNAR 巨证分段**（1-1.5 波）：HOL 528-1830 按 kit 消费点切 6-8 段；
   MHAEYJN_CONVEX_LOCAL_FAN = SUB_LUNAR + XRECQNS_UPDATE（Deformation.XRECQNS 移植，
   另计 0.5 波）；MHAEYJN_p37 = 双窗口 min 组合（SUB_LUNAR 与 CONVEX_LOCAL_FAN 闭后
   约 30-50 行）。
4. HKIRPEP_ALT / LUNAR_IMP_IN_TWO_HAFLS / LOCAL_FAN_* / BIJ_AND_MAP_COMM 族：
   需 LA5/LA6 twins 就地重制（每件 100-300 行），建议单列车道。

## 5. 搬债审计
- `docs/e2e-reachability-map.tsv` LA37/lunar_deform 行查询：**0 行**（预期 0 ✓）；
  e2e 123 不变。
- 本波消费的 sorried 件：**零**（EDGE_FORM 体只消费 Graph/FAN/Finset.card_eq_two/
  Set.Finite.coe_toFinset，全部已在闭包内净证；无 HOL 原路上的 sorry 消费）。
- LOCAL_CONVEX_NOT_COLLINEAR_p37 未消费未闭（清单外 ✓）。

## 6. 预算自报
- 工具调用 ~115/120（超支主因：Lean 编译迭代 6 轮 × ~4 min + 助件 API 逐名核实）。
- wall ~2.8h/3h。
- 编译轮次：baseline → probe_api → w1 → w2 → w3 → w4 → prune → final（8 次整文件级）。
