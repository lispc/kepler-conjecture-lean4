# lane refactor-c1a — Auto 巨文件按声明边界拆分

- base HEAD: `004237b6`（worktree `/tmp/refactor-c1a` 建于此，detached；任务指定基线）
- 注: 本车道运行期间主仓 main 已由**其它车道**推进到 `976ad111`（Hypermap/LocalConcl/TameLp 落库）；
  非本车道操作，本车道 worktree 仍锚定 `004237b6`，patch 相对 `004237b6`。
- 日期: 2026-11-28
- 岛协议编译器: `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`
- `$OUT`（岛池，完整 Kepler 树 rsync 自主仓 .lake + 新 olean）: `/tmp/refactor-c1a-out`
- 禁止项遵守: 无 `lake build`、无 `rm -rf .lake*`、无 auto_gate、无全树构建、未改任何陈述/证明体、未新增 axiom/sorry/admit/native_decide、未 git commit/push、主仓 tracked 零改动。
- 编译并发: 严格串行（1 lean）；每次编译前过内存守卫（lean 总 RSS ≤12GB 且 pressure <2），`nice -n 19`。

## 0. 结果总览

- 拆分文件: **5/5**，新增 part 模块: **16**，5 个原文件变 shim（模块名不变，下游 import 零改动）。
- 全部 part / shim / `Kepler.TextCapstone` 编译: RC=0（见 §2 表）。
- 探针 `#print axioms Kepler.Assembly.textCapstone`:
```
'Kepler.Assembly.textCapstone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 1. 方法与不变量

1. 解析器（`/tmp/refactor-c1a-tools/scan2.py` + `split.py`）按行首 column-0 命令 + 注释/字符串掩码 +
   `section/namespace/end/mutual` 深度跟踪，枚举顶层声明边界；边界只选 depth=1（`namespace Kepler.Text` 内、
   无未闭合 section/namespace）且落在 `/-! ##` 章节头或声明块起点（含 attribute/docstring/`... in` 前缀整体）。
2. 每 part 复制原文件 import + 文件级 set_option + 边界处生效的 `open`/`open scoped`/`variable`（`-- refactor-c1a split marker` 之上）；
   part k≥2 额外 `import Kepler.Text.<Name>.Part{k-1}`。
3. **private 跨 part 提升**: 只提升「被后续 part 代码引用」的 private 声明（删 `private `，名字不变）；
   重名（同文件多次 private 声明）时提升**切点前最后一个**副本，其余副本保持 private。
4. **文件级 private instance 复制**: `instCoeFunSet436`（`CoeFun (Set α)`，4.36 下 `V x` 应用读法必需）
   在每个 part 的 preamble 以**私有副本**复制（不提升——跨 4 文件公共化会撞名）。
5. 不变量脚本（全部 PASS）:
   - 声明名多重集: 原文件 == Σ parts（private instance 副本按 part 数计）；
   - 正文逐行: 每 part 的 body（split marker 之后）== 原文件对应行切片，唯一差异 = 提升行的 `private ` 删除；
   - shim import 闭包 == 原 import ∪ parts（逐行比对）；
   - 私有泄漏静态检查: part k 的代码不引用仅在第 <k part 私有声明且未提升的名字（0 泄漏）；
   - `git diff` 见 patch.diff（新增 part 文件 + 5 个 shim；无声明文本增删）。

## 2. 逐文件明细

### PackingAuto24.lean → `Kepler/Text/PackingAuto24/Part01..02.lean`

- 原文件 13419 行 / 262 声明；shim 148 行
- 切点（原文件 1-based 行号）: [6821]
- 边界后首个声明: ['p24_wedge_witness_of_trace']

| Part | 行数 | 原文件行区间 | 首个声明 |
|---|---|---|---|
| Part01 | 6696 | 148–6820 | `instCoeFunSet436` |
| Part02 | 6626 | 6821–13419 | `p24_wedge_witness_of_trace` |

| 模块 | 编译 | 耗时 |
|---|---|---|
| Kepler/Text/PackingAuto24/Part01 | RC=0 errors=0 | 18s |
| Kepler/Text/PackingAuto24/Part02 | RC=0 errors=0 | 96s |
| Kepler/Text/PackingAuto24 | RC=0 errors=0 | 4s |

- replicated preamble instance: ['instCoeFunSet436']
- private→public 提升 (44):
```
azim_eq_zero_of_collinearY, p24_CONIC_CAP_INTER_CONVEX_HULL_4_GT_0, p24_affGe_mem_affineSpan2, p24_azim_sub_self, p24_barV1, p24_barV2_far_noncollinear, p24_cap_leaf_pointwise_cover, p24_cap_sub_rconeGe2, p24_cap_wedge_cover, p24_cap_wedge_vol, p24_cellParamsD_spec, p24_cell_cap_dihX_strong, p24_collinear3_zero_sub, p24_coplanar_affineSpan_null, p24_dihX_of_nullSet, p24_dotR, p24_edgeX_of_leaf4, p24_finite_edge_cells, p24_finite_leaf_family, p24_finrank_ker_dot, p24_finrank_span_pair_le_two, p24_hdTail_eq_u1, p24_hdV_eq_u0, p24_hl_pair, p24_hsmL, p24_leaf_singleton, p24_mcell_reduce, p24_measSet_wedgeGe, p24_measure_setSum_biUnion, p24_mem_affineSpan_triple, p24_mem_plane_of_azim_eq, p24_mem_sUnion_image, p24_null_trace_pos2, p24_pythI, p24_quartet_nondeg, p24_rconeGt_mono, p24_region_data_strong, p24_setSum_congr, p24_vol_D_inter_affGe, p24_vor_pair_margin, p24_voronoi_pair_split, p24_wedgeCells, p24_wedge_cells_pair_null, p24_wedge_setSum_eq_azim
```
- 提升声明行号: azim_eq_zero_of_collinearY@172, p24_hl_pair@290, p24_pythI@315, p24_hsmL@321, p24_dotR@325, p24_finrank_ker_dot@342, p24_barV1@752, p24_leaf_singleton@818, p24_voronoi_pair_split@836, p24_setSum_congr@976, p24_cellParamsD_spec@1019, p24_mem_affineSpan_triple@1223, p24_finrank_span_pair_le_two@1246, p24_collinear3_zero_sub@1395, p24_azim_sub_self@1414, p24_measSet_wedgeGe@1438, p24_wedgeCells@1637, p24_finite_edge_cells@1713, p24_finite_leaf_family@1824, p24_measure_setSum_biUnion@1865, p24_dihX_of_nullSet@1898, p24_barV2_far_noncollinear@1906, p24_cap_wedge_vol@1956, p24_vor_pair_margin@1983, p24_cap_sub_rconeGe2@2445, p24_coplanar_affineSpan_null@2594, p24_affGe_mem_affineSpan2@2649, p24_mem_plane_of_azim_eq@2794, p24_quartet_nondeg@2832, p24_hdV_eq_u0@2918, p24_hdTail_eq_u1@2928, p24_vol_D_inter_affGe@2976, p24_wedge_cells_pair_null@3330, p24_rconeGt_mono@3368, p24_CONIC_CAP_INTER_CONVEX_HULL_4_GT_0@4214, p24_cap_leaf_pointwise_cover@4223, p24_edgeX_of_leaf4@4456, p24_mem_sUnion_image@4582, p24_cap_wedge_cover@4794, p24_wedge_setSum_eq_azim@4960, p24_mcell_reduce@5545, p24_cell_cap_dihX_strong@5559, p24_null_trace_pos2@6332, p24_region_data_strong@6642

### PackingAuto21.lean → `Kepler/Text/PackingAuto21/Part01..02.lean`

- 原文件 11607 行 / 548 声明；shim 141 行
- 切点（原文件 1-based 行号）: [6798]
- 边界后首个声明: ['p21_finrank_span_pair_le_two']

| Part | 行数 | 原文件行区间 | 首个声明 |
|---|---|---|---|
| Part01 | 6690 | 141–6797 | `instCoeFunSet436` |
| Part02 | 4848 | 6798–11607 | `p21_finrank_span_pair_le_two` |

| 模块 | 编译 | 耗时 |
|---|---|---|
| Kepler/Text/PackingAuto21/Part01 | RC=0 errors=0 | 441s |
| Kepler/Text/PackingAuto21/Part02 | RC=0 errors=0 | 10s |
| Kepler/Text/PackingAuto21 | RC=0 errors=0 | 4s |

- replicated preamble instance: ['instCoeFunSet436']
- private→public 提升 (11):
```
mi_p21e_dih_atn, mi_p21e_dihalg, p21_apply_sub, p21_dist_le_half2, p21_dotPi_comm, p21_dotPi_sub_l, p21_dotPi_sub_r, p21_dot_apply, p21_mcell2_uv_null, p21_mem_affineSpan_of_sum, p21_norm_sq
```
- 提升声明行号: mi_p21e_dih_atn@2173, mi_p21e_dihalg@2708, p21_norm_sq@4189, p21_dot_apply@4194, p21_apply_sub@4198, p21_dotPi_sub_l@4200, p21_dotPi_sub_r@4203, p21_dotPi_comm@4206, p21_dist_le_half2@4255, p21_mcell2_uv_null@4379, p21_mem_affineSpan_of_sum@4830

### PackingAuto22.lean → `Kepler/Text/PackingAuto22/Part01..03.lean`

- 原文件 16614 行 / 555 声明；shim 124 行
- 切点（原文件 1-based 行号）: [7021, 13259]
- 边界后首个声明: ['p22_v3_eq', 'p22_scale_mem_interior']

| Part | 行数 | 原文件行区间 | 首个声明 |
|---|---|---|---|
| Part01 | 6926 | 123–7020 | `instCoeFunSet436` |
| Part02 | 6270 | 7021–13258 | `p22_v3_eq` |
| Part03 | 3389 | 13259–16614 | `p22_scale_mem_interior` |

| 模块 | 编译 | 耗时 |
|---|---|---|
| Kepler/Text/PackingAuto22/Part01 | RC=0 errors=0 | 74s |
| Kepler/Text/PackingAuto22/Part02 | RC=0 errors=0 | 23s |
| Kepler/Text/PackingAuto22/Part03 | RC=0 errors=0 | 8s |
| Kepler/Text/PackingAuto22 | RC=0 errors=0 | 3s |

- replicated preamble instance: ['instCoeFunSet436']
- private→public 提升 (9):
```
p22_cosI_sin_im, p22_cosI_sin_re, p22_cos_sin_eq, p22_dot2_self, p22_enum_sorted, p22_holArg_cos_sin, p22_holArg_lt_two_pi, p22_holArg_nonneg, p22_minrep_skolem
```
- 提升声明行号: p22_dot2_self@527, p22_minrep_skolem@1647, p22_enum_sorted@2238, p22_cosI_sin_re@2443, p22_cosI_sin_im@2449, p22_holArg_nonneg@2467, p22_holArg_lt_two_pi@2478, p22_cos_sin_eq@2490, p22_holArg_cos_sin@2508

### PackingAuto25.lean → `Kepler/Text/PackingAuto25/Part01..03.lean`

- 原文件 17450 行 / 407 声明；shim 82 行
- 切点（原文件 1-based 行号）: [6944, 12383]
- 边界后首个声明: ['p25rpi_azim0_of_affGe', 'rhoX_sym23P25']

| Part | 行数 | 原文件行区间 | 首个声明 |
|---|---|---|---|
| Part01 | 6882 | 81–6943 | `instCoeFunSet436` |
| Part02 | 5464 | 6944–12382 | `p25rpi_azim0_of_affGe` |
| Part03 | 5093 | 12383–17450 | `rhoX_sym23P25` |

| 模块 | 编译 | 耗时 |
|---|---|---|
| Kepler/Text/PackingAuto25/Part01 | RC=0 errors=0 | 10s |
| Kepler/Text/PackingAuto25/Part02 | RC=0 errors=0 | 31s |
| Kepler/Text/PackingAuto25/Part03 | RC=0 errors=0 | 10s |
| Kepler/Text/PackingAuto25 | RC=0 errors=0 | 4s |

- replicated preamble instance: ['instCoeFunSet436']
- private→public 提升 (21):
```
p25_affdep4_coplanar, p25_affineSpan_three_ne_top, p25_f_mod, p25g_affdep4_coplanar, p25m_card4_ne, p25m_cc3_wit, p25m_cc3_wit_b, p25m_dihY_rev, p25rpi_init_len, p25rpi_init_self, p25rpi_init_shift, p25rpi_vor4_affDim0, p25w3_dist_of_pair, p25w3_setSum_congr, p25w4_deltaX_sym23, p25w4_deltaX_sym26, p25w4_dihY_sym23, p25w4_gamma4fgcy_sym23, p25w4_rad2YP25_sym23, p25w6_weight3_core, p25w_atn2_eq_arctan
```
- 提升声明行号: p25_f_mod@1092, p25_affineSpan_three_ne_top@1159, p25g_affdep4_coplanar@1518, p25m_card4_ne@4031, p25w3_setSum_congr@5341, p25w3_dist_of_pair@5347, p25rpi_vor4_affDim0@7300, p25rpi_init_len@7429, p25rpi_init_self@7449, p25rpi_init_shift@7453, p25w_atn2_eq_arctan@7640, p25_affdep4_coplanar@9218, p25w4_deltaX_sym23@9819, p25w4_dihY_sym23@9829, p25w4_deltaX_sym26@9838, p25w4_rad2YP25_sym23@9863, p25w4_gamma4fgcy_sym23@9878, p25m_dihY_rev@11207, p25m_cc3_wit@11224, p25m_cc3_wit_b@11264, p25w6_weight3_core@11575

### LocalAuto35.lean → `Kepler/Text/LocalAuto35/Part01..06.lean`

- 原文件 41147 行 / 983 声明；shim 100 行
- 切点（原文件 1-based 行号）: [6684, 13547, 19187, 26982, 33822]
- 边界后首个声明: ['pmOrthoOffCapFracSub25_p35', 'pm12ffCos3_p35', 'dartsOfHyp_ends_V_p35', 'hvisitWindow_p35', 'frSplitResidueOfCore_p35']

| Part | 行数 | 原文件行区间 | 首个声明 |
|---|---|---|---|
| Part01 | 6605 | 96–6683 | `IsHypE_p35` |
| Part02 | 6882 | 6684–13546 | `pmOrthoOffCapFracSub25_p35` |
| Part03 | 5659 | 13547–19186 | `pm12ffCos3_p35` |
| Part04 | 7814 | 19187–26981 | `dartsOfHyp_ends_V_p35` |
| Part05 | 6860 | 26982–33821 | `hvisitWindow_p35` |
| Part06 | 7346 | 33822–41147 | `frSplitResidueOfCore_p35` |

| 模块 | 编译 | 耗时 |
|---|---|---|
| Kepler/Text/LocalAuto35/Part01 | RC=0 errors=0 | 33s |
| Kepler/Text/LocalAuto35/Part02 | RC=0 errors=0 | 899s |
| Kepler/Text/LocalAuto35/Part03 | RC=0 errors=0 | 10s |
| Kepler/Text/LocalAuto35/Part04 | RC=0 errors=0 | 7s |
| Kepler/Text/LocalAuto35/Part05 | RC=0 errors=0 | 9s |
| Kepler/Text/LocalAuto35/Part06 | RC=0 errors=0 | 10s |
| Kepler/Text/LocalAuto35 | RC=0 errors=0 | 3s |

- replicated preamble instance: （无）
- private→public 提升 (211):
```
CVLF_CIRCULAR_LUNAR_p35, W4AsmKchSlot_p35, W4AsmWindowSlot_p35, W4RootSplitSlot_p35, affGeEmptySet_p35, affGeOneRender_p35, affGePairRender_p35, affGtPairOfSums_p35, affGt_two_mem_p35, azimAddTriple_p35, azimAxis_p35, azimCycle2_p35, azimDeg_p35, azimInFan_two_p35, azimPlanePlace_p35, azimSandwich_p35, azimSpec_rayShift_p35, azimSumCore_le4, coll3swap_p35, coneMem_p35, coneOneSubsetConePair_p35, dartNonColl2_p35, dartOther_p35, diagKGe4_p35, diagNotEdge_p35, diagPlace_p35, edgeOfVertex_p35, eeAugNe_p35, eeAugThree_p35, eeFiniteOfSubVDart_p35, eeOfHyp_apply_mem_p35, eeOfHyp_apply_notmem_p35, epsFixed_p35, exists_other_p35, faceIter_ff_p35, fan7AugSingletonKill_p35, fanOfBB_p35, ffDart_p35, finDartsMem_p35, fvFinite_p35, fvStep_p35, fvSubsetDarts_p35, graph_ne_diag_p35, hs3DiagNe_p35, hypermapOfFan_darts_p35, hypermapOfFan_face_apply_p35, hypermapOfFan_node_apply_p35, ivsTwo_p35, kchAzimCycleEps_p35, kchAzimSequence_p35, kchCharLite_p35, kchCoeAdd_p35, kchCoeInj_p35, kchCoeSmul_p35, kchCoeSub_p35, kchCoeZero_p35, kchCollinear3Cross_p35, kchCrossDotSmulSin_p35, kchCrossSelf0_p35, kchCyclicDotSelfPos_p35, kchDartInE_p35, kchDartInV_p35, kchDartNonColl_p35, kchDotCrossCyclic_p35, kchDotSelfPos_p35, kchFFSubDart1_p35, kchIterInV_p35, kchMemAffGePair_p35, kchMixedProdRangeAzim_p35, kchNoTwoV_p35, kchNotCollinear3_of_cyclicSet_p35, kchOrbitCycle_p35, kchOrbitKey_p35, kchOrbitMapV_p35, kchPeriodMod_p35, kchPermPowIterate_p35, kchPlaneDet_p35, kchPlane_p35, kchRhoDet_p35, kchToLpEqZero_p35, lfUniqueFirst_p35, lfVertKit_p35, modAddCancel_p35, noRayOfFaceTail_p35, nwSlotIff_p35, nwWindowBody_p35, pairSwap_p35, param_dart_slice_p35, param_nnForm_p35, permOfBijOn_apply_mem_p35, permOfBijOn_apply_notmem_p35, pm12Annulus_p35, pm12ChordGe2_p35, pm12DiagGap_p35, pm12EdgeGe2_p35, pm12EdgeLeCstab_p35, pm12Mod4Add4_p35, pm12Mod4Sub3_p35, pm12Ne0_p35, pm12ProjWit_p35, pm12ResDance_p35, pm12SpanDotCross_p35, pm12ffDiagSplit_p35, pm12ffLiftTailKillW_p35, pm12ffLiftTailKill_p35, pm12k5tCloseD2_p35, pm12k5tCloseD3_p35, pm12k6rCloseD2_p35, pm12k6rCloseD4_p35, pm12w3bR3axis_p35, pmAxisOrthoNC_p35, pmAzimNormalChain_p35, pmAzimNormalRender0_p35, pmAzimOrthoCos_p35, pmAzimOrthoFarCos_p35, pmAzimOrthoGap46_p35, pmAzimOrthoGapGe_p35, pmAzimOrthoSideGt_p35, pmAzimOrthoSideLt_p35, pmBRootReduce_p35, pmC1AtDart_p35, pmC2AtDart_p35, pmC3AtDart_p35, pmC4AtDart_p35, pmCountK6_p35, pmCrossAddL_p35, pmCrossAddR_p35, pmCrossGeAll_p35, pmCrossGeDart_p35, pmCrossSmulL_p35, pmCrossSmulR_p35, pmDetCyc_p35, pmDotAddL_p35, pmDotAddR_p35, pmDotNegL_p35, pmDotNormDist_p35, pmDotSmulL_p35, pmDotSmulR_p35, pmEOffPlaneOfLtPi_p35, pmFlatAUpperHalf_p35, pmFork2Kill_p35, pmNormSqDot_p35, pmNormalAxisNe_p35, pmNotSameRay_p35, pmOfLpEqZero_p35, pmOrthoArcChain3_p35, pmOrthoCosThreeMul_p35, pmOrthoOffAzimLeOfCosGe_p35, pmOrthoOffDivBridge_p35, pmOrthoOffK4Kill_p35, pmOrthoOffMidArcWindows_p35, pmOrthoOffTwoPythDist_p35, pmOrthoPeriodicShift_p35, pmOrthoProjOrthoC_p35, pmOrthoProjRepr_p35, pmOrthoPythDist_p35, pmOrthoStepGeA_p35, pmOrthoStepGeQuart_p35, pmOrthoTriAzimNe0_p35, pmOrthoTriBetaLe_p35, pmOrthoTriBetaLt34_p35, pmOrthoTriCos23_p35, pmOrthoTriCos2A_p35, pmOrthoTriCosB_p35, pmOrthoTriCosMono_p35, pmOrthoTriCstabKill_p35, pmOrthoTriFarSplit_p35, pmOrthoTriSinA_p35, pmOrthoTriSinB_p35, pmPlaneCoordZero_p35, pmPlaneCrowding_p35, pmRenderPi_p35, pmSameRayKill_p35, pmTiltUpperHalf_p35, pmTripleCyc_p35, q2setSumGeUnion2, q2setSumNonneg, setSum_Iio_p35, sfCollComm_p35, sfEEinterior_p35, sfMemEdge_p35, sfModPred_p35, sfPredNeSucc_p35, sfVVInjShift_p35, sfVVMod_p35, sigmaFan_two_p35, sigmaTableDiag_p35, slotE_ofEE2_p35, tailOfEdge_p35, triAzimAdd_p35, triMemAffGt_p35, twoNbrOfDart_p35, vplSpan3_p35, vvInjAux_p35, vvIvsDet_p35, vvModEq_p35, vvModPred_p35, vvNonCollStep_p35, vvOrbit_p35, vvRhoDet_p35, vvStep_p35, w4rAugPairComm_p35, wedgeAzimCycle2_p35, wedgeDiagAzim_p35, wedgeInFanGe_two_p35, wedgeInFanGt_two_p35, wedgeMem_p35, wedgeUnpackPair_p35, wedgeVvAddK_p35, zeroMemConeOne_p35, zeroMemConePair_p35
```
- 提升声明行号: epsFixed_p35@976, vvInjAux_p35@983, vvModEq_p35@993, vvStep_p35@1002, vvModPred_p35@1009, modAddCancel_p35@1035, vvRhoDet_p35@1069, vvIvsDet_p35@1089, vvOrbit_p35@1110, triMemAffGt_p35@1168, vvNonCollStep_p35@1323, triAzimAdd_p35@1362, coneMem_p35@1436, azimSandwich_p35@1460, wedgeVvAddK_p35@1527, wedgeAzimCycle2_p35@1605, pairSwap_p35@1761, diagKGe4_p35@1769, fanOfBB_p35@1786, azimAxis_p35@1832, pmCrossGeAll_p35@1885, pmSameRayKill_p35@1934, pmCrossGeDart_p35@2015, pmC1AtDart_p35@2101, pmC2AtDart_p35@2127, pmRenderPi_p35@2165, pmC3AtDart_p35@2252, pmC4AtDart_p35@2279, pmTripleCyc_p35@2321, pmCrossAddL_p35@2327, pmCrossSmulL_p35@2334, pmCrossAddR_p35@2341, pmCrossSmulR_p35@2347, pmDotAddL_p35@2353, pmDotAddR_p35@2359, pmDotSmulL_p35@2365, pmDotNegL_p35@2374, pmNormSqDot_p35@2395, pmDotNormDist_p35@2404, pmNotSameRay_p35@2790, pmDotSmulR_p35@2882, coll3swap_p35@3068, azimPlanePlace_p35@3076, pmPlaneCoordZero_p35@3200, pmDetCyc_p35@3306, pmFork2Kill_p35@3374, pmEOffPlaneOfLtPi_p35@3901, pmBRootReduce_p35@3951, pmTiltUpperHalf_p35@4155, pmFlatAUpperHalf_p35@4185, pmOfLpEqZero_p35@4458, pmNormalAxisNe_p35@4473, pmAxisOrthoNC_p35@4556, pmAzimNormalRender0_p35@4581, pmAzimOrthoCos_p35@4595, pmAzimOrthoSideGt_p35@4727, pmAzimOrthoSideLt_p35@4773, pmAzimNormalChain_p35@4789, pmAzimOrthoGap46_p35@4799, pmAzimOrthoFarCos_p35@4818, pmAzimOrthoGapGe_p35@4836, pmOrthoTriFarSplit_p35@4867, pmOrthoTriAzimNe0_p35@4896, pmOrthoTriCos23_p35@4910, pmOrthoTriBetaLe_p35@4916, pmOrthoTriCosB_p35@4970, pmOrthoTriSinA_p35@4974, pmOrthoTriSinB_p35@4984, pmOrthoTriCos2A_p35@5026, pmOrthoTriCosMono_p35@5034, pmOrthoTriCstabKill_p35@5283, pmOrthoArcChain3_p35@5355, pmOrthoStepGeA_p35@5385, pmOrthoStepGeQuart_p35@5404, pmOrthoTriBetaLt34_p35@5416, pmCountK6_p35@5483, pmOrthoPythDist_p35@5637, pmOrthoProjOrthoC_p35@5667, pmOrthoProjRepr_p35@5680, pmOrthoOffK4Kill_p35@5853, pmOrthoPeriodicShift_p35@5886, pmOrthoOffDivBridge_p35@5994, pmOrthoOffAzimLeOfCosGe_p35@6011, pmOrthoOffTwoPythDist_p35@6025, pmOrthoOffMidArcWindows_p35@6212, pmOrthoCosThreeMul_p35@6530, pm12SpanDotCross_p35@7499, pm12Annulus_p35@7514, pm12Ne0_p35@7526, pm12ResDance_p35@7535, pm12Mod4Add4_p35@7554, pm12Mod4Sub3_p35@7560, pm12EdgeGe2_p35@7572, pm12EdgeLeCstab_p35@7601, pm12ChordGe2_p35@7610, pm12DiagGap_p35@7621, pm12ProjWit_p35@7695, pm12w3bR3axis_p35@9631, pm12k6rCloseD2_p35@11754, pm12k6rCloseD4_p35@12028, pm12k5tCloseD2_p35@12510, pm12k5tCloseD3_p35@12744, pm12ffLiftTailKill_p35@13452, pm12ffLiftTailKillW_p35@13481, pm12ffDiagSplit_p35@13512, pmPlaneCrowding_p35@14627, azimCycle2_p35@15792, sfVVInjShift_p35@15829, sfPredNeSucc_p35@15854, sfMemEdge_p35@15871, azimAddTriple_p35@15929, wedgeDiagAzim_p35@16003, sigmaTableDiag_p35@16070, sfModPred_p35@16285, sfVVMod_p35@16295, ivsTwo_p35@16316, sfEEinterior_p35@16356, sfCollComm_p35@16382, q2setSumNonneg@17220, q2setSumGeUnion2@17238, setSum_Iio_p35@18214, wedgeMem_p35@18458, affGt_two_mem_p35@18465, wedgeInFanGt_two_p35@18478, hypermapOfFan_darts_p35@18511, hypermapOfFan_node_apply_p35@18533, hypermapOfFan_face_apply_p35@18548, exists_other_p35@18564, sigmaFan_two_p35@18622, eeFiniteOfSubVDart_p35@18706, lfUniqueFirst_p35@18717, lfVertKit_p35@18866, dartOther_p35@19036, ffDart_p35@19091, graph_ne_diag_p35@19097, faceIter_ff_p35@19112, param_dart_slice_p35@19299, kchFFSubDart1_p35@19471, kchDartInV_p35@19482, kchDartInE_p35@19491, kchDartNonColl_p35@19496, kchRhoDet_p35@19502, kchIterInV_p35@19515, kchCharLite_p35@19528, azimSpec_rayShift_p35@20092, diagPlace_p35@20139, eeAugNe_p35@20197, eeAugThree_p35@20246, dartNonColl2_p35@20267, twoNbrOfDart_p35@21187, wedgeUnpackPair_p35@21211, diagNotEdge_p35@21241, azimSumCore_le4@21373, eeOfHyp_apply_mem_p35@21431, eeOfHyp_apply_notmem_p35@21436, CVLF_CIRCULAR_LUNAR_p35@21494, azimDeg_p35@21506, permOfBijOn_apply_mem_p35@21573, permOfBijOn_apply_notmem_p35@21580, finDartsMem_p35@21612, kchCoeZero_p35@21844, kchCoeSub_p35@21847, kchCoeAdd_p35@21851, kchCoeSmul_p35@21855, kchCrossDotSmulSin_p35@21942, kchNotCollinear3_of_cyclicSet_p35@22056, kchCyclicDotSelfPos_p35@22072, kchPlane_p35@22126, kchToLpEqZero_p35@22131, kchDotCrossCyclic_p35@22200, kchMixedProdRangeAzim_p35@22216, kchCoeInj_p35@22290, kchCrossSelf0_p35@22301, kchDotSelfPos_p35@22307, kchCollinear3Cross_p35@22316, kchMemAffGePair_p35@22401, kchPeriodMod_p35@22617, kchOrbitKey_p35@22627, kchOrbitCycle_p35@22651, kchPlaneDet_p35@22740, kchAzimCycleEps_p35@23637, kchAzimSequence_p35@23842, kchPermPowIterate_p35@24061, kchOrbitMapV_p35@24069, kchNoTwoV_p35@24159, fvStep_p35@24874, fvSubsetDarts_p35@24884, fvFinite_p35@24893, param_nnForm_p35@25697, azimInFan_two_p35@28132, wedgeInFanGe_two_p35@28149, vplSpan3_p35@29604, w4rAugPairComm_p35@30193, W4RootSplitSlot_p35@30219, W4AsmKchSlot_p35@30635, W4AsmWindowSlot_p35@30653, hs3DiagNe_p35@31762, slotE_ofEE2_p35@32202, affGePairRender_p35@32212, affGtPairOfSums_p35@32241, affGeOneRender_p35@32285, zeroMemConePair_p35@32303, zeroMemConeOne_p35@32310, affGeEmptySet_p35@32335, coneOneSubsetConePair_p35@32368, noRayOfFaceTail_p35@32378, tailOfEdge_p35@32393, edgeOfVertex_p35@32427, fan7AugSingletonKill_p35@32440, nwWindowBody_p35@32767, nwSlotIff_p35@32784

## 3. 跳过项与偏差

- 跳过项: 无（5/5 文件均完成拆分并编译通过）。
- 偏差 1: `LocalAuto35.lean`（41,147 行）按「每 part ≤ ~8k 行」拆成 **6 parts**（6605/6882/5659/7814/6860/7346 行），
  超出「2–4 parts」建议；若强行 4 parts 则每 part ≈10.3k 行，违反 ≤8k 目标。
- 偏差 2: `instCoeFunSet436`（4 个 PackingAuto 文件各有的文件级 `private instance`）按 part 以**私有副本**复制：
  该名字在每个 part 出现一次（总计数 = part 数，即比原文件 +N−1），属任务 §3「文件级声明段复制到 preamble」授权范围；
  未做任何重命名；因是 `private`，不产生跨模块公共实例、不改变下游实例搜索面。
- 注: `LocalAuto35` 末尾 4 行 `#print axioms ...` 是检查命令（非声明），随 body 落入 Part06，编译 Part06 时仍执行；shim 不含它们。
- 偏差 3: 探针在全部 5 文件完成后统一跑一次 `Kepler.TextCapstone`（而非每文件一次），
  因 TextCapstone 是 Text 锥总根，逐文件重跑无额外信息；各 part/shim 已逐模块 RC=0。

## 4. 编译产物与日志

- `$OUT = /tmp/refactor-c1a-out`（含完整 Kepler olean 树 + 本车道 16 parts + 5 shims + TextCapstone）
- 每模块日志: `/tmp/refactor-c1a-tools/logs_*.log`；chain 台账见本文件 §2 表。
- 判据: 每模块日志 `grep -c "error:"` = 0。

## 5. patch

- `patch.diff` = `cd /tmp/refactor-c1a && git add -A && git diff --cached -M`（相对 `004237b6`）
- 内容: 5 个 shim（原文件 body 删除、头部 docstring 保留、import 改为 parts）+ 16 个新 part 文件。
- 5 个 shim 的 `git diff` 新增行经逐行核对，**只有** `import Kepler.Text.<Name>.PartNN`（及空行）；无其它新增。
- 适用性自检: ① `git apply --check -R patch.diff` 在 /tmp/refactor-c1a 通过（patch 与工作区补丁态一致）；
  ② 在 `git archive 004237b6` 的纯净树上 `git apply --check` + 实应用均通过，应用后 Part01 与工作区逐字节相同。

## 6. 残余风险 / 未覆盖

- 本车道按禁令**未编译** Assembly / Final（Assembly 级构建永久禁止）；验收探针只到 `Kepler.TextCapstone`.
- 覆盖证据: `Kepler.TextCapstone`（742 个 import，Text 锥总根）全量重编 RC=0 —— 所有消费这 5 个模块的 Text 锥模块
  都在其闭包内重新走了一遍名字解析/实例搜索；promoted 名与树内公共声明零冲突（冲突脚本扫描全 `Kepler/` 树）。

