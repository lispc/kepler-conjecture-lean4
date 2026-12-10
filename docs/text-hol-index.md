# Kepler.Text ↔ HOL Light Flyspeck 双向索引与重构地图

> **GENERATED** — 由 `python3 scripts/gen_text_hol_index.py` 生成（实测 `fe797e0dd`，2026-12-10）。机读全表见 [`text-hol-index.tsv`](text-hol-index.tsv)。

覆盖 `Kepler.TextCapstone` 闭包内全部 **798** 个 `Kepler.Text.*` 模块（共 **612,478** 行、**19,545** 条声明；其中 **645** 个模块已自动关联到具体 HOL `.hl` 文件；完整 `TextCapstone` 闭包为 886 模块，其余 88 个在 `Graphs`/`Interval`/`Geom`/`Assembly`/`Statement`/`Nli`）。

## 1. 重构爆炸半径分层（防误炸 NLI/LP 已编 `.olean`）

纯 Text 锥全量串行重编仅约 `0.92 h`（平均 `5.2 s`/模块），真正昂贵的是下游重型 NLI/LP 证书分片。下表统计剔除顶层 14 个 `Assembly`/`Nli`/`Final`/`GeoCore` 壳后，每个模块对重型 NLI/LP 分片的精确传递影响面：

| 层级 | 含义（下游受影响重型 NLI/LP 模块数） | 模块数 | 行数 | 重构策略 |
|---|---|---:|---:|---|
| **T0** | **0**（仅 Text 内部 + 顶层壳） | 537 | 166,396 | 安全可随时改目录/拆文件（~10–15 min 局部重编，0 NLI shard 受损） |
| **T1** | **1–50**（仅少量轻型 NLI/LP 胶水） | 150 | 132,067 | 低风险可择机整理（~15–30 min） |
| **T2** | **51–500**（中等 NLI 依赖） | 18 | 60,864 | 暂缓，需要时单独评估 |
| **T3** | **501–5,923**（7 个胖入口及其上游） | 93 | 253,151 | **4.32 池冻结不动**；等升级工具链或先做 `Defs` 解耦后一次性重命名/拆分 |

## 2. 新增代码目录铁律（2026-12-10 起生效，防继续变乱）

1. **禁止将新的 NLI / LP 模块放入 `lean/Kepler/Text/`**：新 NLI 模块一律放 `lean/Kepler/Nli/`，新 LP 模块放 `lean/Kepler/LP/`（或既有 `Kepler/Text/LP/` 隔离区，不向 `Kepler/Text/` 根目录平铺）。
2. **禁止在 `lean/Kepler/Text/` 根目录继续新增 `*Auto<N>.lean`、`Part<N>.lean` 或编号平铺文件**：新增 Text 模块必须放进按主题/HOL 章节划分的子目录（`Tame/`、`Local/`、`Packing/`、`Fan/`、`Hypermap/`、`Trig/` 等）。
3. **新单文件控制在 ≤1,500–2,000 行**：避免新增万行巨石；文件头第一段注明对应的 HOL Light `text_formalization/<chapter>/<FILE>.hl` 与核心定理。

## 3. 按 HOL Light 章节汇总

| 章节 | 模块数 | 总行数 | T0 | T1 | T2 | T3 | 关联到具体 `.hl` 的模块数 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `hypermap` | 20 | 33,387 | 0 | 0 | 0 | 20 | 20 |
| `fan` | 6 | 17,348 | 0 | 2 | 1 | 3 | 6 |
| `trigonometry/volume/ineq` | 18 | 7,135 | 0 | 9 | 0 | 9 | 7 |
| `packing` | 45 | 149,457 | 3 | 13 | 0 | 29 | 45 |
| `local` | 177 | 262,427 | 12 | 120 | 16 | 29 | 120 |
| `tame` | 527 | 141,816 | 522 | 4 | 0 | 1 | 447 |
| `general/misc` | 5 | 908 | 0 | 2 | 1 | 2 | 0 |

## 4. 超大文件清单（≥4,000 行，共 49 个）

| 行数 | 层级 | NLI 影响面 | 4.32 `.olean` | Lean 模块 | 对应 HOL `.hl` |
|---:|:---:|---:|:---:|---|---|
| 10,860 | **T3** | 5,891 | `ok` | `Kepler.Text.PackingAuto18` | `packing/leaf_cell.hl,packing/sum_gamma.hl,packing/YSSKQOY.hl,trigonometry/trig2.hl` |
| 9,192 | **T3** | 1,010 | `ok` | `Kepler.Text.LocalAuto5` | `local/local_lemmas.hl,local/localization.hl,fan/polyhedron.hl` |
| 8,379 | **T2** | 446 | `ok` | `Kepler.Text.LocalAuto34` | `local/IMJXPHR.hl,fan/fan.hl` |
| 8,047 | **T2** | 446 | `ok` | `Kepler.Text.LocalAuto28` | `local/NUXCOEA.hl,local/IMJXPHR.hl,local/ODXLSTC.hl` |
| 7,896 | **T3** | 1,010 | `ok` | `Kepler.Text.LocalAuto14` | `local/ZLZTHIC.hl,general/sphere.hl,local/appendix.hl` |
| 7,814 | **T3** | 1,010 | `missing` | `Kepler.Text.LocalAuto35.Part04` | `local/local_lemmas.hl,local/QKNVMLB.hl,local/local_lemmas1.hl,local/WRGCVDR.hl` |
| 7,674 | **T3** | 1,010 | `ok` | `Kepler.Text.LocalAuto7` | `local/polar_fan.hl` |
| 7,655 | **T3** | 5,923 | `missing` | `Kepler.Text.Hypermap.Part01` | `hypermap/hypermap.hl` |
| 7,346 | **T3** | 1,010 | `missing` | `Kepler.Text.LocalAuto35.Part06` | `local/local_lemmas1.hl,local/local_lemmas.hl,local/QKNVMLB.hl,local/NKEZBFC.hl` |
| 7,141 | **T3** | 1,010 | `ok` | `Kepler.Text.LocalAuto6` | `local/local_lemmas1.hl,general/sphere.hl` |
| 7,111 | **T3** | 5,893 | `ok` | `Kepler.Text.PackingAuto15` | `packing/marchal3.hl` |
| 6,926 | **T1** | 1 | `missing` | `Kepler.Text.PackingAuto22.Part01` | `general/sphere.hl,fan/Conforming.hl,fan/fan_defs.hl,fan/fan.hl` |
| 6,882 | **T3** | 1,010 | `missing` | `Kepler.Text.LocalAuto35.Part02` | `-` |
| 6,882 | **T1** | 1 | `missing` | `Kepler.Text.PackingAuto25.Part01` | `nonlinear/ineqdata3q1h.hl,nonlinear/merge_ineq.hl` |
| 6,860 | **T3** | 1,010 | `missing` | `Kepler.Text.LocalAuto35.Part05` | `local/local_lemmas1.hl,local/local_lemmas.hl,general/sphere.hl,local/localization.hl` |
| 6,730 | **T3** | 5,872 | `missing` | `Kepler.Text.PackingAuto21.Part01` | `general/sphere.hl,packing/TSKAJXY3.hl,nonlinear/merge_ineq.hl,nonlinear/ineq.hl` |
| 6,696 | **T1** | 1 | `missing` | `Kepler.Text.PackingAuto24.Part01` | `packing/REUHADY.hl` |
| 6,626 | **T1** | 1 | `missing` | `Kepler.Text.PackingAuto24.Part02` | `packing/REUHADY.hl,packing/marchal2.hl,packing/leaf_cell.hl,packing/pack_concl.hl` |
| 6,605 | **T3** | 1,010 | `missing` | `Kepler.Text.LocalAuto35.Part01` | `local/QKNVMLB.hl` |
| 6,564 | **T3** | 1,010 | `ok` | `Kepler.Text.LocalAuto22` | `local/OCBICBY.hl,general/sphere.hl,local/terminal.hl` |
| 6,427 | **T1** | 1 | `ok` | `Kepler.Text.PackingAuto23` | `packing/GRUTOTI.hl` |
| 6,270 | **T1** | 1 | `missing` | `Kepler.Text.PackingAuto22.Part02` | `packing/counting_spheres.hl,fan/polyhedron.hl` |
| 6,238 | **T1** | 5 | `ok` | `Kepler.Text.TameLp.Part01` | `fan/fan_defs.hl,fan/fan.hl` |
| 6,048 | **T2** | 446 | `ok` | `Kepler.Text.LocalAuto21` | `local/CUXVZOZ.hl` |
| 5,860 | **T3** | 5,923 | `ok` | `Kepler.Text.Planarity` | `fan/planarity.hl` |
| 5,808 | **T3** | 5,923 | `ok` | `Kepler.Text.PackingAuto2` | `packing/pack_defs.hl,packing/pack_concl.hl,general/sphere.hl` |
| 5,671 | **T3** | 1,010 | `ok` | `Kepler.Text.ClosedSyKit` | `local/WJSCPRO.hl,local/dih2k.hl` |
| 5,659 | **T3** | 1,010 | `missing` | `Kepler.Text.LocalAuto35.Part03` | `local/TECOXBM.hl,local/QKNVMLB.hl,local/local_lemmas1.hl,local/NKEZBFC.hl` |
| 5,584 | **T0** | 0 | `missing` | `Kepler.Text.LocalConcl.Part02` | `local/hexagons.hl,local/JEJTVGB.hl,local/appendix.hl,local/QKNVMLB.hl` |
| 5,464 | **T1** | 1 | `missing` | `Kepler.Text.PackingAuto25.Part02` | `local/CUXVZOZ.hl,leg/collect_geom2.hl,packing/OXLZLEZ3.hl,general/sphere.hl` |
| 5,324 | **T1** | 5 | `ok` | `Kepler.Text.LocalAuto33` | `local/AUEAHEH.hl,local/ARDBZYE.hl` |
| 5,243 | **T3** | 4,559 | `ok` | `Kepler.Text.LocalAuto1` | `local/appendix.hl` |
| 5,243 | **T3** | 1,010 | `ok` | `Kepler.Text.LocalAuto37` | `local/lunar_deform.hl,local/appendix.hl` |
| 5,220 | **T0** | 0 | `missing` | `Kepler.Text.LocalConcl.Part03` | `-` |
| 5,209 | **T2** | 446 | `ok` | `Kepler.Text.FanBaseKit` | `local/YXIONXL2.hl` |
| 5,093 | **T1** | 1 | `missing` | `Kepler.Text.PackingAuto25.Part03` | `nonlinear/merge_ineq.hl,packing/OXLZLEZ3.hl,general/sphere.hl` |
| 4,936 | **T1** | 5 | `ok` | `Kepler.Text.TameLp.Part02` | `fan/hypermap_and_fan.hl,fan/CFYXFTY.hl,local/LVDUCXU.hl,local/localization.hl` |
| 4,885 | **T3** | 1,010 | `ok` | `Kepler.Text.LocalAuto23` | `local/JOTSWIX.hl,local/JKQEWGV.hl` |
| 4,878 | **T3** | 5,872 | `missing` | `Kepler.Text.PackingAuto21.Part02` | `packing/TSKAJXY3.hl,packing/TSKAJXY2.hl,nonlinear/ineq.hl,nonlinear/merge_ineq.hl` |
| 4,859 | **T2** | 446 | `ok` | `Kepler.Text.LocalAuto18` | `local/WJSCPRO.hl,local/IUNBUIG.hl,local/AURSIPD.hl,local/CNICGSF.hl` |
| 4,758 | **T0** | 0 | `missing` | `Kepler.Text.LocalConcl.Part01` | `local/hexagons.hl,local/CNICGSF.hl,local/OCBICBY.hl,local/VASYYAU.hl` |
| 4,598 | **T3** | 1,010 | `ok` | `Kepler.Text.LocalAuto38` | `local/terminal.hl` |
| 4,508 | **T3** | 5,893 | `ok` | `Kepler.Text.PackingAuto13` | `packing/URRPHBZ2.hl,packing/SLTSTLO.hl,packing/DDZUPHJ.hl,general/sphere.hl` |
| 4,492 | **T1** | 5 | `ok` | `Kepler.Text.LocalAuto29` | `local/HIJQAHA.hl` |
| 4,326 | **T3** | 5,923 | `ok` | `Kepler.Text.TopologyFan` | `fan/topology.hl` |
| 4,220 | **T2** | 446 | `ok` | `Kepler.Text.LocalAuto19` | `local/pent_hex.hl,nonlinear/nonlin_def.hl` |
| 4,147 | **T0** | 0 | `ok` | `Kepler.Text.LocalAuto23Vas` | `local/JOTSWIX.hl` |
| 4,061 | **T1** | 5 | `ok` | `Kepler.Text.ContraFanDeep` | `tame/CKQOWSA_4.hl,tame/CKQOWSA_3.hl,packing/pack_defs.hl` |
| 4,060 | **T3** | 5,923 | `missing` | `Kepler.Text.Hypermap.Part02` | `hypermap/hypermap.hl` |

## 5. 重点无语义编号模块（`*Auto*` / `LocalConcl` / `TameLp`）↔ HOL 对照速查

（完整 798 行含 `Reduction*` / `TameSpine/*` / `LocalFan*` 见 [`text-hol-index.tsv`](text-hol-index.tsv)）

| Lean 模块 | 章节 | 行数 | 层级 | NLI 影响面 | 对应 HOL `.hl` | 代表声明 |
|---|---|---:|:---:|---:|---|---|
| `Kepler.Text.Hypermap` | `hypermap` | 656 | T3 | 5,923 | `hypermap/hypermap.hl` | `-` |
| `Kepler.Text.Hypermap.Part01` | `hypermap` | 7,655 | T3 | 5,923 | `hypermap/hypermap.hl` | `res,res_apply_of_mem,res_apply_of_not_mem` |
| `Kepler.Text.Hypermap.Part02` | `hypermap` | 4,060 | T3 | 5,923 | `hypermap/hypermap.hl` | `ext,resPerm,faceFinset` |
| `Kepler.Text.PlanarityAuto10` | `hypermap` | 783 | T3 | 5,923 | `fan/planarity.hl` | `cross_cross_toLp,condition_cross_dot_4point,aff_gt_2_1_cross_dotl_4point` |
| `Kepler.Text.PlanarityAuto11` | `hypermap` | 1,276 | T3 | 5,923 | `fan/planarity.hl` | `JUTSTKG` |
| `Kepler.Text.PlanarityAuto12` | `hypermap` | 1,224 | T3 | 5,923 | `fan/planarity.hl` | `coplanar_imp_continuous_collinear,aff_gt_1_3_eq_unions_aff_gt_1_2,aff_gt_1_3_subset_yfan` |
| `Kepler.Text.PlanarityAuto13` | `hypermap` | 622 | T3 | 5,923 | `fan/planarity.hl` | `AFF_GE_SUBSET_XFAN,KVQWYDL_lemma1,POINT_IN_CLOSURE_AFF_GT_1_2` |
| `Kepler.Text.PlanarityAuto14` | `hypermap` | 775 | T3 | 5,923 | `fan/planarity.hl,fan/fan.hl` | `KVQWYDL_lemma2,PROPERTIES_TRIANGLE_FAN_lemma1,PROPERTIES_TRIANGLE_FAN_lemma2` |
| `Kepler.Text.PlanarityAuto15` | `hypermap` | 758 | T3 | 5,923 | `fan/planarity.hl,general/sphere.hl,volume/vol1.hl` | `CARD_FACE_SET_GE_3_FULLY_SURROUNDED_FAN,CARD_FACE_SET_EQ_3_FULLY_SURROUNDED_FAN,lemma_CARD_FACE_SET_EQ_3_FULLY_SURROUNDED_FAN` |
| `Kepler.Text.PlanarityAuto16` | `hypermap` | 735 | T3 | 5,923 | `fan/planarity.hl,general/sphere.hl,volume/vol1.hl` | `MOZNWEH` |
| `Kepler.Text.PlanarityAuto6` | `hypermap` | 396 | T3 | 5,923 | `fan/planarity.hl` | `sym_line0_fan,sym_line_fan,sym_line01_fan` |
| `Kepler.Text.PlanarityAuto7` | `hypermap` | 482 | T3 | 5,923 | `fan/planarity.hl,fan/topology.hl` | `zpoint_in_yfan,segment_in_segment,dist_smul_segment_lt` |
| `Kepler.Text.PlanarityAuto8` | `hypermap` | 531 | T3 | 5,923 | `fan/planarity.hl` | `place_there_point_line_fan,aff_ge_1_1_subset_xfan,point_in_yfan_and_point_in_xfan_indepent_fan` |
| `Kepler.Text.PlanarityAuto9` | `hypermap` | 1,030 | T3 | 5,923 | `fan/planarity.hl` | `aff_ge_2_1_is_exists_point_inaff_ge_1_2,affGt_subset_affGe_gen,disjoint_of_not_collinear3'` |
| `Kepler.Text.ConformingAuto1` | `local` | 861 | T1 | 6 | `fan/Conforming.hl,fan/fan.hl` | `GINGUAP,REP_OF_INVERSE1_SIGMA_FAN,DARTSET_LEADS_INTO_SUBSET_WDART_FAN` |
| `Kepler.Text.ConformingAuto10` | `local` | 557 | T1 | 6 | `fan/Conforming.hl,fan/fan.hl` | `SET_OF_EDGE_INVARIANT,SIGMA_FAN_OF_FANADD1,SIGMA_FAN_OF_FANADD_AT_POINT1` |
| `Kepler.Text.ConformingAuto11` | `local` | 1,276 | T1 | 6 | `fan/Conforming.hl` | `SIGMA_FAN_OF_FANADD_AT_POINT3,SIGMA_FAN_OF_FANADD_AT_POINT4,SIGMA_FAN_OF_FANADD_AT_POINT5` |
| `Kepler.Text.ConformingAuto12` | `local` | 961 | T1 | 6 | `fan/Conforming.hl` | `f1_fan_of_f30_eq_f10,f10_in_d1_fanadd,pair_disjoint_f10_f20_f30` |
| `Kepler.Text.ConformingAuto13` | `local` | 1,024 | T1 | 6 | `fan/Conforming.hl` | `TRAN_COMMUTATIVE_F1_FAN1,TRAN_COMMUTATIVE_F1_FAN2,TRAN_COMMUTATIVE_F1_FAN3` |
| `Kepler.Text.ConformingAuto14` | `local` | 1,236 | T1 | 6 | `fan/Conforming.hl` | `INJ_TRANF_FACE_DELETE_DS,SUR_TRANF_FACE_DELETE_DS,DOMAIN_TRANF_FACE_DELETE_DS` |
| `Kepler.Text.ConformingAuto15` | `local` | 1,247 | T1 | 6 | `fan/Conforming.hl` | `CARD_DART_FANADD,ZSZIUQE_LEMMA,FAN80_FANADD` |
| `Kepler.Text.ConformingAuto16` | `local` | 1,755 | T1 | 6 | `fan/Conforming.hl` | `INTERS_HALF_SPACE_DS_FANADD1,inverse1_sigma_fan_FANADD,f2_EQ_F30_FANADD` |
| `Kepler.Text.ConformingAuto17` | `local` | 1,591 | T1 | 6 | `fan/Conforming.hl` | `aff_gt_3_1_INTER_aff_SUBSET_aff_gt_2_14,aff_gt_3_1_INTER_aff_SUBSET_aff_gt_2_1_hpos,lemmaINTERS_HALF_SPACE_DS_FANADD3` |
| `Kepler.Text.ConformingAuto18` | `local` | 1,741 | T1 | 6 | `fan/Conforming.hl` | `U_INTER_U2_FANADD,dartset_leads_into_fan_SUBSET_U,RADIAL_AFF_GT_1_2` |
| `Kepler.Text.ConformingAuto19` | `local` | 2,220 | T1 | 6 | `fan/Conforming.hl` | `inverse1_sigma_fan_FANADD1,inverse1_sigma_fan_FANADD2,inverse1_sigma_fan_FANADD3` |
| `Kepler.Text.ConformingAuto2` | `local` | 659 | T1 | 6 | `fan/Conforming.hl` | `version_JUTSTKG,DWFBRQY,NEGLIGIBLE_AFF_3` |
| `Kepler.Text.ConformingAuto20` | `local` | 1,603 | T1 | 6 | `fan/Conforming.hl` | `TXFBALB_VERSION,inverse1_sigma_fan_FANADD4,INDUCTION_FANADD` |
| `Kepler.Text.ConformingAuto21` | `local` | 1,234 | T1 | 6 | `fan/Conforming.hl` | `DART_FANADD_SUBSET_HALFSPACE1,DART_FANADD_SUBSET_HALFSPACE2,DART_FANADD_SUBSET_HALFSPACE3` |
| `Kepler.Text.ConformingAuto22` | `local` | 735 | T1 | 6 | `fan/Conforming.hl` | `NEGLIGIBLE_AFF_3_FAN,NEGLIGIBLE_AFF_3_UNION_INTER_BALL,MEASURE_AFF_3_UNION_FAN` |
| `Kepler.Text.ConformingAuto23` | `local` | 2,130 | T1 | 6 | `fan/Conforming.hl,fan/fan.hl` | `AFF_GT_1_3_SUBSET_AFF_GT_1_3,WGVWSKE,GGRLKHP` |
| `Kepler.Text.ConformingAuto3` | `local` | 596 | T1 | 6 | `fan/Conforming.hl,general/sphere.hl` | `NEGLIGIBLE_AFF_3_auto3,HAS_MEASURE_AFF_GT_1_2_INTER_BALL,MEASURABLE_AFF_GT_2_1_INTER_BALL` |
| `Kepler.Text.ConformingAuto4` | `local` | 560 | T1 | 6 | `fan/Conforming.hl,general/sphere.hl` | `RADIAL_EMPTY,RADIAL_UNIONS,RADIAL_UNIV` |
| `Kepler.Text.ConformingAuto5` | `local` | 466 | T1 | 6 | `fan/Conforming.hl,general/sphere.hl` | `SUM_SOL_IN_TOPOLOGICAL_COMPONENET_EQ_IN_FACE_SET,SOL_DISJOINT_UNION,SOL_UNIONS` |
| `Kepler.Text.ConformingAuto6` | `local` | 777 | T1 | 6 | `fan/Conforming.hl,general/sphere.hl` | `OPEN_TOPOLOGICAL_COMPONENT_YFAN,OPEN_TOPOLOGICAL_COMPONENT_YFAN_INTER_BALL,MEASURABLE_TOPOLOGICAL_COMPONENT_YFAN_INTER_BALL` |
| `Kepler.Text.ConformingAuto7` | `local` | 560 | T1 | 6 | `fan/Conforming.hl` | `FINITE_NODE_FAN` |
| `Kepler.Text.ConformingAuto8` | `local` | 742 | T1 | 6 | `fan/Conforming.hl` | `SEGMENT_CONNECTED` |
| `Kepler.Text.ConformingAuto9` | `local` | 584 | T1 | 6 | `fan/Conforming.hl,fan/fan.hl` | `AFF_GT_SUBSET_DART_LEADS_INTO_FAN,STEP2_REDUCE_FAN,STEP3_REDUCE_FAN` |
| `Kepler.Text.LocalAuto1` | `local` | 5,243 | T3 | 4,559 | `local/appendix.hl` | `LENGTH_s_init_list,JEJTVGB_std_concl,JEJTVGB_std3_concl` |
| `Kepler.Text.LocalAuto10` | `local` | 1,736 | T3 | 1,010 | `local/LVDUCXU.hl,local/WRGCVDR.hl` | `FINITE_AND_LOOP_IMP_BIJ_S_IM_S,FIN_LOOP_IMP_BIJ_ITSELF,FX_IN_S_IMP_ORBIT_SUBSET` |
| `Kepler.Text.LocalAuto11` | `local` | 1,743 | T3 | 1,010 | `local/lp_details.hl,local/PQCSXWG.hl,local/TECOXBM.hl,local/localization.hl` | `FORALL_BIJ_SQUARE_p11,EXISTS_BIJ_SQUARE_p11,CONTINUOUS_WITHIN_SQRT_COMPOSE_p11` |
| `Kepler.Text.LocalAuto12` | `local` | 1,240 | T2 | 446 | `local/YXIONXL.hl,local/appendix.hl,local/SGTRNAF.hl,local/UXCKFPE.hl` | `TRANSTER_IS_UNADORNED,TRANSFER_SUBSET_BB,DSV_LE_DSV_TRANSFER` |
| `Kepler.Text.LocalAuto13` | `local` | 1,455 | T0 | 0 | `local/YXIONXL2.hl` | `SUBSET_SYM_0_p13,UNIONS_IMAGE_FAN_SYM_0_p13,FINITE_SYM_0_p13` |
| `Kepler.Text.LocalAuto14` | `local` | 7,896 | T3 | 1,010 | `local/ZLZTHIC.hl,general/sphere.hl,local/appendix.hl` | `NONPLANAR_OPEN_p14,YBTASCZ1_p14,YBTASCZ2_p14` |
| `Kepler.Text.LocalAuto15` | `local` | 759 | T3 | 1,010 | `local/VPWSHTO.hl,local/appendix.hl` | `VPWSHTO_p15,POINTS_IN_BALL_ANNULUS_NOT_COLLINEAR_p15,POINTS_IN_BALL_ANNULUS_NOT_COLLINEAR2_p15` |
| `Kepler.Text.LocalAuto16` | `local` | 1,880 | T1 | 5 | `local/JEJTVGB.hl,local/XIVPHKS.hl,local/BKOSSGE.hl,local/CQAOQLR.hl` | `BKOSSGE_p16,JEJTVGB_case_breakdown_p16,lp_main_estimate_JEJTVGB_p16` |
| `Kepler.Text.LocalAuto17` | `local` | 3,072 | T3 | 1,010 | `local/EYYPQDW.hl,local/YRTAFYH.hl,local/deformation.hl` | `EYYPQDW_COPLANAR_p17,EYYPQDW_NORMV3_p17,EYYPQDW_NORM_V3_V1_p17` |
| `Kepler.Text.LocalAuto18` | `local` | 4,859 | T2 | 446 | `local/WJSCPRO.hl,local/IUNBUIG.hl,local/AURSIPD.hl,local/CNICGSF.hl` | `CONDITION2_SY_p18,CLOSED_SY_p18,BOUNDED_SY_p18` |
| `Kepler.Text.LocalAuto19` | `local` | 4,220 | T2 | 446 | `local/pent_hex.hl,nonlinear/nonlin_def.hl` | `OWZLKVY4_p19,OPEN_REAL_INTERVAL_SING_p19,SECOND_DERIVATIVE_TEST_p19` |
| `Kepler.Text.LocalAuto19Euler` | `local` | 550 | T1 | 5 | `local/OCBICBY.hl` | `he6t1_setSum_six,he6t1_four_sol0_lt_pi,hE_6T1` |
| `Kepler.Text.LocalAuto19Four` | `local` | 804 | T1 | 5 | `local/OCBICBY.hl` | `r755_noS45S56_p19,r755_db_p19,hex234_step_p19` |
| `Kepler.Text.LocalAuto2` | `local` | 1,754 | T3 | 1,010 | `local/localization.hl,local/LDURDPN.hl,local/LFJCIXP.hl,general/sphere.hl` | `FAN_EDGE_SUBSET_V,V_PRIME_SUBSET_V,SUBSET_P_HULL_p2` |
| `Kepler.Text.LocalAuto20` | `local` | 2,044 | T2 | 446 | `local/hexagons.hl` | `PSORT_5_EXPLICIT,PSORT_3456_PERIODIC,MOD_PERIODIC` |
| `Kepler.Text.LocalAuto21` | `local` | 6,048 | T2 | 446 | `local/CUXVZOZ.hl` | `PQCSXWG1_SYM_p21,SKOLEM_PERIODIC_p21,SKOLEM_PERIODIC2_p21` |
| `Kepler.Text.LocalAuto21Kit` | `local` | 788 | T3 | 1,010 | `local/CUXVZOZ.hl` | `w2_dot_smul_left,w2_dot_smul_right,w2_dot_add_left` |
| `Kepler.Text.LocalAuto22` | `local` | 6,564 | T3 | 1,010 | `local/OCBICBY.hl,general/sphere.hl,local/terminal.hl` | `REAL_OPEN_REAL_INTERVAL_p22,TBRMXRZ1_p22,CARD_3_SUBSET_p22` |
| `Kepler.Text.LocalAuto22Close` | `local` | 2,307 | T1 | 5 | `local/OCBICBY.hl,nonlinear/nonlin_def.hl,local/terminal.hl,nonlinear/functional_equation.hl` | `OCBICBY_4T3_p22',OCBICBY_6T1_p22_of_ht4nn,OCBICBY_6T1_p22_of_ht4nn_only` |
| `Kepler.Text.LocalAuto23` | `local` | 4,885 | T3 | 1,010 | `local/JOTSWIX.hl,local/JKQEWGV.hl` | `LFLACKU_p23,IS_SCS_STABLE_SYSTEM_p23,IS_SCS_TRI_STABLE_SYSTEM_p23` |
| `Kepler.Text.LocalAuto23Jotswix` | `local` | 551 | T1 | 5 | `local/JOTSWIX.hl` | `TAUM_EXTREMAL_p23',LFLACKU_p23'` |
| `Kepler.Text.LocalAuto23Vas` | `local` | 4,147 | T0 | 0 | `local/JOTSWIX.hl` | `PERIODIC_INJ_MOD_p23,NEHXMWH_p23,BZQNDMN_p23` |
| `Kepler.Text.LocalAuto24` | `local` | 3,868 | T2 | 446 | `local/WKEIDFT.hl,local/OTMTOTJ.hl,local/UXCKFPE.hl` | `PROPERTY_OF_K_SCS_p24,WKEIDFT_concl_p24,WKEIDFT_A` |
| `Kepler.Text.LocalAuto25` | `local` | 2,548 | T2 | 446 | `local/VASYYAU.hl,local/ZITHLQN.hl` | `CHOOSE_MOD_3_p25,SMALL_BALL_ANNULUS_6_p25,SMALL_BALL_ANNULUS_6_sqrt8_p25` |
| `Kepler.Text.LocalAuto26` | `local` | 2,976 | T1 | 5 | `local/RRCWNSJ.hl,local/AXJRPNC.hl,local/PPBTYDQ.hl,local/GBYCPXS.hl` | `RRCWNSJ_p26,AXJRPNC_p26,BBPRIME_IMP_BB_p26` |
| `Kepler.Text.LocalAuto27` | `local` | 3,512 | T2 | 446 | `local/TFITSKC.hl,local/JCYFMRP.hl,local/JLXFDMJ.hl,local/SGTRNAF.hl` | `FEKTYIY_p27,TFITSKCv1_p27,TFITSKC_p27` |
| `Kepler.Text.LocalAuto28` | `local` | 8,047 | T2 | 446 | `local/NUXCOEA.hl,local/IMJXPHR.hl,local/ODXLSTC.hl` | `WL_IN_BALL_ANNULUS_p28,MMS_IMP_BBPRIME_p28,CHANGE_A_SCS_MODL_p28` |
| `Kepler.Text.LocalAuto29` | `local` | 4,492 | T1 | 5 | `local/HIJQAHA.hl` | `PSORT_5_EXPLICIT_p29,EXPAND_STAB_DIAG_5M3_p29,JCYFMRP_V2_p29` |
| `Kepler.Text.LocalAuto3` | `local` | 2,808 | T3 | 1,010 | `local/WRGCVDR.hl,general/sphere.hl,local/localization.hl` | `HYPERMAP,PAIRS_IN_UNIONS,X_IN_HYP_ORBITS` |
| `Kepler.Text.LocalAuto30` | `local` | 1,741 | T0 | 0 | `local/UAGHHBM.hl` | `PERIODIC_PSORT_p30,A_LE_A_OVERRIDE_p30,B_OVERRIDE_LE_B_p30` |
| `Kepler.Text.LocalAuto31` | `local` | 3,100 | T2 | 446 | `local/ODXLSTC.hl` | `WW_DEFOR_DEFORMATION_p31,DEFORMATION_IN_BALL_ANNULUS_p31,DEFORMATION_DIST_LE_A_p31` |
| `Kepler.Text.LocalAuto32` | `local` | 3,694 | T0 | 0 | `local/MIQMCSN.hl,local/HIJQAHA.hl` | `PSORT_5_EXPLICIT_p32,EXPAND_STAB_DIAG_4M7_p32,EXPAND_STAB_DIAG_4M8_p32` |
| `Kepler.Text.LocalAuto33` | `local` | 5,324 | T1 | 5 | `local/AUEAHEH.hl,local/ARDBZYE.hl` | `YXIONXL2_p33,YXIONXL3_p33,XWNHLMD_MM_p33` |
| `Kepler.Text.LocalAuto34` | `local` | 8,379 | T2 | 446 | `local/IMJXPHR.hl,fan/fan.hl` | `MHAEYJNv1_concl_p34,ZLZTHICv1_concl_p34,MHAEYJN_prop_p34` |
| `Kepler.Text.LocalAuto35` | `local` | 100 | T3 | 1,010 | `local/QKNVMLB.hl` | `-` |
| `Kepler.Text.LocalAuto35.Part01` | `local` | 6,605 | T3 | 1,010 | `local/QKNVMLB.hl` | `FFBD_MOD_CANCEL_p35,FFBD_OVERRIDE_EDGE_p35,IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_PRIME_3_p35` |
| `Kepler.Text.LocalAuto35.Part02` | `local` | 6,882 | T3 | 1,010 | `-` | `pmOrthoOffCapFracSub25_p35,pmOrthoOffStepCapSub25_p35,pmOrthoOffArcThreeCapGen_p35` |
| `Kepler.Text.LocalAuto35.Part03` | `local` | 5,659 | T3 | 1,010 | `local/TECOXBM.hl,local/QKNVMLB.hl,local/local_lemmas1.hl,local/NKEZBFC.hl` | `TECOXBMv2_step02_p35,TECOXBMv2_step03_p35,TECOXBMv2_step04_p35` |
| `Kepler.Text.LocalAuto35.Part04` | `local` | 7,814 | T3 | 1,010 | `local/local_lemmas.hl,local/QKNVMLB.hl,local/local_lemmas1.hl,local/WRGCVDR.hl` | `CVLF_CIRCULAR_LUNAR_p35,HS_EXISTS_p35,KCHMAMG_p35` |
| `Kepler.Text.LocalAuto35.Part05` | `local` | 6,860 | T3 | 1,010 | `local/local_lemmas1.hl,local/local_lemmas.hl,general/sphere.hl,local/localization.hl` | `HVISIT_HALF_CIRCLE_p35,HALF_CIRCLE_STEP_SEQ_p35,HALF_CIRCLE_STEP_p35` |
| `Kepler.Text.LocalAuto35.Part06` | `local` | 7,346 | T3 | 1,010 | `local/local_lemmas1.hl,local/local_lemmas.hl,local/QKNVMLB.hl,local/NKEZBFC.hl` | `F_PRIME_ABSTRACT_p35,hkHKIRPEP_p35,EJRCFJD_p35_CLOSED_p35` |
| `Kepler.Text.LocalAuto36` | `local` | 2,678 | T2 | 446 | `local/XWITCCN.hl` | `PERIODIC_PROPERTY_p36,VECTOR_3_3,VECTOR_3_4` |
| `Kepler.Text.LocalAuto37` | `local` | 5,243 | T3 | 1,010 | `local/lunar_deform.hl,local/appendix.hl` | `CONS_IMP_CONTINUOUS_ATREAL_p37,AFF_GT_SUBSET_AFFINE_HULL21_p37,DISJTINCT_PROPERTY_p37` |
| `Kepler.Text.LocalAuto38` | `local` | 4,598 | T3 | 1,010 | `local/terminal.hl` | `UNADORNED_NOT_EAR,IMAGE_SUBSET_IN,NONPARALLEL_BALL_ANNULUS40` |
| `Kepler.Text.LocalAuto38Bridge` | `local` | 667 | T3 | 5,873 | `local/terminal.hl` | `DELTA_Y_POS_4POINTS_B` |
| `Kepler.Text.LocalAuto4` | `local` | 1,496 | T3 | 1,010 | `local/dih2k.hl` | `INDEX_VECMAT,VECMAT_ROW,VECMATS_MATVEC_ID` |
| `Kepler.Text.LocalAuto5` | `local` | 9,192 | T3 | 1,010 | `local/local_lemmas.hl,local/localization.hl,fan/polyhedron.hl` | `ORTHONORMAL_CYCLIC,FAN_SINGLETON_V_DARTS,FAN_FST_EQ_SND_SUPPER_EQ` |
| `Kepler.Text.LocalAuto6` | `local` | 7,141 | T3 | 1,010 | `local/local_lemmas1.hl,general/sphere.hl` | `ARC_OPPOSITE,ARCV_EQ_0_ORIGIN,ARCV_PI_OPPOSITE` |
| `Kepler.Text.LocalAuto7` | `local` | 7,674 | T3 | 1,010 | `local/polar_fan.hl` | `AZIM_DIHV_SAME_STRONG,PLANE_AFFINE_HULL_3,AFFINE_HULL_3_GENERATED` |
| `Kepler.Text.LocalAuto7W12A` | `local` | 292 | T1 | 1 | `local/polar_fan.hl` | `p12a_affsign_single,p12a_smul_mem_affLt,p12a_affLt_coeffs` |
| `Kepler.Text.LocalAuto7W12B` | `local` | 192 | T1 | 1 | `local/polar_fan.hl` | `p12b_V,p12b_R,p12b_E` |
| `Kepler.Text.LocalAuto7W12C` | `local` | 382 | T1 | 1 | `local/polar_fan.hl` | `p12c_v_ne_rho,p12c_eq_ivs_of_rho_eq,p12c_conv0_pair_extract` |
| `Kepler.Text.LocalAuto7W12D` | `local` | 334 | T1 | 1 | `-` | `p12d_hedge,p12d_ivsTwo_p3,p12d_ivsSing_p3` |
| `Kepler.Text.LocalAuto7W12E` | `local` | 258 | T1 | 1 | `-` | `p12e_R_surj,p12e_pre,p12e_pre_spec` |
| `Kepler.Text.LocalAuto7W12F` | `local` | 151 | T1 | 1 | `-` | `p12f_FFrev,p12f_FF_eq_image,p12f_FFrev_eq_image` |
| `Kepler.Text.LocalAuto7W12G` | `local` | 154 | T1 | 1 | `-` | `p12g_R_iter_mem,p12g_R_iter_inj,p12g_period` |
| `Kepler.Text.LocalAuto7W12H` | `local` | 79 | T1 | 1 | `-` | `p12h_R_iter_mem,p12h_ff_iter,p12h_ff_period` |
| `Kepler.Text.LocalAuto7W12I` | `local` | 122 | T1 | 1 | `-` | `p12i_ff_step_rev,p12i_ff_pow_mul,p12i_ff_iter_mod` |
| `Kepler.Text.LocalAuto7W12J` | `local` | 51 | T1 | 1 | `-` | `p12j_dart_rev_mem,p12j_ee_step_rev,p12j_nn_step_rev` |
| `Kepler.Text.LocalAuto7W12K` | `local` | 86 | T1 | 1 | `-` | `p12k_darts_swap,p12k_ee_invol,p12k_nn_invol` |
| `Kepler.Text.LocalAuto7W12L` | `local` | 85 | T1 | 1 | `-` | `p12l_hasOrders_two,p12l_edge_hasOrders,p12l_node_hasOrders` |
| `Kepler.Text.LocalAuto7W12M` | `local` | 59 | T1 | 1 | `-` | `p12m_pre_rho,p12m_r_iter_mod` |
| `Kepler.Text.LocalAuto7W12N` | `local` | 149 | T1 | 1 | `-` | `p12n_R_iter_mem,p12n_pre_iter_mem,p12m_pre_rho_iter` |
| `Kepler.Text.LocalAuto7W12O` | `local` | 163 | T1 | 1 | `-` | `p12o_period_on_orbit,p12o_nn_image_FF,p12o_nn_image_FFrev` |
| `Kepler.Text.LocalAuto7W12P` | `local` | 74 | T1 | 1 | `-` | `p12p_dih2k_p3,p12p_localFan_p3,p12p_LocalFan` |
| `Kepler.Text.LocalAuto7W13A` | `local` | 122 | T1 | 1 | `-` | `p13a_epsilon_fixed,p13a_ivs_FF',p13a_r_ne_pre` |
| `Kepler.Text.LocalAuto7W13B` | `local` | 261 | T1 | 1 | `local/polar_fan.hl` | `p13b_collinear3_comm,p13b_ncollinear3_comm,p13a_ncol_ivs_rho` |
| `Kepler.Text.LocalAuto7W13C` | `local` | 95 | T1 | 1 | `local/polar_fan.hl` | `p13c_E_subset,p13c_ivs_v_edge,p13c_generic` |
| `Kepler.Text.LocalAuto7W13D` | `local` | 210 | T1 | 1 | `local/polar_fan.hl` | `p13c_R_eq_rho_of_ne,p13d_arcV_eq_angle,p13d_setSum_congr` |
| `Kepler.Text.LocalAuto7W13E` | `local` | 192 | T1 | 1 | `local/polar_fan.hl` | `p13e_fanPerimeter_setSum,p13e_setSum_arcV_le_two_pi,p13e_straight_perimeter` |
| `Kepler.Text.LocalAuto7W13F` | `local` | 122 | T1 | 1 | `local/polar_fan.hl` | `WSEWPCH_final_aux,WSEWPCH_final` |
| `Kepler.Text.LocalAuto7W16` | `local` | 96 | T1 | 1 | `-` | `p16_EJRCFJD_ALT` |
| `Kepler.Text.LocalAuto7W16b` | `local` | 239 | T1 | 1 | `local/NKEZBFC.hl` | `p16b_order_iff,p16b_vPrime_eq,p16b_fv_eq` |
| `Kepler.Text.LocalAuto7W17` | `local` | 115 | T1 | 1 | `-` | `p17_EJRCFJD_ALT2,p17_EJRCFJD_concl_p9` |
| `Kepler.Text.LocalAuto7W21` | `local` | 88 | T1 | 1 | `hypermap/hypermap.hl` | `p20_face_representation,p21_fully_surrounded_perimeter_bound` |
| `Kepler.Text.LocalAuto7W22a` | `local` | 82 | T1 | 1 | `-` | `p22a_fs_has_edge,p22a_fs_ncard_gt1,p22a_fully_surrounded_imp_conforming` |
| `Kepler.Text.LocalAuto7W22b` | `local` | 153 | T1 | 1 | `fan/hypermap_and_fan.hl` | `p22b_inE_imp_in_dart,p22b_azimDart_dart1,p22b_fs_dartOfFan_eq` |
| `Kepler.Text.LocalAuto7W22c` | `local` | 59 | T1 | 1 | `-` | `p22c_azimDart_eq_azimInFan` |
| `Kepler.Text.LocalAuto7W22c3b` | `local` | 80 | T1 | 1 | `-` | `p22c3_fullySurrounded_cardFaceGe3,p22c3_hcard_bridge,p22c2_f_surr_localization_cond_noHcard` |
| `Kepler.Text.LocalAuto7W22cii` | `local` | 31 | T1 | 1 | `-` | `p22c2_face_subset_darts` |
| `Kepler.Text.LocalAuto7W22ciib` | `local` | 88 | T1 | 1 | `-` | `p22c2_dartsOfHyp_subset,p22c2_f_surr_localization_cond` |
| `Kepler.Text.LocalAuto7W22ciino` | `local` | 57 | T1 | 1 | `-` | `p22c2_vPrime_subset_sUnion,p22c2_noSlot_slice` |
| `Kepler.Text.LocalAuto7W22dA` | `local` | 54 | T1 | 1 | `fan/hypermap_and_fan.hl` | `p22d_dart1NotCollinear2` |
| `Kepler.Text.LocalAuto7W22dC` | `local` | 51 | T1 | 1 | `-` | `p22d_isHypOn_maps_eq` |
| `Kepler.Text.LocalAuto7W22dD` | `local` | 52 | T1 | 1 | `-` | `p22d_simple_congr,p22d_simple_of_isHypOn` |
| `Kepler.Text.LocalAuto7W22dE` | `local` | 46 | T1 | 1 | `-` | `p22d_slice_azimDart_lt_pi` |
| `Kepler.Text.LocalAuto7W22dF` | `local` | 42 | T1 | 1 | `-` | `p22d_simple_expand` |
| `Kepler.Text.LocalAuto7W22dG` | `local` | 310 | T1 | 1 | `-` | `p22dG_mem_darts,p22dG_nn_fst,p22dG_nn_fst_iter` |
| `Kepler.Text.LocalAuto7W22dI` | `local` | 221 | T1 | 1 | `packing/leaf_cell.hl` | `azimBaseShiftLe,wedgeGeSplit,closedWedgeLtPi` |
| `Kepler.Text.LocalAuto7W22dJ` | `local` | 220 | T1 | 1 | `packing/leaf_cell.hl` | `p22dJ_wedgeSubsetWedgeGe,p22dJ_vPrime_subset_wedgeInFanGe,p22dJ_convexLocalFan` |
| `Kepler.Text.LocalAuto7W22dK` | `local` | 97 | T1 | 1 | `-` | `p22dK_H1_simple,p22c2_f_surr_localization_cond_full` |
| `Kepler.Text.LocalAuto7W22dM` | `local` | 103 | T1 | 1 | `-` | `p22dK_isHypOn_dart,p21_hL_of_fullySurrounded` |
| `Kepler.Text.LocalAuto7W22dN` | `local` | 30 | T1 | 1 | `-` | `p21_fully_surrounded_perimeter_bound'` |
| `Kepler.Text.LocalAuto7W22dwedge` | `local` | 62 | T1 | 1 | `-` | `p22d_wedgeInFanGt_eq_wDartFan` |
| `Kepler.Text.LocalAuto8` | `local` | 622 | T2 | 446 | `local/MTUWLUN.hl,local/HDPLYGY.hl,local/dih2k.hl,local/localization.hl` | `EJRCFJD_p8,SCHANGE,DIAGONAL_SY` |
| `Kepler.Text.LocalAuto9` | `local` | 3,398 | T3 | 1,010 | `local/HDPLYGY.hl,local/NKEZBFC.hl,local/PCRTTID.hl` | `EAR_STABLE_SYSTEM_p9,FINITE_J_SY_p9,FINITE_J1_SY_p9` |
| `Kepler.Text.LocalConcl` | `local` | 529 | T0 | 0 | `local/QKNVMLB.hl,local/OTMTOTJ.hl,local/VASYYAU.hl,local/OCBICBY.hl` | `-` |
| `Kepler.Text.LocalConcl.Part01` | `local` | 4,758 | T0 | 0 | `local/hexagons.hl,local/CNICGSF.hl,local/OCBICBY.hl,local/VASYYAU.hl` | `YXIONXL1_discharged,EYYPQDW3_discharged,GSXRFWM_discharged` |
| `Kepler.Text.LocalConcl.Part02` | `local` | 5,584 | T0 | 0 | `local/hexagons.hl,local/JEJTVGB.hl,local/appendix.hl,local/QKNVMLB.hl` | `OEHDBEN_PRIME,OEHDBEN,JEJTVGB_p16` |
| `Kepler.Text.LocalConcl.Part03` | `local` | 5,220 | T0 | 0 | `-` | `la14_capstone_w1,la37_capstone_w1,la17_capstone_w1` |
| `Kepler.Text.PackingAuto10` | `packing` | 2,034 | T3 | 5,893 | `packing/RVFXZBU.hl,packing/HDTFNFZ.hl,packing/YNHYJIT.hl,packing/URRPHBZ1.hl` | `LEFT_ACTION_LIST_PROPERTIES,RVFXZBU,HDTFNFZ` |
| `Kepler.Text.PackingAuto11` | `packing` | 916 | T3 | 5,893 | `packing/LEPJBDJ.hl,packing/marchal2.hl` | `LEPJBDJ,LEPJBDJ_0` |
| `Kepler.Text.PackingAuto12` | `packing` | 3,565 | T3 | 5,893 | `packing/marchal2.hl` | `MEASURABLE_ROGERS,CONVEX_RCONE_GE,FINITE_PERMUTE_3` |
| `Kepler.Text.PackingAuto13` | `packing` | 4,508 | T3 | 5,893 | `packing/URRPHBZ2.hl,packing/SLTSTLO.hl,packing/DDZUPHJ.hl,general/sphere.hl` | `EVENTUALLY_RADIAL_RCONE_GE_ABC_A,EVENTUALLY_RADIAL_RCONE_GE_ABC_B,EVENTUALLY_RADIAL_AFF_GE` |
| `Kepler.Text.PackingAuto14` | `packing` | 3,170 | T3 | 5,893 | `packing/QZKSYKG.hl,packing/marchal2.hl` | `LEFT_ACTION_LIST_1_PROPERTIES_ALT,MCELL2_PERMUTE_01,RVFXZBU_p14` |
| `Kepler.Text.PackingAuto15` | `packing` | 7,111 | T3 | 5,893 | `packing/marchal3.hl` | `HD_IN_ROGERS,ROGERS_SUBSET_VORONOI_CLOSED,FINITE_MCELL_SET_lemma1` |
| `Kepler.Text.PackingAuto16` | `packing` | 2,367 | T0 | 0 | `packing/QZYZMJC.hl,packing/KIZHLTL.hl,packing/pack_concl.hl,packing/UPFZBZM_support_lemmas.hl` | `QZYZMJC,KIZHLTL1,KIZHLTL2` |
| `Kepler.Text.PackingAuto17` | `packing` | 956 | T3 | 5,893 | `packing/URRPHBZ3.hl,packing/AJRIPQN.hl` | `URRPHBZ3,AJRIPQN` |
| `Kepler.Text.PackingAuto18` | `packing` | 10,860 | T3 | 5,891 | `packing/leaf_cell.hl,packing/sum_gamma.hl,packing/YSSKQOY.hl,trigonometry/trig2.hl` | `p18cc_FACET_OF_SEGMENT,p18cc_NWVRFMF,p18cc_COPLANAR_IMP_AFF_DIM` |
| `Kepler.Text.PackingAuto19` | `packing` | 1,217 | T0 | 0 | `packing/UPFZBZM_support_lemmas.hl,packing/UPFZBZM.hl,packing/RDWKARC.hl,packing/pack1.hl` | `FINITE_edgeX,FINITE_critical_edgeX,SUM_SET_OF_2_ELEMENTS` |
| `Kepler.Text.PackingAuto2` | `packing` | 5,808 | T3 | 5,923 | `packing/pack_defs.hl,packing/pack_concl.hl,general/sphere.hl` | `p2g_INITIAL_SUBLIST_APPEND,p2g_INITIAL_SUBLIST_UNIQUE,p2g_INITIAL_SUBLIST_TRANS` |
| `Kepler.Text.PackingAuto20` | `packing` | 2,981 | T3 | 5,873 | `packing/TSKAJXY1.hl,general/sphere.hl` | `KY_COPLANAR_3,NEGLIGIBLE_MEASURE_UNION_klema,SOL_SOLID_TRIANGLE` |
| `Kepler.Text.PackingAuto21` | `packing` | 141 | T3 | 5,872 | `packing/TSKAJXY2.hl,packing/TSKAJXY3.hl,packing/TSKAJXY1.hl,nonlinear/merge_ineq.hl` | `-` |
| `Kepler.Text.PackingAuto21.Part01` | `packing` | 6,730 | T3 | 5,872 | `general/sphere.hl,packing/TSKAJXY3.hl,nonlinear/merge_ineq.hl,nonlinear/ineq.hl` | `bank_QZECFICwt0,bank_QZECFICwt0corner,bank_QZECFICwt0sqrt8` |
| `Kepler.Text.PackingAuto21.Part02` | `packing` | 4,878 | T3 | 5,872 | `packing/TSKAJXY3.hl,packing/TSKAJXY2.hl,nonlinear/ineq.hl,nonlinear/merge_ineq.hl` | `FRUSTT_WEDGE_RCONE_GE,MCELL2_SUBSET_AFF_GE_p21,NOT_COPLANAR_EXTREME_MCELL2` |
| `Kepler.Text.PackingAuto22` | `packing` | 124 | T1 | 1 | `packing/counting_spheres.hl` | `-` |
| `Kepler.Text.PackingAuto22.Part01` | `packing` | 6,926 | T1 | 1 | `general/sphere.hl,fan/Conforming.hl,fan/fan_defs.hl,fan/fan.hl` | `UKBRPFE_bank,WAZLDCD_bank,BIEFJHU_bank` |
| `Kepler.Text.PackingAuto22.Part02` | `packing` | 6,270 | T1 | 1 | `packing/counting_spheres.hl,fan/polyhedron.hl` | `POLYSORT_BIJ2,EMPTY_NOT_EXISTS_IN,p22w4_EUSOTYP_simple_set` |
| `Kepler.Text.PackingAuto22.Part03` | `packing` | 3,374 | T1 | 1 | `packing/counting_spheres.hl,trigonometry/trig1.hl,packing/pack_defs.hl,packing/pack1.hl` | `SEGMENT_EDGE_ONTO,HYPERFACE_EXISTS,BIJ_DART_POLYEDGE` |
| `Kepler.Text.PackingAuto23` | `packing` | 6,427 | T1 | 1 | `packing/GRUTOTI.hl` | `GRUTOTI` |
| `Kepler.Text.PackingAuto24` | `packing` | 148 | T1 | 1 | `packing/REUHADY.hl,packing/OXLZLEZ3.hl` | `-` |
| `Kepler.Text.PackingAuto24.Part01` | `packing` | 6,696 | T1 | 1 | `packing/REUHADY.hl` | `REUHADY_concl1_new,p24_CONIC_CAP_INTER_CONVEX_HULL_4_GT_0,p24_SMALLEST_ANGLE_LINE_EXISTS` |
| `Kepler.Text.PackingAuto24.Part02` | `packing` | 6,626 | T1 | 1 | `packing/REUHADY.hl,packing/marchal2.hl,packing/leaf_cell.hl,packing/pack_concl.hl` | `REUHADY1,WEDGE_GE_ALMOST_DISJOINT_p24,p24_REUHADY_extract` |
| `Kepler.Text.PackingAuto25` | `packing` | 82 | T1 | 1 | `packing/OXLZLEZ3.hl,general/sphere.hl` | `-` |
| `Kepler.Text.PackingAuto25.Part01` | `packing` | 6,882 | T1 | 1 | `nonlinear/ineqdata3q1h.hl,nonlinear/merge_ineq.hl` | `CARD_INSERT_INTER,CARD_INSERT_INTER_ALT,NUMSEG_LT` |
| `Kepler.Text.PackingAuto25.Part02` | `packing` | 5,464 | T1 | 1 | `local/CUXVZOZ.hl,leg/collect_geom2.hl,packing/OXLZLEZ3.hl,general/sphere.hl` | `MCELL4_EDGE_EXPLICIT,CC_4_BETA_BUMP_EXPLICIT,NOT_COPLANAR_IMP_CARD4_ALT` |
| `Kepler.Text.PackingAuto25.Part03` | `packing` | 5,093 | T1 | 1 | `nonlinear/merge_ineq.hl,packing/OXLZLEZ3.hl,general/sphere.hl` | `leaf_CIHTIUM,p25w5_QITNPEA_9063653052,MCELL2_CRITICAL_WEIGHT1` |
| `Kepler.Text.PackingAuto3` | `packing` | 3,575 | T3 | 5,892 | `packing/TARJJUW.hl,packing/OXLZLEZ1.hl` | `CHANGE_TARJJUW_1,CHANGE_TARJJUW_2,CHANGE_TARJJUW_3` |
| `Kepler.Text.PackingAuto4` | `packing` | 2,391 | T3 | 5,891 | `packing/OXLZLEZ2.hl,packing/bump.hl,packing/OXLZLEZ1.hl,packing/pack_defs.hl` | `SUM_POS_LT_NUMSEG,LXDEYBO,MTMLSRF` |
| `Kepler.Text.PackingAuto5` | `packing` | 2,505 | T3 | 5,922 | `packing/pack3.hl,general/sphere.hl` | `SING_UNION_EQ_INSERT,LENGTH_IMP_CONS,LENGTH_1_LEMMA` |
| `Kepler.Text.PackingAuto6` | `packing` | 3,580 | T3 | 5,893 | `packing/Rogers.hl` | `KHEJKCI_GEN,KHEJKCI,VORONOI_BARV_CANONICAL` |
| `Kepler.Text.PackingAuto7` | `packing` | 3,983 | T3 | 5,893 | `packing/Rogers.hl` | `IN_PLANE_NOT_COLLINEAR,PYTHAGORAS_PROJECTION,OBTUSE_ANGLE_PROJECTION` |
| `Kepler.Text.PackingAuto8` | `packing` | 343 | T3 | 5,893 | `packing/marchal1.hl,packing/Rogers.hl` | `TRUNCATE_SIMPLEX_GENERAL_0,TRUNCATE_SIMPLEX_EXPLICIT_0,TRUNCATE_SIMPLEX_GENERAL_1` |
| `Kepler.Text.PackingAuto9` | `packing` | 1,013 | T3 | 5,893 | `packing/EMNWUUS.hl,packing/NJIUTIU.hl,packing/TEZFFSK.hl` | `EMNWUUS1,EMNWUUS2,CLOSEST_POINT_SUBSET_lemma` |
| `Kepler.Text.PolyAuto1` | `packing` | 370 | T3 | 1,010 | `fan/polyhedron.hl` | `CYCLIC_SET,CYCLIC_SET_TRANSLATION_EQ,CYCLIC_SET_LINEAR_IMAGE` |
| `Kepler.Text.PolyAuto3` | `packing` | 1,840 | T3 | 5,892 | `fan/polyhedron.hl,fan/fan.hl` | `FAN_TRANSLATION_EQ,FAN_LINEAR_IMAGE_EQ,BASE_POINT_FAN_TRANSLATION_EQ` |
| `Kepler.Text.PolyAuto5` | `packing` | 944 | T3 | 5,892 | `fan/polyhedron.hl` | `CONTINUOUS_ON_LIFT_DOT,AFFINITE_HULL_BALL_EQ_UNIV,INTERIOR_AFFINIE_HUL_EQ_UNIV` |
| `Kepler.Text.PolyAuto7` | `packing` | 3,005 | T3 | 5,892 | `fan/polyhedron.hl` | `EXPAND_EDGE_POLYTOPE,SUR_FCHANGED,AMHFNXP` |
| `Kepler.Text.MoreLemma2Aux` | `tame` | 107 | T0 | 0 | `tame/more_lemma2.hl,tame/QCDVKEA.hl,tame/PNXVWFS.hl,tame/PPLHULJ.hl` | `minNumLE,minNotEqImpEq,indexlHd` |
| `Kepler.Text.MoreLemma2Island1` | `tame` | 343 | T0 | 0 | `tame/tame_list.hl` | `memLast,memfMap,cardLeSize` |
| `Kepler.Text.MoreLemma2Island2` | `tame` | 214 | T0 | 0 | `tame/tame_list.hl,tame/tame_defs2.hl` | `flatten_pia0,pia0_ne_nil,pia0_cons_ne` |
| `Kepler.Text.MoreLemma2Island3` | `tame` | 390 | T0 | 0 | `tame/tame_list.hl` | `listPairsGetElem,nextElListPairsFst,inverseNodeMapList` |
| `Kepler.Text.MoreLemma2Naming` | `tame` | 253 | T0 | 0 | `tame/AQ23.hl,tame/AQ4.hl,tame/AQ8.hl,tame/DANGEYJ.hl` | `lastFlatten2,leSucPre,memImpNotNil` |
| `Kepler.Text.MoreLemma2PartsFst` | `tame` | 381 | T0 | 0 | `tame/tame_list.hl,hypermap/hypermap.hl` | `listPairsGetElem,nextElListPairsFst,fListFstOfDarts` |
| `Kepler.Text.MoreLemma2QuotientAlt` | `tame` | 273 | T0 | 0 | `tame/tame_list.hl` | `pia0_append_one,flattenHead,nextEl_cons_rest` |
| `Kepler.Text.MoreLemma2QuotientAlt2` | `tame` | 325 | T0 | 0 | `tame/tame_list.hl` | `flatten_append_shape,getElem_append_right_len,getElem_append_cons_right` |
| `Kepler.Text.MoreLemma2a23` | `tame` | 164 | T0 | 0 | `tame/PPLHULJ.hl,tame/PWSSRAT.hl,tame/QCDVKEA.hl,tame/tame_defs2.hl` | `markedListOfDart,memFListPower,ytranMeF` |
| `Kepler.Text.TameLp` | `tame` | 53 | T1 | 5 | `tame/CDTETAT.hl,tame/JGTDEBU.hl,fan/hypermap_and_fan.hl,tame/CRTTXAT.hl` | `-` |
| `Kepler.Text.TameLp.Part01` | `tame` | 6,238 | T1 | 5 | `fan/fan_defs.hl,fan/fan.hl` | `COMPONENTS_HYPERMAP_OF_FAN,DART_EXISTS_TL,SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL` |
| `Kepler.Text.TameLp.Part02` | `tame` | 4,936 | T1 | 5 | `fan/hypermap_and_fan.hl,fan/CFYXFTY.hl,local/LVDUCXU.hl,local/localization.hl` | `MQMSMAB_adm2,MQMSMAB_adm3,AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN` |
| `Kepler.Text.TameLpPerimeter` | `tame` | 59 | T1 | 1 | `-` | `MQMSMAB'` |
