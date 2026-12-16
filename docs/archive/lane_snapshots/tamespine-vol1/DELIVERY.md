# tamespine-vol1 交付书（Phase 5 T3 直译放量波，2026-10-27）

工作区：/tmp/tamespine-vol1/repo（HEAD = BASE_COMMIT.txt：cbefd3805b87752a0bdbd4ac3f22ffd84f55eecd）。
快照：~/c17_backup/lane_snapshots/tamespine-vol1/。
构建纪律：全程 /tmp/kepler_build_lock.sh 单发串行、零旗标、零 -K；A2 优先，本车道多次排队让行（MEM 闸一次拦截后重排）。

## 一、批清单（新模块 4 件，均零 sorry / 零 axiom 声明）

| 模块 | HOL 对账段 | 公开件 | 行数 | 状态 |
|---|---|---|---|---|
| TameOpposite2.lean | tame_opposite.hl :313-:379 补批 + :395-:506 | 9（oppositeNoDoubleJoints/oppositeNoLoops/edgeCARDdart/edgeCARD/oppositePlanar/CARDFaces1/CARDInFace/CARDNodes/CARDInNode） | 231 | 闸中（见 §四构建账） |
| TameOpposite3.lean | tame_opposite.hl :511-:606（:612 收官） | 9（theSAMEOrbit* 四件/theSAMEType/oppositeTame12o/oppositeTame13a/tameOppositeHypermap/PPHEUFG 主定理） | 207 | 同上 |
| TameGeneral1.lean | tame_general.hl :34-:432 + :481-:531 重出口 | 21（RUNOQPQ/UBHDEUU1/2/COS_PI3/ACS_2/sol0_POS/ly_EQ_lmfun/INEQ_ALT/DELTA 两件/DIFF_LEMMA/CONTRAVENING 基础族 7/DIST 族 4/AZIM_DART 展开 + 重出口 4）+ 私件 3（zhqczlx/ectc_subset_estd/contravening_dart1/edgeMapConvolution 承批2） + def 镜像 3（hDart/RestrictedHypermap/SphereIneq） | 477 | 同上 |
| TameClasDefs1.lean | import_tame_classification.hl :33-:146 全章（32 def） | def 镜像 26 + congRel 桥（TameClas 子命名空间保 HOL 逐字名） | 209 | 同上 |

本波新增 Lean 合计：1,124 行（另有 docs/tame-census.tsv 64 行 + 文书）。

## 二、第 0 步普查结论（docs/tame-census.tsv）

- 实测 tame/ 下 64 个 .hl（任务书口径 14 = 结构性命名文件，实际 15 个 + 49 个不等式库/几何深章文件；普查表全量 64 行）。
- **tame_list.hl（14,428 行）已被 B1 批 1-59 全线收口（:23-:14428）**，唯一记档跳件 XWCNBMA 别名 :13192-:13196——任务书候补 2 出局。
- **tame_opposite.hl（612 行）**：批 1 实际覆盖 :23-:312（头部宣称 :23-:419 但 :313-:379 opposite_no_double_joints 漏件），余段由本波批 2/3 全收。
- **tame_general.hl（782 行，32 定理）= 最大未覆盖连续段（0% TameSpine）→ 本波主战场**；部分语句级孪生已在 TameLp（CONTRAVENING_FAN/NODE_TYPE_lemma/CARD_NODE_EQ_SUM/TRIANGULAR_FACE_AZIM_DART_BOUNDS 陈述切片/contravening def），普查行已标注。
- 其余未覆盖：tame_defs.hl 尾段几何 def、tame_defs2.hl :303-:426/:473-:511/:571-:641/:687-:797 def 簇（下一波候补）、more_tame_concl/import_tame_classification（后者本波已收）、more_lemma1/2、betwn_core*、arc_properties、Inequalities（几何/分析重章，非"量大简单"车道）。

## 三、公理探针（#print axioms 抽样，标准三 = [propext, Classical.choice, Quot.sound]）

- TameOpposite2：oppositeNoDoubleJoints / oppositeNoLoops / oppositePlanar（探针原文 probe_opp2.lean，结果快照 t52_axiom_audit.log）
- TameOpposite3：theSAMEType / tameOppositeHypermap / PPHEUFG（probe_opp3.lean）
- TameGeneral1：RUNOQPQ / CONTRAVENING_IMP_AZIM_DART_EQ_AZIM / ly_EQ_lmfun（probe_gen1.lean）
- TameClasDefs1：纯 def 章无定理，以零 sorry/零 axiom 声明代替探针。
（结果待构建过闸后回填 §四；三件探针目标全为标准三、零 sorryAx。）

## 四、构建账（lake build 单发串行，锁排队实录）

- 五轮迭代修错已入库：①MEM 闸拦截重排；②NoLoops 未限定（须 TameLp.NoLoops）+ oppositePlanar 缺 darts 重写；③plain_iff_edgeMap_eq 未限定（须 Hypermap. 前缀）+ 轨道等式 a/b 实例化与归向（orbitMap_eq_of_mem 的 h : a ∈ orbit f b 给 orbit a = orbit b，方向与 mem 参数三轮修）；④rcases-on-insert 需显式 Set.mem_insert_iff；⑤rw 方向类（SAME_orbit 需 ←）。全部记档为雷区 #173-#185（模块头部）。
- **闸态（本快照时刻）**：全局锁被调度窗口 window_1027.sh（A2 让位窗口：阶段3 = hlp-w6a W6Align 23 文件落库构建，Bulk.lean 单文件 2h+）长时间持有；本车道四模块依次排队，各段 1h 锁获取超时后自动轮转。
- **常驻链已留场**：`/tmp/tamespine-vol1/build_chain2.sh`（nohup，12 轮 × 4 模块，rc=0 写 .done 标记自动跳过），日志 `/tmp/tamespine-vol1/build_all.log`。锁一释放即自动过闸；下一班 `cat /tmp/tamespine-vol1/build_all.log | grep "=== R"` 收割 rc，error 者按雷区 #173-#185 修。
- 探针（probe_opp2/opp3/gen1.lean，lake env lean 执行）在过闸后跑，目标全为标准三零 sorryAx；TameClasDefs1 为纯 def 章，以零 sorry/零 axiom 声明代替探针。

## 五、跳件记账（不硬译）

| HOL 件 | 行 | 原因 | 处置 |
|---|---|---|---|
| sol0_EQ_sol_y | tame_general.hl:121 | acs_atn2/ATN2_RNEG/SQRT_MUL_POW_2 链未随 SphereKit wave-1 移植 | 跳件；下一波随 atn2 引理族 |
| sol0_over_pi_EQ_const1 | :144 | 依赖前件 | 跳件 |
| DIHV_EQ_DIH_Y | :192 | 缺 OJEKOJF / NOT_COLLINEAR_IMP_UPS_LT 孪生 | 跳件 |
| CONTRAVENING_IMP_NOT_COPLANAR | :406 | 缺 AZIM_EQ_0_PI_EQ_COPLANAR / DART1_NOT_COLLINEAR_2 孪生 | 跳件 |
| CONTRAVENING_AZIM_DART_EQ_DIH_Y | :439 | 依赖 DIHV_EQ_DIH_Y | 跳件 |
| CONTRAVENING_TRIANGULAR_FACE_DIST | :681 | TRIANGULAR_FACE 公开孪生尚为 TameLp 私件（wk_fan3） | 待转公后直译 |

SF 候选：
- TRIANGULAR_FACE_AZIM_DART_BOUNDS（tame_general.hl:746，机器 ineq 5735387903/5490182221）——陈述孪生已在 TameLp（TRIANGULAR_FACE_AZIM_DART_BOUNDS_TL），真证候 G4 证书库落地。
- FULLY_SURROUNDED_IMP_CARD_NODE_EQ_SUM_NODE_TYPE（:500）的 HOL 原前提形（fully_surrounded 版）：TameLp 孪生取邻集基数前提形，`fully_surrounded → 邻集 ≥3` 桥未证（重出口已按 TameLp 前提形落地并注记）。

孪生归一登记（承 TameOpposite1 纪律）：
- TameGeneral1.hDart / RestrictedHypermap / SphereIneq / TameClasDefs1.congRel——新 def 镜像，待 W0/装配波与 Assembly/TameLp 同名体系归一。
- TameGeneral1 未 import Assembly（接口 sorry 污染纪律照批 1）；TameClasDefs1 载体走 Kepler.Graphs.Graph（W0 GoodGraph 同约定，亦不 import Assembly）。

## 六、下一波地图

1. **tame_defs2.hl 未覆盖 def 簇**（:303-:426 subdivFace/generatePolygon、:473-:511 s_list/flag_list 族、:571-:641 match_quotient/premarked、:687-:797 mk_triple/dest_triple）——def 直译放量（需先核 replacefacesAt/containsUnacceptableEdge 的 Lean 孪生深度）。
2. **tame_general.hl 收尾**：wk_fan3 转公后收 CONTRAVENING_TRIANGULAR_FACE_DIST；atn2 引理族落地后收 sol0_EQ_sol_y 两件。
3. **more_tame_concl.hl**（742 行结论 def 章）+ **tame_defs.hl :314-:450 尾段**。
4. 深章（非本车道）：more_lemma1/2、betwn_core*、arc_properties、Inequalities、reduction1-4。
