# tamespine-vol2 交付书（Phase 5 T3 直译放量第二波，2026-10-27/28）

工作区：/tmp/tamespine-vol2/repo（基线 HEAD = BASE_COMMIT.txt：6a8519e8f3f21c741e88f27a25d422ae9f127846）。
快照：~/c17_backup/lane_snapshots/tamespine-vol2/。
构建纪律：全程 /tmp/kepler_build_lock.sh 单发串行、零旗标、零 -K；A2 优先
（window_1027.sh W6Align/Bulk 长持锁，本车道 nohup 常驻链排队让位）。

## 〇、工作区决策记档

- **暖 .lake 源改选 poolc-w5**（任务书默认 tamespine-vol1/poolc-w4）：
  vol1/poolc-w4 的 .lake 的 SphereKit.olean（10-22）/TameLp.olean（10-26）
  落后基线 HEAD 的 SF-58 SphereKit 修复（10-27 17:03 落库），照搬将触发
  SphereKit→TameLp（13 MB 大模块）→TameSpine 全链重建；poolc-w5 与基线
  HEAD 完全同版（SphereKit 16:27 修复后、TameLp 17:00、TameSpine 75 件
  olean）且空闲，符合任务书"暖缓存优先"精神。APFS cp -Rc 零复制成本。
- **vol1 四模块前置**：vol1 波闸全程被 A2 窗口占用（build_all.log 全为
  LOCK ACQUIRE TIMEOUT rc=1），四模块在本波工作区首次过闸；本波构建链
  顺序 Defs2a→Opp2→Opp3→General1→ClasDefs1→General2→Defs2b。

## 一、批清单（新模块 3 件，均零 sorry / 零 axiom 声明）

| 模块 | HOL 对账段 | 公开件 | 行数 | 状态 |
|---|---|---|---|---|
| TameGeneral2.lean | tame_general.hl :121/:144/:192/:439 收正 + trig2:699/:744 孪生重出口 | 6（sol0_EQ_sol_y/sol0_over_pi_EQ_const1/NOT_COLLINEAR_IMP_UPS_LT/OJEKOJF_ATN2_CONJ/DIHV_EQ_DIH_Y/CONTRAVENING_AZIM_DART_EQ_DIH_Y）+ 私件 6（pv_sqrt_mul_pow_2/pv_arccos_eq_pi2_sub_atn2/pv_atn2_pos_compat/pv_sigma_mem_dart1/pv_dihY_tet/pv_dist_zero） | 342 | 闸中 |
| TameDefs2a.lean | tame_defs2.hl :368-:435 真空件 + :688-:689/:788-:789 | def 镜像 7（subdivFace0Alt/subdivFaceFinal/subdivFace0Alt2/subdivFaceFinal2/PlanegraphRelaxedSpine/facesAtList/ifBetwn） | 120 | 同上 |
| TameDefs2b.lean | tame_defs2.hl :458-:489 trans 五件 + :528-:548 + :584-:624 + :693-:784 真空件 | def 镜像 19（yTrans/zTrans/fTrans/mTrans/transformCountSpine、mkTriple0/1、destTriple0/destTripleFull、MatchQuotientListSpine/PremarkedListSpine、newvertexSpine/newvertexPreppedSpine、contourListConnectedSpine、loopChoice2Spine、rRtransEqSpine、coreSplitNormalListSpine、RestrictedHypermapsArePlaneGraphsV4/GeneratePolygonReductionV7） | 276 | 同上 |

本波新增 Lean 合计：738 行（普查表 64 行更新另计）。
探针预案：TameGeneral2 三件（sol0_EQ_sol_y / DIHV_EQ_DIH_Y /
CONTRAVENING_AZIM_DART_EQ_DIH_Y）目标标准三零 sorryAx；两 defs 模块纯
def 章按 TameClasDefs1 先例以零 sorry/零 axiom 声明 + #check 名录代替。

## 二、普查表增补结论（docs_tame-census.tsv 更新）

1. **tame_general.hl**：vol1 跳件 5 中 4 收正（sol0_EQ_sol_y :121 /
   sol0_over_pi_EQ_const1 :144 / DIHV_EQ_DIH_Y :192 /
   CONTRAVENING_AZIM_DART_EQ_DIH_Y :439）。跳件残余 1：
   CONTRAVENING_IMP_NOT_COPLANAR :406。连带记账 3：tauVEF 三件
   （:539/:653）与 :681 TRIANGULAR_FACE_DIST（瓶颈同为 TRIANGULAR_FACE
   公开孪生 = TameLp 私件 wk_fan3）。SF 1 评估：:746（见 §五）。
2. **tame_defs2.hl 全章收口（重大纠偏）**：vol1 表的四个"未覆盖段"
   经逐件核对大部分为**已覆盖误记**——
   - :303-:426 的 splitFace/subdivFace/generatePolygon/next_plane 簇
     实由 Isabelle AFP 移植层承载：Kepler.Graphs.FaceDivision（7 def）、
     Plane（containsUnacceptable* 簇/generatePolygon/next_plane0/Seed/
     RTranCl）、Plane1（minimalFace/minimalVertex/next_plane/
     PlaneGraphsP/PlaneGraphs）；
   - :473-:511 的 s_list/s_flag_list/flag_list 实为 T13
     （sListSpine/SFlagListSpine/FlagListSpine），rtrans 实为 T17
     （rtransSpine）；
   - :571-:641 的 l'm/l'y/l'p/l'z ↦ T12、transform_assumption ↦ T17、
     dih2k_list ↦ T25、marked_list ↦ T7/T13；
   - :687-:797 的 split_condition_list ↦ T12、hideDupsRec/hideDups/
     indexToVertexList ↦ Graphs.Enumerator + T4；
   真空件 = subdivFace 变体 4 + planegraph_relaxed + trans 五件 +
   mk/dest_triple 四件 + 标记/降预制件 9 + capstone 命题件 2 + α 小件
   2，本波 TameDefs2a/2b 全部补齐，**defs2 全章 def 层零缺口**。

## 三、本波雷区（编号承 vol1 的 #185）

- #186 SphereKit.dihY/dihXf 展开须 `show` 逐字形；deltaX/deltaX4 数值件
  `norm_num [deltaX]` 一发；rw 数值恒等前先对齐乘序（4*4*128 → 2048
  单独 rw，再 √2048 = 48·√(8/9) 用 SQRT_MUL_POW_2 形）。
- #187 atn2 缩放件方向：pv_atn2_pos_compat 是「单→倍」L→R，目标持倍形
  用 ← rw；倍形语法须先 rw 数值恒等造出（48 * -(1/3)），承 #181。
- #188 TameLp.FullySurrounded 是 `∀ x ∈ dartOfFan` 形 def，消费
  `hfs d hd` 两参即闭（surroundedNode 才是三参含 rfl），勿混。
- #189 dist (0:V3) v = ‖v‖ 走 simp [dist_eq_norm]（无全称 simp 引理，
  dihY 前三参逐参 rw）。
- #190 rw 重写目标含 `sqrt(48²·(8/9))` 时，`pv_sqrt_mul_pow_2` 的
  LHS 形必须先由数值恒等 rw 造出（rw 不做算术归一）。

## 四、跳件记账（不硬译）

| HOL 件 | 行 | 原因 | 处置 |
|---|---|---|---|
| CONTRAVENING_IMP_NOT_COPLANAR | tame_general.hl:406 | AZIM_EQ_0_PI_EQ_COPLANAR 孪生仅 Planarity.lean:2272 私件（100+ 行 zOf 标架解析，azim_frame_spec/complex_mul_of_span_two 均私），无公开替代 | 待 Planarity 该件转公或专波移植；DART1_NOT_COLLINEAR_2 的 {v,w} 支 FAN 公理、σ 支 pv_sigma_mem_dart1 本波已零成本覆盖，:406 是五跳件唯一残余 |
| tauVEF_EQ_taum | :539 | TRIANGULAR_FACE 公开孪生尚为 TameLp 私件（wk_fan3:1801），HOL :578 直接消费 | 待 wk_fan3 转公（装配波） |
| CONTRAVENING_TAUVEF_EQ_TAUM | :653 | 依赖前件 | 同上 |
| CONTRAVENING_TRIANGULAR_FACE_DIST | :681 | 同 wk_fan3（HOL :699 消费） | 同上；本波 :439 收口后，转公 wk_fan3 即同时解锁 :681 与 :539 |

孪生归一登记：
- TameGeneral2.pv_* 私件（acs_atn2/ATN2_LMUL_EQ/SQRT_MUL_POW_2/σ-dart1）
  待装配波与 EulerSimplexGeom.ea2 私件族归一（ea2_arccos_eq_pi2_sub_atn2
  / ea2_atn2_pos_compat 转公后零收窄退役）；ea1_atn2_rneg 走
  EulerAtn2Kit 公开件直引。
- TameDefs2b 载体沿 TameList 批链（T3/T5/T6/T7/T8/T12/T13/T17/T54），
  零新增私镜像；Hypermap 级 iso 用既有 Hypermap.Iso（Hypermap.lean:8249）。
- OJEKOJF 全件（trig2:744 双合取）：第一合取（arccos 半）=
  ea2 私件 ea2_dihv_arith_core，本批以 OJEKOJF_ATN2_CONJ（第二合取
  消费形）收口 + 记账，勿在车道内重复 40 行算术核。

## 五、SF 候选评估（任务书点件 :746）

TRIANGULAR_FACE_AZIM_DART_BOUNDS（机器 ineq 5735387903/5490182221）：
- 陈述孪生已在 TameLp（TRIANGULAR_FACE_AZIM_DART_BOUNDS_TL :2775，机器
  ineq 收敛为前提 KcblrqcIneqDef）——G4 证书库路线为真证候，属
  ineq-bank 车道领土，非本车道直译件。
- 本波推进：CONTRAVENING_AZIM_DART_EQ_DIH_Y（:439）收口后，HOL :756
  消费链（azimDart→dih_y 换元半）已就位；剩余半 = :681 的距离六连界
  （同 wk_fan3 记账）。**建议：装配波统一转公 wk_fan3，即可串起
  :539/:653/:681/:746 四件的完整消费链**，本车道不复制面三循环私件。

## 六、下一波地图

1. **more_tame_concl.hl**（742 行结论 def 章）+ **tame_defs.hl :314-:450
   尾段**（rotate/split_at/betwn 已有 TameList 桥，残余为几何/拓扑 def）。
2. **Planarity 私件转公动议**：AZIM_EQ_0_PI_EQ_COPLANAR（:2272）转公后
   本车道 :406 收正；wk_fan3 转公后 :539/:653/:681 四件连收。
3. 深章（非本车道）：more_lemma1/2、betwn_core*、arc_properties、
   Inequalities、reduction1-5。

## 七、构建账（实时，见 build_all.log 收割）

- 常驻链：/tmp/tamespine-vol2/build_chain.sh（nohup，12 轮 × 7 目标，
  rc=0 写 /tmp/tamespine-vol2/<模块>.done 自动跳过），日志
  /tmp/tamespine-vol2/build_all.log。
- 闸态（本快照时刻 00:48）：全局锁由 window_1027.sh（A2 窗口，
  W6Align/Bulk.lean 单文件，lean 进程 CPU 198 min+）持续持有（心跳
  活跃）；本车道 R1 自 23:58 起排队，各段 1h 锁获取超时自动轮转
  （DefS2a→Opp2→Opp3→General1→ClasDefs1→General2→Defs2b），12 轮
  全自动。零插队、零清锁。
- 收割命令（下一班）：
  `cat /tmp/tamespine-vol2/build_all.log | grep "=== R"`（rc 全录）；
  rc=0 查 .done 标记；error 者按雷区 #186-#190 + vol1 #173-#185 修后
  链自动重排（.done 缺失即重试）。
- 探针（过闸后执行，原文在快照 probe_vol2.lean）：
  `cd /tmp/tamespine-vol2/repo/lean && source /tmp/kepler_build_lock.sh
  && lock_build nice -n 19 lake env lean /tmp/tamespine-vol2/probe_vol2.lean`
  目标三件全为标准三 [propext, Classical.choice, Quot.sound] 零 sorryAx；
  TameDefs2a/2b 纯 def 章（模块尾 #check 名录已内嵌），零 sorry/零
  axiom 声明代替探针（TameClasDefs1 先例）。
