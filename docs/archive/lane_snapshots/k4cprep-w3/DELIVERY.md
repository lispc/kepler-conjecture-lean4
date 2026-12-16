# DELIVERY — k4cprep-w3（接管 k4cprep-w2 的 LA18 两件）

- 落库基线 HEAD：`766f8896`（= `2dd2f699` + 3 笔锥外落库；`git diff 2dd2f699 766f8896` 对
  LocalAuto18.lean 及 LA18 全部依赖件（LA14/27/31/5/9/PackingAuto18）statement 为空 diff，
  纯增量改动不影响本件）
- 车道工作区：`/tmp/k4cprep-w3/`；产物：本目录（`~/c17_backup/lane_snapshots/k4cprep-w3/`）
- 改动文件：仅 `lean/Kepler/Text/LocalAuto18.lean`（`patch.diff`，+135/−31，5 hunks，
  `git apply --check` 通过；statement/docstring 零改动，仅证明体 + 注记）
- 编译方式：岛协议单进程直编
  `lake env lean --root=/tmp/k4cprep-w3/src -o <车道olean> <车道src>`（`lake build` 未使用；
  全程仅 1 lean 编译进程，pressure=1）

## 接管说明（w2 → w3）

w2 会话中断时留下两份 WIP：rescue 目录（10:43 快照，**6 处编译错误未修**）与
`/tmp/k4cprep-w2/src/...`（10:49 最后修订，**6 处错误全部已修、从未编译过**）。
本车道以最新 src 为底（md5 `d81b5b7d…`），一次直编通过（RC=0，error 0），
探针双检全绿。patch 内容为 w2 最终版原文，未再改动。

## 交付内容

### 1. `coplanar_aff_gt_simple_p18` 真证 ✅（任务点名件 1/2）

探针：`[propext, Classical.choice, Quot.sound]`（**标准三**）。
证明体 wave-1 已在库内，原唯一在案 sorry 输入是 `EGHNAVX_COLL_SCS_p18`；
本次把该输入真证，目标随即转绿（转绿机制与 w2 侦察一致）。

### 2. 级联真证三件（w2 范围，同 patch 内）

- `EGHNAVX_COLL_SCS_p18`（HOL `IUNBUIG.hl:336`）：LA14:6965 无条件 `EGHNAVX` 在
  `v0 := v p`、`vv := fun i => v (p + i)` 实例化；`hperk`（BBsV39.2.1+hk）、
  `hinj`（`BBs_inj_p21` LA21:2297）、`hiter`（`ITER_vv_rho_node1` LA38:2515）、
  `hcard`（`CARD_V_EQ_SCS_K1_p31` LA31:2071）、内角→azimuth 转换 `hconv`
  （`DETER_RHO_NODE`/`PRE_IVS_RHO_NODE1_DETE` LA5:5598/6406，避开 LA22:1737 sorry 件
  `INTERIOR_ANGLE1_AZIM_p22`）。**注**：EGHNAVX 第 4/5 结论件在 LA14 的真实形状是
  `∀ i, (A i → …) ∧ (B i → …)` 单件双支（w2 首轮按两件拆开 rcases 报错，已修）。
  另：`obtain ⟨…⟩ := hBB` 会消费掉假设 `hBB`，下游再引用须先 `have hBBc := hBB`（w2 实测踩坑）。
- `EGHNAVX_SCS_p18`（HOL `IUNBUIG.hl:432`）：前者 + `PROPERTIES_GENERIC_LOCAL_FAN_p9`
  （LA9:1832；`generic_p2` 与 `Generic` defeq，`hgen` 直传）。
- `L13_LEMMA_p18`（HOL `IUNBUIG.hl:1454`）：`azim_nonneg` 逼 `azim = 0`，
  `EGHNAVX_SCS_p18` 第 4 conjunct（q=3, j=2）给 `v 2 ∈ affGt {0, v 0} {v 1}`，经
  `AFF_GT_SUBSET_AFFINE_HULL` 与共面假设 `hcp` 矛盾。
  （修法注记：`subset_affineSpan` 的第一个显式参数是集合本身，成员证明是第二参。）

### 3. `IUNBUIG_p18` —— BLOCKED（任务点名件 2/2，卡点级，按 AGENTS §7 交付）

探针仍为 `[propext, sorryAx, Classical.choice, Quot.sound]`（自身 sorry 保留原状）。
w2 的卡点分析经本车道在 `766f8896` 上**逐条复核**，修正一处、确认两处：

| 卡点 | 位置（766f8896） | 复核结果 |
|---|---|---|
| `vv_split_azim_generic` | LA38:2669 | **确认仍 sorry**（本体亲验）。IUNBUIG 直接用，且是 `azim5_reduction_p18` 的 DISCHARGES 点名输入 |
| `LEMMA_6843920790_p22` | LA22:3916 | **确认仍 sorry**（本体亲验）。终局矛盾件（taum 第 4 槽 xrr 界版局部严格单调）；同族 `LEMMA_4828966562_p22`（LA22:3833）已有 nli+strictMonoOn 成熟路线可照抄 |
| ~~`deform_planar_exists_p21`~~ | LA21:1799 | **勘误（w2 草稿过时）**：该件在库内已真证（`⟨planarF_p21 …, …deform_planar_p21…⟩` 项证明，非 sorry）。`deform_pent_exists_p18` 的 planar 支外部输入其实已齐，缺的只是 LA18 内在件 `planar_deform_dist_p18`（在案 sorry）的胶合 |

LA18 内部尚存 7 件 in-file sorry（本 patch 后）：ARCV_ADD_AFF_GE / planar_deform_dist /
deform_pent_exists / coplanar_cross_reduction / azim_dih_y / azim5_reduction / IUNBUIG 本体。
其中 IUNBUIG 关键路径上的三件：
- `azim5_reduction_p18`：外部输入 `vv_split_azim_generic` 卡死（见表）；
- `deform_pent_exists_p18`：DISCHARGES = Cuxvzoz 两件外部（`deform_684_pent_exists_p21`、
  `deform_planar_exists_p21` **均已证**）+ 在案 `planar_deform_dist_p18`——纯 LA18 内装配活；
- `azim_dih_y_p18`：外部输入 `AZIM_DIHV_SAME_STRONG`（LA7:592）、`DIHV_EQ_DIH_Y_4PT`
  （LA38:1455）、`NOT_COL_EQ_UPS_X_POS`（LA21Kit:781）均已证，HOL 本体仅 18 行——纯装配活。

链的其余外部件 w2 已全数核实为已证（LOCAL_FAN_AZIM_POS_p22、MMs_minimize_tau_fun_p21、
dih_y_mono_p22、deformation_BBs_ALT_p21、tau3 两件、epsilon_triple_p21、
continuous_nbd_pos_p21、NONPLANAR_OPEN_p14、WNWSHJT_p14、deformation_subset_p14、
FSQKWKK_p16、unadorned_MMs_p27、coplanar_delta_y_zero_p18、DELTA_Y_POS_4POINTS、
taum_sym2、xrr_sym_p22、MOD_5_EXPLICIT_p22、JBDNJJB、sin_azim_pos_p21、AZIM_NN、
FEKTYIY_p27、PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14、real_interval_contains_0_ball_p14），本车道抽查未见反证。

**解锁配方（给编排者）**：① la22mono 车道照 `4828966562` 路线补 `LEMMA_6843920790_p22`；
② LA38/TopologyFan 车道补 `vv_split_azim_generic`；③ K4c 二期派 IUNBUIG 本体
（LA18 内 azim_dih_y / deform_pent_exists / planar_deform_dist / azim5_reduction /
coplanar_cross_reduction 装配 + 终局，EST 另计）。

## 验收证据（详见 Evidence.md）

- 直编 RC=0，`error` 计数 **0**；残留 sorry 7 件 = 基线 10 − 3（与本 patch 删除面恰好相等）。
- 探针 `#print axioms`：目标件 + 3 件级联件全部标准三；回归邻件（EGHNAVX、FEKTYIY_p27、
  FAN_IN_AFF_GE_IMP_EQ、SCS_5M1_SLICE_24_p18）保持标准三。
- patch 内零 `native_decide`、零新 `axiom`/`sorry`。

## 未动 / 边界

- 主仓 tracked 文件零改动（编译/探针用岛协议 + .lake 回灌后已逐字节恢复，
  olean md5 `ef9c32e8…` 与回灌前一致）。
- 工作树既有脏文件（AGENTS.md、LocalAuto29.lean——他车道在飞件）未碰。
- `xrr_le_1553_BB_p29` 按指令未碰。
