# DELIVERY — k4cprep-w2（K4c 的 LA18 侧）

- 基线 HEAD：`3cb72c178b61a643a9073839340182a8bf9f57ba`
- 车道：`/tmp/k4cprep-w2/`；产物：本目录（`~/c17_backup/lane_snapshots/k4cprep-w2/`）
- 改动文件：仅 `lean/Kepler/Text/LocalAuto18.lean`（`patch.diff` 相对 HEAD）
- 编译方式：`lake env lean --root=/tmp/k4cprep-w2/src -o <车道olean> <车道src>`（岛协议，单 lean 进程，`lake build` 未使用）

## 交付内容

### 1. `coplanar_aff_gt_simple_p18` 真证 ✅（任务点名件）

其证明体（wave-1/wave-2 已就位的 w4sg 全套 + 完整两 case 装配）原本只差一个
在案 sorry 输入：`EGHNAVX_COLL_SCS_p18`。本次把该输入真证，目标随即转绿。

### 2. `EGHNAVX_COLL_SCS_p18` 真证（上面的依赖，顺带清账）

HOL `IUNBUIG.hl:336`（EGHNAVX_COLL_SCS）。路线：LA14:6965 的**无条件**
`EGHNAVX`（= HOL `local_lemmas.hl:7170`，已证、标准三）在
`v0 := v p`、`vv := fun i => v (p + i)` 实例化：

- 周期 `hperk`：`BBsV39.2.1` + `hk`；
- 窗内单射 `hinj`：`BBs_inj_p21`（LA21:2297）；
- 轨道 `hiter`：`ITER_vv_rho_node1`（LA38:2515）；
- 基数 `hcard`：`CARD_V_EQ_SCS_K1_p31`（LA31:2071）；
- 内角→扇 azimuth 转换 `hconv`：`DETER_RHO_NODE` / `PRE_IVS_RHO_NODE1_DETE`
  （LA5:5598 / 6406，与 `LOCAL_FAN_AZIM_POS_p22` 同款；避开了 LA22:1737 的
  sorry 件 `INTERIOR_ANGLE1_AZIM_p22`）。

### 3. 级联真证两件（阻塞刚掉、顺手清账）

- `EGHNAVX_SCS_p18`（HOL `IUNBUIG.hl:432`）：`EGHNAVX_COLL_SCS_p18` +
  `PROPERTIES_GENERIC_LOCAL_FAN_p9`（LA9:1832；`generic_p2` 与 `Generic`
  定义全等，`hgen` 直接 defeq 传入）。
- `L13_LEMMA_p18`（HOL `IUNBUIG.hl:1454`）：`azim_nonneg` 逼出 `azim = 0` 假设，
  `EGHNAVX_SCS_p18` 第 4 conjunct（q=3, j=2）给 `v 2 ∈ affGt {0, v 0} {v 1}`，
  经 `AFF_GT_SUBSET_AFFINE_HULL` 得 `{0, v 1, v 2, v 0}` 共面，与 `hcp` 矛盾。

### 4. `IUNBUIG_p18` —— BLOCKED（本轮无法真证，证据如下）

任务第二件。LA18 内全部可动工件证完后，**仍有三个锥外（非 LA18）sorry
卡死在关键路径上**，按 AGENTS §2/§7 判 BLOCKED：

| 卡点 | 位置 | IUNBUIG 中的用途 |
|---|---|---|
| `vv_split_azim_generic` | LA38:2669（sorry；DISCHARGES: EGHNAVX1_ALT + sum4_azim_fan） | IUNBUIG 直接用（azim 加法恒等式），且是 `azim5_reduction_p18` 的前置 |
| `LEMMA_6843920790_p22` | LA22:3633（sorry；同族 `LEMMA_4828966562_p22` 已于 2026-11-12 由 la22mono-w1 用 nli 注册表 + strictMonoOn_of_deriv_pos 真证） | 终局矛盾：taum 在第 4 槽的局部严格单调（xrr 界版） |
| `deform_planar_exists_p21` | LA21:1841（sorry；非共面支的 `deform_684_pent_exists_p21` 已证=std3） | `deform_pent_exists_p18` 的 planar 分支 |

LA18 内部尚存的 5 件 in-file 巨件（均为 IUNBUIG 所需，但在本车道范围内、可后续派单）：
`planar_deform_dist_p18`、`deform_pent_exists_p18`（非共面支外部件
`deform_684_pent_exists_p21` 已证；planar 支外部件 `deform_planar_exists_p21` 见上表卡点）、
`coplanar_cross_reduction_p18`、`azim_dih_y_p18`
（外部件 `AZIM_DIHV_SAME_STRONG` LA7:592、`DIHV_EQ_DIH_Y_4PT` LA38:1455、
`NOT_COL_EQ_UPS_X_POS` LA21Kit:781 均已证；HOL 本体仅 18 行，是其中最小的一件）、
`azim5_reduction_p18`（HOL 本体 ~347 行，且仍吃 `vv_split_azim_generic`）。

除上述三卡点外，IUNBUIG 链的其余外部件已全部核实为已证（PROBE 证据见
`Evidence.md`）：`LOCAL_FAN_AZIM_POS_p22`、`dih_y_mono_p22`、`MMs_minimize_tau_fun_p21`、
`deformation_BBs_ALT_p21`、`tau3_azim_p21`/`tau3_taum_nonplanar_p21`、`epsilon_triple_p21`、
`continuous_nbd_pos_p21`、`NONPLANAR_OPEN_p14`、`WNWSHJT_p14`、`deformation_subset_p14`、
`real_interval_contains_0_ball_p14`、`FSQKWKK_p16`、`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`、
`unadorned_MMs_p27`、`coplanar_delta_y_zero_p18`、`DELTA_Y_POS_4POINTS`、`taum_sym2`、
`xrr_sym_p22`、`MOD_5_EXPLICIT_p22`、`JBDNJJB`、`sin_azim_pos_p21`、`AZIM_NN`、`FEKTYIY_p27`。

**解锁配方（给编排者）**：① la22mono 车道照 `4828966562` 的成熟路线补
`LEMMA_6843920790_p22`（nli 注册表编号 6843920790 应在 `mainNonlinearTerminalV11` 内）；
② LA38/TopologyFan 车道补 `vv_split_azim_generic`；③ LA21 车道补
`deform_planar_exists_p21`（HOL `Cuxvzoz.deform_planar_exists`，planar 形变存在性；
其 `_second_version` 孪生同红）；④ 然后 K4c 二期派 IUNBUIG 本体（LA18 内 5 件
巨件 + 装配，EST 另计）。

## 未动 / 边界

- `xrr_le_1553_BB_p29`（LA29）按指令未碰。
- 主仓 tracked 文件零改动（patch.diff 由编排者应用）。
- LA18 其余 7 件 sorry（ARCV_ADD_AFF_GE / planar_deform_dist / deform_pent_exists /
  coplanar_cross_reduction / azim_dih_y / azim5_reduction / IUNBUIG）保持原状
  （基线 10 件 − 本次清掉 3 件 = 7；`declaration uses sorry` 警告计数 = 7）。
