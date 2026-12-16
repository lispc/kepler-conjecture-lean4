# DELIVERY.md — k4cprep-w1（2026-11-13）

工单：K4c 的 LA18 侧两件真证（`SCS_5M2_IMP_SCS_5T1_p29` 一层红，矩阵 row 11 / E5）。
基线 HEAD `3cb72c17`。只动 LA18；未碰 LA29（`xrr_le_1553_BB_p29`）；K4b（JLXFDMJ）未动。

## 1. 结果总览

| 工单件 | 状态 | 证据 |
|---|---|---|
| `coplanar_aff_gt_simple_p18`（item 1） | **关闭（标准三）** | 探针 `#print axioms` 标准三 + error 0 |
| `IUNBUIG_p18`（item 2） | **BLOCKED，移交** | 卡点台账 §4（2 件外部文件红 + 1 缺身份 + 1 巨件） |

同批净收益（IUNBUIG 关键路径上的在档红件，顺带真证）：

- `EGHNAVX_COLL_SCS_p18`（LA18，HOL IUNBUIG.hl:336）——本工单 item 1 的实际红根；
- `EGHNAVX_SCS_p18`（LA18，IUNBUIG.hl:432）；
- `L13_LEMMA_p18`（LA18，IUNBUIG.hl:1454）。

文件 sorry 声明 10 → 7（净 −3，删除面 = 恰被真证的三条）。SCS_5M2 的一层红
从 R5 降为 R3（`IUNBUIG_p18` 仍红；`JCYFMRP_V3_p29`、`JLXFDMJ_p27` 不在本工单；
`xrr_le_1553_BB_p29` 由 LA29 车道负责）。

## 2. 考古与路线（AGENTS §8）

HOL `coplanar_aff_gt_simple`（IUNBUIG.hl:663-906）的两 case 结构与 w4b 已移植的
Lean 体完全同构；真红根是 `EGHNAVX_COLL_SCS`（HOL :336-429），其数学内核是
`Local_lemmas.EGHNAVX`（local_lemmas.hl:7170 五环轨道序包）。**该件已在
LA14:6965 真证**（车道 la14-egnavx-w16，commit `887330a9`，落库晚于 w4b 的
`8241c7f3`，故 w4b 当时只能消费在档 sorry）。本车道把 LA14 `EGHNAVX` 实例化到
scs 实现（v0 := v p，vv := v (p + ·)），EGHNAVX_COLL/SCS 两证各 ~20 行组装即闭。

## 3. 改动内容（patch.diff，+129/−32，git apply --check PASS）

全部在 `lean/Kepler/Text/LocalAuto18.lean`：

1. `EGHNAVX_COLL_SCS_p18`：sorry → 真证。装配来源（全部在 LA18 既有 import 闭包）：
   `BBS_IMP_CONVEX_LOCAL_FAN_p34`（LA34）、`VV_INJ_p35`/`VV_SUC_EQ_RHO_NODE_PRIME_p35`
   （LA35）、`range_periodic_image_p23`（LA23）、`localFan_p2.of_LocalFan_noIso` +
   `DETER_RHO_NODE` + `ITER_CARD_MINUS1_EQ_IVS_RN1`（LA5）——后四件的原地用法模板
   直接抄自本文件 AURSIPD 节（LA18:2032-2094）。interiorAngle1→azim 恒等式由
   fan 定义（rho/ivs-rho 邻）+ 上两轨道引理给出。
2. `EGHNAVX_SCS_p18`：sorry → 真证 = EGHNAVX_COLL_SCS_p18 +
   `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`（LA14）供给 hcol。
3. `L13_LEMMA_p18`：sorry → 真证（HOL :1454-1493 同路线）：azim_nonneg + by_contra
   + EGHNAVX_SCS (p=0) 第四结 (q,j)=(3,2) 得 v 2 ∈ affGt {0,v 0}{v 1} ⊆
   affineSpan {0,v 0,v 1}，四点共面反撞 hcp。span 桥接用本文件 w4sg 两件
   （`w4sg_mem_affineSpan3_p18` / `w4sg_affGt_pair_mem3_p18`）。
4. 文档纪律同步：文件头 Section B 状态行、W4 wave-2 gap 注记、两处 DISCHARGES
   尾注刷新为已闭描述。

`coplanar_aff_gt_simple_p18` 本体（w4b 所证）**一字未改**——其红只来自
EGHNAVX_COLL_SCS_p18 的 sorryAx 继承，根件一闭即自动转绿（FEKTYIY_p27 已由
m1a-root-w6 于 2026-11-05 真证，是干净的）。

## 4. IUNBUIG_p18 卡点台账（BLOCKED 判词 + 机器证据）

IUNBUIG_p18 的 HOL 证明（IUNBUIG.hl:1496-1888，~390 行）依赖链全部盘点，
红色卡点（ExtProbe 机器核验，见 Evidence.md）：

| # | 卡点 | 位置 | 性质 |
|---|---|---|---|
| B1 | `deform_planar_p21`（sorry）→ `deform_planar_exists_p21` 带 sorryAx | LA21:1795 / :1799 | 外部文件。`deform_pent_exists_p18` 共面分支（HOL :314）必需 |
| B2 | `delta_quadratic` 恒等式全树无陈述 | —（grep 零命中） | `planar_deform_dist_p18`（LA18:466 在档 sorry）必需；或多项式恒等式可 in-file 推（~50-100 行），但 B1 不解仍堵 |
| B3 | `azim5_reduction_p18`（在档 monster，HOL 对应 :1106-1453 ~350 行） | LA18:1397 | in-file。零件齐（vv_split_azim_generic LA38:2669、WNWSHJT_p14、PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14 均干净），组装量大 |
| B4 | `LEMMA_6843920790_p22`（sorry，684 的 y4-单调包装） | LA22:3640 | 外部文件。底层 `num1>0` 有 `t11_6843920790`（T11Proofs:57），包装需另做 |
| B5 | `DIHV_DIH_X` 无独立公开引理（LA21:3996-4132 证明内联） | LA21 | `azim_dih_y_p18`（LA18:1348）需 in-file 重写（~100 行）；零件（AZIM_DIHV_SAME_STRONG、not_col_eq_upsX_pos_p21）均干净 |

**判 BLOCKED 移交**：B1/B4 在 LA21/LA22（只动 LA18 约束下不可修），且 AGENTS §7
单件止损线（~450 行/3 轮）已到。剩余 in-file 可做工（B2/B3/B5 + IUNBUIG 本体
~300 行组装）估 600-900 行，建议编排者另开车道（可并行：B5 azim_dih_y 与
B2 planar_deform_dist 无依赖；B3 最长）。本车道已把 IUNBUIG 链上零外部阻塞的
三件（EGHNAVX×2、L13）全部闭掉，后续车道接手时 in-file 红件只剩
`ARCV_ADD_AFF_GE_p18`、`planar_deform_dist_p18`、`deform_pent_exists_p18`、
`coplanar_cross_reduction_p18`、`azim_dih_y_p18`、`azim5_reduction_p18`、
`IUNBUIG_p18` 七件。

## 5. 验证

- 岛编 Probe.lean：RC=0、error 0、五件 `#print axioms` 如上（Evidence.md 全文）。
- 基线对照：基线同文件探针（矩阵 row 11 实测口径）`coplanar_aff_gt_simple_p18`
  带 sorryAx；本 patch 后标准三。
- 主仓 tracked 零改动；新规矩全守（单 lean 直编、pressure/lean 计数门、
  产物落 lane_snapshots）。

## 6. UNRESOLVED

- B2 delta_quadratic 若其实是某已有恒等式的换名（grep 仅命中 LA18 注释），
  后续车道可省 ~50-100 行；本车道按"全树无"记录。
- LA21 文件头 FILE MAP 已陈旧两处（MMs_minimize_tau_fun_p21 标 sorry 实已证、
  deform_simplex_684_pent_p21 标 sorry giant 实已证），按文档纪律应由 LA21 属主
  刷新，本车道未越界代改。
