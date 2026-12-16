# DELIVERY — lane `kcblrqc-defside`

日期：2026-11-09（10:19 CST 收笔）。性质：**纯侦察交付，零代码改动**。
主仓 tracked 文件零改动（`git status --porcelain` 空）；无 patch、无编译、无仪器。
HEAD 基准：`849bc0c1`（当前库上已到 `cc6d59d8`，本单全程只读未受影响）。

## 0. 一句话结论

**BLOCKED（两支都是深水区）**：`nliKcblrqcIneqDef`（`lean/Kepler/Assembly.lean:1973`）
的真化**在依赖结构上不可能脱离注册表侧 28-id 机器不等式闭合**。工单的预侦察假设
"第一支纯几何、不需要任何证书" 被 HOL 源**直接否证**——第一支的两半在 HOL 里
分别以机器 ineq `5735387903`/`5490182221`（下/上界）与 `2570626711`（>1.15，经
`DIH_Y_INEQ`）为**显式假设**（`mk_imp` 的前件 / section hypothesis），不是几何推导。
按 AGENTS §7 止损交报告；勘误见 §5。

## 1. 靶子与消费面现状（已有资产，全部真证）

定义 `KcblrqcIneqDef`（`lean/Kepler/Text/TameLp.lean:516`）四合取支；`cdTetatPairs`
（`:494`，20 对 = HOL `lp_data` 全部 r=0 行的 `(p,q)`）。**消费链 100% 已建成**：

| 消费件 | 位置 | 状态 |
|---|---|---|
| `TRIANGULAR_FACE_AZIM_DART_BOUNDS_TL`（切片 1 三角支） | TameLp:2860 | 真证（unfold hineq.1） |
| `nonTriangularFaceAzimDartBound`（切片 1 非三角支） | TameLp:2869 | 真证 |
| `CDTETAT` | TameLp:2885 | 真证（消费切片 1） |
| `KCBLRQC`（r=0 表经切片 2） | TameLp:3081 | 真证 |
| `BDJYFFB1`（切片 3 六类型排除） | TameLp:3110 | 真证 |
| `BDJYFFB2`（切片 4，0.6366→0.63 linarith） | TameLp:3183 | 真证 |
| `SZIPOAS` | TameLp:3012 | 真证 |
| `MQMSMAB` + Assembly `mqmsmabWired`/`mqmsmab` | TameLp:10895 / Assembly:2445,2469 | 真证 |

即：本章从 `KcblrqcIneqDef` **往外**的每一跳都已真证；唯一缺口就是定义本身——
而这缺口恰是被注册表侧挡死的（§2）。

## 2. 逐支判定（机器证据）

### 切片 1（azim 界）——BLOCKED，且**不是纯几何**

- **三角支**（face 基数=3 ⇒ `0.852 < azimDart < 1.893`）：HOL 源
  `tame_general.hl:735-769`。`azim_dart_bounds_3_list` 从 Ineq 库取
  `5735387903`、`5490182221` 两条机器 ineq；`TRIANGULAR_FACE_AZIM_DART_BOUNDS`
  的陈述就是 `mk_imp (azim_dart_bounds_3, ...)`——**两条 ineq 是定理的显式前件**。
  证明体 = `CONTRAVENING_AZIM_DART_EQ_DIH_Y`（azim↔dih_y 恒等）+
  `CONTRAVENING_TRIANGULAR_FACE_DIST`（距离特化）+ 把前件 ineq 逐字套上。
  `0.852/1.893` 是 6 维 y-盒上的非线性优化结果（bb 证书内容），树内
  （`grep 0.852` 仅 TameLp 定义与消费处）无任何几何再证路线。
- **非三角支**（基数>3 ⇒ `1.15 <`）：HOL `tame_lemmas-compiled.hl:895-918`，
  位于 `Section Ineqs`（hypothesis `kcblrqc_ineq_def`），经
  `Tame_inequalities.DIH_Y_INEQ`（`Inequalities.hl:647-658`，前件 = 机器 ineq
  `2570626711`）+ `fully_surrounded_delta_pos`。同样吃证书。
- Lean 侧：`DIH_Y_INEQ` 镜像**不存在**（全树 grep 仅 `Interval/Trans.lean:320`
  一条注释提及）；`azim_fan_eq_dih_y` / `contravening_*_face_dist` /
  `fully_surrounded_delta_pos` 的 Lean 对应物**全部缺失**（grep 零命中）。

### 切片 2/3/4（b_tame 表 r=0 六类排除、(5,0,1) 行）——BLOCKED

HOL 证明（`ssreflect/KCBLRQC.vhl:741-812`）：`get_b_tame_ineq (p,q,0)` = 对
`ineq_table` 约 20 行做**线性组合**（`lp_data` 每型 3–6 行 + 全局 `tausum`）。
各行的来源逐一定性：

| ineq_table 行 | HOL 出处 | 消费 |
|---|---|---|
| `anglesum_lo/hi` | `anglesum` ← `SUM_AZIM_DART_FULLY_SURROUNDED` + `PI_APPROX_32` | 纯几何（Lean 已有对应件 `SUM_AZIM_DART_NODE_TL` 等） |
| `tausum` / `tausum_tri` | `tausum_eq` / `tausum_triangles` | 纯集合代数 |
| `tausum_hi` | `sum_tauVEF_upper_bound` | **Lean 已真证**（TameLp:1467） |
| `azimq_hi/azimr_hi` | `azim_hi` + π 近似 | 纯几何 |
| `taup_lo/tauq_lo/taur_lo` | `ineq_tau{3,4,5,6}_tauVEF_std` + `lp_main_estimate`（+CRTTXAT） | **Lean 已真证**（TameLp:2101/10804、CRTTXAT §7c） |
| `azimp_lo` | 机器 ineq **`5735387903`**（KCBLRQC.vhl:208） | 证书 |
| `azimp_hi` | **`5490182221`**（:235） | 证书（raw C549* 在库，粘合缺失） |
| `azimq_lo`/`azimr_lo` | **`2570626711`** 经 DIH_Y_INEQ（:269） | 证书（raw C2570626711p200 在库，粘合缺失） |
| `case50` | **`4652969746 1`+`4652969746 2`** + lp_main（:441-442） | 证书 |
| `p1` | **`3296257235`**（:520） | 证书 |
| `p2` | **`8519146937`**（:541） | 证书 |
| `p3` | **`4667071578`**（:562） | 证书 |
| `q3` | **`3287695934`** + `quad_nonlinear_v10` + lp_main（:581-599） | 证书 |
| `q4` | **`3862621143 side`** + `quad_nonlinear_v10` + lp_main（:602-620） | 证书 |

对 20 个 r=0 行清点：**17/20 行需要机器 ineq**；仅 `(2,2,0)`、`(0,3,0)`、
`(1,3,0)` 三行是 lp_main+几何（Lean 现有件可覆盖）。切片 3 的 6 个排除型
每行都过 `azimr_lo`（⇒2570626711）；切片 4 的 `(5,0,1)` 行过 `p1`+`azimr_lo`。
`quad_nonlinear_v10` 本身由 `add_ineqs_hyp`（KCBLRQC.vhl:622-630）从
`kcblrqc_ineq_def` 合取支推出 ⇒ 又拉进 quad 族 id。

**结构性错位**：Lean 陈述（TameLp.lean:516）只量化 `hmain : lp_main_estimate`，
**没有**把 `kcblrqc_ineq_def` 作为前提——即 Lean 的定义侧陈述比 HOL 的
KCBLRQC section 定理**更强**。HOL 里那 28 条机器 ineq 是 definition
`kcblrqc_ineq_def` 被 section 显式假设的；我们把它从前提里拿掉了，就等于
承诺"这些不等式无条件成立"——这恰是另一条 sorry `nliKcblrqcIneqDefIds`
（Assembly.lean:1982）+ `nliLpIneqs` 的领地。TameLp:516 的原注释也自认：
"真化依赖 G4 证书数据库"。

## 3. 若未来解封，剩余工作量定量（本单不动手的原因之二）

即使证书全部到位（注册表侧过夜批完成），到 `nliKcblrqcIneqDef` 还差三层，
全部可机械移植但量大：

1. **包装层**（6–8 件 contravening 几何）：`azim_fan_eq_dih_y`（azimDart=dih_y
   恒等）、`contravening_triangular_face_dist`、`contravening_non_triangular_face_dist`
   （tame_lemmas-compiled.hl:843-884）、`fully_surrounded_delta_pos`（:401-431）、
   `y_bounds`/`y4'_eq_y4`/`ys_eq` kit（KCBLRQC.vhl:207-232 一带）。
2. **均值层**：`a_azim`/`a_tau`（平均化 + `SUM_BOUND_GEN`/`SUM_NEG`/
   `CARD_EQ_0` 分支），HOL 约 150 行。
3. **表驱动组合层**：28 型 × 各 3–6 行线性组合 + `linarith`，HOL 由
   `REAL_POLY_CONV` 自动化的部分在 Lean 需逐行装配。

证书现状：28 id 中仅 `5490182221`（C549* 族）、`2570626711`（C2570626711p200）、
`3253650737` 三条 raw 证书在库；**certificate→`lpIneqStatement_*` 粘合除 pilot
`3397113841`（Assembly.lean:1986 certifiedIneqHoldsPilotCase）外一条都没有**；
`5735387903`（切片 1 下界的必需件！）不在库。

## 4. azimDart 对应物（工单问题 2 的正面回答）

`Text/Fan.lean:183` `azimDart V E d = if d.1 = d.2 then 2π else azimFan 0 V E d.1 d.2`
与 HOL `azim_dart` 逐字对上（含孤立 dart 的 `&2*pi` 分支）；三常数在 HOL 原文
`tame_general.hl:741-743` 为 `#0.852`/`#1.893`、`Inequalities.hl:648` 一带为
`#1.15`，无换算。

## 5. 勘误（对工单/预侦察，AGENTS §7）

1. **工单**："第一支纯几何，编排者预侦察判断不需要任何证书" —— **否**。
   `TRIANGULAR_FACE_AZIM_DART_BOUNDS` 的两条机器 ineq 是 `mk_imp` 显式前件
   （tame_general.hl:739）；非三角支整段活在 `Section Ineqs` 里（:895）。
   顺带：pq 续400 ③ "定义侧纯数学可能零证书" 的拆分决定同源同错，建议在
   priority-queue 原位勘误。
2. **工单**："第二支 hmain 是量化假设，不需要 lp_main_estimate 为真" —— 该句
   本身成立，但不改变判定：卡的不是 lp_main，是机器 ineq。
3. TameLp §6 注释 "HOL `KCBLRQC`（compiled.hl:868-873）… Lean 折算为 CDTETAT +
   切片 2" 属实；无勘误。

## 6. 建议（交编排者裁决，本单不执行）

- **撤"定义侧零证书"路线**：`nliKcblrqcIneqDef` 的正确闭法 = 注册表侧先落地
  （XL 过夜批 + 28 id 接线 + 逐 id 粘合），然后一次性做 §3 的三层机械移植
  （估 1,500–2,500 行 Lean，可按切片 1 / 切片 2 表 / 切片 3+4 拆三波）。
- 可**提前量产**的一小件（建议新工单、不在本单）：§3.1 包装层 6–8 件几何
  （以机器 ineq 为显式假设的 `mk_imp` 形），零证书、纯 HOL 机械移植，是
  两条 sorry 的公共前置。
- 建议把 §11 #9 的"一句话为什么"改为："定义侧陈述把注册表侧 28-id 合取从
  前提中删除，故证义上强于 HOL section 形；闭合前置 = `nliKcblrqcIneqDefIds`
  + DIH_Y_INEQ/azim↔dih_y 包装层"。

## 7. UNRESOLVED

- `quad_nonlinear_v10` 精确闭包（拉进 28 id 的哪几条 quad 族）未逐条展开——
  只确认它由 `kcblrqc_ineq_def` 合取支推出（KCBLRQC.vhl:622-630）。
- C549* 族与 `lpIneqStatement_089` 的粘合难度未评估（`atan1-fastpath`
  排队项与其相关）。
- 三行 lp_main-only 型（(2,2,0)/(0,3,0)/(1,3,0)）的 `tausum_eq` Lean 对应物
  是否已在 §5a kit 中（`setOfFaceMeetingNode` 的 tau 和拆解）未逐条核实——
  不影响 BLOCKED 判定。

## 8. 时间与合规

- 墙钟：约 1.5 h（含 HOL 解剖、Lean 资产盘点、证书层核查），无编译
  （无需——判定全部由文本证据支撑，不依赖 RC 探针）。
- `grep -rn '^axiom [A-Za-z_]' lean/Kepler/` 未新增（本单零写入主仓）。
- 快照：本目录 `DELIVERY.md`（自含，无外部日志依赖）。
