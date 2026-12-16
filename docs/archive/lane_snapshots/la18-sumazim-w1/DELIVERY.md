# DELIVERY — lane la18-sumazim-w1

## 1. 一句话结论

LA18 的 `SUM_AZIM_EQ_ANGLE_LE4_FUN_p18` 已闭环：statement 逐字冻结，`#print axioms` 恰为
`[propext, Classical.choice, Quot.sound]`，全文件 standalone `lake env lean` 通过（exit 0）。
`AURSIPD_p18` 未能闭（侦察见 §4）。

## 2. 关系判定与桥/证路线

- LA35 `SUM_AZIM_EQ_ANGLE_LE4_p35`（LocalAuto35:18316，20 行体）是 `_FUN_p18` 在
  `ff := fun e => rhoFun ‖e.1‖` 的特例，且 LA35 的 sum/transport 辅助件全部是 `private`
  （`vvInjAux/vvOrbit/vvInangleEq/setSum_Iio/setSum_FF/sum_shift`，LA35:993-18290），
  无法从外部引用。**判定：不能逐字桥，采用本地证**。
- `_FUN_p18` 是任意 `ff : V3 → ℝ` 的强形式（HOL `SUM_AZIM_EQ_ANGLE_LE4_FUN` 的 `ff` 为自由变元，
  AURSIPD.hl:100-197；特例不能推出全称），并且使用 `_p18` 渲染
  `rhoNode1_p18` / `azimInFan_p18`（azimCycle 版而非 LA35 的 sigmaFan 版）。
- 证路线（新增 443 行，删 8 行）：
  1. `hper`/`hinj`/orbit：`BBsV39.2.1` + 公共 LA35 定理 `VV_INJ_p35`、
     `VV_SUC_EQ_RHO_NODE_PRIME_p35`（经 LA18→LA27→LA35 import 锥，axioms 已验干净）；
  2. 逐点恒等式 `interiorAngle1 0 FF (vv i) = azimInFan_p18 (vv i, vv (i+1)) E`
     (`la18sz_vvInangleEq`)：复制 LA35 私有 kit 并重渲染到 `azimCycle_p18`——两点邻居集上
     `azimCycle` epsilon 唯一性直接可证（`hsucc`），绕过 LA35 的 sigmaFan 路线；
  3. `setSum` 折叠/重排：`la18sz_setSum_Iio` / `la18sz_setSum_FF` / `la18sz_sum_shift`
     （LA35 同名私有件重证，仅依赖公共 `periodic_mod_eq_p23` / `range_periodic_image_p23`）；
  4. 组装：`hL`（orbit + 逐点恒等式）、`hR`（dart 集折叠）、`sum_shift`。
- 未消费任何仍 sorry 的件：`#print axioms` 直接验证（见 Evidence.md §5）。

## 3. 闭件表

| 闭件 | 文件位置 | 证明行数 | axioms |
|---|---|---|---|
| `SUM_AZIM_EQ_ANGLE_LE4_FUN_p18` | `lean/Kepler/Text/LocalAuto18.lean`（Work.lean:1885-1927） | 40（+ 私有 kit 约 400 行） | `[propext, Classical.choice, Quot.sound]` |

## 4. AURSIPD_p18 是否闭

**否**（只侦察，未改 statement）。原因（均为实测）：

- HOL 证明 AURSIPD.hl:218-1850（约 1630 行）是嵌套案例分析（全 str / 恰一例外 /
  恰两例外 / ≥3 例外），核心解析输入是 `JKQEWGV1`（`taustar < 0 ⇒ solLocal < π`）；
  Lean 侧 `JKQEWGV1_p23`（LA23，经 LA27 在 import 锥内）已验 **干净**
  （`[propext, Classical.choice, Quot.sound]`），这一项不是阻塞。
- 阻塞在几何链中段：HOL 需要 `BBS_IMP_CONVEX_LOCAL_FAN` → `CVLF_LF_F` → `LocalFan`，
  进而 `PROPERTIES_GENERIC`/`KY_COPLANAR_3` 的共面级联（连续顶点共面，AURSIPD.hl:560-700）。
  该件目前只在 **LA34（在飞车道，任务书明示 la34-taUSTAR 在飞）**；LA18 import 锥内没有，
  且 `MMS_IMP_BBS` 在 LA28（不在锥内）。在本车道纪律（禁消费 sorry、不依赖在飞车道、
  预算 120 调用）下不可闭。
- 结论：`AURSIPD_p18` 维持 sorry；`SUM_AZIM_EQ_ANGLE_LE4_FUN_p18` 已从它的前置面消失。

## 5. LA18 余面侦察

闭环后 LA18 仍有 12 个 sorry（原 13，本车道删除 1 个）：

- Section B（IUNBUIG 塔，11 个）：`ARCV_ADD_AFF_GE_p18`、`coplanar_delta_y_zero_p18`、
  `planar_deform_dist_p18`、`deform_pent_exists_p18`、`EGHNAVX_COLL_SCS_p18`、
  `EGHNAVX_SCS_p18`、`coplanar_cross_reduction_p18`、`azim_dih_y_p18`、
  `azim5_reduction_p18`、`L13_LEMMA_p18`、`IUNBUIG_p18`；
- Section C（1 个）：`AURSIPD_p18`（见 §4）。
- Section A（WJSCPRO）与 Section D（CNICGSF）当前无 `sorry` 行。

## 6. kit 删除面核对

`kit.diff` 删除行共 8 行（不含 `---` 头），全部为允许面：

1. 文件头 FILE MAP 过时行 `SUM_AZIM... , AURSIPD_p18 (sorry).`（改为已证状态）；
2-4. 目标 theorem 上方的过时 docstring 3 行（原文含 "Giant;"，措辞更新）；
5. 被闭件的 `  sorry` 行；
6-8. 被闭件的 3 行 `-- DISCHARGES:` 过时注释。

无 statement 改动：`theorem SUM_AZIM_EQ_ANGLE_LE4_FUN_p18 ... :=` 的签名+结论段与 base
逐字节相同（Evidence.md §3）。`git apply --check -p1` 在 HEAD f2ce85cc 工作树通过。

## 7. 预算自报

- 工具调用：约 50 次（含 6 次 standalone `lake env lean` 全文件编译：1 baseline + 3 迭代 +
  1 final + 1 evidence）；无 `lake build`、无 auto_gate、无官方地图仪器。
- 墙钟：约 1.5 小时。
- 并发：始终 1 个 lean 进程（≤3 限制内）。

## 8. 风险

- 飞行 HEAD：开工 base `f51ed20b`，收工 current `f2ce85cc`；`git diff f51ed20b HEAD --
  lean/Kepler/Text/LocalAuto18.lean` 为空（LA18 无人动），kit 在 current 工作树 apply-check 通过。
- 依赖面：本件只消费 LA1/LA23/LA35 的**公共**件，均 `#print axioms` 干净；LA34/LA28 的
  飞行变更不影响本件。
- 语义风险：`_FUN_p18` 的 `ff` 在 HOL 光文件中为自由变元；本证明对任意 `ff` 成立，
  强于 LA35 特例，无 statement 弱化。
