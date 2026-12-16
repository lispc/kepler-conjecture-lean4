# DELIVERY — lane `la6-slice-w5` (LA6 slicing 下游收割)

## 1. 一句话结论

**`FACE_MAP_SLICING_HYP_TRANS_POINT` 已闭（LA6 own-sorry 25 → 24，标准三）**——它是
`PROVE_SLICING_FAN` 之后唯一无缺失外部件的直接下游，本轮以纯移植（无新私助件）按
HOL `local_lemmas1.hl:2443–2640` 的 DAG 收口；`UNIQUE_SIGMA_FAN` 侦察确认**树内已有
可复制的私有 Lean 证明**（ConformingAuto10），下一波 30–40 行即可补公版；
`DETERMINE_FV` 的缺口仅为 FACE_MAP 三件 + 一个非 import 闭包的 LA10 引理。

## 2. 闭件表

| 件名（LA6，语句逐字冻结） | 证明一句 | axioms |
|---|---|---|
| `FACE_MAP_SLICING_HYP_TRANS_POINT` (local_lemmas1.hl:2443) | `HS.faceMap = ffOfHyp`（`hHS.2.2.2`，不用仍 sorry 的 `ELMS_OF_HYPERMAP_HYP`）⟹ `hsub` 在面尾 `(w,ρw)∈FF` 经 `WEDGE_IN_FAN_LOFA_DETER`（取 `x=ρ⁻¹w`）给中点 `½v+½w∈wedge 0 w (ρw) x` ⟹ `AZIM_EQ_ALT` 把 `azim 0 w ρw v` 归到中点，`AZIM_CYCLE_PROPERTIES` 的最小性排除 `x`、`CROSS_PAIR_NOT_IN_FF`（对 `(w,v)`）排除 `ρw`，故 `ρw` 的 cycle 后继 = `v` ⟹ `AZIM_CYCLE_EQ_SIGMA_FAN` + `SIG_AND_INVERSE1_SIG` + `IVS_AZIM_EQ_INVERSE_SIGMA_FAN` 三连收口。 | `[propext, Classical.choice, Quot.sound]` |

基线：`lean/Kepler/Text/LocalAuto6.lean` @ 开工 HEAD `c595631f`（收工 HEAD `cbfad0c`；
该文件在这两个 HEAD 的 blob 逐字节相同，sha256 均为
`7ee0990471eba37ef5cedea467deadf9fb13d71353d30fa64621623701d0c522`）。
`Work.lean` sha256 = `67c52931f5783a04727915fbf474b3816d29854d5afb3ecac299099a19a8f19d`。

## 3. `FACE_MAP_SLICING_HYP_TRANS_POINT` 的移植结构与新增私助件

### 3.1 结构（HOL 锚 `local_lemmas1.hl:2443–2640`，198 行）

1. **切片 fan**：`hFAN' := PROVE_SLICING_FAN h hv hw hvw hcol hsub`（w4 产物）。
2. **faceMap 读法**：`hface := hHS.2.2.2`，把 `HS.faceMap` 换成 `ffOfHyp_p2 0 V (E∪{{v,w}})`；
   对角 dart `(v,w)` 的 membership 用 `IN_DARTS_EXTENSION`（先 `Set.union_comm`，新边在
   `{{v,w}}` 侧）；`unfold ffOfHyp_p2` + `if_pos` 后只剩 `ivsAzimCycle` 目标。
3. **p2→p3 桥**：`ivsAzimCycle_p2 (EE_p2 …) = ivsAzimCycle_p3 (EE_p3 …)` 与
   `EE_p2 = EE_p3` 均为 `rfl`（两套定义体重逐字相同），一次 `rw [show … from rfl]` 进入
   LA3 引理的世界。
4. **ρ 前驱 `x`**：`LOFA_IMAGE_RHO_NODE_IDE` 给 `x∈V, ρx=w`；`LOCAL_FAN_IMP_NOT_SEMI_IDE`
   给 `ρw ≠ x`；`LOFA_IMP_EE_TWO_ELMS (vv:=x)` 给 `EE w E = {ρw,x}`；`EE_UNION` +
   `EE_SING_SING`（`Set.pair_comm` 换向）给 `EE w (E∪{{v,w}}) = {v,x,ρw}`。
5. **切片楔**：`hsub (w,ρw) hrho_dart` + `WEDGE_IN_FAN_LOFA_DETER (v:=x)` 把
   `affGt {0}{v,w}` 搬到 `wedge 0 w (ρw) x`；中点 `½v+½w ∈ affGt {0}{v,w}` 由 w4 私助件
   `sliceW4_affGtPairOfSums` 给（`FAN_IMP_V_DIFF` 供 `0≠v, 0≠w`）。
6. **方位角归约**：`wedge` 成员拆出 `¬Collinear3 0 w ½v+½w`、`0<azim 0 w ρw 中点`、
   `azim 0 w ρw 中点 < azim 0 w ρw x`；中点同时由 `COLL_AFF_GT_2_1 0 w v` 证入
   `affGt {0,w}{v}`，`azim_eq_azim_iff_alt` 得 `azim 0 w ρw 中点 = azim 0 w ρw v`。
7. **cycle 后继 = v**：`AZIM_CYCLE_PROPERTIES`（非真子集由 `ρw≠x`，有限性由
   `FAN_IMP_FINITE_EE`）在 `p=ρw` 的最小性取 `q=v`（`v∈W`；`v≠ρw` 由
   `CROSS_PAIR_NOT_IN_FF` 的 `(w,v)` 实例得到，需先把 `hsub` 的 `{v,w}` 换向成 `{w,v}`）；
   若 cycle 后继 = `x` 则与 `azim … v < azim … x` 矛盾，故 = `v`。
8. **三连**：`AZIM_CYCLE_EQ_SIGMA_FAN`（取 `u=ρw`，`ρw∈setOfEdge` 由
   `FAN_IMP_EE_EQ_SET_OF_EDGE`）得 `sigmaFan w (ρw) = azimCycle`；再 `SIG_AND_INVERSE1_SIG`
   （`{w,ρw}∈E` 由 `LOCAL_RHO_NODE_PAIR_E`）得 `inverse1SigmaFan w v = ρw`；
   `IVS_AZIM_EQ_INVERSE_SIGMA_FAN` 把目标 `ivsAzimCycle` 化为 `inverse1SigmaFan`，收口。

### 3.2 新增私助件

**零个**。全部复用：w4 私助件 `sliceW4_affGtPairOfSums`（同文件，private 可见）+
`COLL_AFF_GT_2_1`（公开）+ 既有 LA2/3/5/6 引理。kit 只有目标定理的证明体（146 行）。

### 3.3 有意绕开的坑

- **不消费** `ELMS_OF_HYPERMAP_HYP`（LA3 该件仍是 sorry）：`IsHyp_p2` 直接给四个分量，
  取 `.2.2.2` 即可。
- **不消费** `LOFA_IMP_V_DIFF`（全树无此 Lean 名）：用 `localFan_p2` 内的 `FAN 0 V E`
  投影 + `FAN_IMP_V_DIFF`。
- 未使用 `LOCAL_FAN_IN_FF_NOT_COLLINEAR` 的 `Collinear3` 期望型（w4 心跳坑）；
  非共线假设全部保持 `¬ Collinear ℝ {0,·,·}` 形态，仅在 `AZIM_EQ_ALT` 参数位发生
  defeq 展开。
- `obtain := h` 前先 `have hkeep := h`（w4 坑）。

## 4. `UNIQUE_SIGMA_FAN` 侦察工单（FACE_MAP_AT_TURNING_DART 的硬闸）

- **HOL 出处/量级**：`reference/flyspeck/text_formalization/fan/fan.hl:742–785`
  （44 行，含内嵌 `th` 引理；仓库内另有注释引作 fan.hl:2107）。
  `FACE_MAP_AT_TURNING_DART` 本体 `local_lemmas1.hl:2233–2421`（**189 行**，非 210）。
- **HOL 语句**：`¬(set_of_edge v V E = {u}) ∧ FAN ∧ u∈set_of_edge ∧ w∈set_of_edge ∧
  w≠u ∧ (∀w1∈set_of_edge, w1≠u → azim x v u w ≤ azim x v u w1) ⟹ sigma_fan x V E v u = w`。
- **依赖（Lean 侧全部已证）**：`unique1_point_fan`（Fan.lean:353）、`SIGMA_FAN`
  （Fan.lean:317）、`properties_of_setOfEdge_fan`（Fan.lean:334）、
  `unique_azim_point_fan`（Fan.lean:463）、`azim_eq_azim_iff`（AZIM_EQ，Geom/AzimLemmas）。
- **树上已有 Lean 证明（关键发现）**：`private theorem unique_sigma_fan`
  @ `lean/Kepler/Text/ConformingAuto10.lean:334–361`，**已证无 sorry**，签名
  `(hfan : FAN x V E) (hw : {v,w}∈E) (hw1 : w1∈setOfEdge v V E) (hw1w : w1≠w)
  (hmin) : sigmaFan x V E v w = w1`。与 HOL 仅差假设包装：`w∈setOfEdge` ↔ `{v,w}∈E`
  （`properties_of_setOfEdge_fan`），非单点 `¬(setOfEdge={u})` 由 `hw1∈setOfEdge`、
  `hw1≠w` 直接推出。**但 private 且 ConformingAuto10 不在 LA6 import 闭包内**，不可直接消费。
- **port 路径（推荐）**：把该 28 行证明复刻为 **`Fan.lean` 的公版 `UNIQUE_SIGMA_FAN`**
  （Fan.lean 是叶文件，已被 LA2/3/5/6 全部导入，且 SIGMA_FAN/unique_azim_point_fan 的
  家）；或在 LA6 内放 private 副本。约 **30–40 行**，无新 import、无新数学。
- **补齐后 FACE_MAP_AT_TURNING_DART 的剩余缺口**：仅 `LOFA_IMP_V_DIFF`（3 行，
  `FAN_IMP_V_DIFF` 即可）与 `LOCAL_FAN_IMP_FAN`（`localFan_p2` 投影，1 行）；
  `ELMS_OF_HYPERMAP_HYP` 同样可用 `hHS` 分量绕过。其余 20+ 外部件（`DETER_RHO_NODE`、
  `LOCAL_FAN_IMP_IN_V`、`LOFA_IMP_EE_TWO_ELMS`、`LOFA_CARD_EE_V_1`、
  `AZIM_CYCLE_TWO_POINT_SET`、`sum4_azim_fan`、`AZIM_POS_IMP_SUM_2PI`、`AZIM_RANGE`、
  `AZIM_EQ_ALT`、`COLL_AFF_GT_2_1`、`CROSS_PAIR_NOT_IN_FF`、`WEDGE_IN_FAN_LOFA_DETER`
  等）**全部已证**。判定：**可就地 port，下一波高 ROI 单件**（189 HOL 行，
  预计 250–350 Lean 行）。

## 5. `DETERMINE_FV` 缺口侦察

- HOL `local_lemmas1.hl:2672–3055` = **384 行**（含语句；w4 记 405 略高）。
- **上游硬缺口**：`FACE_MAP_AT_TURNING_DART`（需 `UNIQUE_SIGMA_FAN`，见 §4）与
  `FACE_MAP_AT_TURNING_DART1`（依赖前者）；`FACE_MAP_SLICING_HYP_TRANS_POINT` 本轮已闭 ✓。
- **其余依赖全部在 import 闭包内且已证**：`LOCAL_FAN_ORBIT_MAP_V`、
  `LOOP_SET_DETER_FIRTS_ELMS`(LA5:5687)、`LOCAL_FAN_ITER_RHO_NODE_IN_V`(LA5:1238)、
  `lemma_in_orbit_iter`(LA5:5697)、`LOCAL_RHO_NODE_PAIR_E`(LA6:1037)、
  `LOFA_IMP_DIS_ELMS23`(LA5:7256)、`LOCAL_FAN_ORBIT_MAP_VITERFF`(LA6:2313)、
  `CARD_IS_LEAST_CYCLE`(LA6:2336)、`LOCAL_FAN_IN_FF_IN_ORD_PAIRS2`(LA5:6429)、
  `IN_DARTS_EXTENSION`(LA6:1030)、`LOCAL_FAN_RHO_NODE_PROS2`(LA5:1044)、
  `FACE_MAP_ADD_SET2_EQ`(LA6:1989)、`LOCAL_FACE_MAP_RHO_NODE1`(LA6:2030)、
  `IN_ORBIT_MAP_IMP_F_Y`(LA3:354)、`POWER_TO_ITER`(LA3:335)。
- **唯一非闭包外部件**：`ITER_CYCLIC_ORBIT` 仅在 `LocalAuto10.lean:355`。LA10 只 import
  LA3/Polytope/Fan/Mathlib、**不 import LA6**，故 LA6 可安全 `import Kepler.Text.LocalAuto10`
  （无环）；或就地用 `orbit_cyclic`（Hypermap.lean:1102，已在闭包）内联 4 行。
- **平凡项**：`LOCAL_FAN_IMP_FAN`=投影；`LOFA_IMP_V_DIFF`=`FAN_IMP_V_DIFF`；
  `Hypermap.lemma_in_subset` 是集合论平凡项（Hypermap.lean 已注明跳过）。
- **结论**：DETERMINE_FV 不是缺失数学，而是 **FACE_MAP 三件（尤其 UNIQUE_SIGMA_FAN）
  之后的纯移植**；量级 384 HOL 行 → 预计 400–600 Lean 行，中高风险来自
  `face_map` 迭代 + 周期计数的分支交织。

## 6. kit 删除面核对

`kit.diff`（`a/lean/Kepler/Text/LocalAuto6.lean` → `b/...`）删除行**恰 2 行**：

```
-    HS.faceMap (v, w) = (w, rhoNode1_p2 FF w) :=     -- 语句尾，改为 := by
-  sorry                                               -- 被闭件 sorry 行
```

新增 146 行（全部为证明体，无 `sorry`、无新声明）。该件 statement 的假设与结论逐字未动；
diff hunk 仅 `@@ -2294,8 +2294,152 @@`，只覆盖该定理尾部。
**未动** `WEDGE_IN_FAN_LOFA_DETER`（其上一件，w4 后的现状）与其它任何定理。

## 7. 预算自报

- 工具调用 ≈ 75 / 120；墙钟 ≈ 20 min / 3 h（00:01 → 00:20）。
- 编译 6 次（baseline + 4 次收敛 + 1 次 axioms probe），全部 standalone
  `nice -n 19 lake env lean`，并发 1；未用 `lake build` / `auto_gate.sh` / 官方地图仪器。
- 2-strike：目标件非首轮收敛（3 处机械错误：p3 重写过度、`hsub` 换向、漏 `IVS` 改写），
  第 4 次编译 RC=0；未触发 2-strike 止损。
- 基线编译 7.2 s / 25 sorry；收工编译 6.9 s / 24 sorry（新增证明未显著拖慢）。

## 8. 风险

1. **主仓 LA6 正被 la14-azimcond-w11 并发改写**（工作树已有 `import Kepler.Text.ConicCapVolume`
   + `AZIM_COND_FOR_COPLANAR` 区的 212 行新私助件，且 LA2 也在改）。我们的 hunk 在 2298 行、
   与其插入点（~2674）不重叠；收工 `git apply --check -p1` 在工作树上 **PASS**（见 Evidence），
   且 kit 已对 pristine base blob 全量 apply 验证。
2. 主仓 HEAD 飞行推进 `c595631f → cbfad0c`；LocalAuto6 blob 两处相同（sha 7ee0990），
   kit base 有效。
3. 证明第 3 步依赖 `EE_p2/EE_p3`、`ivsAzimCycle_p2/_p3` 的 **definitional equality**（两处
   `rfl`/`change`）。若后续 AzimBridge 去重把 p2 别名改成非 rfl，这 2 处需要重跑。
4. 复用 w4 私助件 `sliceW4_affGtPairOfSums`——若 w4 的 kit 在上游被回滚/重排，需把该
   私助件随迁（同文件、无外部依赖）。
5. `FACE_MAP_AT_TURNING_DART` 的 UNIQUE_SIGMA_FAN 复刻自 ConformingAuto10 的 private 证明，
   若该文件后续被重构，需重新对齐签名（内容仍是 30–40 行）。
