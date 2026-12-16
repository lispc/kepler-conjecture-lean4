# DELIVERY — lane `la6-slice-w4` (LA6 slicing 主链总闸)

## 1. 一句话结论

**`PROVE_SLICING_FAN` 已闭（LA6 own-sorry 27 → 25，标准三）**，并顺势收割其直接下游
`LOFA_HYP_UNION_CARD_GT2`（同为标准三）；其余 19 个 slicing 链件的精确缺口已按 HOL
依赖 DAG 逐条列于 §5（全部被 4 个深水件或缺失移植件挡死，非本轮可闭）。

## 2. 闭件表

| 件名（LA6，语句逐字冻结） | 证明一句 | axioms |
|---|---|---|
| `PROVE_SLICING_FAN` (local_lemmas1.hl:1378) | FAN 六分量：五分量直迁自 `FAN 0 V E`（fan6 新边用 `hcol`，Graph 用 `hvw`）；fan7 归约为「旧 fan7 + 新边锥支」，新边锥支 = 对角自交 / 旧边（`e2 ∈ E`，开锥-旧边锥楔排除 + 边界射线 + 单点射线排除）/ 单点三分。 | `[propext, Classical.choice, Quot.sound]` |
| `LOFA_HYP_UNION_CARD_GT2` (local_lemmas1.hl:1868) | `rho v ≠ w`（由已证 `CROSS_PAIR_NOT_IN_FF` 直接取得，替代 HOL 的楔矛盾支）⟹ 增广 faceMap 在 `(v,rho v)` 上 = `(rho v, rho(rho v))`（`FACE_MAP_ADD_SET2_EQ` + `LOCAL_FACE_MAP_RHO_NODE1`）⟹ 三个互异 dart 落在 `fv` ⟹ `3 ≤ fv.ncard`。 | `[propext, Classical.choice, Quot.sound]` |

基线：`lean/Kepler/Text/LocalAuto6.lean` @ HEAD `e9d847fa`（收工 HEAD `5fe9b91f`；
该文件在两 HEAD 间未变，`git diff HEAD -- lean/Kepler/Text/LocalAuto6.lean` 为空，
base sha256 = `329565f4ca2707112b1e42ec64a49d09d8062929c178b96402ac82fdee791088`）。

## 3. `PROVE_SLICING_FAN` 的证明结构与新增私助件

### 3.1 结构（HOL 锚 `local_lemmas1.hl:1378–1846`）

`FAN 0 V (E ∪ {{v,w}})` = `(⋃₀ ⊆ V) ∧ Graph ∧ fan1 ∧ fan2 ∧ fan6 ∧ fan7`：

1. **⋃₀ ⊆ V**：旧边走 `hFAN.1`；新边 `{v,w}` 两端 `hv/hw`。
2. **Graph**：旧边走 `hFAN.2.1`；新边 `ncard {v,w} = 2`（`SET2_HAS_SIZE2` + `hvw`）。
3. **fan1 / fan2**：与边集无关，直迁。
4. **fan6**：新边 `¬ Collinear ℝ (insert 0 {v,w})` = `hcol v w`（`w ∈ V \ {v}`）。
5. **fan7**：`sliceW4_fan7Augment` 把 `E ∪ {{v,w}}` 的 fan7 归约为旧 `fan7 0 V E`
   + 新边锥支 `sliceW4_fan7New`（HOL 的 4-way `TAUT` 拆分）。
6. **新边锥支**（`sliceW4_fan7New`，对 `e2 ∈ (E ∪ {{v,w}}) ∪ singletons`）三分：
   - `e2 = {v,w}`：`Set.inter_self` 直出；
   - `e2 ∈ E`：`sliceW4_fan7NewEdge`（含 `v,w` 双含 ⟹ `e2 = {v,w}`（Graph 两元素）自交、
     含一 `Hit`、皆不含 `Disj`）；
   - `e2 = {u}`：`u ∈ {v,w}` 纯锥代数；`u ∉ {v,w}` 用 `sliceW4_fan7AugSingleton`
     （`u = c•v / c•w` 由 `hcol` 非共线排除，双正系数由面尾射线排除）。

### 3.2 核心几何（HOL 的 half-circle 分析，全部在 `_p2` 世界新证）

- **`sliceW4_openConeMissEdge`**（`e2 ∈ E` 的闭锥 ∩ 对角开锥 ⊆ {0}）：
  面尾 dart `(y, rhoNode1_p2 FF y) ∈ FF`（`LOCAL_FAN_RHO_NODE_PROS2`，免 HOL 的
  `tailOfEdge`/`Dih2k` 覆盖论证）⟹ `hsub` 给切片楔
  `wedge 0 y db (azimCycle_p2 (EE_p2 y E) 0 y db)`（`wedgeInFanGt_p2` 两邻点展开，
  `1 < ncard` 由 `LOFA_CARD_EE_V_1` 免费得到，即 HOL 的 `hEE2`）⟹ 方位角的
  射线-轴平移不变（`sliceW4_azimConeRay` + `sliceW4_azimSpecRayShift`，HOL `AZIM_EQ` 机制）
  把 `x` 的方位归到 `y'` 的方位 ⟹ `y' ∈ {db, c2}` 两支分别撞 `0 < azim` 与 `azim < 上界`。
  边界支（`s = 0` 或 `t = 0`）用正缩放把边端点搬进对角开锥，撞面尾射线排除。
- **`sliceW4_noRayOfFaceTail`**：面尾 dart 的楔以 `u` 为轴 ⟹ `u ∉ affGt {0}{v,w}`
  （`wedge` 的共线支）。
- **`sliceW4_fan7AugSingleton`**：单点 `{u}` 的锥分配律；RHS 塌缩为 `{0}`，LHS 射线归位
  由 `hcol`（`u = c•v` / `c•w`）与面尾射线排除（双正系数）两支合围。

### 3.3 新增私助件（25 件，全部 `private`，无新 sorry）

锥代数（11）：`sliceW4_affGePairRender` · `sliceW4_affGtPairRender` ·
`sliceW4_affGtPairOfSums` · `sliceW4_affGeOneRender` · `sliceW4_memConePair` ·
`sliceW4_zeroMemConePair` · `sliceW4_memConeOne` · `sliceW4_zeroMemConeOne` ·
`sliceW4_affGeEmptySet` · `sliceW4_coneOneSubsetConePair` · `sliceW4_coneOneOfSmul`

几何/楔（7）：`sliceW4_edgePairElms` · `sliceW4_zeroConeEdge` ·
`sliceW4_wedgeUnpackPair` · `sliceW4_azimCyclePair` · `sliceW4_azimSpecRayShift` ·
`sliceW4_azimConeRay` · `sliceW4_noRayOfFaceTail`

fan7 装配（7）：`sliceW4_openConeMissEdge` · `sliceW4_fan7NewEdgeHit` ·
`sliceW4_fan7NewEdgeDisj` · `sliceW4_fan7NewEdge` · `sliceW4_fan7AugSingleton` ·
`sliceW4_fan7Augment` · `sliceW4_fan7New`

### 3.4 与 p35 世界既有证明的关系（诚实记账）

`LocalAuto35` 有同一内容的 `crFan7NewEdge_p35` / `crFan7New_p35` / `crFanAug_p35`，
但它们是 `private`（不可 import），且绑定 `ConvexLocalFan` + 显式 `hEE2` + p35 私有
helper（`tailOfEdge_p35`、`noRayOfFaceTail_p35`、`pmSameRayKill_p35` 等）。本轮在 `_p2`
世界重证并**简化**了三处：
- `hEE2` 由 `LOFA_CARD_EE_V_1`（local fan 的两正则性）免费取得，无需假设；
- 面尾 dart 由 `LOCAL_FAN_RHO_NODE_PROS2` 直供，免 `tailOfEdge`/`Dih2k` 覆盖；
- `pmSameRayKill_p35`（用旧 fan7 打 `cone{u}`）整体替换为 `hcol` 非共线（更短更强）。
另：`rho v ≠ w` 直接消费已证 `CROSS_PAIR_NOT_IN_FF`（sweep 波产物），替代 HOL 的
`AFF_GE_MONO_TRANS + AFF_GE_WEDGE_DISJOINTION + AFF_GT_1_2` 楔矛盾支（~100 行）。

## 4. 施工/纪律核对

- 施工在 `/tmp/la6-slice-w4/`（`Work.lean` = 基线拷贝 + 追加），**主仓零写入**：
  `git status` 中 `lean/Kepler/Text/LocalAuto6.lean` 无改动（其他车道在改
  LA12/LA20/LA26/LkgrquiKernel 等，与本车道无关）。
- 只用 standalone lean：`nice -n 19 lake env lean /tmp/la6-slice-w4/Work.lean`
  （并发 1，未用 `lake build`、未用 `auto_gate.sh`）。
- 无新 sorry、无 sorry 搬移：`grep -c "declaration uses .sorry"` 26 → 25
  （原 27 own sorry 中 2 件闭：27 → 25）。
- 被闭件 statement 逐字冻结（见 §6 删除面核对）。
- 未消费仍 sorry 的件：`PROVE_SLICING_FAN` 只消费 `LocalAuto2/3/5` 已证件与
  LocalAuto6 已证件（`CROSS_PAIR_NOT_IN_FF`、`FACE_MAP_ADD_SET2_EQ`、
  `LOCAL_FACE_MAP_RHO_NODE1`）；未触碰 `AZIM_COND_FOR_COPLANAR` 与分析巨人。

## 5. 未闭链件的逐条缺口（HOL 依赖 DAG，实测）

本轮已闭：`PROVE_SLICING_FAN` ✓、`LOFA_HYP_UNION_CARD_GT2` ✓。

| 件（LA6） | HOL 行数 | 缺口（精确） |
|---|---|---|
| `FACE_MAP_AT_TURNING_DART` (:2233) | 210 | 需缺失移植 **`UNIQUE_SIGMA_FAN`**（fan.hl sigma 唯一性，全树无 Lean 版）+ `LOFA_IMP_V_DIFF`（≈`FAN_IMP_V_DIFF` 一行）；其余外部件在 LA3/LA5 均已有。 |
| `FACE_MAP_SLICING_HYP_TRANS_POINT` (:2443) | 198 | **无缺失件**（`AZIM_CYCLE_EQ_SIGMA_FAN`/`AZIM_CYCLE_PROPERTIES`/`SIG_AND_INVERSE1_SIG`/`IVS_AZIM_EQ_INVERSE_SIGMA_FAN`/`FAN_IMP_EE_EQ_SET_OF_EDGE` 均在 LA3；`LOCAL_FAN_IMP_NOT_SEMI_IDE`/`LOFA_IMAGE_RHO_NODE_IDE` 在 LA5）——纯 198 行移植，是下一波最高 ROI 单件。 |
| `FACE_MAP_AT_TURNING_DART1` (:2641) | 31 | 依赖上一行的 `FACE_MAP_AT_TURNING_DART`。 |
| `DETERMINE_FV` (:2672) | 405 | 依赖三件 `FACE_MAP_*`（上三行）；本体是 ff-轨道刻画。 |
| `HAFL_CIRCLE_FORM_LOCAL_FAN` (:3077) | 665 | 依赖 `DETERMINE_FV` + `LOFA_HYP_UNION_CARD_GT2`（已闭）+ `PROVE_SLICING_FAN`（已闭）+ 缺失件 `IMP_FAN_V_PRIME_E_PRIME`（WRGCVDR，未移植）+ `LOCALIZE_PRESERVE_FACE` 的 dih2k 转移。 |
| `HAFL_CIRCLE_FORM_LOCAL_FAN2` (:3742) | 26 | 依赖 HAFL。 |
| `POINTS_IN_HAFL_CIRCLE` (:3894) | 79 | 依赖 `DETERMINE_FV`（405 行深水）。 |
| `COVEX_OF_LOFA_HALF_CIRCLE` (:3973) | 677 | 依赖 `POINTS_IN_HAFL_CIRCLE` + `DETERMINE_FV` + `HAFL`。 |
| `COVEX_OF_LOFA_HALF_CIRCLE2` (:4650) | 21 | 依赖 COVEX。 |
| `CONDS_IN_V_PRIME_NUM` (:4759) | 57 | 依赖 `POINTS_IN_HAFL_CIRCLE`（`DIFFERENCE_IMP_LT_CARDV`/`LT_CARD_MONO_LOFA` 已证）。 |
| `CONDS_IN_V_PRIME_NUM2` (:4816) | 119 | 依赖 `POINTS_IN_HAFL_CIRCLE` + `CONDS_IN_V_PRIME_NUM` + `CARD_V_TWO_HAFL_CIRCLE`（已证）。 |
| `DETERMINE_FV2` (:4935) | 53 | 依赖 `DETERMINE_FV`。 |
| `INTERIOR_ANGLE_LEM_SLICING_FAN` (:4988) | 133 | 依赖 `DETERMINE_FV2` + `HAFL2` + `CARD_V_TWO_HAFL_CIRCLE`。 |
| `INTERIOR_ANGLE_LEM_SLICING_FAN2` (:5121) | 27 | 依赖上一行。 |
| `INTERIOR_AGL_EQ` (:5148) | 64 | 依赖 `DETERMINE_FV2` + `HAFL`。 |
| `SUM_INTERIOR_AGL_LEMMA` (:5212) | 368 | 依赖 6 件上游（POINTS/CONDS×2/DETERMINE_FV2/IAL2/INTERIOR_AGL_EQ/HAFL2/CARD_V）。 |
| `THE_SLICING_INTO_2_LEMMA` (:5580) | 29 | 依赖 `COVEX_OF_LOFA_HALF_CIRCLE2` + `SUM_INTERIOR_AGL_LEMMA`。 |
| `PROVE_THE_SLICE_ASSUMPTION` (:5647) | 320 | **仍被 `AZIM_COND_FOR_COPLANAR` 挡**（该件依赖两个不在 import 闭包内的 HOL 引理，见任务书；本轮未碰）。 |
| `EJRCFJD` (:5967) | 633 | 依赖 `THE_SLICING_INTO_2_LEMMA` + `PROVE_THE_SLICE_ASSUMPTION`。 |

结论：`PROVE_SLICING_FAN` 闭后，**唯一无缺失外部件、纯移植即可推进的直接下游是
`FACE_MAP_SLICING_HYP_TRANS_POINT`（198 行）**，其后 `FACE_MAP_AT_TURNING_DART` 需先补
`UNIQUE_SIGMA_FAN`；其余全部串在 `DETERMINE_FV`(405) → `HAFL`(665) → `POINTS`(79) →
`COVEX`(677) 深水链上。任务书列出的 `POINTS_IN_HAFL_CIRCLE` / `COVEX_*` /
`CONDS_*` / `DETERMINE_FV2` / `INTERIOR_*` / `SUM_*` / `THE_SLICING_*` /
`PROVE_THE_SLICE_ASSUMPTION` **本轮均不可闭**（非「只差 PROVE_SLICING_FAN」）。

## 6. kit 删除面核对

`kit.diff`（`a/lean/Kepler/Text/LocalAuto6.lean` → `b/...`）删除行恰 4 行：

```
-    FAN 0 V (E ∪ {{v, w}}) :=        -- PROVE_SLICING_FAN 语句尾（改为 := by）
-  sorry                              -- PROVE_SLICING_FAN 的 sorry
-    2 < fv.ncard :=                   -- LOFA_HYP_UNION_CARD_GT2 语句尾（改为 := by）
-  sorry                              -- LOFA_HYP_UNION_CARD_GT2 的 sorry
```

即只有「被闭件 sorry 行 + 其 `:=` 改写」，无其他删除/搬移；新增 1007 行（25 私助件 +
2 件证明）。两件 statement 的假设与结论逐字未动（diff 中对应行仅为 `:=` → `:= by`）。

## 7. 预算自报

- 工具调用 ≈ 88 / 120；墙钟 ≈ 2h20m / 3h；并发 1（standalone lean）。
- 编译：`Work.lean` 2985 行，`EXIT=0`，0 error，`declaration uses sorry` 25（own sorry
  27 → 25），单次全文件编译 ≈ 2.5–3 min（基线 ≈ 8 s，增量来自 25 件新证 + 大项）。
- 2-strike：`PROVE_SLICING_FAN` 首轮 3 次编译内收敛（无止损触发）；第二件 3 次编译收敛。

## 8. 风险

1. **证明依赖的 `hsub` 使用点**：只用面尾 dart `(x, rhoNode1_p2 FF x)`（`x ∈ V`）处的
   `hsub`，与 HOL 一致（HOL 亦经 `LOCAL_FAN_RHO_NODE_PROS2` 取面尾）；未使用 HOL 的
   `tailOfEdge`/Dih2k 覆盖，等价性由 `LOCAL_FAN_RHO_NODE_PROS2` 保证。
2. **`Kepler.Text.wedge` vs `Kepler.Geom.wedge`**：本文件内 `wedge` 解析为
   `Kepler.Text.wedge`（PackingAuto15，体逐字相同）；新证全部用文件内解析名，
   与 `wedgeInFanGt_p2` 的体一致，无跨副本混用。
3. **elaborator 坑（已绕开，供他车道参考）**：`LOCAL_FAN_IN_FF_NOT_COLLINEAR h hdFF`
   直接对 `¬ Collinear3 0 y ρy` 期望型使用会 5M heartbeat 确定性 isDefEq 烧穿
   （pair 投影 + `Collinear3` 展开）；改在 `¬ Collinear ℝ {0,y,ρy}` 形态下使用即净。
   另 `obtain ⟨...⟩ := h` 会清除 `h`，后续再用 `h` 需先 `have hkeep := h`。
4. **主仓飞行**：收工 HEAD `5fe9b91f`（LA12/LA20/LA26/LkgrquiKernel 等被他车道改动），
   `git apply --check -p1 kit.diff` 在收工树上 **PASS**（见 Evidence）。
