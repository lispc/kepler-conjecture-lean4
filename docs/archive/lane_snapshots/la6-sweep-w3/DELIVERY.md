# 车道 la6-sweep-w3 · LA6 清扫波交付

## 一句话结论

LA6（`lean/Kepler/Text/LocalAuto6.lean`）own-sorry **43 → 27**：本轮闭了 **16 件**，全部 standalone `lake env lean` 绿、`#print axioms` 恰 `[propext, Classical.choice, Quot.sound]`、未消费任何仍 sorry 的件；`kit.diff` 单文件 `git apply -p1` 可用（apply-check 通过，删除面仅 16 条 `sorry` 行 + 对应 `:=` → `:= by`）。

## 闭件表（16 件）

| # | 件名 | 证明一句 | axioms |
|---|------|----------|--------|
| 1 | `LOCAL_FAN_ORBIT_MAP_VITERFF` | `LOCAL_FAN_RHO_NODE_PROS.1` 作用在 `ρ^[n] v`（`LOCAL_FAN_ITER_RHO_NODE_IN_V`），`Function.iterate_succ_apply'` 收尾 | [propext, Classical.choice, Quot.sound] |
| 2 | `WEDGE_IN_FAN_LOFA_DETER` | `ρ v = w` ⇒ `(v,w) ∈ FF`，`ivs w = v`（ρ 在 V 上单射），`EE w E = {ρ w, v}`，`wedgeInFanGt` 展开后 `AZIM_CYCLE_TWO_POINT_SET` | 同上 |
| 3 | `FACE_MAP_ADD_SET2_EQ` | `faceMap = ffOfHyp`，`y ∉ {a,b}` ⇒ 并边不改变 `dartsOfHyp` 归属与 `EE y`；自对偶情形单独处理 | 同上 |
| 4 | `LOCAL_FACE_MAP_RHO_NODE1` | `ffOfHyp` 展开 → `DETER_RHO_NODE`（第一分量）+ `EE y E = {ρ y, x}` 上 `ivsAzimCycle` 的 ε 唯一性（`epsilonFixed`），非退化用 `SET2_HAS_SIZE2` | 同上 |
| 5 | `LOCAL_FAN_SIMPLE_HYP` | `IsHyp_p2` 逐分量 ⇒ `HS = HS'`（`Equiv.coe_fn_injective` + `Finset.ext`），`dih2k_p2` 转 `dih2k_p3` 用 `DIH2K_IMP_SIMPLE_HYPERMAP`；`FF.ncard ≠ 0` 由 `∃x∈darts` 得 | 同上 |
| 6 | `CONTINUOUS_FUN_DISTINCT_FINITE_SET` | `Set.Finite.induction_on`（先 `revert h1 h2`）+ 两步 ε 取 `min` | 同上 |
| 7 | `CONTINUOUS_ATREAL_INJ_PRESERVED` | 归纳同上；新增点与旧集合用件 6 分离，再 `min` | 同上 |
| 8 | `CONTINUOUS_ATREAL_DISTINCT_FINITE` | 归纳同上；新增点用 `CONTINUOUS_ATREAL_DISTINCT`，再 `min` | 同上 |
| 9 | `WEDGE_IN_FAN_LOFA_DETER2` | 件 2 在 `v := ivs v` 的直接实例（`LOCAL_FAN_RHO_NODE_IVS` + `LOCAL_FAN_IVS_IN_V`） | 同上 |
| 10 | `AFF_SUB_PLANE` | `plane_p2` 取出三见证，`P = affineSpan{3pts}` 后 `affineSpan_le.mpr hS` | 同上 |
| 11 | `CROSS_PAIR_NOT_IN_FF` | **不用** AFF_GE_WEDGE_DISJOINTION：中点 `p=½v+½w ∈ affGt{0}{v,w}`（内联 Affsign 三系数见证），`p ∈ affGe{0,v}{w}`（`mem_affGe_pair`），`AZIM_EQ_0_GE_ALT2` 给 `azim=0` 与 wedge 的 `0<azim` 矛盾 | 同上 |
| 12 | `AFF_GE_WEDGE_DISJOINTION` | 只用 `azim` 定义自带的退化分支（共线 ⇒ 0）+ `AZIM_EQ_0_GE_ALT2` / `azim_eq_zero_iff_alt` / `azim_eq_azim_iff_alt`；两分支对称 | 同上 |
| 13 | `AZIM_POS_IMP_CYCLIC_SET` | `0<azim` 逼出两向非共线；平行差 `p−q ∥ 轴` ⇒ 一端 ∈ `affGe` ⇒ `azim=0`（`AZIM_EQ_0_SYM2`）；交集空用 `collinear3_iff_mem_affineSpan` | 同上 |
| 14 | `DIJ_AFF_GE_PARTITION` | `mem_affGe_pair`/`AFF_GE22` 展开三系数；`t3=0` 走 `mem_affineSpan_pair_iff_exists_lineMap_eq`，`0<t3` 走 `affGt_pair_iff`；`u=v` 退化用 `mem_affGe_singleton` + 内联两点 Affsign 见证 | 同上 |
| 15 | `LUNAR_DEFORM_PRESERVE_NORM` | **无需球坐标**：ONB 下 `‖ΣAᵢeᵢ‖²=ΣAᵢ²`，再 `sin²+cos²` 恒等式（`ring_nf` + `linear_combination`；`nlinarith` 过不了） | 同上 |
| 16 | `NOT_COLL_ORTHONORMAL` | 显式 `u = normize((x·y)x − (x·x)y)`：非零 ⇔ 不共线（`collinear3_iff_smul`），模 1 内联证，正交由点积展开；仿射包成员走 `vectorSpan` + `direction_affineSpan` + `vadd_mem_of_mem_direction` | 同上 |

## 跳过清单（27 件，原因一句话）

| 件名 | 原因 |
|------|------|
| `ARCV_DETER_DIRECTION` | 分析巨人：需 HOL `Rogers.IN_PLANE_NOT_COLLINEAR` 型平面代数 + 三角恒等（未移植）。 |
| `ARCV_EQ_IMP_NORMIZE` | 依赖仍 sorry 的 `ARCV_DETER_DIRECTION`。 |
| `AZIM_AND_ARCV_EQ_IMP_PARA` | 分析巨人：azim/arcV 特征刻画（AzimSpec）联立，未移植的 HOL 三角路线。 |
| `LUNAR_DEFORM_INJ` | 需球坐标表示（azim/arcV 恢复角坐标）才能反演，属深分析。 |
| `PROVE_SLICING_FAN` | fan2/fan6/fan7 全量验证（HOL ~120 行，多处 `AFF_GE`/`AZIM_CYCLE` 分支），是本批 5 件的共同前置；预算内不可靠。 |
| `LOFA_HYP_UNION_CARD_GT2` | 依赖 `PROVE_SLICING_FAN`（取并边 FAN）+ 面基数估计。 |
| `FACE_MAP_AT_TURNING_DART` | 依赖 `PROVE_SLICING_FAN` + sigma/ivs 的 azim 次序论证。 |
| `FACE_MAP_SLICING_HYP_TRANS_POINT` | 依赖 `PROVE_SLICING_FAN` + `IVS_AZIM_EQ_INVERSE_SIGMA_FAN` 链。 |
| `FACE_MAP_AT_TURNING_DART1` | 依赖仍 sorry 的 `FACE_MAP_AT_TURNING_DART`。 |
| `DETERMINE_FV` | 依赖 `FACE_MAP_SLICING_HYP_TRANS_POINT` 与 `FACE_MAP_AT_TURNING_DART`。 |
| `HAFL_CIRCLE_FORM_LOCAL_FAN` | 依赖 DETERMINE_FV 链 + 切片局部扇构造。 |
| `HAFL_CIRCLE_FORM_LOCAL_FAN2` | 同上（w 侧的镜像）。 |
| `POINTS_IN_HAFL_CIRCLE` | 依赖 `DETERMINE_FV`（vPrime 的轨道刻画）。 |
| `COVEX_OF_LOFA_HALF_CIRCLE` | 依赖件 11 + 凸扇 kit。 |
| `COVEX_OF_LOFA_HALF_CIRCLE2` | 依赖件 12 + 凸扇 kit。 |
| `CONDS_IN_V_PRIME_NUM` | 依赖 `POINTS_IN_HAFL_CIRCLE` + 轨道单射。 |
| `CONDS_IN_V_PRIME_NUM2` | 同上（w 侧）。 |
| `DETERMINE_FV2` | 依赖 `DETERMINE_FV`/`POINTS_IN_HAFL_CIRCLE` 链。 |
| `INTERIOR_ANGLE_LEM_SLICING_FAN` | 依赖 DETERMINE_FV + interior_angle1 分解。 |
| `INTERIOR_ANGLE_LEM_SLICING_FAN2` | 同上（双侧）。 |
| `INTERIOR_AGL_EQ` | 依赖 DETERMINE_FV 的 vPrime 刻画。 |
| `SUM_INTERIOR_AGL_LEMMA` | 依赖件 19/20/21 + `setSum` 重排。 |
| `THE_SLICING_INTO_2_LEMMA` | 依赖件 14/22 的合取。 |
| `AZIM_COND_FOR_COPLANAR` | `AZIM_EQ_0_PI_IMP/EQ_COPLANAR` 不在 import 闭包（`ConicCapVolume`），双向都要重造 azim 退化/π 分支。 |
| `PROVE_THE_SLICE_ASSUMPTION` | 依赖仍 sorry 的 `AZIM_COND_FOR_COPLANAR`（+ HOL `KCHMAMG`/`HKIRPEP` 路线）。 |
| `EJRCFJD` | 依赖 `THE_SLICING_INTO_2_LEMMA` 的合取。 |
| `ALL_TO_THE_NONPARALLEL_PART` | 形变连续性巨人：fan1/fan2/fan6 在 `deformation_p2` 下的小邻域保持。 |

## own-sorry 读数

- base（`e1031f08` 的 LA6）：`grep -c "  sorry"` = **43**（总 `sorry` 44，含 docstring 1 处提及）
- work：`grep -c "  sorry"` = **27**；最终 standalone 编译 `declaration uses 'sorry'` 警告 = **27**
- 差 = 16 · 0 新增 sorry / 0 搬移 / 0 新声明（theorem 计数 118 = 118）

## kit 删除面逐行核对

- `diff -u` 单文件：725 行，`+` 588 行 / `-` 33 行。
- 其中 `-` 恰为：1 行 `---` 头 + **16 条 `-  sorry`** + **16 条被闭件的语句末行 `… :=`**。
- 自动核对：全部 16 条非 sorry 的 `-` 行都是对应 `+` 行的**前缀**（`:=` → `:= by` + 证明体），即语句逐字冻结、仅替换 `:= sorry`。
- `+` 侧：`theorem` 0 行、`sorry` 0 行、`axiom` 0 行、`native_decide` 0 行、`private` 0 行（全部为证明体，无新顶层声明）。

## “名巨实浅”配方（供后续波）

1. **`WEDGE_IN_FAN_LOFA_DETER` / `…DETER2`**：不用任何几何，`LOFA_IMP_EE_TWO_ELMS` 把 `EE` 化成两点集，`AZIM_CYCLE_TWO_POINT_SET` 一步到位；`DETER2` 就是 `DETER` 在 `ivs v` 的实例。
2. **`LOCAL_FACE_MAP_RHO_NODE1`**：`ffOfHyp` 展开后只剩 `ivsAzimCycle` 的 ε 唯一性；用 `epsilonFixed` + `SET2_HAS_SIZE2`（`EE` 基数 2 保证 `ρ y ≠ x`）。
3. **`CROSS_PAIR_NOT_IN_FF`**：HOL 走 `AFF_GE_WEDGE_DISJOINTION` 是绕路；直接取中点 `½v+½w`，`azim` 在该点退化为 0 即与 wedge 的严格正矛盾。
4. **`AFF_GE_WEDGE_DISJOINTION`**：Lean 的 `azim` 定义自带 `if 共线 then 0` 分支，退化情形一行 `if_pos`；非退化只需 `AZIM_EQ_0_GE_ALT2`。
5. **`LUNAR_DEFORM_PRESERVE_NORM`**：**不需要球坐标**。范数平方 = ONB 系数平方和，`sin²+cos²` 用 `ring_nf` + `linear_combination`（`nlinarith` 在这条恒等式上必挂）。
6. **`CONTINUOUS_*_FINITE*` 三件**：统一是 “有限集上取 min”，`Set.Finite.induction_on` 前必须 `revert` 依赖集合的假设。
7. **`NOT_COLL_ORTHONORMAL`**：仿射包成员别走 `affineCombination` 的 `toFinset`（黑洞）；走 `vectorSpan` + `direction_affineSpan` + `vadd_mem_of_mem_direction`（后者不先 `rw [direction_affineSpan]` 会 isDefEq 超时）。
8. **`DIJ_AFF_GE_PARTITION`**：`u = v` 退化必须单独设分支（本文件 `mem_affGe_pair` 要求 `u ≠ v`）。

## 预算自报

- 墙钟：22:04 → 23:06 左右，约 **1h02m**（预算 3h）。
- 工具调用：约 **112 / 120**（含侦察、probe 迭代、整文件编译与证据整理）。
- 每件都是 “先侦察 HOL 原文 + Lean 语句 + 相邻已证件 → `/tmp` probe 文件迭代 → 绿后才并入 Work.lean”，全文件编译约 6–8s，共 ~20 次整文件编译。

## 风险

1. 主仓 HEAD 飞行中推进（开工 `e1031f08` → 收工 `9700cf51`）；已核对 LA6 blob 自 `e1031f08` 未变，`git apply --check -p1` 通过。
2. `Work.lean` 内含 `set_option maxHeartbeats 5000000`（原文件既有），未新增任何 option。
3. 16 件都是 issue 里的批 1/2/3 及两件额外几何件；slicing 主链（批 4）一件未动，属预期。
4. 无新增顶层声明、无 `sorry` 搬移；`ALL_TO_THE_NONPARALLEL_PART` 等仍 sorry 件未被任何新证明引用（`#print axioms` 无 `sorryAx` 佐证）。
