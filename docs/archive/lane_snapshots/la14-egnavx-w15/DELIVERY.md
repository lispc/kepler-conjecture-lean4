# la14-egnavx-w15 交付

## 一句话结论

GATE-B 三件中 **2 件真闭**（`TWO_SIDES_SUCESSIVE`、`CNVX_IMP_INTERIOR_ANGLE_PI`），并顺带闭掉它们此前未移植的两个先决（`SUCCESSIVE_RHO_NODE1_AFF_LT`、`OPPOSITE_SIDES_IMP_INTER`）；第 3 件 `MONO_AZIM_AS_BTA_I` 判定为 **"非纯 port，但数学上无条件可证"** —— 仓库只有条件形（LA35 `MONO_AZIM_AS_BTA_I_p35`），无条件形需移植 HOL ll:6457-6927 的 480 行三角/半平面论证，**本轮未硬造**，工单见 §3（本轮新闭的 `OPPOSITE_SIDES_IMP_INTER` 恰好是 HOL 回卷支消解的关键输入，阻塞面已缩小）。`EGHNAVX` 本体未闭（缺 `MONO_AZIM_AS_BTA_I` 一条），剩余清单见 §4。

## 闭件表

| 件名 | 文件·行 | HOL 锚 | `#print axioms` |
|---|---|---|---|
| `w15_char3`（= HOL `LOCAL_FAN_CHARACTER_OF_RHO_NODE3`） | `LocalAuto14.lean:5125` | `local_lemmas.hl:7065` | `[propext, choice, Quot.sound]` |
| `w15_affLt_swap`（side-swap 助件） | `LocalAuto14.lean:5190` | `local_lemmas.hl:6324` 证明内 | 同上 |
| `OPPOSITE_SIDES_IMP_INTER` | `LocalAuto14.lean:5224` | `local_lemmas.hl:6324` | 同上 |
| `SUCCESSIVE_RHO_NODE1_AFF_LT` | `LocalAuto14.lean:5290` | `local_lemmas.hl:6928` | 同上 |
| **`TWO_SIDES_SUCESSIVE`** | `LocalAuto14.lean:5329` | `local_lemmas.hl:7036` | 同上 |
| `w15_clf2`（LA1 `ConvexLocalFan` → LA2 `convexLocalFan_p2` 公开桥） | `LocalAuto14.lean:5362` | —（编码桥） | 同上 |
| **`CNVX_IMP_INTERIOR_ANGLE_PI`** | `LocalAuto14.lean:5385` | `local_lemmas.hl:7080` | 同上 |

- 陈述逐字对照 HOL（`local_fan`↔`LocalFan`、`plane`↔`plane_p2`、`ITER n f x`↔`f^[n] x`、`conv0`↔`conv0_p2`、`aff`↔`affineSpan ℝ`、`interior_angle1`↔`interiorAngle1`）。
- 全部 7 项 `#print axioms` 恰为 `[propext, Classical.choice, Quot.sound]`（见 `la14_w15_c1.log`）。
- kit 段 0 sorry；LA14 own-sorry 9 → 9（未动、未搬移、未新增）。

## §1 三件判定

### 1. `TWO_SIDES_SUCESSIVE` — **纯 port**（已闭）
HOL 证明链是 `SUCCESSIVE_RHO_NODE1_AFF_LT` → `Fan.th3a`（非共线⟹DISJOINT）→ `IN_OPOSITE_SIDE_IMP_INTER` → `OPPOSITE_SIDES_IMP_INTER`。
- `SUCCESSIVE_RHO_NODE1_AFF_LT` 本轮移植：**不重做 HOL 的叉积符号计算**，而是复用 LA37 已闭的 `ITER_IN_AFF_GT_2_1_p37`（`ρ^{j+2} ∈ affLt {0,ρ^{j+1}} {ρ^j}`）作 `j = i-1` 代换，再加一个纯仿射的 `affLt` 侧向对称 `w15_affLt_swap`（`AFF_LT_2_1` 系数重解，`t3<0 → 1/t3<0`）。约 40 行。
- `OPPOSITE_SIDES_IMP_INTER` 本轮移植：不照抄 HOL 的 `CONV0_SET2`/`AFF_2POINTS_INTERPRET`，改用 `affGt_pair_iff` + `AFF_LT_2_1` 取系数、显式构造交点 `p = λ b + μ a`（`λ=c/(c-t3)`, `μ=-t3/(c-t3)`），`p ∈ conv0 {a,b}` 由 LA5 `IN_CONV0` 直给（`μ+λ=1` 归一），`p ∈ affineSpan {va,vb}` 由 `vc` 系数对消 `μc+λt3=0` + `mem_affineSpan_pair_iff_exists_lineMap_eq`。**额外需要的 `va ≠ vb` 在调用点由 `0 ≠ ρ^i v`（`FAN_IMP_V_DIFF`）直接供给**；`vc ∉ aff {va,vb}` 经核实证明中并不需要（已从陈述删除，见 §5 风险）。

### 2. `CNVX_IMP_INTERIOR_ANGLE_PI` — **纯 port**（已闭）
HOL 链 `CVX_LO_IMP_LO` → `TWO_SIDES_SUCESSIVE` → `LOCAL_FAN_CHARACTER_OF_RHO_NODE3` → `OZQVSFF`。树上唯一缺的是编码桥 `ConvexLocalFan → convexLocalFan_p2`（LA37 的 `la37g5_clf2` / CircularSolKit 的 `kcs_clf2` 都是 private），本轮补为公开 `w15_clf2`（`localFan_p2.of_LocalFan_noIso` + `azimInFan_eq_azimInFan_p3` + `wedgeInFanGe_eq_wedgeInFanGe_p3`）。其余全部现成：`OZQVSFF`(LA5:3772)、`CVX_LO_IMP_LO`(LA5:4711)、`collinear_triple_iff`(LA5:124)、`IN_CONV0`(LA5:4105)。约 90 行。

### 3. `MONO_AZIM_AS_BTA_I` — **非纯 port：仓库只有条件形；无条件形数学上可得，但需移植 HOL 480 行**（本轮不硬造）
- 树上现状（LA35）：`NEXT_PRO_IMP_ALLS_STRICT_p35`（:28100，窗口归纳骨架，无条件）、`MONO_AZIM_AS_BTA_I_p35`（:28123，**带 `hstep` 的条件形**）、`monoStepCore_p35`（:28349）、`monoStepOrbit_p35`（:28402，逐相邻对给出**析取** `azim ≤ azim ∨ (azim=π ∧ next=0)`）、`monoWindowNowrap_p35`（:28430，用 `hnowrap` 排除回卷支后的窗口结论）。**无无条件形**。
- 判定：**不是"陈述无法无条件化"，而是"无条件化所需的回卷支消解尚未移植"**。本轮读 HOL ll:6700-6760 确认其结构：
  1. 由 `IN_V_IMP_AZIM_LESS_PI`（LA9:1378，已闭）得 `va = azim 0 v0 (vv1) (vv i) ≤ π`，`AZIM_RANGE` 得 `0 ≤ vb`；
  2. 唯一障碍是 `vb - va = -π`，HOL 显式化归为 `vb = 0 ∧ va = π`；
  3. 该回卷支用 `AZIM_EQ_0_ALT` / `AZIM_EQ_PI_ALT` 转成 `vv(i+1) ∈ affGt {0,v0} {vv1}`、`vv i ∈ affLt {0,v0} {vv1}`，再调 `OPPOSITE_SIDES_IMP_INTER` + `CONV_SUBSET_AFF_GE` + `CONV02_SU_CONV2` + `LOCAL_FAN_RHO_NODE_PROS2` + `LOCAL_FAN_IN_FF_IN_ORD_PAIRS2` + `KCHMAMG` 得矛盾；
  4. 非回卷支用 `SEQUENCE_OF_RHO_NODE_IS_SUC`（LA5:2552，已闭）给 `azim 0 ee v0 (vv i) < azim 0 ee v0 (vv(i+1))`，再经 `SIN_AZIM_MUTUAL_SROSS` / `SIN_AZIM_POS_PI_LT` 的三重积符号比对收口。
- **关键发现**：第 3 步的核心件 `OPPOSITE_SIDES_IMP_INTER` **本轮已闭**（此前树上没有），所以该支不再是空白。

#### 精确工单（`hstep` 从何而来）
目标（LA35 条件形的缺口）：
```
hstep : ∀ i, i + 1 < k → azim 0 v0 (vv 1) (vv i) ≤ azim 0 v0 (vv 1) (vv (i+1))
```
在 `convexLocalFan_p2` + `v0 ∈ V` + `V.ncard = k` + `∀v∈V, v≠v0 → ¬Collinear {0,v0,v}` + `ρ^i v0 = vv i` 下，逐点证：
1. `hva : va ≤ π` ← `IN_V_IMP_AZIM_LESS_PI`（LA9:1378）+ `rhoNode1 FF v0 = vv 1`。
2. `hvb : 0 ≤ vb` ← `azim_nonneg` / `AZIM_RANGE`。
3. `by_cases hwrap : vb - va = -Real.pi`：
   - **回卷支**：`va = π ∧ vb = 0`（用 `hva`/`hvb` 线性算术）。转 `affLt`/`affGt` 需要 **public** 的 `AZIM_EQ_PI_ALT`——树上只有 LA2 的 `private w11_azim_pi_iff_affLt`（LocalAuto2:1812），需先公开（`azim_eq_zero_iff_alt` 在 AzimLemmas:307 已是 public）。随后 `OPPOSITE_SIDES_IMP_INTER`（本轮，LA14:5224）+ `CONV_SUBSET_AFF_GE`(LA5) + `LOCAL_FAN_RHO_NODE_PROS2`(LA5/LA37) + `LOCAL_FAN_IN_FF_IN_ORD_PAIRS2`(LA5) + `KCHMAMG`(LA5:5833) 得矛盾。**缺件：`CONV02_SU_CONV2`（HOL Geomdetail，未移植，约 20 行：`conv0 {a,b} ⊆ conv {a,b}`）。**
   - **非回卷支**：`SEQUENCE_OF_RHO_NODE_IS_SUC`（LA5:2552）+ 三重积符号比对。**缺件：`SIN_AZIM_MUTUAL_SROSS`（HOL ll:6310，未移植；等价物是 `w13_sin_pos_iff_triple_pos` 型，见 w13 DELIVERY §1 的 sine kit，可作为替代）、`SIN_AZIM_POS_PI_LT`（未移植，可用 `Real.sin_pos_of_pos_of_lt_pi` 直代）、`AFF_GT_2_1`（未以该名移植，可用 `affGt_pair_iff` 替代）。**
4. 装 `MONO_AZIM_AS_BTA_I_p35`（LA35:28123）即得无条件窗口单调。
预估：非回卷支 ≈ 60-90 行（sine 符号已由 w13 kit 铺好），回卷支 ≈ 120-160 行（`KCHMAMG` 消费面最重）。**本轮未动，0 行。**

## §2 EGHNAVX 剩余清单

`EGHNAVX`（HOL `local_lemmas.hl:7170`）五个合取：
1. `bta 1 = 0` ← `FIRST_EQ0_LAST_LT_PI`（LA5:9149，已闭）+ `azim 0 v0 b b = 0`。**可闭**。
2. `bta (k-1) ≤ π` ← 同上件。**可闭**。
3. `∀ i j, i<j ∧ j<k → bta i ≤ bta j` ← **`MONO_AZIM_AS_BTA_I`，未闭**（唯一阻塞）。
4. `bta i = 0 ∧ i<k → (∀j, 0<j<i → interiorAngle1 0 FF (vv j) = π) ∧ {vv k' | 0<k'≤i} ⊆ affGt {0,v0} {vv 1}` ← 角度支由**本轮 `CNVX_IMP_INTERIOR_ANGLE_PI`** 供（取 `l = i`、`U = {vv n | n ≤ i}`、`P` 由平面性给），`affGt` 支由 `AFF_GT_SUBSET_AFFINE_HULL` + `azim = 0 ↔ affGt`（`azim_eq_zero_iff_alt`）+ 单调性供。**先决已齐**。
5. `bta i = bta (k-1) ∧ 0<i ∧ i<k-1 → (∀j, i<j<k → interiorAngle1 ... = π) ∧ {vv n | i≤n<k} ⊆ affGt {0,v0} {vv (k-1)}` ← 同 4（`i-1` 平移 + `CNVX_IMP_INTERIOR_ANGLE_PI`）。**先决已齐**。

结论：**EGHNAVX 剩余 = 1 条**（`MONO_AZIM_AS_BTA_I` 的无条件形）。合取 4/5 的角度半支此前被 w13 列为阻塞，本轮 `CNVX_IMP_INTERIOR_ANGLE_PI` 已把它解掉——这是本轮对 EGHNAVX 的实际推进。下游 `EGHNAVX1_ALT`（LA38:2634）、`EGHNAVX_COLL_SCS_p18`（LA18:501）同受这一条支配。

## §3 kit 删除面核对

- `la14_w15.patch`：**+365 / -0**（唯一 `-` 行是 diff 的 `---` 文件头）。即 **零删除**：未删任何 sorry 行、未改任何既有陈述、未动任何注释。
- LA14 `sorry` 计数：基 9 → 后 9（`grep -c sorry`），kit 段自身 0。
- `patch --dry-run -p0` 对当前工作树 **通过**（开工 HEAD `64959a80`；收工时 HEAD 已推进至 `8e0b4597`，LA14 tracked 内容未变，`git diff --stat -- lean/Kepler/Text/LocalAuto14.lean` 为空）。
- 全文件 `lake env lean` 复编译：**exit 0 / 0 error**，7 条 axioms 行全部标准三（`la14_w15_c1.log`）。

## §4 预算自报

约 **86/120** 次工具调用、约 1h50m。2-strike 记录：
- `collinear_pair` 隐式 `k` 推断失败（2 轮，`(k := ℝ)` 修）；
- `FAN_IMP_V_DIFF` 参数序、`Set.eq_empty_iff_forall_not_mem` 不存在、`Set.disjoint_left` 用法各 1 轮；
- olean 被并行 lane 重建导致 1 次 retry（`LocalAuto37.olean` 缺失，等 45s 后通过）。
未新增/搬移任何 sorry；未使用 `lake build` / `auto_gate.sh` / 官方地图仪器；自有并发 ≤3。

## §5 风险

1. **`OPPOSITE_SIDES_IMP_INTER` 陈述比 HOL 多一个 `va ≠ vb`**。HOL 只用 `DISJOINT {va,vb} {vc}`；退化 `va = vb` 支本轮未做（`affGt_pair_iff` 要求 `v0 ≠ v1`）。调用点（`TWO_SIDES_SUCESSIVE`，`va = 0`、`vb = ρ^i v`）由 `FAN_IMP_V_DIFF` 直接供给，**不影响下游**；若后续有别的消费点落在 `va = vb`，需补 `AFF_GT_2_1` 的退化支（约 30 行）。
2. **`vc ∉ affineSpan {va,vb}` 已从 `OPPOSITE_SIDES_IMP_INTER` 陈述删除**（证明中经核实不需要，Linter 报 unused）。若合并方要求与 HOL 逐字对齐，可加回为 `_hdep`（纯装饰，不影响 axioms）。
3. **`SUCCESSIVE_RHO_NODE1_AFF_LT` 依赖 LA37 的 `ITER_IN_AFF_GT_2_1_p37`**。该件由 la14-xivphks 车道的 `_p37` kit 提供；若 LA37 被重写/回退，本件需改走 HOL 原证（`RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT` + `THREE_NOT_COLL_DETER_PLANE` + `AFF_LT_2_1` 叉积符号，LA5 内自足，约 120 行）。合并时建议同时 pin LA37。
4. **`w15_clf2` 与 LA37 `la37g5_clf2`、CircularSolKit `kcs_clf2` 三胞胎**。本轮把它做成 public（LA14），合并时应统一去重（把 LA37/CircularSolKit 的 private 副本改调本件，或反向）。
5. **`MONO_AZIM_AS_BTA_I` 的工单依赖 3 个未移植件**（`CONV02_SU_CONV2`、`SIN_AZIM_MUTUAL_SROSS`、`AFF_GT_2_1`）。其中 `SIN_AZIM_MUTUAL_SROSS` 可用 w13 的 sine kit 替代、`AFF_GT_2_1` 可用 `affGt_pair_iff` 替代，真正的新件只有 `CONV02_SU_CONV2`（约 20 行）。
6. **EGHNAVX 未闭**：不得把 `CNVX_IMP_INTERIOR_ANGLE_PI` 已闭误读为 EGHNAVX 可闭——合取 3（单调性）仍无来源。

## 产物位置

- `~/c17_backup/lane_snapshots/la14-egnavx-w15/LocalAuto14.lean`（post-patch 全文件，base = 开工工作树）
- `~/c17_backup/lane_snapshots/la14-egnavx-w15/la14_w15.patch`（+365 / -0，apply-check 通过）
- `~/c17_backup/lane_snapshots/la14-egnavx-w15/w15_section.lean`（kit 段独立摘录，0 sorry）
- `~/c17_backup/lane_snapshots/la14-egnavx-w15/w15_gnavx_kit_draft.lean`（独立草稿，`import Kepler.Text.LocalAuto14` + 全部 `#print axioms`）
- `~/c17_backup/lane_snapshots/la14-egnavx-w15/la14_w15_c1.log`（全文件编译日志，含 7 条 axioms 行，exit 0 / 0 error）
- 施工目录 `/tmp/la14-egnavx-w15/`（Scratch.lean / S2.lean / S3.lean 为代数助件探针）
