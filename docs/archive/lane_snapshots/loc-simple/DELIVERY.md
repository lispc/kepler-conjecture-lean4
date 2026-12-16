# loc-simple 车道交付 — `localization_simple_hypermap` 主体

基线 HEAD **`cee26a78`**（2026-11-10）。主仓 tracked 零改动（工作树里 `M lean/Kepler/Text/TameLp.lean`
是编排者并发改动，非本车道）。车道源 = `/tmp/loc-simple/Kepler/Text/LocalAuto7W22dG.lean`。

## 1. 件（1 公开定理 + 11 private 辅助；310 行）

| 件 | 位置 | 陈述 |
|---|---|---|
| **`p22d_locSimple_hypermap`** | 257–304 行 | `FAN 0 V E → IsHypOn_p10 0 V E H1 → x ∈ dartsOfHyp_p3 E V → FF = H1.face x → IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2 → 2 ≤ FF.ncard → H1.Simple → H2.Simple` |

即 `hsimple` 槽的**唯一出口**（HOL `local/RNSYJXM-compiled.hl:182-258`）。private 辅助：

* `p22dG_mem_darts` / `p22dG_nn_fst` / `p22dG_nn_fst_iter` / `p22dG_node_iter`（映射面，~35 行）；
* `p22dG_face_start_unique` / `p22dG_face_end_unique`（`FF` 内起点/终点唯一，
  `H1.Simple` + `CYCLIC_SET_IMP_STABLE_SET2` 的 σ-轨道 = 邻集，~55 行）；
* `p22dG_rev_step` / `p22dG_rev_face_iter`（`FFᵀ` 逆面封闭：`AZIM_CY_FST_Y_IN_FF` 前驱
  + 2 元邻集 `azimCycle` 替换 + `BIJ_AZIM_CYCLE_EE` 唯一性，~70 行）。

## 2. 验收（机器证据）

* 岛编译命令：`cd lean && export LEAN_PATH="$(lake env printenv LEAN_PATH)" && nice -n 19 lake env lean -o /tmp/loc-simple/Kepler/Text/LocalAuto7W22dG.olean Kepler/Text/LocalAuto7W22dG.lean`
  （源文件为 `git add -N` 前的暂存副本，编译后即删；patch 输出与编译源 sha256 逐字节相同）。
* **RC=0；0 error；0 warning**；编译日志仅 1 行（即 `#print axioms` 输出），
  `~/c17_backup/lane_snapshots/loc-simple/logs/compile5.log`。
* **`#print axioms Kepler.Text.p22d_locSimple_hypermap` = `[propext, choice, Quot.sound]`**
  （零 `sorryAx`）。
* 禁词 grep 0（`axiom|sorry|admit|native_decide`）；注释 depth max 1 / final 0。
* `patch.diff`：**+310 / −0**（新文件 `lean/Kepler/Text/LocalAuto7W22dG.lean`）；
  `git apply --check` **PASS** 于当前 HEAD 工作树与 `git archive cee26a78` 干净树；
  patch 实产 sha256 `464f945b…`（= 编译源）。
  sha256 patch：`456808f7…`。

## 3. 证法（两分支，与 HOL 76 行 dense 逐段对表）

`LVDUCXU` 第 1 合取给 `FF = H2.face x`；`DARTS_E_PRIME_GT1_SWITCH` 给
`H2.darts = FF ∪ FFᵀ`（`FFᵀ = {p | (p.2,p.1) ∈ FF}`）。逐点 `z ∈ H2.darts`：

1. **`z ∈ FF`**：`p22dG_nn_fst_iter` ⇒ `H2.node z` 内所有点第一分量 = `z.1`；`H2.face z = FF`
   （`face_eq_of_mem`）。交点落在 `FF` 同一顶点，`p22dG_face_start_unique` 收成 `{z}`。
2. **`z ∉ FF`**：`(z.2,z.1) ∈ FF`。`p22dG_rev_face_iter` 归纳证面轨道每步都满足逆关系
   （一步 = `p22dG_rev_step`），故 `y ∈ H2.face z ⇒ (y.2,y.1) ∈ FF`；node 给 `y.1 = z.1`，
   `p22dG_face_end_unique` 收成 `y = z`。

**DIFFERS（绕法，按前任 §P2 采信）**：HOL `fst_node_hypermap_of_fan` ⇒ 本地 `p22dG_nn_fst`
（`nnOfHyp_p3` 定义展开）；HOL `localization_node_subset` **未用**（本件只需第一分量守恒，
不需要整条轨道包含）；HOL `lemma_different_faces`/`face_face_map_eq` 被 `face_eq_of_mem`
+ `H1.faceMap.injective` 替代。不新造同义件。

**边界（如实报）**：
* 本件是**新增定理**；`hsimple` 槽的接线与 `sorry` 删除由编排者做（AGENTS §2：删除面必须
  恰好等于被真证的声明）。本车道未动任何既有文件。
* 行数 **310**，超出工单估计 100–150 / ≤220：主体数学 76 行 dense 需 6 个辅助件
  （起点/终点唯一、逆面一步/归纳、`nn` 保第一分量、node 迭代桥）；无逻辑注水，
  按 AGENTS §7 单件 ≤450 行在限内。

## 4. 产物

* `~/c17_backup/lane_snapshots/loc-simple/patch.diff`（+310 / −0）
* `~/c17_backup/lane_snapshots/loc-simple/logs/compile5.log`（最终验收，1 行）
  + `compile1-4.log`（错误迭代记录）+ `probe1.log`（签名探针，RC=0）
