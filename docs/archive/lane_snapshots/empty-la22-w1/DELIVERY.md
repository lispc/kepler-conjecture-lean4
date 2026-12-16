# DELIVERY — 车道 `empty-la22-w1`

目标：`lean/Kepler/Text/LocalAuto22.lean` 的
`empty_6T1_p22`（:2319）与 `empty_5T1_p22`（:2324），
即 `BBsV39 scs{6,5}T1 vv → 0 ≤ taustarV39 scs{6,5}T1 vv`。

## 0. 判词：两件均 **BLOCKED**（AGENTS §2）

两件的 HOL 原证都直接消费 **本文件内仍为 `sorry`** 的引理（且被工单明令禁止触碰），
且都卡在 `vv_split_azim_generic`（LA38 自身 `sorry` 且不可 import）；`empty_6T1` 另卡
`terminal_hex_taum`（Lean 无陈述）。在"不许新增 axiom/sorry、不许碰其它 sorry 件、
陈述逐字不动"的约束下**无法闭合**；不搬债、不绕假桩，故本车道**不落库**：
`patch.diff` = **0 字节**，主仓 tracked 零改动。

点名（每条均 `#print axioms` 实测含 `sorryAx`，见 §2/§3 与 `Evidence.md`）：

**`empty_6T1_p22` 的 6 条 in-file 必需上游（全部 LA22 内 `sorry`）：**
`vv_inj_lemma_p22`(:1585)、`azim_in_fan_azim_p22`(:1564)、`sol_local_azim_p22`(:1573)、
`scs_6T1_generic_p22`(:2307)、`EAR_SOL_NN_p22`(:2285)、`DIH_IMP_EULER_A_POS_p22`(:196)。

**`empty_5T1_p22` 的 5 条 in-file 必需上游（全部 LA22 内 `sorry`）：**
`vv_inj_lemma_p22`(:1585)、`azim_in_fan_azim_p22`(:1564)、`scs_5T1_generic_p22`(:2313)、
`periodic_sum_shift_p22`(:2334)、`terminal_pent_taum2_p22`(:2361)。

**两者共同的 2 条结构级缺口：**
1. `Kepler.Text.vv_split_azim_generic`（`LocalAuto38.lean:2654`）—— **自身 `sorryAx`**，
   且 LA38 不可 import（`LA38 → … → LA22` 成环），无任何可达绿孪生；
2. `Kepler.Text.tau_fun_azim` / `tau3_taum_40` / `taum_sym2`（仅 LA38，绿但不可达）
   —— 需 `_p22` 复制。

**`empty_6T1_p22` 独有的 1 条结构级缺口：**
`Pent_hex.terminal_hex_taum`（`reference/.../pent_hex.hl:3180`）—— **Lean 树内无陈述**；
LA19 的 `terminal_hex_{234,126,135}_reduction_p19` 实测 **`sorryAx`** 且 LA19 不可 import（成环）。

**`empty_5T1_p22` 独有的 2 条缺口：**
`VPWSHTO_PRIME_p15`（`LocalAuto15.lean:591`）实测 **`sorryAx`**；
`delta_y_hex_cases` / `dih_y_sym` 在 LA22 闭包内**无公开陈述**（HOL 侧是 trivial 对称；见 §3）。

---

## 1. 基线与纪律

| 项 | 值 |
|---|---|
| 起点 HEAD | `d77b67757ddc5209e9da64d0ece009551b5bf9ff`（`docs 续1009`，纯文档） |
| 交付时 HEAD | `d7c3cab5`（`docs 续1010`，纯文档：ocbicby-w1 BLOCKED 入账 + 本车道发车；代码面未动） |
| LA22 最近代码提交 | `055dfcea`（2026-11-12 05:12，四件真证；此后 LA22 零代码改动） |
| 主仓状态 | `git status --porcelain` 空（全程未改 tracked 文件；`git diff --stat` 空） |
| 岛编命令 | `cd lean && nice -n 19 lake env lean -o /tmp/empty-la22-w1/out/Kepler/Text/LocalAuto22.olean Kepler/Text/LocalAuto22.lean` |
| 岛编结果 | **RC=0，0 error**；`declaration uses 'sorry'` = **70**（= 工单基线 70；本车道闭件 0，故 N=0） |
| 警告面 | 无新增警告**类型**：`declaration uses sorry` 70、`simp argument is unused` 11、`this tactic is never executed` 7、`'rfl' tactic does nothing` 2、`'norm_num…' does nothing` 4、`Variable name … not explicitly referenced` 4、`'exact scs_mk_unadorned_unadorned_p22' does nothing` 1（逐字见 `logs/warning_histogram.txt`） |
| olean 纪律 | 新岛编 olean 与 `.lake/build/lib/lean/Kepler/Text/LocalAuto22.olean` **sha1 完全相同** = `11bd6ec8988dc7c65c82556fbc7ee2df904df66f`。所有 `#print axioms` 探针对的就是当前源码的安装 olean（非 `LEAN_PATH` 假绿） |
| 并发 | 编译/探针期间同时存在的真编译进程 ≤2（另一条车道 `g482-482-w4` 1 个 + 本车道 1 个），满足全局 ≤3 |
| 删除面 | ∅（无源码改动；`-` 面为空，零声明删除） |

---

## 2. `empty_6T1_p22` — HOL 原证与逐条依赖

HOL：`local/OCBICBY.hl:2860–3135`（约 275 行）。结构：
`is_scs_6T1` → `vv_inj_lemma` → `JKQEWGV1` → `scs_6T1_generic` →
`tau_fun_azim` 展开 `tau_fun` → 边长/范数/`delta_y_pos` →
`azim_in_fan_azim` + `sol_local_azim` + `vv_split_azim_generic` 拆 azim →
`PROPERTIES_GENERIC_LOCAL_FAN` 得非共线 → `AZIM_DIHV_SAME_STRONG` + `DIHV_EQ_DIH_Y`
转 dihV → `tau3_taum_40` → `terminal_hex_taum`（9 变量主估计）→
`EAR_SOL_NN` ×3 → `DIH_IMP_EULER_A_POS` 收尾矛盾。

| # | HOL 引用 | Lean 声明 | 位置 | `#print axioms` 实测 | 判定 |
|---|---|---|---|---|---|
| 1 | `is_scs_6T1` | `is_scs_6T1_p22` | LA22:1073 | `[propext, Classical.choice, Quot.sound]` | OK |
| 2 | `vv_inj_lemma` | `vv_inj_lemma_p22` | LA22:1585 | `[propext, sorryAx, …]` | **BLOCKED（in-file sorry）** |
| 3 | `Jkqewgv.JKQEWGV1` | `JKQEWGV1_p23` | LA23:4729 | 标准三 | OK（LA22 已 import LA23） |
| 4 | `scs_6T1_generic` | `scs_6T1_generic_p22` | LA22:2307 | `[propext, sorryAx, …]` | **BLOCKED（in-file sorry）** |
| 5 | `Terminal.tau_fun_azim` | `tau_fun_azim` | LA38:2439 | 标准三 | 不可达（LA38 成环）→ 需 `_p22` 复制 |
| 6 | `Terminal.get_main_nonlinear "6459846571"` | `mainEstimate_6459846571`（`get_main_nonlinear` 分派） | LA1:1696 / 2098 | def，无公理；`∈ ids` 与 `= _` 探针 `rfl`/`simp` 通过 | OK |
| 7 | `Tame_lemmas.delta_y_pos` | `DELTA_Y_POS_4POINTS_B` | LocalAuto38Bridge:503 | 标准三 | OK（`v0 := 0` 实例化） |
| 8 | `azim_in_fan_azim` | `azim_in_fan_azim_p22` | LA22:1564 | `[propext, sorryAx, …]` | **BLOCKED（in-file sorry）** |
| 9 | `sol_local_azim` | `sol_local_azim_p22` | LA22:1573 | `[propext, sorryAx, …]` | **BLOCKED（in-file sorry）** |
| 10 | `Terminal.vv_split_azim_generic` | `vv_split_azim_generic` | LA38:2654 | `[propext, sorryAx, …]` | **BLOCKED（自身 sorry + 不可达）** |
| 11 | `Nkezbfc_local.PROPERTIES_GENERIC_LOCAL_FAN` | `PROPERTIES_GENERIC_LOCAL_FAN_p9` | LA9:1832 | 标准三 | OK（经 LA23 可达） |
| 12 | `Polar_fan.AZIM_DIHV_SAME_STRONG` | `AZIM_DIHV_SAME_STRONG` | LA7:592 | 标准三 | 不在闭包；**LA7 不反向依赖 LA22，可 import（无环）**，但属新增 import 决策 |
| 13 | `Terminal.tau3_taum_40` | `tau3_taum_40` | LA38:1314 | 标准三 | 不可达 → 需 `_p22` 复制 |
| 14 | `Terminal.taum_sym2` | `taum_sym2` | LA38:1655 | 标准三 | 不可达 → 需 `_p22` 复制（连带 private `dihY_swap23_p38`） |
| 15 | `Merge_ineq.DIHV_EQ_DIH_Y` | `DIHV_EQ_DIH_Y_4PT_B` | LocalAuto38Bridge:600 | 标准三 | OK（语句同形，见 §4） |
| 16 | `Pent_hex.terminal_hex_taum` | **无** | pent_hex.hl:3180 | — | **BLOCKED：无陈述**；LA19 的 `terminal_hex_*_reduction_p19` 实测 `sorryAx` 且 LA19 成环 |
| 17 | `Terminal.EAR_SOL_NN` | `EAR_SOL_NN_p22` | LA22:2285 | `[propext, sorryAx, …]` | **BLOCKED（in-file sorry）** |
| 18 | `DIH_IMP_EULER_A_POS` | `DIH_IMP_EULER_A_POS_p22` | LA22:196 | `[propext, sorryAx, …]` | **BLOCKED（in-file sorry）** |

辅助项（非公理负担）：`Appendix.BBs_v39`↔`BBsV39`、`cs_adj`↔`csAdj`、
`scs_unadorned_explicit`↔`unadornedV39`、`dsv_unadorned`↔`dsvV39`、
`Sphere.periodic`↔`Periodic`、`Sphere.sol_y`↔`solY`、`Sphere.cstab/h0`、
`Appendix.d_tame`↔`dTame`、`FINITE6`/`SUM_CLAUSES_alt`（Finset 替换）、
`Qknvmlb.IN_IMAGE_VV`/`SUC_MOD_NOT_EQ`、`Local_lemmas.CVX_LO_IMP_LO`↔`CVX_LO_IMP_LO`(LA5，可达)
——均为定义/一行重写，不是证明负担。

> `scs_6T1_props_p22`（:2293）**不是** `empty_6T1` 的直接依赖（HOL 正文未引用；
> 它服务于 `scs_6T1_generic`，后者本身已 BLOCKED）。表中不列，避免误伤。

---

## 3. `empty_5T1_p22` — HOL 原证与逐条依赖

HOL：`local/OCBICBY.hl:3476–3820`（约 345 行）。结构：
`is_scs_5T1` → `vv_inj_lemma` → `scs_5T1_generic` → `tau_fun_azim` 展开 →
两条对角线距离（`i,i+2` / `i,i+3`）→ `VPWSHTO_PRIME`（挑 `j`）→
`azim_in_fan_azim` + `vv_split_azim_generic` 拆 azim → `periodic_sum_shift` 移和 →
`PROPERTIES_GENERIC_LOCAL_FAN` → `MOD_EQ_MOD_SHIFT` → `AZIM_DIHV_SAME_STRONG` →
`tau3_taum_40` → `dih_y_mono` + `scs_diag_cs_adj` + `get_main_nonlinear "2125338128"` +
`delta_y_hex_cases` + `terminal_pent_taum2` → `DIHV_EQ_DIH_Y` + `taum_sym2` 收尾。

| # | HOL 引用 | Lean 声明 | 位置 | `#print axioms` 实测 | 判定 |
|---|---|---|---|---|---|
| 1 | `is_scs_5T1` | `is_scs_5T1_p22` | LA22:1083 | 标准三 | OK |
| 2 | `vv_inj_lemma` | `vv_inj_lemma_p22` | LA22:1585 | `[propext, sorryAx, …]` | **BLOCKED（in-file sorry）** |
| 3 | `scs_5T1_generic` | `scs_5T1_generic_p22` | LA22:2313 | `[propext, sorryAx, …]` | **BLOCKED（in-file sorry）** |
| 4 | `Terminal.tau_fun_azim` | `tau_fun_azim` | LA38:2439 | 标准三 | 不可达 → `_p22` 复制 |
| 5 | `Vpwshto.VPWSHTO_PRIME` | `VPWSHTO_PRIME_p15` | LA15:591 | `[propext, sorryAx, …]` | **BLOCKED（自身 sorry）**；LA15 无环可 import，但照样 `sorryAx`，不可用 |
| 6 | `azim_in_fan_azim` | `azim_in_fan_azim_p22` | LA22:1564 | `[propext, sorryAx, …]` | **BLOCKED（in-file sorry）** |
| 7 | `Terminal.vv_split_azim_generic` | `vv_split_azim_generic` | LA38:2654 | `[propext, sorryAx, …]` | **BLOCKED（自身 sorry + 不可达）** |
| 8 | `periodic_sum_shift` | `periodic_sum_shift_p22` | LA22:2334 | `[propext, sorryAx, …]` | **BLOCKED（in-file sorry）** |
| 9 | `Nkezbfc_local.PROPERTIES_GENERIC_LOCAL_FAN` | `PROPERTIES_GENERIC_LOCAL_FAN_p9` | LA9:1832 | 标准三 | OK |
| 10 | `Polar_fan.AZIM_DIHV_SAME_STRONG` | `AZIM_DIHV_SAME_STRONG` | LA7:592 | 标准三 | 不在闭包；可 import（无环），新增 import 决策 |
| 11 | `Hdplygy.MOD_EQ_MOD` | `MOD_EQ_MOD_SHIFT_p22` | LA22:1125 | `[propext]` | OK |
| 12 | `Terminal.tau3_taum_40` | `tau3_taum_40` | LA38:1314 | 标准三 | 不可达 → `_p22` 复制 |
| 13 | `Terminal.taum_sym2` | `taum_sym2` | LA38:1655 | 标准三 | 不可达 → `_p22` 复制（收尾 `taum` 换序用） |
| 14 | `dih_y_mono` | `dih_y_mono_p22` | LA22:2595 | 标准三 | OK |
| 15 | `scs_diag_cs_adj` | `scs_diag_cs_adj_p22` | LA22:906 | 标准三 | OK |
| 16 | `Terminal.get_main_nonlinear "2125338128"` | `mainEstimate_2125338128` | LA1:1351 / 2023 | def；`∈ ids`、`= _` 探针通过 | OK |
| 17 | `Tame_lemmas.delta_y_pos` | `DELTA_Y_POS_4POINTS_B` | LocalAuto38Bridge:503 | 标准三 | OK |
| 18 | `Pent_hex.delta_y_hex_cases` | **无公开陈述** | pent_hex.hl:2395 | — | 缺口；HOL 本质是 `delta_y` 对称，可用 LA22 既有 private `la22_deltaY_rot231564/312645`(:2718/:2723) + 3 行 swap12 复证（**未做**） |
| 19 | `Nonlinear_lemma.dih_y_sym` | **无公开陈述** | nonlinear_lemma.hl:506 | — | 缺口；LA38 private `dihY_swap23_p38`(:271) 不可达，需 ~10 行 `dihY` 定义级重证（**未做**） |
| 20 | `Merge_ineq.DIHV_EQ_DIH_Y` | `DIHV_EQ_DIH_Y_4PT_B` | LocalAuto38Bridge:600 | 标准三 | OK |
| 21 | `Terminal.terminal_pent_taum2` | `terminal_pent_taum2_p22` | LA22:2361 | `[propext, sorryAx, …]` | **BLOCKED（in-file sorry）** |

辅助项：`Sphere.packing`↔`Kepler.Packing`(Statement:35)、`ADJ`/`MOD_LT`/`DIVISION`（Mathlib）、
`Uxckfpe.ARITH_5_TAC`（`omega`/`norm_num` 替代）——非负担。

> `scs_5T1_props_p22`（:2300）、`LEMMA_7175074394_p22`(:2340)、`angle_sum_5T1_p22`(:2348)
> **不是** `empty_5T1` 的直接依赖：`LEMMA_7175074394`/`angle_sum_5T1` 只被
> `terminal_pent_taum2`（已是 BLOCKED）消费；props 只在 `scs_5T1_generic` 内用。

---

## 4. 本车道确认的正面事实（供后续拆单直接复用）

1. **可达绿孪生已存在**（无需复制 LA38）：
   - `DIHV_EQ_DIH_Y_4PT_B`（LocalAuto38Bridge:600）语句与 HOL `Merge_ineq.DIHV_EQ_DIH_Y`
     同形：`dihV v0 v1 v2 v3 = dihY (dist v0 v1) (dist v0 v2) (dist v0 v3)
     (dist v2 v3) (dist v1 v3) (dist v1 v2)`，前提 `¬Collinear {v0,v1,v2}` / `{v0,v1,v3}`；
   - `DELTA_Y_POS_4POINTS_B`（Bridge:503）即 HOL `Tame_lemmas.delta_y_pos` 的 4 点版；
   - `PROPERTIES_GENERIC_LOCAL_FAN_p9`、`JKQEWGV1_p23` 均在闭包且标准三。
2. **LP registry 不是瓶颈**：两个 id（`6459846571`、`2125338128`）的
   `mainEstimate_*` 是**定义**（非公理），`get_main_nonlinear` 分派 `rfl` 可归约，
   `∈ mainNonlinearTerminalV11Ids_t11` 的 `simp` 证明通过（`logs/probe_ProbeIds.log`，RC=0）。
3. **ERRATA（相对 LA22 文件头）**：文件头仍写
   "The giants (`empty_6T1`, `empty_5T1`, `RRCWNS_WEAK`, `SYNQIWN`, …) keep `sorry` bodies"，
   但实测 `RRCWNS_WEAK_p22`、`SYNQIWN_p22` 均已 **标准三**（`logs/probe_ProbeLA22.log`）。
   `scs_{6,5}T1_generic` 在 HOL 只是 `RRCWNS_WEAK` + props 的薄包装
   （`OCBICBY.hl:2831/3173`），故这两条 generic 解除成本可能远低于"巨件"直觉。
4. **`vv_split_azim_generic` 是最硬的结构缺口**：LA38 自身注释
   `BLOCKED: needs EGHNAVX1_ALT + sum4_azim_fan (TopologyFan lane)`；
   LA18 的 4 点变形版（:1440 起）也是 `sorry` 且 LA18 成环。**没有捷径**。
5. `AZIM_DIHV_SAME_STRONG`（LA7）**可以** import 进 LA22：实测 `closure(LA7)` 不含
   `LocalAuto22`（无环）；但这是编排者决策，本车道未改 import。

---

## 5. 为什么 `patch.diff` 是 0 字节

- 两件均 BLOCKED；工单规定"若两件都 BLOCKED 则 0 字节 + 依赖表"。
- 未新增/删除任何声明，未新增 `axiom`/`sorry`/`admit`/`native_decide`；
  未触碰 `scs_*_generic_p22`、`periodic_sum_shift_p22`、`terminal_pent_taum2_p22`
  等其它 sorry 件；陈述/签名/docstring 逐字未动。
- `git apply --check` 对 0 字节补丁报 `No valid patches in input`（与 `ocbicby-w1` 先例一致，
  属预期，见 `Evidence.md` §5）。

---

## 6. 建议的解除顺序（供编排者拆单；成本为本次侦察的定性判断，未实测）

| 批次 | 内容 | 说明 |
|---|---|---|
| U1 | `scs_6T1_props_p22` / `scs_5T1_props_p22` | 从 `scs{6,5}T1` 定义 + `BBsV39` 展开；不依赖巨件 |
| U2 | `scs_6T1_generic_p22` / `scs_5T1_generic_p22` | HOL 为 `RRCWNS_WEAK` + props 薄包装；`RRCWNS_WEAK_p22` 已绿 |
| U3 | `vv_inj_lemma_p22` + `azim_in_fan_azim_p22` + `sol_local_azim_p22` | 本地 fan/azim kit；`LOCAL_FAN_AZIM_POS_p22` 已给出同路线样板 |
| U4 | `periodic_sum_shift_p22` + `EAR_SOL_NN_p22` + `DIH_IMP_EULER_A_POS_p22` | 文件内独立件 |
| U5 | `vv_split_azim_generic` 的 `_p22` 证明 | **最高风险**；LA38 原版也 BLOCKED，需先补 `EGHNAVX1_ALT`/`sum4_azim_fan` |
| U6 | LA38 三件 `_p22` 复制：`tau_fun_azim`、`tau3_taum_40`、`taum_sym2`（含 `dihY_swap23_p38`） | 均为标准三，机械复制 |
| U7 | `terminal_hex_taum`（6T1 必需） | 先立陈述（AGENTS §2 要求同笔带证）；LA19 的 `_p19` 版本全 `sorryAx`，只能作参考 |
| U8 | `terminal_pent_taum2_p22` + `VPWSHTO_PRIME` 等价物（5T1） | `VPWSHTO_PRIME_p15` 是 `sorryAx`，需另起真证 |
| U9 | 新 import 决策：LA7（`AZIM_DIHV_SAME_STRONG`） | 无环；或者复制 `_p22`（更符合本文件"不拖上游 sorry"惯例） |

两件巨件本体只有在 U1–U9 全绿后才可动；预计各自 250–350 行 Lean（HOL 275/345 行）。

---

## 7. 预算

* 工具调用约 45 次（预算 ≤150）；墙钟约 55 分钟（含两次整文件岛编 ~1:45×2）。
* 未跑 `lake build` / `auto_gate.sh` / 地图仪器；主仓 tracked 零改动；未 commit。
* 交付物：`patch.diff`（0 B）、`DELIVERY.md`、`Evidence.md`、`logs/`（岛编、6 份探针、
  import 可达性、warning 直方图、olean sha1）、`logs/probes/`（6 个探针源码）、
  `logs/tools/`（import 图脚本）。
