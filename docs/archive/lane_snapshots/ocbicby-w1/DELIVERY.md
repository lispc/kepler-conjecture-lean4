# DELIVERY — 车道 `ocbicby-w1`（目标 `Kepler.Text.LocalAuto22.OCBICBY_p22`）

## 0. 判词：**BLOCKED**（AGENTS §2：必需上游 `sorryAx`，点名见 §3）

`OCBICBY_p22`（`lean/Kepler/Text/LocalAuto22.lean:3856`）的 HOL 原证（`OCBICBY.hl:4755`）
只做两件事：

```
DISCH_TAC;
REPEAT (GMATCH_SIMP_TAC pos_imp_scs_arrow_empty);
BY(REWRITE_TAC arrow_rewrite_list)
```

即 **`pos_imp_scs_arrow_empty` × 14 + 14 条 `empty_*`**。装配侧在 Lean 已全绿
（`pos_imp_scs_arrow_empty_p22`、`scs_arrow_sing_empty_p22` 均探针标准三，见 §5/`logs/probe_axioms.log`），
**唯一缺口是 14 条 `empty_*`**。其中：

* **2 条是 LA22 本文件内的 `sorry`**：`empty_6T1_p22`（LA22:2319）、`empty_5T1_p22`（LA22:2324）
  —— 探针 `[propext, sorryAx, Classical.choice, Quot.sound]`。这两条是文件头自述的
  "the analytic core of the terminal emptiness" 巨件。
* **1 条在 LA38 是 `sorry`**：`empty_3T2`（`LocalAuto38.lean:3121`），探针含 `sorryAx`；
  且 LA38 → LA18 → LA27 → LA24 → LA20 → **LA22** 有 import 环（实测 BFS，见 §6），
  LA22 **不能** import LA38。
* **其余 11 条在 Lean 树内没有陈述**（不能新增 `sorry` 占位，AGENTS §2）。

因此本车道**不落库**：`patch.diff` 为 0 字节（BLOCKED 允许；`git apply --check` 对空补丁
报 `No valid patches in input`，属预期，见 `logs/evidence_commands.txt`）。主仓 tracked 零改动。

---

## 1. 基线与纪律

| 项 | 值 |
|---|---|
| 起始 HEAD | `001731a7`（会话开始）；交付时 HEAD `d77b6775`（`docs 续1009` 纯文档提交，代码面未动） |
| LA22 最近提交 | `055dfcea 2026-11-12 05:12:26 +0800` |
| 主仓状态 | `git status --porcelain` 空（全程未改 tracked 文件） |
| 岛编命令 | `cd lean && nice -n 19 lake env lean -o /tmp/ocbicby-w1/out/Kepler/Text/LocalAuto22.olean Kepler/Text/LocalAuto22.lean` |
| 岛编结果 | **RC=0，0 error**，`declaration uses 'sorry'` = **70**（与工单"当前 70"一致），耗时 1:17.28 |
| olean 纪律 | 新岛编 olean 与 `.lake` 已装 olean **sha1 完全相同**（`11bd6ec8988dc7c65c82556fbc7ee2df904df66f`），即探针针对的是当前源码的 olean，非 `LEAN_PATH` 假绿 |
| 并发 | 编译/探针期间 `ps aux | grep lean` 实际编译进程 ≤2（全局约束 ≤3） |

---

## 2. HOL 原证结构（`reference/flyspeck/text_formalization/local/`）

| 件 | 行 | 内容 |
|---|---|---|
| `OCBICBY.hl:4725` | `scs_arrow_sing_empty` | `scs_arrow_v39 {s} {} <=> MMs_v39 s = {}` |
| `OCBICBY.hl:4734` | `pos_imp_scs_arrow_empty` | `(!vv. BBs ==> 0 <= taustar) ==> scs_arrow_v39 {s} {}` |
| `OCBICBY.hl:4746` | `arrow_rewrite_list` | 15 项 list（`empty_3T6` 出现两次；`terminal.hl:2668` 的陈述是 `let s = scs_3T6'`，所以第 13 个合取项 `scs_3T6'` 由它覆盖；重复项无害） |
| `OCBICBY.hl:4755` | `OCBICBY` | 14 条 arrow-to-empty 的合取 |

14 条 `empty_*` 的 HOL 位置与依赖：

| # | HOL 上游（文件:行） | HOL 直接依赖（除 `taustar_taum` 外） | Lean 孪生（文件:行） | Lean 状态 |
|---|---|---|---|---|
| 1 | `Terminal.empty_3T1`（terminal.hl:2721） | `get_main_nonlinear "3603097872"`；`taum_sym2`/`delta_y_sym` | **无** | 缺陈述 |
| 2 | `Terminal.empty_3T2`（terminal.hl:2558） | `get_main_nonlinear "OMKYNLT 3336871894"` | `LocalAuto38.empty_3T2`（LA38:3121） | **sorryAx**；LA38 不可 import |
| 3 | `Terminal.empty_3T3`（terminal.hl:2598） | `get_main_nonlinear "4010906068"`；`taum_sym2` | **无** | 缺陈述 |
| 4 | `Terminal.empty_3T4`（terminal.hl:2618） | `get_main_nonlinear "6833979866"` | **无** | 缺陈述 |
| 5 | `Terminal.empty_3T5`（terminal.hl:2644） | `get_main_nonlinear "5541487347"` | **无** | 缺陈述 |
| 6 | `Terminal.empty_3T6`（terminal.hl:2668；陈述 `s = scs_3T6'`） | `get_main_nonlinear "5026777310a"` | **无** | 缺陈述 |
| 7 | `Terminal.empty_3T7`（terminal.hl:2696） | `get_main_nonlinear "2468307358"` | **无** | 缺陈述 |
| 8 | `Terminal.empty_4T1`（terminal.hl:2752） | `DELTA_Y_POS_4POINTS` + 实算术（反证 `delta_y < 0` 矛盾；**不用** mnl registry） | **无** | 缺陈述 |
| 9 | `Terminal.empty_4T2`（terminal.hl:2888） | `terminal_quad_lemma`、`ineq_5691615370_asym`、`DELTA_Y_POS_4POINTS`、`cs_adj4_EXPLICIT`、`periodic2_mod_reduce`、`get_main_nonlinear "9563139965 d"/"e"/"f"`（三个 id 都用） | **无**（`ineq_5691615370_asym` 的唯 Lean 版在 LA38:3128，**也是 sorryAx**） | 缺陈述 |
| 10 | `Terminal.empty_4T3`（terminal.hl:3943） | `terminal_quad_lemma`、`vv_quad_split_short`、`delta_4680581274`、`DELTA_Y_POS_4POINTS`、`periodic2_mod_reduce` | **无** | 缺陈述 |
| 11 | `Terminal.empty_4T4`（terminal.hl:3224） | `terminal_quad_lemma`、`get_main_nonlinear "5405130650"` + `"3603097872"`、`periodic2_mod_reduce` | **无** | 缺陈述 |
| 12 | `Terminal.empty_4T5`（terminal.hl:3331） | `terminal_quad_lemma`、`get_main_nonlinear "9096461391"` + `"2445657182"`、`periodic2_mod_reduce` | **无** | 缺陈述 |
| 13 | `Ocbicby.empty_5T1`（OCBICBY.hl:3476-3820，约 345 行） | `is_scs_5T1`、`scs_5T1_props`、`scs_5T1_generic`、`periodic_sum_shift`、`c110186`、`LEMMA_7175074394`、`angle_sum_5T1`、`terminal_pent_taum2`、`delta_diff4`、`dih_y_mono`、`MOD_EQ_MOD`、`vv_split_azim_generic`、`VPWSHTO_PRIME`、`get_main_nonlinear "2125338128"` | `empty_5T1_p22`（LA22:2324） | **sorryAx** |
| 14 | `Ocbicby.empty_6T1`（OCBICBY.hl:2860-3135，约 275 行） | `is_scs_6T1`、`scs_6T1_props`、`scs_6T1_generic`、`JKQEWGV1`、`vv_inj_lemma`、`tau_fun_azim`、`delta_y_pos`、`vv_split_azim_generic`、`terminal_hex_taum`、`get_main_nonlinear "6459846571"` | `empty_6T1_p22`（LA22:2319） | **sorryAx** |

> 注：3T 系列还用到 `Sphere.taum_sym2`（3T1/3T6 另用 `delta_y_sym`）等平凡对称重写，
> 表中不逐行列全；它们不是证明负担。
>
> 14 条 empty 共用到 **15 个去重后的 mnl registry id**（`3603097872` 被 3T1/4T4 共用；
> 4T2 的 `9563139965 d/e/f` 三个都要），全部在 Lean `mainNonlinearTerminalV11Ids_t11`（109 条）中
> （逐条 `grep -c` = 1，见 `logs/ids_list.txt` 与 `logs/evidence_commands.txt`）：
> **statement 级都拿得到**，缺的是证明/kits。

---

## 3. 点名 BLOCKED 上游（AGENTS §2）

**必需且含 `sorryAx`：**

1. `Kepler.Text.empty_6T1_p22` — `lean/Kepler/Text/LocalAuto22.lean:2319`
   `#print axioms` = `[propext, sorryAx, Classical.choice, Quot.sound]`
2. `Kepler.Text.empty_5T1_p22` — `lean/Kepler/Text/LocalAuto22.lean:2324`
   `#print axioms` = `[propext, sorryAx, Classical.choice, Quot.sound]`
3. `Kepler.Text.empty_3T2` — `lean/Kepler/Text/LocalAuto38.lean:3121`
   `#print axioms` = `[propext, sorryAx, Classical.choice, Quot.sound]`；LA38 自身注释仍标
   `BLOCKED: ... LP registry OMKYNLT 3336871894`（注释里"taustar_taum hole"已过时，该项现已证明）；
   且 **LA38 不可从 LA22 import**（import 环，见 §6）。

**必需但 Lean 树内无陈述（11 条）**：`empty_3T1`、`empty_3T3`、`empty_3T4`、`empty_3T5`、
`empty_3T6'`、`empty_3T7`、`empty_4T1`、`empty_4T2`、`empty_4T3`、`empty_4T4`、`empty_4T5`。
（AGENTS §2 禁止新增 `sorry`，所以不能只立陈述；必须连同证明一起落。）

**结论**：`OCBICBY_p22` 是本仓库"`empty_*` lane"的总装点，不是可独立收口的 sorry。
LA22 文件头 docstring 也已写明：*"discharges LocalAuto16's `JEJTVGB_case_breakdown_p16` NEEDS
marker when the `empty_*` lane lands"* —— 本次侦察与该自述一致。

---

## 4. 为什么装配侧不是问题（机器证据）

`logs/probes/AssemblyProbe.lean`（一次性 scratch，**未入库**）把 14 条 emptiness 全作为假设，
用 `pos_imp_scs_arrow_empty_p22` 逐项装配，编译 **RC=0**，且

```
'ocbicby_assembly_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
```

也就是说：一旦 14 条 `empty_*` 落地，`OCBICBY_p22` 的证明体就是 14 个
`pos_imp_scs_arrow_empty_p22 _ (empty_xx_p22 h)`（HOL 的 `REPEAT GMATCH_SIMP_TAC` 同构），
`h : main_nonlinear_terminal_v11` 在装配层甚至不被直接使用（由各 empty 消耗），无额外信任成本。

---

## 5. 探针汇总（全部针对已装 olean，sha1 与源码岛编一致）

| 名字 | `#print axioms` | 判定 |
|---|---|---|
| `OCBICBY_p22`（目标） | `[propext, sorryAx, Classical.choice, Quot.sound]` | 目标本身 sorry |
| `pos_imp_scs_arrow_empty_p22` | `[propext, Classical.choice, Quot.sound]` | ✅ 标准三 |
| `scs_arrow_sing_empty_p22` | `[propext, Classical.choice, Quot.sound]` | ✅ 标准三 |
| `empty_6T1_p22` | `[propext, sorryAx, ...]` | ❌ 必需上游 |
| `empty_5T1_p22` | `[propext, sorryAx, ...]` | ❌ 必需上游 |
| `empty_3T2`（LA38） | `[propext, sorryAx, ...]` | ❌ 必需上游且不可 import |
| `is_scs_6T1_p22` / `is_scs_5T1_p22` | `[propext, Classical.choice, Quot.sound]` | ✅ 已绿（6T1/5T1 巨件的 is_scs 段） |
| `is_scs_3T1_p22` / `is_scs_4T1_p22` | 标准三 | ✅ 已绿（抽样） |
| `dih_y_mono_p22` / `delta_diff4_p22` | 标准三 | ✅ 已绿（5T1 链的两块） |
| `MOD_EQ_MOD_SHIFT_p22` | `[propext]` | ✅ 已绿 |
| `scs_6T1_props_p22` / `scs_5T1_props_p22` | `[propext, sorryAx, ...]` | ❌ |
| `scs_6T1_generic_p22` / `scs_5T1_generic_p22` | `[propext, sorryAx, ...]` | ❌ |
| `periodic_sum_shift_p22` / `LEMMA_7175074394_p22` / `angle_sum_5T1_p22` / `terminal_pent_taum2_p22` | `[propext, sorryAx, ...]` | ❌ |
| LA38 kit：`taustar3` / `taustar_taum` / `tau3_taum` / `DELTA_Y_POS_4POINTS` / `terminal_quad_lemma` / `delta_4680581274` / `vv_quad_split_short` / `cs_adj4_EXPLICIT` / `periodic2_mod_reduce` | 标准三（`periodic2_mod_reduce`=[propext]） | ✅ 但**不可 import**（§6） |
| `ineq_5691615370_asym`（LA38） | `[propext, sorryAx, ...]` | ❌（`empty_4T2` 需要） |

原始输出：`logs/probe_axioms.log`、`logs/probe_support.log`、`logs/probe_la38.log`、
`logs/probe_assembly.log`。

---

## 6. 结构性障碍：LA38 的 kit 不可 import

实测 import BFS（`logs/tools/importgraph.py`，证据在 `logs/evidence_commands.txt`）：

```
REACHES: Kepler.Text.LocalAuto22 <- Kepler.Text.LocalAuto20 <- Kepler.Text.LocalAuto24
         <- Kepler.Text.LocalAuto27 <- Kepler.Text.LocalAuto18 <- Kepler.Text.LocalAuto38
```

即 `LocalAuto38` 传递依赖 `LocalAuto22`。3T/4T 的全部解析 kit
（`taustar_taum`、`taustar3`、`tau3_taum*`、`DELTA_Y_POS_4POINTS`、`terminal_quad_lemma`、
`delta_4680581274`、`vv_quad_split_short`、`cs_adj4_EXPLICIT`、`periodic2_mod_reduce`）
都只在 LA38，LA22 内 **零命中**（逐名 `grep -c` 全 0，见 `logs/evidence_commands.txt`）。
要在 LA22 内做 3T/4T empty，必须按仓库既有先例（LA16 对 `DELTA_Y_POS_4POINTS` 的做法）
复制 `p38_* → p22_*` 私有 kit；LA16 注释还明确写了"importing `LocalAuto38` would drag 36
unrelated sorries into the dependency graph"，即上游 import 是被有意禁止的。

---

## 7. 解除条件 / 建议工单（供编排者拆单）

`OCBICBY_p22` 关闭的**充要条件**是 14 条 emptiness 全绿。建议按成本递增拆：

| 批次 | 内容 | 关键依赖 | 备注 |
|---|---|---|---|
| E1 | `empty_3T1/3T3/3T4/3T5/3T6'/3T7`（6 条） | LA38 `taustar_taum`/`taustar3`+`tau3_taum*`+`DELTA_Y_POS_4POINTS`（均标准三，需 `_p22` 复制） + 各 1 个已注册 mnl id + 算术 | 每条约 30–60 行 Lean，kit 复制约 300–500 行（**均为估算**，未实测） |
| E2 | `empty_4T1` | 仅 `DELTA_Y_POS_4POINTS` + 实算术 | 最便宜的 4T；无 mnl |
| E3 | `empty_4T3/4T4/4T5` | `terminal_quad_lemma`、`vv_quad_split_short`、`delta_4680581274`、`periodic2_mod_reduce`（标准三）+ mnl | 与 E2 共用 quad kit |
| E4 | `empty_4T2` | 上述 + `ineq_5691615370_asym` + `"9563139965 d"/"e"/"f"` | 该 ineq 的唯 Lean 版在 LA38 也是 **sorryAx** → 需先真证 `ineq_5691615370_asym`（HOL terminal.hl:2797） |
| E5 | `empty_3T2` | `"OMKYNLT 3336871894"` LP registry | LA38 自己的 empty_3T2 就标 BLOCKED 于此 |
| E6 | `empty_5T1` | LA22 in-file 链：`scs_5T1_props`、`scs_5T1_generic`、`periodic_sum_shift`、`LEMMA_7175074394`、`angle_sum_5T1`、`terminal_pent_taum2`（均 sorry）；已绿：`dih_y_mono_p22`、`delta_diff4_p22`、`MOD_EQ_MOD_SHIFT_p22`；**不在 LA22 闭包**：`vv_split_azim_generic`（仅 LA38）、`VPWSHTO_PRIME`（仅 LA15，LA22 不可达，实测 BFS） | HOL ~345 行巨件 |
| E7 | `empty_6T1` | 同上型：`scs_6T1_props`、`scs_6T1_generic`（均 sorry）；已绿：`JKQEWGV1_p23`（LA23，LA22 可 import）、`vv_inj_lemma_p22`（LA22:1585）、`PROPERTIES_GENERIC_LOCAL_FAN_p9`（LA9，经 LA23）；**不在 LA22 闭包**：`tau_fun_azim`（仅 LA38）、`AZIM_DIHV_SAME_STRONG`（仅 LA7，不可达）、`vv_split_azim_generic`（仅 LA38）、`terminal_hex_taum`（Lean 树内无陈述） | HOL ~275 行巨件 |

14 条全绿后，`OCBICBY_p22` 本体一笔落库（14 个 `pos_imp_scs_arrow_empty_p22`），
预期 `declaration uses sorry` 70 → 69。

**本车道不建议**在 11 条陈述缺失时先动 `OCBICBY_p22` 本体：既不能减 sorry，也不能立占位。

---

## 8. 预算与交付清单

* 调用数：约 50 次工具调用（预算 ≤150）；墙钟约 40 分钟（预算 ≤3.5h）。
* 未触碰主仓 tracked 文件；未跑 `auto_gate.sh` / `lake build` / 地图仪器。
* 交付物：
  * `patch.diff` — **0 字节**（BLOCKED 豁免）
  * `DELIVERY.md` — 本文件
  * `Evidence.md` — 命令与原始输出索引
  * `logs/` — `la22_island.log`、4 份探针日志、`olean_hashes.txt`、`warning_histogram.txt`、
    `ids_list.txt`、`evidence_commands.txt`、`probes/`（4 个探针源码）、`tools/importgraph.py`
