# DELIVERY — 车道 `la22emptykit-w1`

目标（工单）：清 `empty_6T1_p22` / `empty_5T1_p22` 的前置 kit（LA22）。
本车道落库范围：**7 件真证，0 件 BLOCKED-with-patch**；工单第 3 项
`terminal_pent_taum2_p22` 判 **BLOCKED**（上游点名见 §3），不进 patch。

| # | 声明（LA22 补丁后行号） | 类别 | `#print axioms`（shadow olean 实测） |
|---|---|---|---|
| 1 | `scs_6T1_generic_p22` (:2435) | 工单 1 | `[propext, Classical.choice, Quot.sound]` |
| 2 | `scs_5T1_generic_p22` (:2456) | 工单 2 | 同左 |
| 3 | `scs_6T1_props_p22` (:2396) | 工单 1/2 的必需前置（U1） | 同左 |
| 4 | `scs_5T1_props_p22` (:2415) | 工单 1/2 的必需前置（U1） | 同左 |
| 5 | `vv_inj_lemma_p22` (:1678) | 工单 4 | 同左 |
| 6 | `azim_in_fan_azim_p22` (:1602) | 工单 4 | 同左 |
| 7 | `periodic_sum_shift_p22` (:2551) | **额余量（U4，empty_5T1 直依赖）** | 同左 |

> 说明：`scs_{6,5}T1_generic` 的 HOL 证明是 `RRCWNS_WEAK` + props 的薄包装，
> 但其 `hl` 槽必须用 props 的边长方差/周期性；props 本体仍是 `sorry` 时
> generic 必然带 `sorryAx`。故本车道按 U1+U2 一起闭（2 条 props 为 generic
> 的**必需**前置，不是顺手扩大删除面）。`periodic_sum_shift` 是工单顺序表
> 之外的额余量件，可作为独立 hunk 拆分（见 §5）。
> 新增 1 个 private helper `la22ee_vv`（:1565，HOL `Terminal.EE_vv` 的孪生）
> 与 3 个 private mod-arith helper（:2491/:2505/:2533），均零公理。

---

## 0. 判词

- **工单 1/2/4：DONE**（6 件，标准三）。
- **工单 3 `terminal_pent_taum2_p22`：BLOCKED**（AGENTS §2）。HOL 原证
  （`OCBICBY.hl:3357-3400`）唯一消费链是
  `angle_sum_5T1` → `LEMMA_7175074394` ×2 + `Pent_hex.terminal_pent_taum`；
  Lean 侧 `angle_sum_5T1_p22`/`LEMMA_7175074394_p22` 均 `sorryAx`，
  `terminal_pent_taum` 只有 LA19 的 `_p19`（`sorryAx` 且 LA19 不可 import），
  `delta_y_hex_cases`/`dih_y_sym` 无公开陈述，`taum_sym2`/`tau3_taum_40`/
  `tau_fun_azim` 不在 LA22 环境（LA38 不可达）。逐条证据见 §3。
  不搬债、不绕假桩，本件不动。
- 额余量：`periodic_sum_shift_p22` **DONE**（U4 件，docstring 的
  `Finset.sum_nbij` 路线按其备忘实现）。

---

## 1. 基线与纪律

| 项 | 值 |
|---|---|
| 起点 HEAD | `d7c3cab54f2987558733e64b0d105ebd0700db2b`（`git log -1`，`docs 续1010`） |
| 主仓状态 | `git status --porcelain` 空（全程未改 tracked 文件；`git diff --stat` 空） |
| 工作目录 | `/tmp/la22emptykit-w1/work/LocalAuto22.lean`（repo 文件的拷贝；**唯一**改动面） |
| 岛编命令（基线） | `cd lean && nice -n 19 lake env lean -o /tmp/la22emptykit-w1/out/base/Kepler/Text/LocalAuto22.olean Kepler/Text/LocalAuto22.lean` |
| 岛编命令（补丁） | `cd lean && nice -n 19 lake env lean -R /tmp/la22emptykit-w1/work -o /tmp/la22emptykit-w1/out/patched/Kepler/Text/LocalAuto22.olean /tmp/la22emptykit-w1/work/LocalAuto22.lean` |
| 基线结果 | **RC=0 / 0 error**；`declaration uses 'sorry'` = **70**；warning 总数 99（1:19.58） |
| 补丁结果 | **RC=0 / 0 error**；`declaration uses 'sorry'` = **63**（**恰少 N=7**）；warning 总数 92（1:20.84） |
| 警告面 | 直方图逐类 diff：**只有** `declaration uses sorry` 70→63；其余 12 类计数逐字不变（`logs/warning_histogram_{base,patched}.txt`） |
| olean 纪律 | 基线 olean sha1 = `11bd6ec8988dc7c65c82556fbc7ee2df904df66f`，与安装 `.lake/build/lib/lean/Kepler/Text/LocalAuto22.olean` **完全相同**（源码与安装 olean 同步，自证）；补丁 olean sha1 = `c50d2b63f10d9c5d88f53ed7d0d12958145a9e21` |
| 探针纪律 | 装 shadow（`.lake` 目标模块级）→ `lake env lean` 探 → 立刻回灌基线 olean；回灌后 sha1 复测 = `11bd6ec…`（见 §4 与 `logs/shadow_timeline.txt`） |
| 并发 | 本车道全程单编译进程；实测同时存在的真编译 ≤2（另车道 1 + 本车道 1），满足全局 ≤3 |
| 删除面 | `-` 面 = **7 行 `  sorry`**，零声明删除、零陈述/签名/docstring 语义改动 |
| patch | 相对 HEAD，4 hunk，`+244 / -7`；`git apply --check` **PASS** |

---

## 2. 逐件：HOL 原证 → Lean 孪生 → 证明路线

### 2.1 `scs_6T1_props_p22` / `scs_5T1_props_p22`（U1）

HOL `OCBICBY.hl:2806/3148`，四元组：
`k = 6/5`、`scs_basic`、`scs_diag ⇒ cstab ≤ dist`、`BBs ⇒ 边长 = 2`。

Lean 证明（4 + 4 行级）：
1. `k`：`rfl`（`scs6T1/scs5T1 := mkUnadornedV39 k …`）。
2. `scsBasicV39`：`scs_basic_unadorned_p22`（标准三）。
3. 对角：`BBsV39` 的 `s.a i j ≤ dist` 槽 + `scs_diag_cs_adj_p22`（`csAdj k 2 cstab i j = cstab`）。
4. 边：`BBsV39` 的 `a ≤ dist ≤ b` 夹 + `csAdj_adj_p22 (1 < k)`（两侧都归 2）+ `linarith`。

依赖（全部实测标准三）：`scs_basic_unadorned_p22`、`scs_diag_cs_adj_p22`、
`csAdj_adj_p22`、`h0_eq_p22`（仅为 `rfl` 换成 `1.26`）。

### 2.2 `scs_6T1_generic_p22` / `scs_5T1_generic_p22`（工单 1/2；U2）

HOL `OCBICBY.hl:2831/3173`：`MATCH_MP_TAC RRCWNS_WEAK`，随后
`REWRITE_TAC[arith 'i+6-1 = i+5']` + 周期性把 `dist(vv i, vv(i+k-1))` 化为
相邻边 `dist(vv(i+5), vv(SUC(i+5))) = 2`，`h0 = 1.26` 收口。

Lean 证明：`RRCWNS_WEAK_p22 h scs6T1 vv hB (3<6) ht is_scs_6T1_p22
props.2.1 (props.2.2.1 …) hl`；`hl : Lunar →` 四槽：
- 边长 = 2（props）⇒ `≤ 2*h0`（`linarith [h0_eq_p22]`）；
- `dist(vv i, vv(i+5)) = 2`：`props` 在 `i+5` 的边 + `BBsV39.2.1 i : vv(i+6)=vv i`
  + `dist_comm`（`(i+5)+1` 与 `i+6` 核归约相等）；5T1 同形换 `i+4`/`i+5`；
- 两个 `norm = 2 ∨ dist = 2` 槽取 `Or.inr`。

依赖：`RRCWNS_WEAK_p22`（实测标准三）、`is_scs_6T1_p22`/`is_scs_5T1_p22`
（标准三）、`h0_eq_p22`、上文 props。

### 2.3 `vv_inj_lemma_p22`（工单 4）

HOL `OCBICBY.hl:2306`（`is_scs_v39` 的 `2 ≤ a i j` 槽 + `BBs` 的 `a ≤ dist`，
反证 `dist = 0`）。

Lean（~12 行）：`h1` 展开取第 16 合取（`∀ i j, i < s.k ∧ j < s.k ∧ i ≠ j → 2 ≤ s.a i j`），
`h2.2.2.1` 取 `s.a i j ≤ dist`，`hvij` 把 `dist` 归零，`linarith`。
零新依赖。

### 2.4 `azim_in_fan_azim_p22`（工单 4）

HOL `OCBICBY.hl:2225`：`EE_vv`（terminal.hl:1254）算邻边集
`{vv(SUC i), vv(i+k-1)}`，再 `AZIM_CYCLE_TWO_POINT_SET` 取两元集的方位角。

Lean 路线（与本文件 `azimInFan` 的 `sigmaFan` 渲染一致，未复制 `azimCycle`）：
1. **新 private `la22ee_vv`**：`ee (vv i) (range fun j => {vv j, vv(j+1)}) =
   {vv(i+1), vv(i+(k-1))}`。用 `periodic_mod_eq_p23` 把任意 `j` 归结到残类，
   `hinj` 在 `[0,k)` 上分离，分两种 `Set.pair_eq_pair_iff` 情形还原 `i+1` /
   `i+k-1`；反向用 `j=i` 与 `j=i+k-1`（`hper i` 收 `vv(i+k)=vv i`）。
2. `vv(i+1) ≠ vv(i+k-1)`：残类若相等则 `k ∣ (k-2)`，与 `3 ≤ k` 矛盾
   （`Nat.modEq_iff_dvd'` + `Nat.le_of_dvd`）。
3. `1 < ncard`：`Set.ncard_pair`。
4. `sigmaFan 0 univ E vv_i vv_{i+1}`：`setOfEdge = ee`（`V = univ`），
   非单点 ⇒ ε-分支；`Classical.epsilon_spec` 的谓词含 `w ≠ u`，两元集里
   只剩 `vv(i+k-1)`；`rw [hsig]` 收口。

依赖（实测标准三）：`AZIM_CYCLE_TWO_POINT_SET` 路线**不需要**；
`periodic_mod_eq_p23`（`[propext]`）、`Nat.modEq_iff_dvd'` 等。

### 2.5 额余量 `periodic_sum_shift_p22`（U4）

HOL `OCBICBY.hl:3204`（`Oxl_def.periodic_sum` + `BIJ_SUM`）。
Lean：按其 docstring 备忘用 `Finset.sum_nbij'`
（`i a = (a + n - j % n) % n`、`jmap b = (j + b) % n`）。
新增 3 个 private helper：`la22sum_shift_arith1/arith2/mod`
（`Nat.ModEq` 手算，`Nat.add_sub_of_le` / `Nat.sub_add_cancel` /
`Nat.ModEq.add_right_cancel'`）。两侧求和只差旋转置换，`periodic_mod_eq_p23`
把 `f` 拉回残类。零公理，零新依赖。

---

## 3. `terminal_pent_taum2_p22` — BLOCKED 点名（AGENTS §2）

HOL `OCBICBY.hl:3357-3400` 的全部直接上游与 Lean 实测：

| HOL 引用 | Lean 孪生 | 实测 | 判定 |
|---|---|---|---|
| `angle_sum_5T1`（:3317） | `angle_sum_5T1_p22`（LA22:2461 补丁后） | `[propext, sorryAx, …]`（`logs/probe_P7_blocked.log`） | **BLOCKED（in-file sorry）** |
| `Terminal.get_main_nonlinear "6789182745"` / `"4887115291"` | `mainEstimate_6789182745` / `_4887115291`（LA1 定义） | 定义，无公理（但只服务上面的 `angle_sum_5T1`） | OK，但无独立路径 |
| `LEMMA_7175074394` ×2 | `LEMMA_7175074394_p22`（LA22:2440 补丁后） | `[propext, sorryAx, …]` | **BLOCKED（in-file sorry）** |
| `Pent_hex.terminal_pent_taum`（pent_hex.hl:2223） | 仅 `terminal_pent_taum_p19`（LA19:1251） | `[propext, sorryAx, …]`（`logs/probe_P14_la19.log`）；且 import 图实测 `closure(LA19) ∋ LocalAuto22` ⇒ LA22 **不可** import LA19（成环） | **BLOCKED（无可用陈述）** |
| `Pent_hex.delta_y_hex_cases`（pent_hex.hl:2395） | **无公开陈述**（全树仅 LA11 docstring 提及） | — | **BLOCKED（无陈述；AGENTS §2 不许立壳）** |
| `Nonlinear_lemma.dih_y_sym`（nonlinear_lemma.hl:506） | **无公开陈述** | — | **BLOCKED（无陈述）** |
| `Terminal.taum_sym2` | `taum_sym2` 不在 LA22 环境（`#check` unknown；LA38:1655，标准三但不可达） | — | **BLOCKED（不可达）** |
| `Terminal.tau3_taum_40` / `tau_fun_azim` | 同上（LA38:1314 / :2439，均不在 LA22 环境） | — | BLOCKED（不可达；`terminal_pent_taum2` 本体实际不用 `tau_fun_azim`） |

结论：`terminal_pent_taum2_p22` 的证明面**完全覆盖**在至少两条 `sorryAx`
陈述（`angle_sum_5T1_p22`、`LEMMA_7175074394_p22`）之下，另有 3 条无陈述/
不可达结构缺口。本件不动；**不新增 `sorry` 壳、不加 `axiom`、不绕假桩**。
`angle_sum_5T1_p22` 若要清，需要 `get_main_nonlinear` 三条 LP id 的真估计
（`6789182745`/`4887115291`）+ `dih_y_sym` + `delta_y_hex_cases` + LEMMA，
属独立巨件（HOL ~80 行 dense），建议单独立项。

---

## 4. 探针与 olean 纪律（新纪律：装 shadow → 探 → 回灌）

1. 基线快照（`logs/base_compile.log` + `out/base/…olean`）：sha1 = `11bd6ec…`，
   **与安装 olean 相同** ⇒ 安装 olean 就是当前源码，探针不是假绿。
2. 基线声明盘点（`logs/probe_P1_ax.log`）：`RRCWNS_WEAK_p22`/`is_scs_6T1/5T1`/
   `scs_basic_unadorned`/`scs_diag_cs_adj`/`csAdj_adj`/`DIHV_EQ_DIH_Y_4PT_B`/
   `DELTA_Y_POS_4POINTS_B`/`dih_y_mono` 全标准三；7 个目标件全 `sorryAx`
   （闭前基线）；`empty_6T1/5T1` 等巨件仍 `sorryAx`。
3. 补丁岛编 → 装 shadow：
   `.lake/build/lib/lean/Kepler/Text/LocalAuto22.olean` ← 补丁 olean
   （sha1 `c50d2b63…`），跑 `logs/probe_shadow_final.log`，**立刻**回灌基线
   olean；回灌后 sha1 = `11bd6ec…`（逐字见 `logs/shadow_timeline.txt`）。
4. `logs/probe_shadow_final.log` 结果：
   - 7 个闭件全部 `[propext, Classical.choice, Quot.sound]`；
   - 9 个已绿回归件全部标准三（`RRCWNS_WEAK_p22` 等，无回归）；
   - `empty_6T1_p22` / `empty_5T1_p22` / `terminal_pent_taum2_p22` /
     `sol_local_azim_p22` / `angle_sum_5T1_p22` / `LEMMA_7175074394_p22` /
     `EAR_SOL_NN_p22` / `DIH_IMP_EULER_A_POS_p22` 仍 `sorryAx`（未动）。
5. **给编排者的风险注**：shadow 窗口约 2026-11-12 08:01:5x–08:02:09（本机时间），
   同刻有另一车道编译进程（`ps` 实测 pid 23668 100% CPU）。`closure(LocalAuto21) ∋
   LocalAuto22`（实测 import 图），若该车道恰在窗口内起编 `LocalAuto21`，
   其 olean 可能引用 shadow 的 LA22。**落库后请让 `g482-482-w4` 重跑一次目标文件
   的 `lake env lean`**；或编排者落库本 patch 后统一 invalidate。
   shadow 本身零 `sorryAx`，不会造成"假绿"性质的错误，只是 import 基线漂移。
6. `-R` 用法：`lake env lean` 默认拒绝树外输入文件（`must be contained in root
   directory`）；`-R /tmp/la22emptykit-w1/work` 后可用绝对路径输入，oleal 输出到
   `-o` 指定路径。主仓 tracked 全程零改动。

---

## 5. 拆分/落库建议

- 本 patch 4 个 hunk 可独立 `git apply --only` 拆单（按 `@@` 段）：
  1. `azim_in_fan_azim_p22` + `la22ee_vv`；
  2. `vv_inj_lemma_p22`；
  3. `scs_{6,5}T1_props` + `scs_{6,5}T1_generic`（2×2 四件，generic 依赖 props，**不可再拆**）；
  4. `periodic_sum_shift_p22`（额余量；若编排者认为超出本波范围，可单独入库）。
- 建议 commit message 记：7 件、`70→63` sorry（N=7）、patch sha1 前
  `11bd6ec…` 后 `c50d2b63…`。
- 落库后请重跑 `auto_gate.sh`（本车道未跑，按 AGENTS §3 由编排者执行）。

## 6. 下一步（本车道未做，交下一波）

1. `sol_local_azim_p22`：`azim_in_fan_azim_p22` 已绿，但还需 `setSum` over
   `range` 的置换引理（LA18 `la18sz_setSum_FF` 不可达；LA22 闭包内无公开版），
   估计 ~60–100 行；它是 `empty_6T1` 的直依赖（empty-la22-w U3）。
2. `EAR_SOL_NN_p22` / `DIH_IMP_EULER_A_POS_p22`（U4，文件内独立件）。
3. `vv_split_azim_generic` 的 `_p22`（U5，最高风险；LA38 原版仍 BLOCKED）。
4. LA38 三件 `_p22` 复制：`tau_fun_azim`、`tau3_taum_40`、`taum_sym2`（U6，机械搬运）。
5. `terminal_hex_taum`（U7，先立陈述+同笔带证）/ `VPWSHTO` 等价物（U8）/
   LA7 `AZIM_DIHV_SAME_STRONG` import 决策（U9）。
6. `terminal_pent_taum2_p22`：先清 `angle_sum_5T1_p22`（含 LEMMA + LP id 真估计）。

## 7. 预算

- 工具调用 ~65 次（工单预算 ≤120）；墙钟 ~1h50m（≤3h）。
- 全部编译为独立 `nice -n 19 lake env lean`（2 次整文件岛编：基线 1:19.58、
  补丁 1:20.84；其余为秒级探针）；未跑 `lake build` / `auto_gate.sh` /
  地图仪器；未 commit、未 apply 到主仓。
