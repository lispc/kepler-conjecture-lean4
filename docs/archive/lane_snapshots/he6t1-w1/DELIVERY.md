# DELIVERY — he6t1-w1（6T1 的 `hE`：把残余压到只剩 `ht4nn`）

基线：主仓 `2cd7f37c`（worktree `/tmp/he6t1-w1`；落单时主仓 HEAD 已前进到
`c9d55133`（仅 docs 提交），`patch.diff` 对 `c9d55133` 亦 `git apply --check` PASS）。
单车道、零 commit/push、零 `lake build`/`auto_gate`/地图仪器、主仓 tracked 零改动。
单 lean（`nice -n 19`，起编前 `pgrep -x lean` = 0/1）。

## 0. 判词

**GO（带目标陈述修正）** —— 6T1 的两条残余输入压到**一条**：只剩 `ht4nn`。
`hE` 已证、探针**恰标准三**；两条 `_only` 条件件已证、探针恰标准三。

**陈述修正（必须记录）**：工单 §0 的**无条件** `hE_6T1` 是**假的**（反例 = 半径 2 正六边形，
Euler-A = −4 < 0，而它是合法 `BBsV39 scs6T1` 且 `ConvexLocalFan` 两条合取均满足；
见 `RECON.md` §2 与本文 §4）。正确形态 = HOL `empty_6T1` 的
`PROOF_BY_CONTR_TAC` 形态：

```lean
theorem hE_6T1 (h : main_nonlinear_terminal_v11) (vv : ℕ → V3)
    (hB : BBsV39 scs6T1 vv) (ht : taustarV39 scs6T1 vv < 0) :
    0 ≤ yOfX eulerAx_p19 ‖vv 0‖ ‖vv 2‖ ‖vv 4‖ (dist (vv 2) (vv 4))
      (dist (vv 0) (vv 4)) (dist (vv 0) (vv 2))
```

两条 `_only` 件**陈述逐字按工单**（只留 `ht4nn`），内部在 `by_contra` 的
`taustar < 0` 分支用上述条件形 `hE_6T1`。

## 1. 交付内容（+580/−0，零删除）

| 文件 | 变化 | 内容 |
|---|---|---|
| `lean/Kepler/Text/LocalAuto19Euler.lean` | **+550（新文件）** | `hE_6T1`（条件形）+ 2 条 private helper（`he6t1_setSum_six`、`he6t1_four_sol0_lt_pi`）；模块文档串含完整推导链 |
| `lean/Kepler/Text/LocalAuto22Close.lean` | **+30/−0** | ① `import Kepler.Text.LocalAuto19Euler`（插在 `import Kepler.Text.LocalAuto19` 之后，工单指定位置）；② `empty_6T1_p22_of_ht4nn_only`（在 `empty_6T1_p22_of_ht4nn` 之后，位置按工单）；③ `OCBICBY_6T1_p22_of_ht4nn_only`（紧随其后） |

未改动任何既有声明/陈述；Close 的 2 条基线 `sorry`（`empty_6T1_p22`（:1604）、
`OCBICBY_p22`（:1836））原样保留（编译日志 2 条 `declaration uses sorry` = 基线同数）。

### 新声明清单

| 件 | 行 | 说明 |
|---|---|---|
| `he6t1_setSum_six` | 60 | `setSum {i|i<6} g = g 0 + … + g 5`（private） |
| `he6t1_four_sol0_lt_pi` | 71 | `4·sol0 + 0.712 < π`（private；`g4d_sol0_bounds` + `Real.pi_gt_three`） |
| `hE_6T1` | 81 | 偶三元 Euler-A 非负（条件形；HOL `OCBICBY.hl:3105-3125`） |
| `empty_6T1_p22_of_ht4nn_only` | Close | `ht4nn` ⇒ `0 ≤ taustarV39 scs6T1 vv`（**工单陈述**） |
| `OCBICBY_6T1_p22_of_ht4nn_only` | Close | `ht4nn`(∀) ⇒ `scsArrowV39 {scs6T1} ∅`（**工单陈述**） |

### 与工单模板的差异（全部报备）

1. **`hE_6T1` 带 `h` + `taustar < 0`**：见 §0/§4。无条件形假，且 HOL 原文也在
   `PROOF_BY_CONTR_TAC` 下证（`OCBICBY.hl:3105`）；`Generic`（非共线供给）只能由
   `scs_6T1_generic_p22`（需 `taustar < 0`）给出 —— 无条件的非共线本身也无来源。
2. **`OCBICBY_6T1_p22_of_ht4nn_only` 不是逐字消费 `OCBICBY_6T1_p22_of_ht4nn`**：
   后者的假设是**无条件 ∀-形 `hE`**，不可满足（§4）；因此 `_only` 版**镜像**其证明模板
   （`rw [scs_arrow_sing_empty_p22]` + `ext vv` + 逐点 `hneg : taustar < 0` + 条件形 `hE_6T1`）。
   `empty_6T1_p22_of_ht4nn_only` 则**逐字**消费已证的 `empty_6T1_p22_of_ht4nn`
   （`empty_6T1_p22_of_ht4nn h vv hB (hE_6T1 h vv hB hlt) ht4nn`）。
   已证的 `OCBICBY_6T1_p22_of_ht4nn`（双输入 ∀-形）保留不动，可作双输入上限的存档件。
3. **新模块 import 面**：`LocalAuto22` + `LocalAuto19` + `Gamma4EnvNum` + `Mathlib`
   （工单写 "LA19 + Mathlib；LA19 闭包已含 LA22/LA38 的 scs kit" —— 实测**不成立**：
   LA19 只 import LA18/SphereKit/LA4/Mathlib，`EAR_SOL_NN_p22`/`azim_*`/`scs_6T1_generic_p22`
   都在 LA22，故必须显式 import LA22；`g4d_sol0_bounds` 在 Gamma4EnvNum）。
   **无环**：LA22/LA19/Gamma4EnvNum 均不 import Close，均不 import 本新模块。
   未 import Close/LA16（工单禁令）✓。

## 2. 验证（全部本车道亲跑；RC + error 计数 + 探针 axioms 三检）

### 直编（岛协议：worktree 源码 + pool symlink farm + 主仓 LEAN_PATH）

```
LEAN_PATH="/tmp/he6t1-w1/pool:<主仓 lake env LEAN_PATH>" nice -n 19 lean -o <pool>/Kepler/Text/<Mod>.olean Kepler/Text/<Mod>.lean
```

| 文件 | RC | error 计数 | 备注 |
|---|---|---|---|
| `LocalAuto19Euler.lean` | **0** | **0** | `logs/build_euler_r1.log` |
| `LocalAuto22Close.lean` | **0** | **0** | `logs/build_close_r1.log`；2 条基线 `sorry` warning（与改前同数） |

### 探针（`#print axioms`，编排者需亲跑复核）

```
'Kepler.Text.hE_6T1'                        depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.empty_6T1_p22_of_ht4nn_only'   depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OCBICBY_6T1_p22_of_ht4nn_only' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.hex_tower_hnum_p22'            depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.empty_6T1_p22_of_ht4nn'        depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OCBICBY_6T1_p22_of_ht4nn'      depends on axioms: [propext, Classical.choice, Quot.sound]
```

日志：`logs/probe_euler_axioms.log`、`logs/probe_close_axioms.log`。**恰标准三，零 sorryAx**。

### patch

`patch.diff`（604 行）：头 `diff --git a/lean/... b/lean/...` 双侧正确
（新文件 /dev/null → b/lean/…）；`git apply --check --stat` 对主仓
`2cd7f37c` **PASS**，对落单时 HEAD `c9d55133` 亦 **PASS**
（`2cd7f37c..c9d55133` 只有 docs 提交，Close 未动）。

禁项零：新文件与 Close 增量里 `sorry|admit|native_decide|axiom` 全 **NONE**（grep 复核）。

## 3. 数学路线（机检版，详见 `RECON.md` §3）

`DIH_IMP_EULER_A_POS_p22`（LA22:286）⇐ 三非共线（`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`，
`Generic` 来自 `scs_6T1_generic_p22`）+ `ΣdihV(even) < 2π` + 距离箱。
`ΣdihV < 2π` 的推导：fan 方位角拆分 × `EAR_SOL_NN` 的三条实心角下界
⇒ `h ≤ Σ t_i − 3π`；再由 `tau_fun_azim` + `dsv_unadorned` 把 `taustar < 0` 展开为
`Σ rho_i t_i < 4(π+sol0) + 0.712`，`rho_i ≥ 1` ⇒ `Σ t_i < 4π + 4sol0 + 0.712`
⇒ `h < π + 4sol0 + 0.712 < 2π`（`4·0.551408 + 0.712 < 3 < π`）。全程树内件，零新 registry 条目。

## 4. 反例（目的：为何无条件 `hE` 不可证）

半径 2 正六边形 `vv i = 2(cos 60°i, sin 60°i, 0)`：`BBsV39 scs6T1` 成立
（半径 2 ∈ [2,2.52]；邻边 2；对角 2√3 ∈ [3.01,6]；`ConvexLocalFan` 两条合取手验成立——
`azimInFan = π ≤ π`、`V ⊆ wedge` 因全部方位角 ∈ {0,π}），但
`yOfX eulerAx_p19 2 2 2 (2√3)³ = 8 + 3·2·(8−12)/2 = −4 < 0`。
该点 `taustar ≈ 2π − 4sol0 − 0.712 ≈ 3.366 > 0`，故与 HOL `empty_6T1`（结论是
`0 ≤ taustar`）**不矛盾**；它只证明「无条件 hE」这条**中间引理**不可证，
HOL 的 eulerA 分支本来就在 `taustar < 0` 反证假设下运行。
完整坐标/数值/逐合取对表见 `RECON.md` §2。

## 5. 残余与下一步

- 6T1 残余：**`ht4nn` 一条**（`∀ y1 y2 y3 y5` 箱的 `0 ≤ taum`；LP 义务口径见
  `ocbicby6t4-w1/LP-OBLIGATION-6T1.md` §O1）。补齐后
  `empty_6T1_p22 := empty_6T1_p22_of_ht4nn_only h vv hB ht4nn`（删除面恰 1 个 `sorry`），
  `OCBICBY_6T1_p22` 同理（删除面恰 1 个）。
- 若编排者决定不再补 `ht4nn`，本单交付也可直接用于 `OCBICBY_p22` 的条件面。

## 6. 快照

`patch.diff` / `DELIVERY.md` / `Evidence.md` / `RECON.md` / `STATUS.md` /
`b/`（基线 `LocalAuto19.lean`、`LocalAuto22Close.lean` 副本）/ `logs/`（4 份）——
全部在 `~/c17_backup/lane_snapshots/he6t1-w1/`。
