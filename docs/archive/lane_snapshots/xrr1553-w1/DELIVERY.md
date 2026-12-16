# DELIVERY — lane xrr1553-w1 (2026-11-13)

LocalAuto29 N4 双件（5M2/HIJQAHA 线）：`xrr_le_1553_p29` + `xrr_le_1553_BB_p29`。
陈述逐字节未动（面 = 恰 2 条 `sorry` 删除 + 证明体 + 3 条 private 辅助件 + DISCHARGED 注记）。

## 1. 结论

| 件 | 状态 | 编译 | axioms 探针 |
|---|---|---|---|
| `xrr_le_1553_p29` (LA29) | PROVED | RC=0, error 0（logs/compile_w1.log） | `[propext, Classical.choice, Quot.sound]`（logs/probe_xrr1553.log） |
| `xrr_le_1553_BB_p29` (LA29) | PROVED | 同上（同文件一次编译） | 同上 |
| `p29keitdwb` / `p29arcV_eq_acs` / `p29xrr_two_le_four`（新增 private） | PROVED | 同上 | 随主件一并检查 |

行数分解（净增 164）：`p29keitdwb` 23 / `p29arcV_eq_acs` 23 /
`p29xrr_two_le_four` 13 / `xrr_le_1553_p29` 证明体+注记 101 /
`xrr_le_1553_BB_p29` 12+注记 17。

- patch：`patch.diff`（单文件 LA29；+170/−6 = 净 +164 行；`git apply --check`
  实测通过）。基线：车道开工时 HEAD `71b141f3`；交付前 HEAD 已漂至 `55d93005`
  （编排者并行落库 LA21/docs），期间 **LocalAuto29 内容零改动**（基线 vs 现 HEAD
  md5 均 `0ad774bd…` 逐字节一致），补丁对现 HEAD 复验 `git apply --check` 通过。
- 零新增 import（详见 §4 import 闸核验）；主仓 tracked 文件零改动。
- 净增 164 行，远低于 450 行预算。

## 2. 证明路线（xrr_le_1553_p29）

HOL 总链：`arcV 0 v u ≤ 2π/3 = arccos(-1/2)`，再经 `arclength_xrr` 把 `arcV` 接到
`arccos(1 - xrr/8)`，由 `ACS_MONO_LE_EQ` 单调收口 `xrr ≤ 12 ≤ 15.53`。

Lean 实现（每件括号 = 文件内行号，HEAD 基准 + 偏移）：

1. annulus 下界：从 `ballAnnulus` 拆 `2 ≤ ‖v‖, ‖u‖, ‖w‖`（simp 同款
   `ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt,
   dist_zero_right`）。**上界 `2.52` 全程不用**（勘误 HOL 表面依赖：
   `ckq_in_ball_annulus` 的双边只用到下界）。
2. `p29xrr_two_le_four`（私有）：`2 ≤ a, b ⇒ xrr a b 2 ≤ 4`，一次性 nlinarith
   （`a²+b²-4-ab = (a-b)²+(a-2)(b-2)+2(a-2)+2(b-2) ≥ 0`）。对应 HOL `OIQKKEP`
   的核心（HIJQAHA.hl:3524-3533 经 `xrr_increasing`/`xrr_decreasing` 的单调链）。
3. 2-边 ⇒ 角 ≤ π/3：`p29arcV_eq_acs`（`arcV 0 a b = arccos(1 - xrr ‖a‖ ‖b‖ (dist a b)/8)`，
   私有复制 VasArcKit.lean:58 的 `vasArcKit_arcV_eq_acs`）+ `dist v w = 2` 代入 +
   `Real.arccos_le_arccos` + `arccos(1/2) = π/3`（直接 `arcsin_sin`+`sin_pi_div_six`，
   与在案的 `ARC_222_p29` 同型但不经 `arcLength`）。
4. 球面三角不等式：`p29keitdwb`（私有复制 YebwjngKit.lean:134 的 `KEITDWB_kit` =
   HOL `ARCV_INEQUALTY` trig2.hl:1048）⇒ `arcV 0 v u ≤ arcV 0 v w + arcV 0 w u ≤ 2π/3`。
5. 收口：`arcV 0 v u = arccos(1 - xrr ‖v‖ ‖u‖ ‖v-u‖/8)`；`cos` 在 `[0,π]` 反单调
   （`Real.cos_le_cos_of_nonneg_of_le_pi`）⇒ `cos(2π/3) = -1/2 ≤ 1 - xrr/8`
   （`cos_arccos` 需要 `-1 ≤ 1-xrr/8 ≤ 1` 即 `0 ≤ xrr ≤ 16`，由**非严格**三角不等式
   `|‖v‖-‖u‖| ≤ ‖v-u‖ ≤ ‖v‖+‖u‖`（`abs_norm_sub_norm_le`/`norm_sub_le` +
   `mul_self_le_mul_self`）给出）。`xrr ≤ 12`，`12 ≤ 15.53` norm_num 收尾。

**与 HOL 的两处实质偏离（均记录，非陈述改动）**：

- HOL 走 `arclength`（atn2 定义）+ `arclength_xrr`（需 strict `ups_x > 0`，
  由 `NOT_COL_EQ_UPS_X_POS` 从非共线取）。Lean 侧 `p29arcV_eq_acs` 从 `arcV` 定义
  直接展开余弦律，等价且更短；`cos_arccos` 只需**非严格** `0 ≤ xrr ≤ 16`，
  纯三角不等式即得 ⇒ **非共线假设 `_hcol` 在本证明中真实未用**（原 HOL 用它只是
  为了 strict 三角形条件上 `arclength_xrr`）。结论在有该假设下当然为真。
- HOL 的 `OIQKKEP` 经 `arclength 2 2 2 = π/3`（= 在案 `ARC_222_p29`）；本证直接
  `arccos(1/2) = π/3`，`arclength` 完全不进场。

`xrr_le_1553_BB_p29`：主件对 `(v i, v (i+2), v (i+1))` 的直应用；annulus 成员性
取 `hbb.1 (Set.mem_range.mpr ⟨i, rfl⟩)`（`BBsV39` 首合取 `Set.range v ⊆ ballAnnulus`，
= HOL `WL_IN_BALL_ANNULUS` Nuxcoea.hl:192 的使用方式，与 VasArcKit.lean 的
`vasArcKit_annulus` 同款）。22 行小件。

## 3. HOL 行段对照

| HOL（reference/flyspeck） | 内容 | Lean 落点 |
|---|---|---|
| HIJQAHA.hl:3517-3557 `xrr_le_1553` | annulus 情形分析 + xrr 包络 | `xrr_le_1553_p29` 全程 |
| HIJQAHA.hl:3523 `ckq_in_ball_annulus` | annulus ⇒ `2 ≤ norm`（+`≤ 2.52`，未用） | simp 拆 `ballAnnulus` |
| HIJQAHA.hl:3524-3525 `ARCV_INEQUALTY` | `arcV 0 v u ≤ arcV 0 v w + arcV 0 w u` | `p29keitdwb` |
| HIJQAHA.hl:3526-3529 `OIQKKEP` ×2 (+`ARC_222`) | 2-边 ⇒ `arcV ≤ π/3` | `p29xrr_two_le_four` + `Real.arccos_le_arccos` |
| HIJQAHA.hl:3544-3545 `arcVarc`+`IMP_NORM_FAN` | `arcV 0 v u = arclength (norms)` | `p29arcV_eq_acs`（直达 acs 形） |
| HIJQAHA.hl:3548 `arclength_xrr` | `arclength = acs(1 - xrr/8)` | `p29arcV_eq_acs` 恒等式 |
| HIJQAHA.hl:3549-3551 `ACS_NEG`+`ACS_MONO_LE_EQ` | `acs x ≤ acs y ↔ y ≤ x` | `Real.cos_le_cos_of_nonneg_of_le_pi` + `cos_arccos` |
| HIJQAHA.hl:3559-3567 `xrr_le_1553_BB` | 主件 + `WL_IN_BALL_ANNULUS` | `xrr_le_1553_BB_p29` |
| trig2.hl:1048-1049 `ARCV_INEQUALTY` 陈述 | p≠u,v,x ⇒ 角三角不等式 | 同上 `p29keitdwb` |
| OCBICBY.hl:1137-1160 `arclength_xrr` | （引用，未走） | 同上 |
| appendix.hl:809 `xrr` 定义 | `8(1-(y1²+y2²-y6²)/(2y1y2))` | LocalAuto1.lean:935 同形 |

## 4. import 硬闸核验（工单要求）

LA22 kit（`xrr_sym/bounds_2/increasing/decreasing/arclength_xrr_p22`）**全部未消费**：
路线只需 `xrr` 定义（LA1，本就已 import）+ Mathlib。仍跑了 BFS 脚本验证
（脚本与输出存 logs/bfs_import_closure.log）：

- `LocalAuto22` 闭包 91 个模块，**不触及 LocalAuto29**，且 LA22 本就在 LA29 传递闭包内
  （`LA29→LA24/LA26→…→LA22`，alreadyInLA29closure=True）⇒ 若需要本可安全 import；
- `YebwjngKit`/`VasArcKit` 闭包**触及 LocalAuto29**（它们 import LA28/33/34 等回边）
  ⇒ 明确不可 import；这正是 `KEITDWB_kit`/`vasArcKit_arcV_eq_acs` 必须就地
  私有复制的原因（复制的是公开证明文本，无新增公理面）。

## 5. 验证

- 岛编译：`env LEAN_PATH=<island> nice -n 19 lean Kepler/Text/LocalAuto29.lean -o …`
  RC=0、**error 0**（logs/compile_final.log；24 s、峰值 1.6 GB；warnings 与基线同口径，
  新增区段唯一 warning 已消——`p29keitdwb` 三未用假设改名 `_hxp/_hup/_hvp`；
  :3909 的 `declaration uses sorry` 为下游在案 `SCS_5M2_IMP_SCS_5T1_p29`，非本车道件）。
  岛 farm：主仓 `.lake` 只读经 symlink，零写穿；单 lean 编译，编译前 guard：lean=0、p=1。
- 探针（拼接法：岛副本尾部加 `#print axioms`，重编 RC=0）：输出原文
  （logs/probe_xrr1553.log）：
  ```
  '_private.Kepler.Text.LocalAuto29.0.Kepler.Text.p29keitdwb' depends on axioms: [propext, Classical.choice, Quot.sound]
  '_private.Kepler.Text.LocalAuto29.0.Kepler.Text.p29arcV_eq_acs' depends on axioms: [propext, Classical.choice, Quot.sound]
  '_private.Kepler.Text.LocalAuto29.0.Kepler.Text.p29xrr_two_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.xrr_le_1553_p29' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.xrr_le_1553_BB_p29' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- 陈述冻结：diff 的面 = 恰 2 `sorry` + 4 旧 DISCHARGES 注释行删除（logs/diff_face.txt），
  定理头/签名行零改动（`git apply --check` 已过，应用后即本工作副本）。

## 6. 新雷区 / 勘误

1. **`Real.arccos_le_arccos` 在本版 Mathlib 无需边条件**（`arccos` 有 junk 钳制），
   反向（`arccos x ≤ arccos y ⇒ y ≤ x`）**没有 iff 版**——收口须走
   `cos` round-trip（`cos_arccos` 需非严格双边界），这同时解释了为何
   HOL 的 strict `ups_x>0` 链可整段绕开。
2. **`-rn` 是 `rg` 的 replace 旗标**：`rg -n "x"` 误写成 `rg -rn` 会把命中文本
   全替换成 `n`，本次侦察两次中招（输出 mangled）。lane 工单模板已有 §7.1-21
   rg 纪律，建议补这一条。
3. LA29 的两件 xrr 事在 §2.1d 闭包矩阵的下游（`SCS_5M2_IMP_SCS_5T1_p29` /
   `HIJ_STEP_1` 链）里，`xrr_le_1553_BB_p29` 是 row 11 红层的已知依赖
   （tfitskc-w1 patch-3 矩阵注记）；本双件落地后该链应可推进。

## 7. 产物清单

- `patch.diff`（git 格式，自 HEAD `71b141f3`，单文件）
- `DELIVERY.md`（本文件）
- `logs/`：compile_w1.log、probe_xrr1553.log、bfs_import_closure.log、diff_face.txt
- 工作副本 `/tmp/xrr1553-w1/work/LocalAuto29.lean`；岛 `/tmp/xrr1553-w1/island/`
