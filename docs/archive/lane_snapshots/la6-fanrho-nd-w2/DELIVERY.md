# DELIVERY — 车道 la6-fanrho-nd-w2

## 一句话结论

LA6 fan-rho ND 组四件全闭（`LF_AZIM_CYCLE_EQ_IVS_ND` / `AZIM_IN_FAN_RHOND_IVS_RHOND` /
`LOFA_IMP_EE_TWO_ELMS_INS_ND` / `WEDGE_IN_FAN_RHOND_IVS_RHOND`），四件 `#print axioms` 均恰
`[propext, Classical.choice, Quot.sound]`；kit 单 hunk `+16/−4`，删除面恰 4 条 `sorry` 行
（无 statement/注释删除）；整文件 Work.lean 编译 RC=0，`git apply --check -p1` 对收工工作树与
index 均 PASS，主仓零改动、零 untracked。

- 开工 HEAD：`c0cc1d091ebc2d108c45fea87d81ce7205442bb0`
- 收工 HEAD：`dc2723daf35e8ae3ad544b4f04857e9d10ccfd44`（飞行中被他车道推进；
  `lean/Kepler/Text/LocalAuto6.lean` 收工 sha256 与开工 base 逐字节一致，见 Evidence §2）
- 工作区：`/tmp/la6-fanrho-nd-w2/`；快照：`~/c17_backup/lane_snapshots/la6-fanrho-nd-w2/`

## 闭件表

| 件名 | 证明一句 | axioms |
|---|---|---|
| `LOFA_IMP_EE_TWO_ELMS_INS_ND` | 一行式：LA5 `LOFA_IMP_EE_TWO_ELMS`（LocalAuto5:3391）取 `vv := ivsRhoNode1_p2 FF v`，两假设由本文件已闭的 `LOCAL_FAN_IVS_IN_V` 与 `LOCAL_FAN_RHO_NODE_IVS` 提供。 | `[propext, Classical.choice, Quot.sound]` |
| `LF_AZIM_CYCLE_EQ_IVS_ND` | `LOFA_IMP_EE_TWO_ELMS` 把 `EE_p2 v E` 化为 `{ρ v, ivs v}`，再用 LA5 已证 `AZIM_CYCLE_TWO_POINT_SET (ρ v) (ivs v) 0 v`（二元集的 `azimCycle_p2` 直接返回另一点，含 `ρ v = ivs v` 退化支）。 | 同上 |
| `AZIM_IN_FAN_RHOND_IVS_RHOND` | `LOFA_CARD_EE_V_2`（`vv := ivs v`）给 `ncard = 2`，`1 < ncard` 走 `azimInFan_p2` 的 true 支，再 `rw [LF_AZIM_CYCLE_EQ_IVS_ND]` 即两侧同项。 | 同上 |
| `WEDGE_IN_FAN_RHOND_IVS_RHOND` | 同上一行路线：`wedgeInFanGe_p2` 的 `if` 条件同一 `ncard`，走 true 支后 `rw [LF_AZIM_CYCLE_EQ_IVS_ND]`，余下 `wedgeGe_p2 0 (v,ρ v).1 (v,ρ v).2 (ivs v)` 与目标定义相等（`rfl` 级 defeq，`rw` 直接收口）。 | 同上 |

四件均零 `sorryAx`。未新增私助件（全部复用 LA5 已证件）。

## LA6 own-sorry base → work

口径：裸 `sorry` 行 `grep -cE '^[[:space:]]*sorry[[:space:]]*$'`；六文件 = 目标文件 + 五个直接 import。

| 文件 | base（HEAD） | work | 说明 |
|---|---:|---:|---|
| `Kepler/Text/LocalAuto6.lean` | **49** | **45** | −4，恰为四件闭合 |
| `Kepler/Text/LocalAuto2.lean` | 0 | 0 | 未改 |
| `Kepler/Text/LocalAuto3.lean` | 0 | 0 | 未改 |
| `Kepler/Text/LocalAuto5.lean` | 0 | 0 | 未改（消费其已证件） |
| `Kepler/Text/Polytope.lean` | 0 | 0 | 未改 |
| `Kepler/Text/Fan.lean` | 0 | 0 | 未改 |

编译器 `declaration uses 'sorry'` 警告数同步为 49 → 45（Work.lean RC=0，零 error）。

## kit 删除面逐行核对

`kit.diff` 单文件、单 hunk（`@@ -893,24 +893,36 @@`，覆盖 base :893–:916，即四件本体 +
下一件 `IVS_RHO_NODE_DIFF_ID` 的 docstring/签名作上下文），`+16/−4`：

```
$ grep -n '^-[^-]' kit.diff
8:-  sorry
17:-  sorry
28:-  sorry
35:-  sorry
```

- 4 条删除行全部是目标件原 `  sorry`（base 行号 :896 / :902 / :907 / :913）。
- 零 statement 行改动：四件 statement 从 `theorem <name>` 至 `:=` 逐字节比对
  `SIGNATURE IDENTICAL`（`frozen_check.py`，见 Evidence §6）。
- 零 import 变更、零其他声明改动、零注释删除；新增行不含 `import`/`admit`/`native_decide`/`sorry`。
- docstring 的旧 “giant” 标签按 la6-giants-w1 先例保留未删（删除面更小）。
- hunk 区间 :893–:916 与并行车道 `la6-slicing-w1` 的 :976/:983/:989 一带互不重叠。

## 对 LA14 wedge–XIV 族的解锁（逐件点名）

以下 LA14 件当前各含 1 条裸 `sorry`（实测 HEAD `dc2723da`），本 kit 落库后可直接消费：

| LA14 件 | 解锁方式 |
|---|---|
| `zlz_wedge_refl_p14` (:3159) | 结论是 `f v t ∈ wedgeInFanGe (f w t, f (ρ w) t) …`，`v ∈ {w, ρ w, ivs w}`。t=0 处 `wedgeInFanGe (w,ρ w) E` 经 `w5cA7_wedgeInFanGe_p2_eq`（LA14:858）落到 `wedgeInFanGe_p2`，再由 **`WEDGE_IN_FAN_RHOND_IVS_RHOND`** 化为显式 `wedgeGe_p2 0 w (ρ w) (ivs w)`——epsilon/`azimCycle` 项被消掉，三支成员性直接变成 `azim` 不等式。 |
| `zlz_wedge_open_p14` (:3171) | 假设 `v ∈ Kepler.Geom.wedge 0 w (ρ w) (ivs w)`，正是 `wedgeGe_p2`/`wedgeGe` 形式；**`WEDGE_IN_FAN_RHOND_IVS_RHOND`** 把目标 `wedgeInFanGe` 侧翻成同一 `wedgeGe` 语言，两端同构。 |
| `zlz_wedge_boundary_p14` (:3874) | 与 skolem 件同形（`x ∈ FF ∧ v ∈ V` 点态 ε），需要把 `wedgeInFanGe (x.1,x.2)` 从 fan 定义解开为几何 wedge：**`WEDGE_IN_FAN_RHOND_IVS_RHOND`** + `AZIM_IN_FAN_RHOND_IVS_RHOND` 提供 `d = (v, ρ v)` 处的确定性展开。 |
| `XIV_DEFORMATION_p14` (:3224) | 结论含 `f (w 1) t ∈ wedgeGe 0 (f (w (r+1)) t) (f (w (r+2)) t) (f (w r) t)`；直线端点的 fan-wedge 展开由 **`WEDGE_IN_FAN_RHOND_IVS_RHOND`** 给出，`azim … (ivs ·)` 的识别由 **`AZIM_IN_FAN_RHOND_IVS_RHOND`** 给出，`EE` 二元性（构造 `ivs` 与 `ρ` 的配对）由 **`LOFA_IMP_EE_TWO_ELMS_INS_ND`** 给出。 |
| `XIV_ECAU_p14` (:3248) | 同上三件组合；其 `azim` 端点恒等式依赖 `azimCycle_p2` 的显式值，即 **`LF_AZIM_CYCLE_EQ_IVS_ND`**（本 kit 的底层件）。 |
| `XIV_ECAU_BACK_p14` (:3848) | 同上。 |

附带（非阻塞、但同样受益）：`zlz_reduction_p14` (:2872)、`zlz_azim_p14` (:2914) 的 `wedgeInFanGe`
/`azimInFan` 展开走同一条 p2 桥；`zlz_wedge_skolem_p14`（:3117）与 `zlz_generic_p14`（:2985）
已闭/无 sorry，是本 kit 的下游可用面。LA14 侧既有 `w5cA7_inangle_eq_azimInFan_p2`（:927）里
手写复刻的 `AZIM_CYCLE_TWO_POINT_SET + LOFA_DETERMINE_AZIM_IN_FA` 段落，落库后可整体由
**`AZIM_IN_FAN_RHOND_IVS_RHOND`** 一行替代。

## 预算自报

- 调用：约 33 次工具调用（含 2 轮全文件编译、1 轮快速探针、1 轮还原重排）。
- 墙钟：约 40 分钟（<1h）。
- 并发：全程 ≤2 个 `nice -n 19 lake env lean`；未跑 `lake build`、未跑 auto_gate.sh、未用官方地图仪器。
- 2-strike：未触发（四件均在首轮探针（probe2）一次通过）。

## 风险

1. **文件行进**：开工 HEAD `c0cc1d09` → 收工 `dc2723da`，但 `LocalAuto6.lean` sha256 保持不变
   （`bd19f0ba…`），kit 对收工工作树/index `apply --check` 双 PASS；若 `la6-slicing-w1` 在同一文件
   :893–:916 之外落 hunk，行号可能漂移，`git apply -3` 或重生成即可。
2. **证明依赖面**：四件只消费 LA5 已证件（`LOFA_IMP_EE_TWO_ELMS`、`AZIM_CYCLE_TWO_POINT_SET`、
   `LOFA_CARD_EE_V_2`）与本文件已闭件（`LOCAL_FAN_IVS_IN_V`、`LOCAL_FAN_RHO_NODE_IVS`），
   不触碰 LA6 其余 sorry 件；若上游件未来改写 statement，需回归本 kit。
3. **LA14 消费口**：LA14 的 `w5cA7_*` 桥是 `private`，其 `wedgeInFanGe` 侧仍需先过桥再套本 kit；
   本 kit 只保证 p2 词汇层的展开，不保证 LA14 侧 epsilon 估计（`SKOLEM_EPSILON`）路线自动成立。
