# la6-slicing-w1 交付（LA6 slicing 三卡数巨人）

## 一句话结论

三件全部闭合：`CARD_V_TWO_HAFL_CIRCLE` / `DIFFERENCE_IMP_LT_CARDV` 本轮以纯轨道计数净证（零新 sorry、零 sorry 搬移、不消费任何仍 sorry 的件）；`LT_CARD_MONO_LOFA` 在开工 base `64819e1b` 已由 `LOFA_IMP_DIS_ELMS23` 净证（本轮仅复核）。三件 `#print axioms` 均恰为 `[propext, Classical.choice, Quot.sound]`；LA6 own-sorry 49 → 47。

## 闭件表

| 件 | 证明一句 | axioms |
|---|---|---|
| `CARD_V_TWO_HAFL_CIRCLE` | 令 `d = n + n'`。由 `hn : ρ^[n] v = w`、`hn' : ρ^[n'] w = v` 得 `ρ^[d] v = v`（`Function.iterate_add_apply`）；由 `LOFA_IMP_ITER_RHO_NODE_ID2` 得 `ρ^[V.ncard] v = v`。若 `d < V.ncard`，`LOFA_IMP_DIS_ELMS23` 在 `(0,d)` 上直接矛盾；若 `d > V.ncard`，则 `d = r + V.ncard`、`ρ^[r] v = v` 且 `0 < r < V.ncard`，同样被 `LOFA_IMP_DIS_ELMS23` 杀掉。故 `d = V.ncard`。 | `[propext, Classical.choice, Quot.sound]` |
| `DIFFERENCE_IMP_LT_CARDV` | 反证 `m ≥ V.ncard`。`LOFA_IMP_LT_CARD_SET_V` 给出 `w = ρ^[n] v` 对某个 `n < V.ncard ≤ m`，与 `hm n (n < m)` 直接矛盾。 | `[propext, Classical.choice, Quot.sound]` |
| `LT_CARD_MONO_LOFA` | base 已净证：`i < j` 或 `j < i` 时 `LOFA_IMP_DIS_ELMS23` 给出两个迭代值不等，反证得 `i = j`。本轮未改该行，仅 `#print axioms` 复核。 | `[propext, Classical.choice, Quot.sound]` |

## LA6 own-sorry base → work

- base（开工 HEAD `64819e1b` 的 `lean/Kepler/Text/LocalAuto6.lean`）：精确 `^  sorry$` 行 **49** 条（`grep -c "sorry"` = 50，其中 1 条是文件头注释里的单词 `sorry`）。
- work：精确 `^  sorry$` 行 **47** 条；standalone 编译的 `declaration uses 'sorry'` warning 也是 **47** 条。
- 即净闭 2 条（第三件 `LT_CARD_MONO_LOFA` base 即无 sorry）。

## kit 删除面逐行核对

- `kit.diff` 删除面**仅 2 行**，均为 `-  sorry`（分别位于 `CARD_V_TWO_HAFL_CIRCLE` 与 `DIFFERENCE_IMP_LT_CARDV` 证明体位置）。
- 三件 statement 逐字未动：为保持 statement 行字节不变，proof 特意写成 `结论 :=` 换行 `by`（而不是 `:= by` 附着在 statement 行）。
- 未删任何过时注释（保持最小 diff；两处 `— giant.` 注释仍在）。
- `git apply --stat`：`1 file changed, 43 insertions(+), 2 deletions(-)`。
- 删除面原文（`diff -u Base.lean Work.lean | grep '^-'`）：

```
-  sorry
-  sorry
```

## 对 la37 G5 的解锁关系

### `HKIRPEP_ALT_p37`

- LA5 已有净证 `HKIRPEP`（`localFan_p2`/`lunar_p2` 版完整 lunar 清单：interior angle 四段 + 两个独立 `∃ i`、`∃ j` 的半圆/弧集描述），位置 `lean/Kepler/Text/LocalAuto5.lean:9062`。
- `HKIRPEP_ALT_p37` 相对它多出的**唯一数学内容**就是 `i + j = Set.ncard V`（并把两个独立 `∃` 合并成一个 `∃ i j`）。这正是本轮 `CARD_V_TWO_HAFL_CIRCLE`（HOL 原文的证明即 `NHANH Local_lemmas.HKIRPEP` + `MATCH_MP_TAC CARD_V_TWO_HAFL_CIRCLE`）。
- 因此该件的数学缺口已清零；剩余是 p37 工程桥接，见下。

### `LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37`

- HOL 路线：`HKIRPEP_ALT` + `Local_lemmas.CVX_LO_IMP_LO` + `Localization.LOFA_IMP_LT_CARD_SET_V_ALT` + 算术。
- Lean 对应件均已净：`CVX_LO_IMP_LO`（LocalAuto5:4711）、`LOFA_IMP_LT_CARD_SET_V`（LocalAuto5:8626）、`HKIRPEP`（LocalAuto5:9062）+ 本轮 CARD。**不要**消费 `LocalAuto2:1571` 的 `LOFA_IMP_LT_CARD_SET_V_ALT`（仍 `sorry`；LA5 的 set-builder 版是净的且内容等价）。

### `LOCAL_CONVEX_NOT_COLLINEAR_p37`

- HOL 路线：`LUNAR_IMP_IN_TWO_HAFLS_PLANE` + `CVX_LO_IMP_LO` + `LOCAL_FAN_CHARACTER_OF_RHO_NODE2` + `LOFA_IMP_NOT_COLL_IVS` + `Planarity.aff_gt_imp_not_collinear`。
- Lean 净件：`LOCAL_FAN_CHARACTER_OF_RHO_NODE2`（LocalAuto5:7352）、`LOFA_IMP_NOT_COLL_IVS`（LocalAuto5:8828）；`aff_gt_imp_not_collinear` 在 `Kepler/Text/PlanarityAngle.lean:1069`，LA37 目前未 import（需加 import 或本地转写）。

### `HKIRPEP_ALT_p37` 的额外缺口（逐条，均非数学）

1. **`ConvexLocalFan` (LA1) → `convexLocalFan_p2` (LA2) 桥**：LA37 的 import 闭包里没有公开件。现有三份都是 `private`、不可导入：`CircularSolKit.lean:91 kcs_clf2`、`LocalAuto23.lean:4988 w5sg3_clf2`、`LocalAuto26.lean:538 w5sg_clf2_p26`；其 helper `*_hedge` / `*_ffSubDart` 也是 private。p37 lane 需本地复刻约 25 行（公开上游：`localFan_p2.of_LocalFan_noIso`、`azimInFan_eq_azimInFan_p3`、`wedgeInFanGe_eq_wedgeInFanGe_p3`，均在 AzimBridge）。`CircularSolKit` 只 import `AzimBridge`+`LocalAuto5`，与 LA37 无 import 环，可作为参考/新增 import。
2. **p1/p2 命名层**：`Lunar ↔ lunar_p2`、`Circular ↔ circular_p2`、`rhoNode1 = rhoNode1_p2`、`ivsRhoNode1 = ivsRhoNode1_p2`、`interiorAngle1 = interiorAngle1_p2` 全部 `rfl`（见 `logs/Probe37clean.lean`，RC=0）。不是缺口。
3. **弧集写法**：target 用 `{z | ∃ l, 0 < l ∧ l < i ∧ z = ρ^[l] v}`，HKIRPEP 给的是 `(fun l => ρ^[l] v) '' {l | 0 < l ∧ l < i}`；一层 `Set.ext`/`simp` 改写。
4. **`LOFA_IMP_LT_CARD_SET_V_ALT`**（LocalAuto2:1571）仍 `sorry`；p37 侧用 LA5 净版 `LOFA_IMP_LT_CARD_SET_V` 替代（仅 `LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37` 需要）。
5. **LA37 头注的 `LOCAL_FAN_CHARACTER_OF_RHO_NODE3` "nowhere materialised"**：不在 G5 三件的 HOL 证明里（`LOCAL_CONVEX_NOT_COLLINEAR` 用的是 `..._NODE2`），不阻塞 G5。
6. **`aff_gt_imp_not_collinear` 的 import**：见上，`PlanarityAngle` 不在 LA37 现有 import 闭包中。

结论：G5 三件在数学上已无缺口；剩余全是 p37 工程桥接（1 个约 25 行本地桥 + intro/集合改写 + 1 个 import）。

## 预算自报

- 工具调用约 30 次（上限 120），墙钟约 25 分钟（21:47–22:00，上限 3h）。
- standalone 编译 3 轮（Work 两轮 + AxiomCheck 一轮），defeq probe 2 轮；全部 `nice -n 19`，峰值并发 1–2。
- 未用 `lake build` / `auto_gate.sh` / 官方地图仪器；未写主仓任何 tracked/untracked 文件。

## 风险

- `LT_CARD_MONO_LOFA` 是 base 预证件，本轮未改文件；若验收口径要求"三件都在 diff 里"，需说明第三件无需改动。
- `CARD_V_TWO_HAFL_CIRCLE` 的签名参数 `hw` 在证明中未用（statement 冻结，仅有 linter unused-variable warning，不影响 RC/公理面）。
- kit 以开工 HEAD `64819e1b` 为 base。收工期间 HEAD 推进到 `dc2723da` 又到 `2b9331e7`；`2b9331e7`（并发 lane）已在同一文件 `LocalAuto6.lean` 闭了 4 件 ND（+16/−4），worktree 另有未提交修改。由于两个 lane 的 hunk 间隔约 60 行、互不重叠，`git apply --check -p1` 在**当前 worktree** 与 **64819e1b 干净副本**上均 RC=0（`logs/apply-check-final.txt`）。收尾时 HEAD 再推进到 `402a5d6d`、worktree 干净，apply-check 仍 RC=0（`logs/wrapup.txt`）。合入时两个 lane 的 hunk 可共存，顺序不敏感。
- 主仓工作树存在他 lane 的 ` M lean/Kepler/Text/LocalAuto28.lean`，与本 lane 无关，未触碰。
- 本 lane 未在 LA37 施工；G5 的剩余工程缺口已逐条列于上，无新数学风险。
