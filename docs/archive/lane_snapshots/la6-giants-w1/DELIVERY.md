# DELIVERY — 车道 la6-giants-w1

## 一句话结论

LA6 四件全闭（`LOCAL_FAN_IVS_IN_V` + 三巨人 `UPS_X_CONTS_FUNC` / `CONTINUOUS_PRESERVE_COLLINEAR` /
`EACH_ELM_PRESERVED_IMP_ALLL`），四件 `#print axioms` 均恰
`[propext, Classical.choice, Quot.sound]`；kit 单文件 +121/−4（删除面恰 4 条 `sorry`），
整文件 / Work.lean 编译 RC=0，`git apply --check -p1` 对收工工作树与 index 均 PASS。

- 开工 HEAD：`1f329bc39ce048119f94ed5f05e51706cfd41b00`
- 收工 HEAD：`b1878753cf9250ac6c7736a5ec2dafcb7e24e6b6`（飞行中被他车道推进；LA6 内容未变，
  base 文件 sha256 与开工 HEAD 逐字节一致，见 Evidence §2）
- 工作区：`/tmp/la6-giants-w1/`；主仓 tracked 零改动、零 untracked（收工 `git status --porcelain` 为空）

## 闭件表

| 件名 | 证明一句 | axioms |
|---|---|---|
| `LOCAL_FAN_IVS_IN_V` | `ITER_CARD_MINUS1_EQ_IVS_RN1` 把 `ivsRhoNode1_p2` 换成 `(rhoNode1_p2 FF)^[V.ncard-1] v`，再套 LA5 `LOCAL_FAN_ITER_RHO_NODE_IN_V`（轨道闭包）。 | `[propext, Classical.choice, Quot.sound]` |
| `UPS_X_CONTS_FUNC` | 展开 `upsX_p6`（½(x1+x2+x6+√(s²−2Σxᵢ²))），`fun_prop` 自动处理 dist/平方/加减乘/`Real.sqrt` 的 `ContinuousAt`。 | 同上 |
| `CONTINUOUS_PRESERVE_COLLINEAR` | 非共线 ⟺ 差向量叉积非零（私助件 `w6g_collinear3_iff_cross_eq_zero`，借 `collinear3_iff_smul` + `crossProduct_ne_zero_iff_linearIndependent`）；叉积坐标展开连续（`w6g_continuousAt_crossProduct`），在 `r` 取 `ε=‖H r‖/2` 的开球即保非共线。 | 同上 |
| `EACH_ELM_PRESERVED_IMP_ALLL` | `E.Finite.toFinset` 上 Finset 归纳：每元素取各自 ε，`insert` 步取 `min εa εs`；空集取 `1`。 | 同上 |

三巨人原先标注 "giant" 的 docstring 未改（删除面纪律：只删 4 条 sorry；docstring 留存仅是旧标签，不影响证明）。

## own-sorry 6 文件读数（base → work）

口径：裸 `sorry` 行 `grep -cE '^[[:space:]]*sorry[[:space:]]*$'`；六文件 = 目标文件 + 五个直接 import。

| 文件 | base | work | 说明 |
|---|---:|---:|---|
| `Kepler/Text/LocalAuto6.lean` | **53** | **49** | −4，恰为四件闭合；工单记 "51" 为旧读数，开工 HEAD 实测 53 |
| `Kepler/Text/LocalAuto2.lean` | 0 | 0 | 未改 |
| `Kepler/Text/LocalAuto3.lean` | 0 | 0 | 未改 |
| `Kepler/Text/LocalAuto5.lean` | 0 | 0 | 未改（消费其已证件 `LOCAL_FAN_ITER_RHO_NODE_IN_V` / `ITER_CARD_MINUS1_EQ_IVS_RN1`） |
| `Kepler/Text/Polytope.lean` | 0 | 0 | 未改 |
| `Kepler/Text/Fan.lean` | 0 | 0 | 未改 |

（LA2/LA3/LA5/Polytope 中 `grep sorry` 的非零计数均为注释/文档提及，不是裸 sorry 行。）

## kit 删除面逐行核对

`kit.diff` 共 3 个 hunk、+121/−4；4 条删除行全部是目标件原 `sorry`（base 行号 :888 / :1241 /
:1248 / :1258），其余 hunk 内容均为新增证明行与两条 `w6g_*` 私助件：

```
$ grep -n '^-[^-]' kit.diff
8:-  sorry
20:-  sorry
88:-  sorry
122:-  sorry
```

- 零 import 变更（未新增/删除 import 行）。
- 零其他声明改动：四件签名逐字比对 `SIGNATURE IDENTICAL`（脚本见 Evidence §6）。
- 未新增 `sorry` / `admit` / `native_decide`；work 中裸 sorry 49 = base 53 − 4。
- 新增私助件均 `private`、前缀 `w6g_`：`w6g_continuousAt_crossProduct`、
  `w6g_collinear3_iff_cross_eq_zero`。

## TOWER-STATE（三巨人 + 下游）

三件巨人**均已闭，无剩余缺口**：

| 巨人 | 状态 | 下游用途 |
|---|---|---|
| `UPS_X_CONTS_FUNC` | 闭（标准三） | la37 G5 / la14 连续性组装所需的 `ups_x` 连续性外部骨 |
| `CONTINUOUS_PRESERVE_COLLINEAR` | 闭（标准三） | 非共线开性，la14/la37 形变小 t 窗口 |
| `EACH_ELM_PRESERVED_IMP_ALLL` | 闭（标准三） | 有限族统一 ε（G5 / 形变窗口） |

塔层剩余（不在本车道范围，供编排者排波）：

- **LA6 本体**仍有 49 条裸 sorry，集中在 slicing 章巨人（`DETERMINE_FV`、
  `HAFL_CIRCLE_FORM_LOCAL_FAN(_2)`、`LUNAR_DEFORM_PRESERVE_NORM`、`ALL_TO_THE_NONPARALLEL_PART` 等）。
- **la14 `ZLZTHIC_p14`**：四件外部骨已齐；剩余为 612 行边界巨人 + LA14 内部 own-sorry 链
  （priority-queue 记 W8 在飞，16 件量级）。
- **la37 G5**：四缺口不变（hhalf 需 `LUNAR_IMP_TWO_HAFLS`+`HKIRPEP`；段 5 窗口需
  `LOCAL_CONVEX_NOT_COLLINEAR`；含 u 边；`u'=u_t`）。本波四件可直接喂给其连续性/开性组装。

下一步建议：① 优先落本 kit，让 la14-chain-w8 与 la37 G5 在标准三的新接口上重跑；
② 若两塔仍需 LA6 其它巨人，按 `DETERMINE_FV` → `HAFL_CIRCLE_FORM_LOCAL_FAN` →
`HAFL_CIRCLE_FORM_LOCAL_FAN2` 顺序排（它们共享 `IsHyp_p2`/`vPrime`/`ePrime` 词汇表）。

## 预算自报

- 工具调用：约 55 / 120。
- 墙钟：约 20 分钟 / 3 小时（单次整文件编译 5–10 s，导入 olean 全缓存）。
- 编译并发：全程单进程 `nice -n 19 lake env lean`；未跑 `lake build`、未跑 `auto_gate.sh`、未跑地图仪器。

## 风险

1. **HEAD 飞行**：base = 开工 `1f329bc3`，收工 HEAD `b1878753`；LA6 未被上游改动，apply-check PASS。
   若合并前 LA6 再被改，需按上下文 rebase（kit 仅 3 hunk，冲突面小）。
2. `UPS_X_CONTS_FUNC` 的 `fun_prop` 收尾依赖 Mathlib pin `v4.32.2`；升级 Mathlib 后若 tactic 行为变化，
   可改写成显式 `ContinuousAt` 组合（当前无需）。
3. 四件 statement 已逐字冻结；kit 只在声明间插入私助件，行号平移不影响声明。
4. LA6 余下 49 条 sorry 仍会使其下游 `#print axioms` 带 `sorryAx`（本波只保证四目标件干净）；
   若下游塔件曾消费这四件，其公理面需在合并后由编排者复测。
5. 文件头既有 `open ... Classical` 未动；`#print axioms` 中 `Classical.choice` 即标准三之一。
