# la7-angadd-w1 — ANGLES_ADD_AFF_GE 闭件交付

## 一句话结论
`lean/Kepler/Text/LocalAuto7.lean:768`（HEAD 行号）的 `theorem ANGLES_ADD_AFF_GE`
（HOL `polar_fan.hl:74`）已闭合：`sorry` 替换为 69 行证明，standalone `lean`
编译 0 error，`#print axioms` 恰为标准三 `[propext, Classical.choice, Quot.sound]`；
kit 单 hunk、删除面 11 行（1 行 `sorry` + 两段重复的 5 行过时 W1 注记），
apply-check 在当前主仓 HEAD 上 PASS。LA28 `INCREASING_IN_ANGLE` 的唯一缺口解除。

## 交付状态
- 状态：**闭（1 轮绿）**，未使用 2-strike 兜底。
- 目标陈述逐字未动（theorem 行 + 前提 + 结论 + `:= by` 全部保留，见 kit.diff 上下文行）。
- 无 sorry 搬移：本文件 `declaration uses sorry` 告警 14 → 13（恰 −1），
  其余 13 件与本波无关（原样）。
- 未顺手闭同层第二件（保持单件聚焦；预算与风险控制）。

## 文件清单（工作区 `/tmp/la7-angadd-w1/`）
| 文件 | 说明 |
|---|---|
| `kit.diff` | 单文件单 hunk 补丁（`a/lean/Kepler/Text/LocalAuto7.lean` → `b/...`） |
| `work/Work.lean` | = HEAD + kit（2219 行，HEAD 2161 行） |
| `work/WorkCheck.lean` | Work.lean + 末尾 `#print axioms Kepler.Text.ANGLES_ADD_AFF_GE`（仅取证用，不入 kit） |
| `baseline/HeadBase.lean` | HEAD 原文 + 同一 `#print axioms`（基线对照，仅取证） |
| `logs/WorkCheck.log` | WorkCheck.lean 编译日志（0 error，39 warning） |
| `logs/HeadBase.log` | HEAD 基线编译日志（0 error，39 warning） |
| `logs/applycheck.log` | apply-check 记录（当前 HEAD 文件） |
| `logs/warn_head.txt` / `logs/warn_work.txt` | 告警多重集对照 |
| `logs/sha256.txt` | kit.diff / Work.lean 摘要 |
| `DELIVERY.md` / `Evidence.md` | 本件 |

## 公理面（原文，见 logs）
- Work（闭件后）：
  `'Kepler.Text.ANGLES_ADD_AFF_GE' depends on axioms: [propext, Classical.choice, Quot.sound]`
- HEAD 基线（闭合前）：
  `'Kepler.Text.ANGLES_ADD_AFF_GE' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`
（sorryAx 消失，标准三不变。）

## kit 摘要与落库检查
- `kit.diff` sha256：`1f57f393102b6c06408c160468ca4eb91dac775bb529d9cf1aeb94b2597c56a9`
- `work/Work.lean` sha256：`262697b57354301e910e4358d81d9eeb6af7a569d1704bec44beb375e6fade08`
- 目标文件 @HEAD sha256：`157ed1e12f222dcfe997a7088a4d23aa647acad9c6b53eef146c26846c263558`
  （与本波开工时 HEAD `7eca665` 的同名文件逐字节相同；开工后主仓被其他波推进
  到 `9298ebf`/`5f0504f`，该文件未动，故 kit 仍逐字命中）
- apply-check（对当前 HEAD 工作树文件）：`PASS`
  - `git apply --check --verbose` → `Checking patch lean/Kepler/Text/LocalAuto7.lean...` 无报错
  - 应用后与 `work/Work.lean` `diff -q` → 一致
- 编译（standalone `lean`，`nice -n 19`，LEAN_PATH 取自 `lake env printenv LEAN_PATH`）：
  `WorkCheck.lean` → `EXIT:0`，0 error。

## 证明路线（实现与注记的差异）
HOL 侧 `aff_ge` + `AFF_GE_1_2_0` + `ANGLES_ADD_BETWEEN`；Lean 陈述更强（`affGt`），
按 W1 注记路线实施：

1. `v = w` 退化支（`subst w`）：`affGt {u} {v}` 单点展开，得
   `x - u = f v • (v - u)`，`0 < f v`；`angle_smul_right_of_pos` /
   `angle_smul_left_of_pos` 把 `∠vux`、`∠xuv` 都归到 `∠vuv = 0`
   （`angle_self_of_ne hv`），`ring` 收口。
2. `v ≠ w` 主支：`sum_insert_pair_s/_v`（`Kepler.Geom.Aff` 已有引理）把
   `Affsign` 的三点组合展开为 `x = f u • u + f v • v + f w • w`、
   `f u + f v + f w = 1`，得 `x - u = f v • (v-u) + f w • (w-u)`（`f v, f w > 0`）。
3. 取 `x' := u + (f v + f w)⁻¹ • (x-u)`：`(f v + f w) • (x'-u) = x-u`，
   故 `∠vux = ∠vux'`、`∠xuw = ∠x'uw`（两个 `angle_smul_*_of_pos`，正标量）。
4. `x' = lineMap v w (f w/(f v+f w))`，参数 ∈ Ioo 0 1，得 `Wbtw ℝ v x' w`；
   用 `EuclideanGeometry.angle_add_of_ne_of_ne hv.symm hw.symm hW`
   （= Mathlib `Triangle.lean:347`，与注记的 `angle_add_angle_eq_of_sbtw` 同一
   收口点，但只需 `Wbtw`，免去 `x' ≠ v/w`）得 `∠vux' + ∠x'uw = ∠vuw`。
5. `calc` 合并，收口。

注：`hx : x ≠ u` 在该陈述下是冗余前提（`x = u` 时两角均为 junk `π/2`，等式仍成立），
证明未引用它，产生 1 条 `linter.unusedVariables` 告警（纯 lint，构建不视为错误；
陈述冻结，保留 binder）。详见 Evidence.md 的告警对照。

## 主仓状态
开工前后与本波收工时 `git status --short` 均为空（tracked 零改动）；
主仓 HEAD 在本波期间被他波推进（`7eca665` → `9298ebf` → `5f0504f`），非本波所为。

## 预算
- 工具调用：约 52 / 80；用时约 45 min / 2 h。
- standalone `lean` 编译：3 / 3（Test.lean 迭代、WorkCheck.lean 取证、HeadBase.lean 基线）。
- 禁用项遵守：未跑 `lake build`、未跑 `auto_gate`、未动官方地图。

## 风险 / 备注
1. **1 条新增 lint 告警**（`hx` 未显式引用）。无 error；如仓库未来开启
   warnings-as-errors，可给 `hx` 加一行无害引用或把该前提标记 `_`（需改陈述，未做）。
2. kit 删除面含两段重复的 W1 注记（每段 5 行）。若审核要求保留注记，可只回退注释删除，
   证明体不受影响；但注记所述 `Sbtw`/`angle_add_angle_eq_of_sbtw` 与最终实现
   （`Wbtw`/`angle_add_of_ne_of_ne`）不完全一致，故按"过时注记"删除。
3. 目标文件在他波 HEAD 推进中未变（sha256 已核），但若后续有人先改该文件，
   kit 需重做 apply-check。
