# DELIVERY — pm12-w4c-b2（pmPlaneCrowding 收官 Branch-2 证书 + R-w3c-1 合龙）

日期：2026-10-28。基座 = `$S/pm12-stack2/pm12_stack2.lean`（38,224 行，编排者
整编 0 错；唯一 bare sorry = pm 根 `pmPlaneCrowding_p35` @:11780）。工作副本
/tmp/pm12b2；交付本目录：`kit-w4cb2.diff`（对 pm12_stack2.lean 的 unified diff，
双头 `--- a/pm12_stack2.lean` / `+++ b/pm12_stack2.lean`，单 hunk 纯插入
@@ -11328,6 +11328,413 @@，+408/−1（−1 = diff 头本身）、`pm12w4cb2.patched.lean`
（38,631 行 = 基座 + 407 kit 行）、`axioms_probe1.log`、`logfull-w4cb2.log`、
`logax-w4cb2.log`、`cert_b2.py` / `cert_b2_output.txt`、本文件。主仓只读零改动；
零 lake；`.lake/` 未触；`/tmp/lfainteg/` 未触。

## 0. 一句话结论

**R-w3c-1 全闭**：W4c 交付的三弦挤压条件形（`hbr1 : s·(c1+2) ≤ 2·pp·S0`）的
互补分支 `2ppS0 < s(c1+2)` 本波以**联合边地板/对角窗挤压**闭死（新件
`pm12w4cb2JointX_p35`，**全程零 √、零 S0、零乘积侧读数**——DELIVERY 建议的
`X(ψ) = c·cosψ + √(4−c²sin²ψ)` 路线被全有理化替代路线超越，W4a/W5rbc 先例
第三次重演），并 `by_cases` 合龙为**无条件角落闭合件**
`pm12w4cb2TriChordFull_p35`。数值证书（cert_b2.py，全精确分数）：真系统最小
11.7588 > cstab² = 9.0601（余量 2.699，与 W4c DELIVERY 预测 ≈11.7/≈2.6 吻合）。
**R-w3c-2 未开工**（诚实边界见 §4；按预算条款交精确缺口定尺）。

## 1. 新件清单（3 件 private `_p35`，全部零 sorry / 零 native_decide / 零
open Classical；插入点 = `pm12w4cTriChordSqueeze_p35` 末行 :11330 之后、
W4a docstring 之前，纯插入）

| # | 件名 | 行 | 内容 |
|---|---|---|---|
| 1 | `pm12w4cb2MonoStep2_p35` | ~16 | 单调步：`t ↦ 8−2t²+4tT` 在 `[2, 63/25]` 于 `T ≤ 1+2719/3969` 时在 `t = 63/25` 取最小（`(63/25−c)·(2(63/25+c)−4T) ≥ 0` 恒等式 + T₀ ≤ T 收缩）。 |
| 2 | `pm12w4cb2JointX_p35` | ~330 | **THE BRANCH-2 JOINT-X KILL**（§2）。前提 = `pm12w4cTriChordSqueeze_p35` 全部前提**去掉 hbr1**（逐字同面）。 |
| 3 | `pm12w4cb2TriChordFull_p35` | ~30 | **R-w3c-1 无条件角落闭合件**：同前提面（无 hbr1），`by_cases` 于 `s·(c1+2) ≤ 2·pp·S0`：正支 `exact pm12w4cTriChordSqueeze_p35 … hbr`；负支 `exact pm12w4cb2JointX_p35 …`（该支不读乘积侧，析取负半边直接丢弃）。 |

## 2. Branch-2 闭法（逐件；证书先行，GO 后落 Lean）

配置面（与 Branch-1 共享，前缀逐字复制自 TriChordSqueeze）：`a=‖u‖, b=‖w‖,
c=‖v4‖ ∈ [2, 63/25]`；`θ := azim w u ∈ [2α₀, β₀]`、`cw := azim w v4 ∈ [α₀, θ−α₀]`
（窗口链 hchain/hcomp1/hcomp2/hgapWV/hfarUW 逐字同基）；对角 `dist u w ≤ cstab`
给 `a² + b² + 2γ₀·ab ≤ 90601/10000`（`γ₀ = 967039/15752961 = −cos 2α₀` 精确）。

杀链四步（全部精确有理）：

1. **边地板代 `a,b ≥ 2`**：`e1/e2` 中 `2·c·a·cosψ ≥ 4c·cosψ`（`ψ ∈ [α₀, β₀−α₀] ⊂
   (0, π/2)`，余弦非负由 `cos ψ ≥ cos(β₀−α₀) ≥ R_B > 0` 给出，`R_B =
   (−10601/80000)(2719/3969) + (9911/10000)(7284/10000) ≈ 0.6311`，经 `cos_sub` +
   SinA/SinB 下界有理化）：`a² ≥ 4 − c² + 4c·cos(θ−cw)`、`b² ≥ 4 − c² + 4c·cos cw`。
2. **和积化 + 反射**：`cos cw + cos(θ−cw) = 2cos(θ/2)cos(cw−θ/2) ≥
   2cos(θ/2)cos(θ/2−α₀) = cos(θ−α₀) + cos α₀`（`|cw−θ/2| ≤ θ/2−α₀`，基座
   ArcSumPin 的 hsplit/hrefl/hkeyI 模式逐字同门）。
3. **代入对角窗 + 单调步**：`90601/10000 ≥ 8 − 2c² + 4c·(cos(θ−α₀)+cosα₀) + 8γ₀`，
   经 `pm12w4cb2MonoStep2_p35` 把 `c` 步进到 `63/25`。
4. **两段拆分（cos θ vs −1/10）**：
   - **A 支**（cos θ ≥ −1/10 ⟹ θ ≤ arccos(−1/10)）：`cos(θ−α₀) ≥
     cos(arccos(−1/10)−α₀) ≥ R_A = (−1/10)(2719/3969) + (99/100)(7284/10000)`
     （sin(arccos(−1/10)) = √(99/100) ≥ 99/100 精确）；
   - **B 支**（cos θ < −1/10）：`−cos θ ≥ 1/10` 直接替换 γ 项（`2·(1/10)·ab ≥ 4/5`），
     `cos(θ−α₀) ≥ cos(β₀−α₀) ≥ R_B`；
   - 终值（精确分数，cert_b2.py）：`V_A = 228270459915497/24614001562500 ≈ 9.2740`
     （裕 **0.2139**）、`V_B = 20489155767/2187500000 ≈ 9.3665`（裕 **0.3064**），
     两支均 > 90601/10000 = cstab²，矛盾。

**诚实校验**：不分拆的单发形式 `V = 9.0576 < 9.0601`（差 −0.00026）——拆分
必要且充分，证书里如实录档。两支 Lean 终局均为纯文字分数的 linarith 矛盾。

## 3. 分支账（R-w3c-1 终账）

| 分支 | 杀法 | 状态 |
|---|---|---|
| `s·(c1+2) ≤ 2·pp·S0`（Branch-1） | W4c `pm12w4cTriChordSqueeze_p35`（4S0-杀 + s ≤ 1033/250） | 已闭（上波，条件形） |
| `2ppS0 < s·(c1+2)`（Branch-2） | 本波 `pm12w4cb2JointX_p35`（联合 X，不读乘积侧） | **本波闭** |
| 合并 | `pm12w4cb2TriChordFull_p35`（by_cases） | **无条件闭合** |

R-w3c-1 的陈述面冻结逐字：slot 配置侧只需摆出三弦挤压的 23 项前提面
（方位钉 hwule/hvwle/hord 由自由镖读 DartHighHead/Tail 给出，见 W4c DELIVERY
§4）+ 对角/双边弦窗，即可 `exact pm12w4cb2TriChordFull_p35 …` 消费——
**不再需要任何乘积侧预备**。被撤的 k5 gap-3 树装配件在 `/tmp/lane_pm12w4c/`
留档中确认不存在（probe1–21 全查），需按 W4c §4 的三钉清单重建。

## 4. 缺口定尺（R-w3c-2，精确到消费件）

* **配置**：`pm12HrootTree_p35` 的 `hG6k6d2` 槽（patched :7904；消费位 :8227/:8332），
  W3c §3 情形 B（witness `vv(a6+3)`），y1 面内支：楔 `[θ_w−π, θ_w−α₀]`（宽 133°），
  v4/v5 四个高度组合（其中 v5 高 ∧ v4 面内已闭于 W3c）。
* **每子情形两段**：(i) 自由镖钉——`pm12w4cDartHighHead_p35`/`Tail_p35` 通用件
  直接复用（与 R-w3c-1 同法，无需新数值）；(ii) 三弦窗——**y1 双枝边窗
  `[α₀,θ_w−α₀] ∪ [2π−β₀, θ_w]` 分拆**是唯一新数学：第一枝把
  (u′, w′, v4′) := (环点, y1, 对侧环点) 的窗摆进 `[2α₀, β₀] × [α₀, θ−α₀]` 面后
  **逐字消费 `pm12w4cb2TriChordFull_p35`**（无条件形使每子情形较 W4c 估算省
  一半：无 Branch-1/Branch-2 再分拆、无乘积侧装配）；**第二枝 `[2π−β₀, θ_w]`
  需镜像证书**（`cw′ := 2π−cw` 反射，JointX 同构但窗口、单调步、两段拆分
  全部在反射角下重推 + python 证书复跑，~1 件同规模）。
* **估尺**：第一枝 3 子情形 ×（钉装配 ~40 行 + 窗装配 ~30 行）+ 镜像件 ~200 行
  + 证书 ~1 轮 ≈ **300–400 行 + 1 证书轮**（W4c §2 的 250–400 与 W3c §3 的
  120–180 之间，偏上因第二枝镜像）。
* **风险**：方位正负向（W4c 曾在分支方向上烧 8 轮）——建议先 python 枚举
  k6d2 case-B 的 9 原始/7 σ-轨道方位符号面再落 Lean。

## 5. 编译与环境账（诚实）

* **截断探针 4 轮**（= 基座 :1–11330 + kit + 命名空间内 `#print axioms` +
  `end Kepler.Text`）：轮 1 九错（Σ 词法不识别——W4c §6 预警过的同坑，hΣ 改名；
  hθ2α/hcwθ 死因 = 误删 `huv4ge/hv4uπ/hαv4u`（它们是窗口链真输入）+ 
  `cos_le_cos_of_nonneg_of_le_pi` 参数语义（`h₂ : y ≤ π` 是**大角**有界）；
  轮 2 七错；轮 3 两错（`linear_combination` 写在 term 位缺 `by`）；轮 4
  **EXIT=0 / 0 error**，三件 standard-three（`axioms_probe1.log`）。
* **全文件直译 1/2**：`logfull-w4cb2.log` **EXIT=0 / 0 error**（38,631 行，
  kit 区一次通过）。
* **全文件直译 2/2（axcheck 孪生）**：`logax-w4cb2.log`——孪生构造失误：
  追加的 `#print axioms <simple-name>` 放在了 `end Kepler.Text` 之后，private
  简名在命名空间外不解析，5 条 unknown-identifier（**仅孪生尾部，非栈体**；
  栈体 0 error，22 条栈自带 audit 全过，根 `pmPlaneCrowding_p35` = sorryAx
  如旧）。新件 axiom 审计以 probe1 命名空间内口径为准（三件全
  `[propext, choice, Quot.sound]`，与 W4c ax_w4c.lean 同门）。后续车道做
  全文件 axcheck 时请把 `#print` 行放在 `end Kepler.Text` 之前。
* sorry 计数：patched 47 处文本命中（同 W4c 基线），**代码级唯一 sorry = 根
  :12187**（= 基座 :11780 + 407 平移 ✓；warning :12124 唯一）。
* diff 自检：纯插入（`^-` 行仅 diff 头）；构造三分校验 prefix IDENT（:1–11330）/
  kit 逐字 / suffix IDENT（:11738←:11331 起）✓。
* 环境坑两枚（供档）：`Σ` 不可作词法标识符成分；`Real.sin_arccos` 单显式参数
  形（无 ≤1 侧条件前提）。

## 6. 纪律账

- 主仓 tracked 零改动（只读）；scratch /tmp/pm12b2 自建；零 lake；`.lake/` 未触；
  `/tmp/lfainteg`、`/tmp/pm12_oleans`、`/tmp/orch_*`、`/tmp/lane_*`、`/tmp/sweep*`
  未写（/tmp/lane_pm12w4c 只读查档）。
- 陈述冻结：基座全部 kit、G7 树、根 sorry 逐字未动（diff 纯插入 + 构造三分
  校验 ✓）；新件零 sorry / admit / native_decide / open Classical（扫描 clean）。
- 数值常数全部精确分数（2719/3969、10601/80000、967039/15752961、9911/10000、
  7284/10000、−1/10、99/100、63/25、90601/10000、R_A/R_B/V_A/V_B 精确分数形），
  norm_num/linarith/linear_combination 支撑，无浮点。
- 证书先行：cert_b2.py（Fraction 全精确 + 网格自检）在写 Lean 之前完成并 GO；
  两支裕度 0.214/0.306，单发 −0.00026 拆分必要性如实录档。

## 7. 预算自报（2×）

- 工具调用 ≈ **45**（读档 12、证书 3、探针 4、全文件 2、写改 10、交付校验 8、
  其余 6）——110 限内；未满 55，无中途简报节点。
- 墙钟 ≈ **110 min**（预算 120 内）。编译轮次：截断 4 + 全文件 2（1/2 直译 +
  1/2 axcheck）= 6；证书轮 3（首版两处网格自检 bug 修正后全绿）。
- R-w3c-2 未开工按预算条款交定尺（§4）：其第二枝镜像证书无法在剩余墙钟内按
  本波诚实口径（证书先行 + 探针迭代）完成。
