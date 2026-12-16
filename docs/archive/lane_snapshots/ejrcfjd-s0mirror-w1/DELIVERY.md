# DELIVERY — lane `ejrcfjd-s0mirror-w1`（Kepler Lean4，LA35 EJRCFJD 线，2026-10-28）

## 路线一句话

原案（去 `hsgn` 交付无 hsgn 同陈述版 `HNOWRAP_OF_KCHMAMG_ALL_p35`）**数学裁决为假**：
s0 < 0 支不是可闭镜像而是真反例面（具体反例见下），故按预算条款改交**已闭子件 +
诚实剩余，不定义 ALL 名**（防 sorry 伪闭）；两条建议路线 (a)/(b) 均查实不可行，
不可行原因一并记账。

## 件清单（追加块 `/tmp/LA35_stack31u_s0.lean` 行 18587–18806，纯追加 220 行）

| 件 | 可视性 | 状态 | 内容 |
|---|---|---|---|
| `monoSinZero_p35` | private | 闭 | `[0, 2π)` 内 `sin α = 0 ⟹ α = 0 ∨ α = π`（sin-零半圆归位） |
| `kchS0NeZero_p35` | public | 闭 | **s0 = 0 排除件**：`e ⊥ p.1`、`e ⊥ p.2`、`e ⬝ e ≠ 0`、三点非退化 `⟹ (e × p.1) ⬝ p.2 ≠ 0`（JBDNJJB + azim ∈ {0,π} 两支渲染 + 点积消去 ⟹ p.2 ∥ p.1 矛盾） |
| `kchS0NeZeroOfPlane_p35` | public | 闭 | 上件对冻结 `hplane`/`hcy` 面的消费级重述（**显式补 `p.2 ∈ vPrime` 前提**） |
| `monoHalfNeg_p35` | private | 闭 | `monoHalfPos_p35` 的**镜像门**（s0 < 0：t > 0 ⟹ 方位 > π、t < 0 ⟹ 方位 < π） |

## axioms 实测（最终探针 `/tmp/LA35_stack31u_s0.log` 末尾）

```
'_private.LA35_stack31u_s0.0.Kepler.Text.monoSinZero_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.kchS0NeZero_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.kchS0NeZeroOfPlane_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack31u_s0.0.Kepler.Text.monoHalfNeg_p35' depends on axioms: [propext, choice, Quot.sound]
```

**验收项 `#print axioms Kepler.Text.HNOWRAP_OF_KCHMAMG_ALL_p35` 未达成且不可达成**：
该冻结陈述（原陈述逐字去 `hsgn`）为假（反例见下），按硬约束「不得 sorry 伪闭」
不定义此名。四件子件的 axioms 全部为标准三，零 sorryAx。

## 实测

- 全文件 error：**0**（`grep -c "error:"` = 0）；新件零新 error、零新 warning
  （唯一新 linter 警告 `E'` 未引用，与基底 18404 行同款同风格）。
- sorry 计数：**5 不变**（`grep -cE "^\s*sorry\s*$"` = 5，即基底原位 3092 / 6014 /
  7871 / 7886 / 7900）。
- 纯追加：`diff -u` 220 增 0 删（`^-[^-]` = 0）；基底 `head -18586` 逐字节同
  `/tmp/LA35_stack31t.lean`；基底本体未触碰。
- 墙钟：终探针 **51.65 s**（单进程，`-M 24000`，nice 19），与编排者基线 58 s 同量级。
- 探针调用：全文件串行探针 **3 次**（53 s / 53 s / 52 s，前两次各消 1 个新件错误：
  `.mpr`/`.mp` 方向、`zero_add`/`add_zero`+`zero_add` 零侧）；系统口径自报按 2× 估算：
  6 次探针 / 约 6 分钟编译墙钟，总任务墙钟自报 < 30 分钟（2× 口径），远低于
  110 调用 / 2h 硬上限。

## 诚实剩余（本波最大产出：反例裁决）

### 反例（5 顶点凸扇，冻结前件全真、结论翻转失败；s0 = −1 < 0）

- 轴/平面：`e = ẑ = (0,0,1)`，`A =` xy 平面；`p.1 = (1,0,0)`，
  `p.2 = (0,−1,0)` ⟹ `s0 = (ẑ×x̂)⬝p.2 = −1 < 0`；`hb`：x̂ 与 (0,−1,0) 非共线 ✓。
- 顶点：`v1 = (cos 60°, sin 60°, 0)`、`v2 = (cos 170°, sin 170°, 0)`、
  `v3 = (cos 200°, sin 200°, 0)`；fan 环向（succ = e-取向 CCW-最小方位环，
  即 `azimCycle_p3 V0 0 ẑ v = rhoNode1 fv v` 逐点成立）：
  `p.1 → v1 → v2 → v3 → p.2 → p.1`；每点 succ 方位 60°/110°/30°/70°/90° 全 < π，
  `= dihV = arcV`（共面向量 succ 方位 ≤ π 时三方一致）✓。
- 轨道：`ρ 0 = p.1, ρ 1 = v1, ρ 2 = v2, ρ 3 = v3`，`k = 4`（hrV 覆盖 j < 4 ✓，
  hstep 覆盖 i ∈ {0,1,2} ✓，hvx/hvx0 ✓）。
- hplane：A = affineSpan{x̂, ŷ, x̂+ŷ}（三点非共线）⊇ vPrime，ẑ ⊥ A ✓；
  hcy：V0 有限、无 (0−ẑ)-向弦、V0 ∩ z 轴 = ∅ ✓；hfanL/hEE2：5-循环凸扇、每顶点
  2 邻居 ✓。
- **翻转点（i = 2，严格在轨道内部，非 p.2 到站步）**：azim 0 p.1 p.2 (ρ 2) = π
  （v2 的 y 坐标 sin 170° > 0，投影落 +ŷ 半平面）∧ azim 0 p.1 p.2 (ρ 3) = 0
  （v3 的 y 坐标 sin 200° < 0，投影落 −ŷ 半平面）⟹ nowrap 结论失败。
  （方位 0/π 判据：azim 0 p.1 p.2 z 对 xy 平面内 z 而言 = 0 ⟺ z_y < 0、
  = π ⟺ z_y > 0，与 `monoStepRender0_p35`/`pmRenderPi_p35` 的 t-符号渲染一致。）
- 结论：**ALL 冻结陈述（其余前提一字不改）为假**；连「s0 ≠ 0 件」都不真
  （反例 s0 = −1 ≠ 0）。w4splice 车道不能无取向消费此槽：取向信息必须由窗口束
  或 KCHMAMG 产出面携带（如保留 `hsgn`、改带 `azim 0 e p.1 p.2 ∈ (0, π)` 面、
  或 KCHMAMG 产出面补逆环向/双轴版 hq）。

### 路线 (a)（镜像 e ↦ −e 翻转三重积）不可行记账

非退化时 `azim 0 (−e) v w = 2π − azim 0 e v w`（标架右手性翻转），故
`azimCycle_p3 V0 0 (−e) v` 变 ε-**最大**方位环（逆环向 = 前驱映射），与
`hq` 的「azimCycle = rhoNode1（ε-最小）」直接冲突；且 `hq` 末合取支
`azim 0 (−e) v succ < π ⟺ azim 0 e v succ > π` 与 `hq` 自身的 `< π` 矛盾。
镜像后 `hq` 无输入面可套（`hcy`/`hplane` 反而可翻译，败点全在 `hq`）。

### 路线 (b)（复制证明体对称改写）不可行记账

镜像门（`monoHalfNeg_p35`，已闭）翻转后：α_x ∈ (0, π)、α_y ∈ (π, 2π)；
`azimAddTriple_p35` 给 `azim 0 e x y = α_y − α_x`；`hq` 给 `< π`；ε-下界
q := p.1：`azim 0 e x p.1 = 2π − α_x` ⟹ 只得 `α_y ≤ 2π`（无矛盾）；
q := p.2（即便补 `p.2 ∈ vPrime`）：`azim 0 e x p.2` 自由（反例中 30° ≤ 100°
一致满足）⟹ 无矛盾。反例本身就是该支的模型。

### s0 = 0 支的两个缺口（`kchS0NeZeroOfPlane_p35` 已显式化）

1. `e ≠ 0`：**可得**（编排者问询的核实）——`hcy` 经 `kchCyclicDotSelfPos_p35`
   给 `e ⬝ e > 0 ⟹ e ≠ 0`（与 `HNOWRAP_OF_KCHMAMG_p35` 体内 `hEpos`/`hEnz`
   同源），已进件。
2. `e ⬝ p.2 = 0`（p.2 落平面 A）：**冻结前件面不可得**——`hplane` 只给
   `vPrime_p3 V fv ⊆ A`，而 `p.2 ∈ vPrime` 不在任何前件中（`hrV` 只覆盖 j < k，
   无 `ρ k = p.2` 面）。本件显式补 `p.2 ∈ vPrime` 前提并闭；若上游能供
   `p.2 ∈ vPrime`（或 `p.2 ∈ A`），此件零改拼上。

## 硬约束自检

- 主仓 tracked 零改动 ✓（本波只写 `$S` 与 `/tmp`；未触 `lean/.lake/`、
  `/tmp/la35split/`、基底 `/tmp/LA35_stack31t.lean`、其他车道工作件）。
- 零 `lake` 子命令 ✓；探针单进程串行 ✓（3 次）。
- 既有件一字不改 ✓（diff 0 删）；新件零 sorry/admit/native_decide ✓；
  禁 `open Classical` ✓（未新增 open）；`#print axioms` 全名 ✓。

## 文件

- `kit-stack31t-s0mirror.diff` — 纯追加 diff（220 增 / 0 删）。
- `LA35_stack31u_s0.lean` — 终态副本（18,806 行）。
- `LA35_stack31u_s0.log` — 最终探针日志（0 error，4 条 axioms 实测行，
  `real 51.65s`）。
