# Euler 泛型立体角 W3 交付书（lane BB）

波次：Euler 工程第 3 波（WAVES.md W3 行：真数学核——DERIVATIVE_WRT_C1 一元 +
DERIVATIVE_WRT_A 二元 + EULER_TRIANGLE_REAL_INTERVAL 的 Convex ℝ 件）。
文件：**新建** `lean/Kepler/Text/EulerDerivCore.lean`（829 行，md5
`82c5c7a60920c3691d4ea28e0d4153bb`），工作区 /tmp/p4pJ @ HEAD a96c8078，
**tracked 树零改动**（git status 仅本文件 + 既有无关 untracked）。
验收：锁内 `lake build Kepler.Text.EulerDerivCore` **自然退出 0，0 error**
（14 条装饰性 warning：unused simp args / linter，全部位于私有引理）；
三件收官件 `#print axioms` = **标准三**（propext / Classical.choice /
Quot.sound，无 sorryAx）；禁词扫描全文 0 命中。

## 1. 件清单（3 public 收官 + 14 private）

### 收官件（public）
| 件 | 内容 | HOL 正本 |
|---|---|---|
| `ea3_derivative_wrt_c1` | 一元恒等式：实区间 P ∋ 2、P 上 x≠0 ∧ 4−x≠0 ⟹ 对 c∈P：`-π/2 - 2·atn(1 - c/2) + 2·atn((4-c)/c) = 0`（Convex ℝ + 区间导数 0 + 一点定值 c=2 全流程） | euler_multivariate.hl:109 DERIVATIVE_WRT_C1_Euler_lemma（242 行 HOL 压缩至 ~30 行 Lean） |
| `ea3_derivative_wrt_a` | 二元恒等式（HOL 逐前提）：`d = ups_x a b c - a·b·c > 0`、`0<a,b,c<4` ⟹ `π/2 - atn((-2a+2b+2c-bc)/(2√d)) + π/2 - atn((-2b+2c+2a-ca)/(2√d)) + π/2 - atn((-2c+2a+2b-ab)/(2√d)) - π = π - 2·atn((8-a-b-c)/√d)`（2,889 行 HOL 压缩至 ~350 行 Lean） | euler_multivariate.hl:351 DERIVATIVE_WRT_A_Euler_lemma |
| `ea3_euler_triangle_convex` | EULER_TRIANGLE_REAL_INTERVAL：`{x | 0 < ups_x x b c - x·b·c}` 是 `Convex ℝ`（HOL is_realinterval → Lean Convex） | euler_complement.hl:685 |

### 私有件（14 个，`ea3_` 前缀）
- `ea3_const_of_derivWithin_zero`：区间导数 0 ⟹ 常值（HOL
  HAS_REAL_DERIVATIVE_ZERO_CONSTANT2 的 Mathlib 直代，两行 glue 到
  `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`，bound 0）。
- `ea3_hasDerivAt_lin/poly`：线性/二次多项式的 `HasDerivAt` 原子。
- `ea3_D` + `ea3_D_eq`：二次型 `d(a) = ups_x a b c - a·b·c` 的多项式形
  `-a² + (2b+2c-bc)a + (2bc-b²-c²)`。
- `ea3_hD/hsqrtD`：d 与 √d 的 `HasDerivAt`（d' = L1 = -2a+2b+2c-bc）。
- `ea3_F`：DERIVATIVE_WRT_A 的四 arctan 槽组合函数（HOL :372-383 的
  FUNCTION）。
- `ea3_slot1..4_deriv`：四槽约简导数值——slot1 ≡ `-1/√d`（HOL subgoal
  3.8.4.3 的 M = -(4d+Da²)/√d）；slot2/3 = `(2(2-c)d - Db·Da)/(√d(4d+Db²))`
  与 c↔b 对称（HOL subgoal 3.13.4.3 的 M = ((4-2c)d - Da·Db)/√d 形）；slot4
  = `(-2d - G·Da)/(2√d(d+G²))`（G = 8-a-b-c，d+G² = (4-b)(4-c)(4-a)）。
- `ea3_F_deriv`：F' ≡ 0——四槽值经乘 (s·E2·E3·E4) 后的原子四次恒等式
  `2X = 2N2E3E4 + 2N3E2E4 + N4E2E3`（hEqN，sympy 逐项验证；数值对拍
  b=c=1,a=1 与 b=2,c=3,a=1.5 均 ≈0）。
- `ea3_point_value`：点值恒等式 `π/2 + atn α + atn β = 2·atn γ`
  （α=(2-b)s/(2r), β=(2-c)r/(2s), γ=(4-b)(4-c)/(rs)，r=√(b(4-b))，
  s=√(c(4-c))）——用余弦单射（`Real.strictAntiOn_cos`）+ 平方余弦恒等式
  hsq1 + 符号引理 hsignle（`(1-γ²)(α+β) ≤ 0`，sympy 逐项验证），全程无
  arctan 分支讨论（HOL 用第二段常值导数论证 + DERIVATIVE_WRT_C1 收尾，
  Lean 直接在 a0 点算术展开）。
- `ea3_point_zero`：`ea3_F b c (b+c-bc/2) = 0`——a0 处首 arctan 项为零
  （Da(a0) = 0），√d(a0) = r·s/2，余三槽恰为 α/β/γ。
- `ea3_core`：核心组合——F 在凸集 `{a | 0 < d(a)}` 上导数 0（ea3_F_deriv）
  且 a0 ∈ 该集（d(a0) = d(a) + (a-a0)²，即 HOL 的
  `d(a') - d(a) = (a-a')²`）+ F(a0) = 0 ⟹ F ≡ 0。
- `ea3_c1_deriv`：C1 组合的导数 ≡ 0（链式法则经 `Real.deriv_arctan`）。

## 2. 三分类（scout 口径）
- **(a) 树内/Mathlib 直代**：`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`
  （MeanValue 一族，bound 0 的两行 glue）、`Real.hasDerivAt_arctan`、
  `HasDerivAt.sqrt`、`Real.strictAntiOn_cos`、`sin/cos_arctan`、
  `mul_div_cancel_left₀`、`lt_of_mul_lt_mul_right`、`div_lt_iff₀`。
- **(b) 机械**：四次原子恒等式 hEqN（ring）、槽值约简（field_simp+ring）、
  d(a0)-d(a) = (a-a0)²（ring）、凸性 key（ring）、点值 hα/hβ/hγ（field_simp）。
- **(c) 桥/构造**：ea3_F 组装、ea3_point_value 的 cos-单射论证（替代 HOL
  的第二段常值导数论证 + C1 收尾——Lean 路线更短且无分支）。
- **(d) 真数学缺口**：本波即真数学核本体——导数恒等式的数学内容
  （链式法则+凸区间+一点定值）全部落地，**0 遗留缺口**。

## 3. 陈述问题记录（只记录不修）
1. `ea3_derivative_wrt_a` 的前提 `0 < a` 与 `a < 4` 为 HOL 忠实保留
   （HOL 的 a 前提同样未进入证明体——恒等式只需 b,c ∈ (0,4) 与 0 < d）。
   linter warning 刻意保留。
2. HOL 的 `atn` ≡ Mathlib `Real.arctan`（同函数）。
3. HOL 的 `N4`（slot4 分子）在本文件取**负号约定** `N4 = -2s² - L4·L1`
   （= -(2d + G·Da)），与 W-full 逐项验证的 `s·X = N2·E3·E4 + N3·E2·E4 +
   N4·E2·E3` 一致——即 HOL 的 `(2d + G·Da)` 项以 `- N4·E2·E3` 形进入恒等式。
4. `ea3_euler_angle_sum_unit`（单位盒 EULER_ANGLE_SUM 骨架）**未在本波交付**：
   按 WAVES.md 依赖图，EULER_ANGLE_SUM_rescal 属 W4 装配（di 到 dihV 桥、
   xlist、euler_p 展开），且需 W2 的 dihV 桥与 dihXf 恒等式先行——W4 装配时
   以 `ea3_core` + W2 的 `ea2_dihV_eq_dih_y` 直接收尾，接口已备。

## 4. 给 W4 装配的接口说明
- `ea3_derivative_wrt_a` 即 HOL DERIVATIVE_WRT_A_Euler_lemma 的逐前提转录，
  W4 的 EULER_ANGLE_SUM_rescal 在单位盒（x1=x2=x3=1、d = 8-x4-x5-x6 > 0、
  a,b,c := x4,x5,x6 ∈ (0,4)）处直接引用即可完成 α1+α2+α3-π = π-2·atn2 侧。
- `ea3_derivative_wrt_c1` 供 DERIVATIVE_FORMULA/一元恒等式的其他消费点
  （如 rescale 后的单变量论证）。
- `ea3_euler_triangle_convex` 供 EULER_FORMULA_RESCALE 的区间论证。

## 5. 技术要点复盘（供 W4/W5 避坑）
- `rw` 链中任一 `rewrite` 失败会**整条 rw 中止且不应用任何已成功的重写**——
  长 rw 链必须逐段验证每个 pattern 的精确树形（含 `2 * s * G2` vs
  `2 * (s * G2)` 的结合差）。
- `mul_div_cancel_left₀` 的 pattern `c * a / c` 对 `(s * X) / s` 的匹配在
  本上下文不稳定——t1 改用 `field_simp [hs0]`（小目标，可靠）。
- `field_simp` 会把 `X`（set 原子）经 hXdef 展开——若需保持 X 原子空间，
  不要把 hXdef 传给 field_simp，改用后续 `rw [hXdef]; ring` 收残差。
- `linarith` 不证**乘积**不等式（如 `0 < b * (4 - b)`）——一律
  `mul_pos hb (by linarith)` 供证。
- `strictAntiOn_cos` 的第二参需**严格**小于（`h` 非 `le`）——分点相等时用
  `eq_or_lt_of_le` 先分情况。
- `set` 出来的原子在 `linear_combination (norm := ring_nf)` 中不展开——
  证书与目标必须同处一个原子空间（本轮：值目标 W 全程用 L/E/N/X 原子，
  `hEqN` 亦然，`linear_combination` 一次闭合）。
