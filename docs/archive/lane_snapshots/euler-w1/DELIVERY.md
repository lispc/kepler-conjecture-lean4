# Euler 泛型立体角 W1 交付书（lane AY）

波次：Euler 工程第 1 波（WAVES.md W1 行：atn2 全 kit + sqrtdelta 泛型 + 备用 8 前提锚陈述）。
文件：**新建** `lean/Kepler/Text/EulerAtn2Kit.lean`（321 行，md5
`47623904c35af1cbbaea3c8b1ba1b0c3`），工作区 /tmp/p4pG @ HEAD 04d31efb，
**tracked 树零改动（git diff HEAD 空）**，唯一 lane 产物 = 上述新文件。
验收：锁内 `lake build Kepler.Text.EulerAtn2Kit` **自然退出 0，0 error**
（5 条 unusedVariables 装饰性 warning，其中 2 条为刻意保留的 HOL 忠实前提）；
全 12 个 public 件 `#print axioms` = **标准三**
（propext / Classical.choice / Quot.sound，无 sorryAx）；禁词扫描
（sorry/admit/native_decide）全文 0 命中。

## 1. 件清单（12 public + 6 private）

### 收官件
| 件 | 形态 | 内容 | HOL 正本 |
|---|---|---|---|
| `ea1_sol_euler_x_sqrtdelta` | theorem（真证） | `2·atn2(2·ea1_eulerAX, √Δ) = √Δ·solEulerXDivSqrtdelta`，前提 0<x1,0<x2,0<x3,0<eulerA,0≤Δ | merge_ineq.hl:1060 `sol_x_sol_x_sqrtdelta`（sol_euler_x 按 sphere.hl:735 内联展开） |
| `ea1_euler_anchor8` | def（Prop 陈述） | 8 前提备用锚：6 前提 + `0<x2 → 0<x3 →`（scout §5.2 缓解处方） | PA21 `p21k_euler_anchor` 加 premise |
| `ea1_euler_anchor6` | def（Prop 陈述） | 6 前提锚，逐字镜像 PA21 `p21k_euler_anchor`（eulerAX→ea1_eulerAX） | merge:841 ⊕ merge:1060 强化合并 |

### atn2 kit（trig1.hl + merge_ineq.hl:584-640 忠实转录）
| 件 | private? | HOL 对应 |
|---|---|---|
| `ea1_atn2_breakdown` | public | trig1.hl:341 `ATN2_BREAKDOWN` 四分支合取 |
| `ea1_atn2_0` | public | merge:581 `atn2_0`（(0,0) 角点 = π） |
| `ea1_atn2_rneg` | public | trig1.hl:420 `ATN2_RNEG`（第二宗奇性） |
| `ea1_atn2_pos` | public | merge:600 `ATN2_POS` |
| `ea1_atn2_le_pi2` | public | merge:614 `ATN2_LE_PI2` |
| `ea1_pi2_sub_atn2` | public | merge:592 `pi2_sub_atn2` |
| `ea1_matan_pos` | public | merge:584 `matan_pos`（= W2a `mi_p21e_matan` PA21:2108 复制） |
| `ea1_atn2_xpos/ypos/yneg/corner` | private（4 件） | ATN2_BREAKDOWN 单支拆分（xpos = W2a `mi_p21e_atn2` PA21:2089 逐字复制） |

### 支撑件
| 件 | private? | 内容 |
|---|---|---|
| `ea1_eulerAX` | public（def） | HOL `eulerA_x`（sphere.hl:830）桥拷贝，体与 PA21 `eulerAX` 逐 token 相同 |
| `ea1_sqrtprod` / `ea1_solEulerXDivSqrtdelta_eq` | private | √(x1x2x3) 三因子拆分（带 0≤x1,0≤x2 前提）；ICD let-`a` 改写为 ea1_eulerAX 的 def 级恒等式 |
| `ea1_euler_anchor8_of_anchor6` | public（theorem，真证） | anchor6 ⇒ anchor8（弱前提⇒强前提的平凡方向），把两锚并列关系落成件 |
| `ea1_regular_tetrahedron_check` | public（theorem，真证） | WAVES 验收阀：正则四面体 (4,4,4,4,4,4) 反向单测，见 §4 |

## 2. 三分类（scout 口径）

- **(a) 树内/Mathlib 直代**：`ea1_matan_pos`（W2a 复制）、`ea1_atn2_xpos`
  （W2a `mi_p21e_atn2` 逐字）、`ea1_eulerAX`（PA21 桥拷贝）、Mathlib 侧
  `Real.arctan_inv_of_pos/neg/pos/lt_pi_div_two/neg_pi_div_two_lt_arctan/
  sqrt_mul/div/sq/ne_zero'/pi_pos` 全直代，零自补。
- **(b) 机械**：atn2 kit 其余 6 件 + 两个 sqrt/def 恒等式 +
  `ea1_sol_euler_x_sqrtdelta` 本体（Δ=0 支 + Δ>0 支各 ~10 行，与 HOL 证明
  同构：Δ=0 时两侧归零；Δ>0 时 `2·atn2(2a,√Δ) = 2·atn(√Δ/2a)` 与
  `√Δ·matan(Δ/4a²)/a = 2·atn(√Δ/2a)` 对拍）+ anchor8_of_anchor6。
- **(c) 桥**：无（W1 不触几何层；dihV 桥归 W2）。
- **(d) 真数学缺口**：**0 件**（与 WAVES 预告一致：W1 全部 x-空间纯实数）。

## 3. 陈述问题记录（只记录不修，纪律条款）

1. **强化合并前提差（scout §5.2，已知项）**：HOL `sol_x_sol_x_sqrtdelta`
   自带 `0<x2 ∧ 0<x3`，锚（6 前提）没有。按处方：双锚并列入账
   （anchor6 = PA21 逐字镜像；anchor8 = 备用），8 前提形式已落
   `ea1_euler_anchor8`，且 `ea1_euler_anchor8_of_anchor6` 证得
   anchor6 ⇒ anchor8，W5 任一口径接线皆可。
2. **新记录（W1 实测）**：重标一步的证明只消费 `0<x1` 与 `0<x2`
   （`ea1_sqrtprod` 的两处 `Real.sqrt_mul`）；`0<x3` 在 HOL 原证明中同样
   未实质进入该步。故 6 前提强化的**实质增量全在另一半**
   （`sol_x = sol_euler_x`，W4 的 EULER_TRIANGLE 总装），W1 侧无追加债务。
   8 前提锚的 `0<x3` 按 HOL 忠实保留（linter warning 1 条，刻意为之）。
3. **`ea1_pi2_sub_atn2` 保留 HOL 双前提签名**：`0<a` 数学上未被消费
   （证明显只走 ypos/xpos 各需 0<b），按忠实转录保留（linter warning 1 条）。
4. **PA21 成环禁令已遵守**：新文件 import 仅
   SphereKit + IneqClosureDefs + Mathlib；W2a 的 `mi_p21e_atn2/mi_p21e_matan`
   以 `ea1_atn2_xpos`/`ea1_matan_pos` 复制入件（逐字），未 import PA21。
   `ea1_eulerAX` 与 PA21 `eulerAX` 体逐 token 相同（编译期未对拍——不能
   import PA21——但两边都是 sphere.hl:830 的直接转录，W5 用 rfl 接线）。

## 4. 验收阀：正则四面体反向单测

`ea1_regular_tetrahedron_check`（真证 theorem，非 example）在 (4,4,4,4,4,4)
上**不经泛型定理**独立化约两侧后对拍：
- atn2 侧：`2·atn2(40, √128) = 2·arctan(√2/5)`（经 `ea1_atn2_xpos`）；
- matan 侧：`√128·(matan(2/25)/20) = 2·arctan(√2/5)`
  （经 `ea1_matan_pos`；`solEulerXDivSqrtdelta 4..4 = matan(2/25)/20` 按
  ICD spot-check 同款证明落地）。
即 W5 消费位 `p21k_gamma4fgcy_div_sqrtdelta` 的正则特例坐标（eulerA=20,
deltaX=128）与 ICD 对拍点完全咬合。

## 5. 给 W3/W4/W5 的接口说明

- **W3**（导数核/装配）：`ea1_atn2_breakdown`（public）以合取式暴露全部
  四分支；四个单支引理是 private，如需直接引用请改 public 或走 breakdown。
  `ea1_pi2_sub_atn2` / `ea1_atn2_pos` / `ea1_atn2_le_pi2` 可直接 import
  本模块取用（EulerSolidAngle 若为独立新文件，import Kepler.Text.EulerAtn2Kit
  即可，无环风险：本件只依赖 SphereKit/ICD/Mathlib）。
- **W4**（`sol_x_sol_euler_x` 总装）：本件给出的是重标半边
  `2·atn2(2·ea1_eulerAX, √Δ) = √Δ·solEulerXDivSqrtdelta`。W4 只需再证
  `solX x1..x6 = 2·atn2(2·ea1_eulerAX x1..x6, √Δ)`（即 sol_x_sol_euler_x
  的 EULER_TRIANGLE 半边），两式拼接即 anchor6/anchor8 的证明体。
- **W5**（PA21 接线）：`ea1_euler_anchor6` ↔ PA21 `p21k_euler_anchor`
  的桥 = `ea1_eulerAX x1..x6 = eulerAX x1..x6`（`rfl`，体逐字相同）+
  陈述逐字同构；若走 8 前提备胎，gamma4fgcy 消费位本就持有
  `h1..h6` 全正，`ea1_euler_anchor8` 直接可用。

## 6. 与使命书的偏差

- 行数 321（估 100-210）：超出部分为仓内 Convention B 硬要求的逐件
  HOL 锚 docstring + 文件头 provenance 块 + 双锚陈述与单测展开；证明体
  本身 ~180 行。 Gates（0 error / 标准三 / 对拍单测）全绿。
- `ea1_solEulerXDivSqrtdelta_eq` 携带 `0 ≤ x1 → 0 ≤ x2 →` 两前提
  （√(x1x2x3)=√x1√x2√x3 需非负性；主定理调用点由 h1/h2 供给）——HOL 原件
  的 SQRT bookkeeping 同样隐含该条件，非陈述弱化。
