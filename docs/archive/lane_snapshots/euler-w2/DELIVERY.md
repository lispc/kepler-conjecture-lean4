# Euler 泛型立体角 W2 交付书（lane AZ）

波次：Euler 工程第 2 波（WAVES.md W2 行：几何层——Δ = 4·det² + Δ>0⇒三非共线 +
simplex_exists 六棱定四面体 + dihV 桥 + DIHV_RESCALE_UNCHANGED + √Δ 重标）。
文件：**新建** `lean/Kepler/Text/EulerSimplexGeom.lean`（1106 行，md5
`c3dfe675e5425e64a949a696ed0903c4`），工作区 /tmp/p4pH @ HEAD 04d31efb，
**tracked 树零改动（`git diff HEAD` 空）**，唯一 lane 产物 = 上述新文件。
验收：锁内 `lake build Kepler.Text.EulerSimplexGeom` **自然退出 0，0 error**
（39 条装饰性 warning：unusedVariables / unused simp arg / 冗余 ring，
全部位于私有 kit，不影响验收）；全 10 个 public 件 `#print axioms` =
**标准三**（propext / Classical.choice / Quot.sound，无 sorryAx）；
禁词扫描（sorry/admit/native_decide）全文 0 命中（含注释）。

## 1. 件清单（10 public + 34 private）

### 四大主干件（任务书指定）
| 件 | 内容 | HOL 正本 |
|---|---|---|
| `ea2_delta_eq_four_det_sq` | Cayley–Menger `Δ = 4·(三重积)²`，三重积 = `crossProduct (v1−v0) (v2−v0) ⬝ᵥ (v3−v0)` | delta_x.hl:45-230 族（CHI/DELTA_X 关系） |
| `ea2_not_collinear_of_delta_pos` | `0 < Δ ⇒ 三点两两非共线`（¬Collinear3 ×3 拆自 crossProduct ≠ 0） | delta_x.hl + collect_geom2 NOT_COL 族 |
| `ea2_simplex_exists` | 六棱长**平方** `0<x1 ∧ 0<upsX x1 x2 x6 ∧ 0<Δ ⇒ ∃ 四点`：dist² 全对上 + 三组非共线 + 三重积 ≠ 0（非共面） | merge_ineq.hl:746-768 + `vector_of_simplex_edge_lemma`:720-733 显式坐标 |
| `ea2_dihV_eq_dih_y`（+ 内核 `ea2_dihV_dih_x`） | LuneVolume `dihV`（投影定义）= 解析角 `dihY`（六距离）/ `dihXf`（六距离平方） | merge_ineq.hl:782-800 DIHV_EQ_DIH_Y + DIHV_DIH_X |

### 重标件（任务书指定）
| 件 | 内容 | HOL 正本 |
|---|---|---|
| `ea2_dihv_rescale_unchanged` | 三棱自 v0 沿正系数 (m,n,p) 缩放时 `dihV` 不变 | euler_complement.hl:92-113 DIHV_RESCALE_UNCHANGED |
| `ea2_sqrt_delta_rescale` | 三棱沿非负系数缩放时 `√Δ` 乘 `m·n·p` | euler_complement.hl:230-330 sqrt_delta_x_after_rescale |

### 支撑 public 件
| 件 | 内容 |
|---|---|
| `ea2_chi_eq_det` | 三重积 = 行列式 ![det] 形（W4 装配备用） |
| `ea2_upsX_pos_iff` | `0 < upsX (d01²)(d02²)(d12²) ↔ ¬Collinear3`（双向；collect_geom2.hl:1420 NOT_COL_EQ_UPS_X_POS 转录） |
| `ea2_simplex_exists_y` | 六棱长（非平方）形式：dist = yi 逐条 `sq_eq_sq₀` 换算 |

### 私有 kit（34 件，全部 `ea2_` 前缀）
- **coe 规范层（12）**：`ea2_coe_smul/coe_sub/smul_dot/dot_smul/sub_dot/dot_sub/
  dot_smul_pi/dot_neg_pi/neg_dot_pi/smul_cross_left/cross_smul_right/dot_negneg`
  ——WithLp coe 与 dotProduct/crossProduct 的逐条交换（多数为 Mathlib 引理直代）。
- **dist/dot 原子层（5）**：`ea2_dist_sq/dist_sq'/dist_sq_components/dmix/
  norm_cross_sq`（dist² = ⬝ᵥ 自身、(f−g)² 混积展开、‖cross‖² = Gram 行列式）。
- **标量原子层（4）**：`ea2_ups_atoms/d4_atoms/delta_atoms/hkey_atoms` ——
  upsX/deltaX4/deltaX/4·x01·Δ = ups1·ups2 − d4² 的 Gram 形闭式
  （DELTA_X_AND_DELTA_X4）。
- **非共线层（2）**：`ea2_collinear3_iff_cross/chi_sq_atoms`。
- **atn2 桥层（5）**：`ea2_atn2_pos_compat/pos_div/rneg/zero/
  arccos_eq_pi2_sub_atn2`（trig1.hl:420/435 acs_atn2 转录 + 四分支）。
- **dihV 桥层（6）**：`ea2_dihv_arith_core`（arccos(d4/√ups1ups2) =
  π/2 + atn2(√(4x01Δ), −d4)，纯算术）、`ea2_dot_subsmul`（Pi 形）与
  `_V3`（V3 形，rfl 桥）、`ea2_smul_dot_pi`、`ea2_vap_scale`
  （vap 双缩放恒等式）、`ea2_arcV_smul_smul`（arcV 正系数缩放不变）。

## 2. 三分类（scout 口径）

- **(a) 树内/Mathlib 直代**：coe 规范层 12 件中 9 件（smul_dot/dot_smul/
  sub_dot/dot_sub/dot_smul_pi/dot_neg_pi/neg_dot_pi/smul_cross_left/
  cross_smul_right 直代 Mathlib `smul_dotProduct/dotProduct_smul/
  sub_dotProduct/dotProduct_sub/dotProduct_neg/neg_dotProduct`）、
  `ea2_smul_dot_pi`、`ea2_norm_cross_sq`（cross_dot_cross 直代）。
- **(b) 机械**：标量原子层 4 件（simp + ring 闭合的 Gram 闭式）、
  dist/dot 原子层其余、atn2 桥层 5 件（四分支 if 展开 + arctan 单射，
  与 HOL 同构）、`ea2_delta_eq_four_det_sq`/`ea2_chi_eq_det`（Fin 3 求和
  展开 + ring）、`ea2_not_collinear_of_delta_pos`/`ea2_upsX_pos_iff`
  （linearIndependent 转接 + nlinarith）、`ea2_simplex_exists_y`
  （sq_eq_sq₀ 换算）、`ea2_sqrt_delta_rescale`（√(4T²) = 2|T| 拆解）、
  `ea2_arcV_smul_smul`、`ea2_vap_scale`。
- **(c) 桥（显式坐标/投影计算）**：`ea2_simplex_exists`（merge:720-733
  逐坐标转录：v0=0, v1=√x1·e1, v2=((x1+x2−x6)/2y1, u1/2y1, 0),
  v3=(…, −Pp/2y1·u1, d1/u1)，六距离 + 三非共线 + 非共面逐条验证）、
  `ea2_dihV_dih_x` + `ea2_dihV_eq_dih_y` + `ea2_dihv_rescale_unchanged`
  （dihV/arcV unfold 后 coe 归一 → 投影点积原子化 → arccos/atn2 核心）。
- **(d) 真数学缺口**：**0 件**（与 WAVES 预告一致：W2 全部机械/桥）。

## 3. 陈述问题记录（只记录不修，纪律条款）

1. **simplex_exists 强化前提**：本件前提为严格 `0 < deltaX`（并加
   `0 < upsX`），比 HOL `vector_of_simplex_edge_lemma` 的非退化合取更紧；
   严格版直接支撑 W4 的 EULER_TRIANGLE 装配，非退化边界情形（Δ=0）W4
   用 sol_x 的 Δ=0 支另行处理（与 W1 `ea1_sol_euler_x_sqrtdelta` 同口径）。
2. **dihV 桥前提形**：`ea2_dihV_dih_x` 前提取 `0 < upsX（距离平方形）`
   而非 HOL DIHV_DIH_X 的非共线形——两者经 `ea2_upsX_pos_iff` 等价；
   消费方（W3/W4）拿到的接口是 `ea2_dihV_eq_dih_y`，直接吃
   `¬ Collinear3`，与 HOL 口径一致。
3. **dihY/dihXf 平方口径**：本文件陈述全部走 `dihXf`（距离平方），
   `ea2_dihV_eq_dih_y` 内部以 `pow_two` 桥接 dihY（距离）；与 SphereKit
   `dihY y = dihXf (y·y)` 定义严格对齐，未新增陈述。
4. **atn2 桥双形式**：私有 `ea2_arccos_eq_pi2_sub_atn2` 是 HOL
   acs_atn2（π/2 − 形）；`ea2_dihv_arith_core` 是 π/2 + 形（dihXf 定义
   形状），两者经 `ea2_atn2_rneg` 衔接——若 W4 需要公共版本的
   arith_core，可按需把该 private 提为 public 或在 W4 侧复制。
5. **V3 coe elaboration 不对称（技术记录，非陈述缺陷）**：`a ⬝ᵥ b` 且
   a、b 为 V3 层复合项时，Lean 对两宗量的 coe 插入位置随
   metavariable 状态漂移（第一宗常为 `ofLp 包裹`、第二宗可能 Pi 级展开）。
   本文件全部 coe 敏感陈述采用两种确定性写法：显式 `(: V3)` ascription
   （强制 ofLp 包裹）或显式 `WithLp.ofLp (…) / (x : Fin 3 → ℝ)`（强制
   Pi 展开），并在证明里用 `WithLp.ofLp_sub/ofLp_smul` simp 归一后再接
   Pi 级引理。W3/W4 触几何层时务必沿用此规约（见 §5）。

## 4. 给 W3/W4 的接口说明

- **W3（导数核）**：
  - 非共线性入口：`ea2_not_collinear_of_delta_pos`（从 0<Δ 直达）与
    `ea2_upsX_pos_iff`（从 0<upsX 直达，双向）。
  - 三重积/Δ 关系：`ea2_delta_eq_four_det_sq`；若 W3 需要 |三重积| 的
    Gram 式，私有 `ea2_norm_cross_sq` 可按需提公共。
  - 单位盒取点：`ea2_simplex_exists_y`（六距离形，0<y 全体）。
- **W4（装配+重标）**：
  - dihV → 解析角总入口：`ea2_dihV_eq_dih_y v0 v1 v2 v3 (h1 : ¬Collinear3 v0 v1 v2)
    (h2 : ¬ Collinear3 v0 v1 v3)`（吃距离形 dihY）；
    平方形走 `ea2_dihV_dih_x`。
  - 重标两件：`ea2_dihv_rescale_unchanged`（棱 `vi − v0 = 系数 • (wi − w0)`
    直接等式前提）与 `ea2_sqrt_delta_rescale`（√Δ 乘 m·n·p）。
  - arccos ↔ atn2 算术核现为 private `ea2_dihv_arith_core`（陈述见 §1
    私有清单）；W4 的 sol_x 总装若需同形，复制或提升均可，陈述已
    与 dihXf 定义严格对齐。
  - √Δ 具体形：`ea2_delta_eq_four_det_sq` + `ea2_chi_eq_det` 已把 Δ /
    三重积 / 行列式三向打通。
- **W2 不触碰**：PackingAuto18/21/25（未 import）；LuneVolume/Azim/
  SphereKit 只读；`git diff HEAD` 空。

## 5. 技术要点复盘（供 W3/W4 避坑）

- **rw 对 WithLp coe 不透明**：`rw [ea2_引理]` 匹配失败的第一原因是
  目标里 coe 包裹形态与引理陈述漂移。对策：引理陈述用 `(: V3)`
  ascription / 显式 `WithLp.ofLp`；证明里先
  `simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_zero,
  sub_zero]` 归一到 Pi 级，再接 Pi 级引理（`ea2_dot_subsmul` 等）。
- **Group 泛型除法引理与 ℝ 的 instance 路径不合**（本次实测）：
  `div_eq_div_iff_mul_eq_mul`、`mul_div_mul_left_eq_div` 的
  `CommGroup/Group` 投影路径与 `Real.instDivInvMonoid` 不语法匹配，
  rw 全部失败。对策：Real 除法化简一律走 `field_simp [x≠0 事实]`。
- **`by positivity` 不能用于带 metavariable 的引理参数位**（如
  `Real.sqrt_mul (by positivity) (by positivity)`）——改用显式
  `mul_nonneg/sq_nonneg` 项或 `by norm_num` 数值位。
- **`Real.sqrt_mul` 的 x 由前提锁定**：`Real.sqrt_mul hx01ge y` 强制
  x := x01，若目标是 `√(x01*x01 * K)` 须先 `show`/ring 改写为
  `√((x01*x01) * K)` 并给 `mul_nonneg hx01ge hx01ge`。
- **atn2/atan**：`Real.tan` 经 `Complex.tan` 展开，atan 单射前提
  （±π/2 界）须显式给；四分支 if 用 `if_pos/if_neg + linarith` 逐支
  而非 `split_ifs`（后者会静默剪枝存活分支数）。
- **`set … with h` 的 h 与后置 `have h` 同名会遮蔽**：本文件 x01 的
  正性件命名为 `hxp01`，set 方程保留 `hx01` 供 `rw [← hx01] at` 用。
