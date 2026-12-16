# Euler 泛型立体角 W4 交付书（lane BE）

波次：Euler 工程 W4（WAVES W4 行：装配+重标——euler_p↔eulerAX 平移 + 重标代数 +
EULER_FORMULA_RESCALE（单位盒→全形）+ EULER_ANGLE_SUM_rescal + EULER_TRIANGLE +
`sol_x_sol_euler_x` 总装 + 6 前提锚真证）。
文件：**新建** `lean/Kepler/Text/EulerAssembly.lean`（606 行，md5
`f95c882a2e0de751000463fa9ed378bb`），工作区 /tmp/p4pL @ HEAD c59adb32，
**tracked 树零改动**（`git diff HEAD` 空）。
验收：锁内 `lake build Kepler.Text.EulerAssembly` **自然退出 0，0 error，
本文件自身 0 warning**（465 条 warning 全部来自传递 import 的
TopologyFan 等既有模块）；全部 7 件 public theorem `#print axioms` =
**标准三**（propext / Classical.choice / Quot.sound，无 sorryAx，
逐件探针输出见 §4）；禁词扫描（sorry/admit/native_decide）全文 0 命中
（含注释）。

主仓无 `EulerDerivCore.lean`（W3 尚未入仓），已从
`~/c17_backup/lane_snapshots/euler-w3/` 复制入工作区并核对
md5 `82c5c7a60920c3691d4ea28e0d4153bb` ✓；W1/W2 两件与任务书 md5 逐字一致 ✓。
**编排者 APPLY 时需保证三前置模块已入仓**（见 APPLY.md）。

## 1. 件清单（8 public：7 theorem + 1 def；12 private 全 `ea4_` 前缀全真证）

### 收官件（public，任务书指定）
| 件 | 内容 | HOL 正本 |
|---|---|---|
| `ea4_euler_p_eulerAX` | **平移件**：`ea4_eulerP v0 v1 v2 v3 = ea1_eulerAX (dist v0 v1^2)…(dist v1 v2^2)`——余弦定律把三个 `x2+x3-x4` 槽化为 `2*(wi·wj)`，`√(dist²)=dist`；直接喂 LocalAuto22:161（见 §5） | merge_ineq.hl:899-916（sphere.hl:394 `euler_p`） |
| `ea4_euler_after_rescale` | 重标代数：三棱正系数缩放时 `euler_p` 乘 `m*n*p`（每项各带一因子） | euler_complement.hl `LEMMA_FOR_EULER_AFTER_RESCALE` |
| `ea4_atn2_smul` | atn2 双宗量正齐性 `atn2 (c*a) (c*b) = atn2 a b`（0<c；四分支逐支） | EULER_FORMULA_RESCALE 的缩放步骤 |
| `ea4_euler_angle_sum_rescal` | **单位盒 EULER_ANGLE_SUM_rescal**：三棱出 v0 单位长时 `alpha1+alpha2+alpha3-π = π - 2·atn2(√d, 2p)`；非共线 ← `0<d`（ea2_not_collinear_of_delta_pos），`0<x_i<4` ← `ups_x 1 1 x = x(4-x)`，三角角坍缩为 `π/2 - atn(L_i/(2√d))`（`L_i` = 旋转 `delta_x4 1 1 1`，ring 闭式），收尾 = W3 `ea3_derivative_wrt_a` @ (x4,x5,x6) | euler_main_theorem.hl:42-59 |
| `ea4_euler_triangle` | **EULER_TRIANGLE 全形**：`0 < delta_x ⇒ alpha1+alpha2+alpha3-π = π - 2·atn2(√d, 2·euler_p)`。路线 = EULER_FORMULA_RESCALE 方向：三点退化（d=0 逐案 ring）→ 单位点（⁻¹ 缩放，ea2_dihv_rescale_unchanged 保角、ea2_sqrt_delta_rescale 缩 √d、ea4_euler_after_rescale 缩 p）→ `ea4_atn2_smul` 还原 | euler_main_theorem.hl:504-518 |
| `ea4_sol_x_sol_euler_x` | **总装**（merge:841 逐前提）：`0<x1 ∧ 0<ups_x x1x2x6 ∧ 0<ups_x x2x3x4 ∧ 0<ups_x x1x3x5 ∧ 0<eulerA_x ∧ 0<delta_x ⇒ sol_x = 2·atn2(2·eulerA_x, √d)`（sol_euler_x 按 sphere.hl:735 内联）。证人单纯形 = W2 `ea2_simplex_exists`，三旋转 dihV→dihXf = W2 `ea2_dihV_dih_x` + 自带 `ea4_upsX_sym`/`ea4_collinear3_right`，`π/2` 换位 = W1 `ea1_pi2_sub_atn2` | merge_ineq.hl:841-916 |
| `ea4_euler_anchor6 : ea1_euler_anchor6` | **锚命题真证**：6 前提锚 = merge:841（本波）⊕ merge:1060（W1 `ea1_sol_euler_x_sqrtdelta`）两半拼接；**W1 记录的前提缺口在本波闭合**——`0<x2 ∧ 0<x3` 由 `0<x1 ∧ 0<upsX x1 x2 x6` 导出（private `ea4_pos_of_upsX_pos`：`ups_x a b c = 4ac-(b-a-c)² > 0` 界出 `b > (√a-√c)² ≥ 0`） | PA21:10973 `p21k_euler_anchor` 逐字镜像 |

### 支撑 def（public）
| 件 | 内容 |
|---|---|
| `ea4_eulerP` | HOL `euler_p`（sphere.hl:394，ylist 距离形）：`y1y2y3 + y1(w2·w3) + y2(w1·w3) + y3(w1·w2)`。两个内积槽按余弦定律输出朝向（`(v1-v0)·(v3-v0)`）书写，与 HOL `w3 dot w1` 差一 dot 交换（docstring 已注记，`dotProduct_comm` 级等价） |

### 私有 kit（12 件，全 `ea4_` 前缀）
`ea4_coe_smul/coe_sub/dist_sq/dmix/law_cos`（V3/Pi 点积 + 距离平方原子，沿 W2 §3.5 显式 coe 规约）、`ea4_upsX_sym`（UPS_X_SYM）、`ea4_collinear3_right`（Collinear3 尾交换，subset+tauto）、`ea4_ups4_unit/ea4_unit_lt4`（`ups_x 1 1 x = x(4-x)` 及 `0<x<4` 读出）、`ea4_pos_of_upsX_pos`（**6 前提关键件**，上表）、`ea4_atn2_xpos`（W1 私件 `ea1_atn2_xpos` 的逐字复制——W1 未导出，此为唯一复制件）。

## 2. 三分类（scout 口径）
- **(a) Mathlib 直代**：`ea4_coe_smul/coe_sub`（rfl）、`ea4_dmix`（dotProduct 线性引理+ring）、`ea4_upsX_sym/ea4_ups4_unit`（unfold+ring）、atn2 四分支（`Real.arctan_inv_of_pos` 等，与 W1 同源）、`smul_smul`/`mul_inv_cancel₀`/`inv_mul_cancel₀`/`mul_pos` 族。
- **(b) 机械**：`ea4_atn2_smul`（四分支 split_ifs+field_simp）、`ea4_unit_lt4`（lt_trichotomy 五支）、`ea4_pos_of_upsX_pos`（配方展开+`sq_lt_sq`+linarith）、三点退化 d=0（subst+`zero_pow`+ring）、`delta_x4 1 1 1` 闭式（ring）、`hDsym`（delta_x 旋转对称，ring）、hpE（eulerA 单位盒数值，linarith）。
- **(c) 桥/构造**：`ea4_euler_p_eulerAX`（余弦定律装配）、`ea4_euler_after_rescale`（距离/点积双缩放装配）、`ea4_euler_angle_sum_rescal`（W2 非共线→ups 界→三旋转 dihV 坍缩→W3 恒等式，六条距离形改写原子 hDf*/hD4f*）、`ea4_euler_triangle`（退化排除+单位点重标+√d/p/atn2 三重缩放还原）、`ea4_sol_x_sol_euler_x`（simplex_exists 证人 + 三旋转桥 + π/2 换位）。
- **(d) 真数学缺口**：**0 件**（与 WAVES 预告一致：W4 纯装配；唯一真核 W3 已签）。

## 3. 陈述问题记录（只记录不修）
1. **W1 前提缺口已闭合（升级记录）**：W1 曾记 "upsX > 0 does not imply x2 > 0"——单条 ups_x 确实不行，但 6 前提锚**含 `0 < x1`**，此时 `ups_x x1 x2 x6 = 4·x1·x6-(x2-x1-x6)² > 0` 强制 `x1x6>0 ∧ x2>(√x1-√x6)² ≥ 0`，故 `0<x2`（及 x3，经第二条 ups）**可导**。`ea4_euler_anchor6` 因此按 W1 陈述逐字证毕，无需 8 前提备胎；`ea1_euler_anchor8_of_anchor6` 仍真（保留备用）。
2. **`ea4_eulerP` 内积槽朝向**：与 HOL `w3 dot w1`/`w2 dot w1` 相差 dotProduct_comm（见 §1 支撑 def 行）。数学等价，消费方（LA22 对接）注意 rfl 桥时以 `dotProduct_comm` 归一。
3. **`ea3_derivative_wrt_a` 前提 `0<a`/`a<4`**：W3 已记录（HOL 忠实保留、证明未消费）；本波在单位盒处恰好全部供给（`0<x_i<4` 来自 `ea4_unit_lt4`），无新增债务。
4. **`ea1_atn2_xpos` 私有未导出**：W1 把 xpos/ypos/yneg/corner 四单支设为 private；本波复制 xpos 为 `ea4_atn2_xpos`（逐字，真证）。若后续 lane 需要可统一提 public 消重。

## 4. 验收探针（编排者可复跑）
`lake env lean` 探针文件逐件 `#print axioms`（实跑输出全为
`[propext, Classical.choice, Quot.sound]`）：
`ea4_euler_p_eulerAX` / `ea4_euler_after_rescale` / `ea4_atn2_smul` /
`ea4_euler_angle_sum_rescal` / `ea4_euler_triangle` /
`ea4_sol_x_sol_euler_x` / **`ea4_euler_anchor6`** / `ea1_euler_anchor6`。
构建：`lake build Kepler.Text.EulerAssembly` 自然退出 0（EXIT=0 实录）。

## 5. 给 W5 的 PA21 接线配方（附 SF-51 hg 依赖说明）

**主仓先决**：`Kepler.Text.EulerDerivCore`（W3）须随本波一起入仓（主仓正在整合；
本工作区从 euler-w3 快照复制，md5 见 MD5SUMS）。

**(1) `p21k_euler_anchor` 真证一行**——PA21 内（`import Kepler.Text.EulerAssembly`
后，无环：EulerAssembly 不 import 任何 PA\*）加：

```lean
theorem p21k_euler_anchor_true : p21k_euler_anchor := ea4_euler_anchor6
```

依据：`p21k_euler_anchor`（PA21:10973）与 `ea1_euler_anchor6` 逐字镜像，唯
`eulerAX` ↔ `ea1_eulerAX` 之别，两 def 体逐 token 相同（sphere.hl:830 同源转录），
陈述整体 defeq，直接赋型即过。若 elaborator 拒绝隐式 unfold，备胎：

```lean
theorem p21k_euler_anchor_true : p21k_euler_anchor := by
  intro x1 x2 x3 x4 x5 x6 h1 u1 u2 u3 he hd
  exact ea4_euler_anchor6 x1 x2 x3 x4 x5 x6 h1 u1 u2 u3
    (by rw [show eulerAX x1 x2 x3 x4 x5 x6 = ea1_eulerAX x1 x2 x3 x4 x5 x6 from rfl]; exact he) hd
```

（`rfl` 桥同理适用于 8 前提备胎 `ea1_euler_anchor8`。）

**(2) TSKAJXY_034 翻除一行**（PA21:4166-4168 的 `sorry` 换成）：

```lean
exact p21j_tskajxy034 hyp (p21k_cell4_from_ineq_of_euler p21k_euler_anchor_true hg hyp.2.2)
```

其中 `hyp.2.2 : tsk_bank`（PA21 注释原文确认），`p21k_cell4_from_ineq_of_euler :
p21k_euler_anchor → tsk_bank → TSKAJXY034W3.cell4_from_ineq` 为 PA21:10785 区
既留的放电面；`hg : p21k_glsa_correct` 的来源即 **SF-51 依赖**：
`p21k_glsa_correct`（PA21:10991）是叶 `bank_TSKAJXYGXSA`（PA21:267）的
显式前提副本——在树 bank 带有已记录的**符号转写缺陷**（内层括号丢失，翻转
HOL idv；修复提案补丁已在树：`docs/statement-fix-proposals-patches/51-tskajxygxsa-hol-sign.patch`）。
SF 通道按补丁修 `bank_TSKAJXYGXSA` 后，`hg := <bank 符号修复推演>`；
SF 未落地前 W5 亦可先行接线验证（hg 仍作显式前提），但 `#print axioms
TSKAJXY_034` 归零 sorryAx **不受 hg 影响**（hg 是命题前提非 axiom），
全树 sorry 计数归零以 TSKAJXY_034 翻除为准。

**(3) 白送件**：`ea4_euler_p_eulerAX` 供 LocalAuto22:161
`euler_p_eulerA_x_p22`——该件当前卡在 `eulerP_p22`/`eulerAX_p22` 两个
sorry 桩 def 上；OCBICBY 车道给两桩落体（逐字 euler_p / eulerAX 身体）后，
LA22:161 一行 `exact ea4_euler_p_eulerAX v0 v1 v2 v3`（经 def unfold / rfl
桥；注意 §3.2 朝向注记）即收。
