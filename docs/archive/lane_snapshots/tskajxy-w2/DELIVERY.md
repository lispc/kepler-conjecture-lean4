# TSKAJXY W2 交付书（i = 3 / mcell3 臂）

日期：2026-10-23。工作区 /tmp/p4pC（APFS clone）。车道文件唯一：
`lean/Kepler/Text/PackingAuto21.lean`。

## 0. 开波核对

- 开波 md5 `fe36d4de4d67c3d89f291bb306790453`（9,999 行，含 W1 的
  TSKAJXY034W1 区块）——与编排者给定一致，未停波。
- 收波 md5 `c2005eacbe3ea76038107156f9bb4989`（10,403 行）。
- 纯追加核验：`git diff --numstat` = `1186 0`（0 删改；该数含 W1 未提交块）。
  W1 区块（9218-9997 行）与文件头 9997 行逐字未动；新件全部位于
  `namespace TSKAJXY034W2`（10033 行起）至 10401 行 `end TSKAJXY034W2`，
  之后即原 `end Kepler.Text`。
- 新增区块内 `sorry`/`admit`/`native_decide` 子串计数 = 0（含注释）。
- 未做任何 git add/commit/push；编译一律走
  `source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build …`。

## 1. 填证清单（本波新件，全在 namespace TSKAJXY034W2）

| 行 | 件名 | 可见性 | 内容 |
|---|---|---|---|
| 10036 | `p21h_set3` | private | `setOfList [a,b,c] = {a,b,c}` 三元桥 |
| 10043 | `p21h_etaX_swap` | private | `etaX a b c = etaX c b a`（upsX 对称） |
| 10052 | `p21h_eta_y_swap` | private | `eta_y a b c = eta_y c b a` |
| 10068 | `p21h_radv_sqrt` | private | **Heron/外心代数**：`radV {u0,u1,u2} = √(三边²积/upsX)`。PA25 `p25_radv_etay_core`(:999) 的重装（PA25 在链后不可 import）；将原件的 ¬Collinear3 前提换成显式非平行前提 `hnp : ∀ t, u2 - u0 ≠ t • (u1 - u0)`（原件中 hnc 仅用于此一处） |
| 10237 | `p21h_eta_bridge` | private | **D5 eta 桥**：`eta_y (dist u1 u2) (dist u0 u2) (dist u0 u1) = hl [u0,u1,u2]` |
| 10254 | **`p21h_cell3_branch`** | **public** | **收官件**：mcell3 前提束 → `gammaX V X lmfun ≥ 0` |
| 10390-10399 | 7 条 `#print axioms` | 审计探针 | 仓内惯例（参照文件头"措辞降级 #print axioms 核查"条目），把本波+消费件+D4 键的 axiom 面钉进构建日志 |

### 收官件陈述（public，供下游直接消费）

```lean
theorem p21h_cell3_branch {V X : Set V3} (hs : saturated V) (hp : Packing V)
    (hc3 : cell3_from_ineq)
    {ul : List V3} (hb : barV V 3 ul) {i : ℕ} (hi : i = 3)
    (hX : X = mcell i V ul) : gammaX V X lmfun ≥ 0
```

陈述形与 W1 `p21g_cell0_branch` 同型；多出的一槽 `hc3 : cell3_from_ineq`
即"缺口显式陈述"（见 §3）。`tsk_hyp_new = GRKIBMP_concl ∧ cell3_from_ineq ∧
tsk_bank` 的 **`.2.1` 槽一字不差就是这个 leaf**——未来 TSKAJXY_034 收编时
直接 `p21h_cell3_branch hs hp hyp.2.1 hb hi hX`。

### 证明路线（对使命五把钥匙的兑现）

1. **D1 归一** ✓：`¬nullSet X` → `mcell 3 V ul ≠ ∅` → rfl 展开 mcell3 体
   `split_ifs` 得分支条件对（h2 : `hl (truncateSimplex 2 ul) < √2`，
   h3 : `√2 ≤ hl ul`）。`barV V 3 ul` 的 `.1 : length = 4` 拆
   `ul = [u0,u1,u2,u3]`（PA18 GBEWYFX 的 cases 同法）。
2. **D2（MXI_EXPLICIT）/D3（OMEGA_LIST_N_IN_VORONOI_LIST_GEN +
   CONVEX_VORONOI_LIST）**：**本层不需要**——PA20 `gammaX_gamma3f`
   （D4）内部已封装全部 Voronoi/mxi/顶点集结构（其证明内的
   `hVX : VX V X = {u0,u1,u2}` 与 `p20g_apex_dist3` 即 D2/D3 内容）。
   W1 验明它们可用，但接 D4 后成为冗余键，如实记录。
3. **D4** ✓ 一发命中：`gammaX_gamma3f V X [u0..u3] u0 u1 u2 u3 (dist u1 u2)
   (dist u0 u2) (dist u0 u1) hs hp hb hX3 hnull rfl rfl rfl rfl` 的第 8 合取支
   给 `gammaX = gamma3f y4 y5 y6 √2 lmfun`。
4. **D5 eta 桥** ✓：重装完成（`p21h_radv_sqrt` 168 行 + 桥 14 行），自证
   零债（axiom 面标准三，见 §4）。
5. **gamma3f ≥ 0 最后一步**：树内**有条件地有**——
   `cell3_from_ineq_thm : cell3_bank → cell3_from_ineq`（PA21:4094）。
   `cell3_bank` 的 7 个 bank_* 项（QZECFICwt0 等）全树无 `_proof`
   （grep 全仓），是 merge-ineq G4 假设叶。故按使命预案把
   `cell3_from_ineq` 立为收官件的显式前提（外部锚），几何归约全部闭死。
   另注意：`tsk_hyp_new` 携带的正是 `cell3_from_ineq` 本身（不是
   cell3_bank），以它为锚是下游可消费性最强、且与 HOL TSKAJXY2.hl 原文
   （3-cell 案在 `cell3_hyp` 假设下运行）一致的选法。

### 几何归约的三个实件（全部真证）

- 下界 `2 ≤ y_k`：`hmem : {u0,u1,u2} ⊆ V`（barV V 2 的 voronoiNondg.2.1）+
  `Packing.dist_ge_two` + W1 `p21g_barV_distinct`（经全限定名
  `TSKAJXY034W1.*` 消费，同文件 private 可达——本次构建实证）。
- 上界 `y_k ≤ 2√2`：外心弦界。`OAPVION2`（PA2，真件）给
  `dist (circumcenter {u0,u1,u2}) w = radV = hl [u0,u1,u2] < √2`，三角形
  不等式得 `dist a b ≤ 2·R < 2√2`。
- `eta_y y4 y5 y6 < √2`：D5 桥 + hcond.1。

## 2. 三分类统计

| 类 | 件数 | 明细 |
|---|---|---|
| 真闭（axiom 面标准三） | 5 | p21h_set3 / p21h_etaX_swap / p21h_eta_y_swap / p21h_radv_sqrt / p21h_eta_bridge |
| 外部锚（显式前提，非 sorry） | 1 | `p21h_cell3_branch` 的 `hc3 : cell3_from_ineq` 槽（下游 `cell3_from_ineq_thm ← cell3_bank`（G4 叶）放电；HOL 原文同构） |
| 上游债（继承 taint，本波只记录） | 1 | 收官件 axiom 面的 `sorryAx`，唯一入口 = PA20 `gammaX_gamma3f`（见 §4） |

本波新增 0 个 sorry/admit/native_decide；未为任何缺口立 sorry。

## 3. 陈述问题清单（只记录，不修——SF 通道）

1. **"预期标准三"在 D4 现状下不可达**：使命终验条款预期收官件
   `#print axioms` = 标准三；实测
   `[propext, sorryAx, choice, Quot.sound]`。逐一探针定位：唯一 taint 入口
   是 W1 交接的 D4 键 `gammaX_gamma3f` 本身；其 PA20:2335 docstring 明文
   自载 "sorryAx taint inherited from the PA5/PA6 omega-tower base"。
   在该带清除前，建议编排者把 W2 验收口径改记为
   "标准三 + gammaX_gamma3f 既载带"。
2. **PA20:2335 taint 名单部分过时**：名单列
   `MXI_EXISTS_concl`/`QZKSYKG1`/`RVFXZBU`/LEPJBDJ 上游。今日探针：
   `MXI_EXISTS_concl` 已于 2026-10-20 换接 `MXI_EXPLICIT`（真件、干净）、
   `QZKSYKG1` 干净、`HDTFNFZ`/`LEPJBDJ` 干净、`SOL_SOLID_TRIANGLE`/
   `DIHV_EQ_DIH_Y_4PT_B`/`volume_real_convexHull_tetra` 干净；**活着的是
   `RVFXZBU`**（`[propext, sorryAx, choice, Quot.sound]`；其 PA2:5489-5507
   `RVFXZBU1/2/3_concl` 为冻结 `by sorry` 桩带）。建议 SF 更新该注释并立项
   RVFXZBU 放电。
3. **`sub_eq_sub` 不存在**：Mathlib 无此名；等价物走
   `Set.mem_singleton_iff` + `sub_add_cancel` + simpa（已入 §5 笔记）。
4. **`RADV_FORMULAR` 树内无名**：使命文本提到的该名在仓内不存在；实际
   载体是 PA25 `p25_radv_etay_core`/`RADV_ETAY`（本波已重装 W2 侧）。
   手册核对用。
5. **`p21g_barV_distinct` 槽位图**（右结合 6 槽）：`.1`=x0≠x1、`.2.1`=x0≠x2、
   `.2.2.1`=x0≠x3、**`.2.2.2.1`=x1≠x2**、`.2.2.2.2.1`=x1≠x3、`.2.2.2.2.2`=x2≠x3。
   本波曾按直觉取 `.2.2.1` 当 x1≠x2 被编译器纠正；后续消费者直接用此图。

## 4. axiom 审计（构建日志内联，行号 10392-10399）

- `p21h_radv_sqrt` / `p21h_eta_bridge`：`[propext, choice, Quot.sound]` ✓
- 消费的 W1 私件 `p21g_null_branch` / `p21g_barV_distinct` /
  `p21g_ne_empty`：`[propext, choice, Quot.sound]` ✓
- `p21h_cell3_branch`：`[propext, sorryAx, choice, Quot.sound]`；
  `gammaX_gamma3f`：同面——两面逐项相等，且其余全部依赖
  （OAPVION2/OAPVION3_concl/TRUNCATE_SIMPLEX_BARV/BARV_AFFINE_INDEPENDENT/
  HDTFNFZ/LEPJBDJ/MXI_EXPLICIT/SOL_SOLID_TRIANGLE/DIHV_EQ_DIH_Y_4PT_B/
  QZKSYKG1/volume_real_convexHull_tetra）逐一探针均为标准三 ⇒ taint 唯一
  入口即 D4 键，本波自有代码零新增 taint。

## 5. 给下一波（W3 解析核 / W4 收编 TSKAJXY_034）的笔记

1. **TSKAJXY_034 收编配方**：`i = 0` → W1 `p21g_cell0_branch`；`i = 3` →
   本波 `p21h_cell3_branch`（喂 `hyp.2.1`）；`i ≥ 4` → W4
   `p21g_cell4_antecedents`（W1 件，陈述即 TSKAJXY_DERIVED4 前提束）；
   `i = 1 ∨ i = 2` 由 `TSKAJXY_statement_special_case` 的前提
   `¬(∃ i ul, barV V 3 ul ∧ (i = 1 ∨ i = 2) ∧ X = mcell i V ul)` 直接排除。
2. **同文件跨 namespace 消费 W1 私件**：写全限定 `TSKAJXY034W1.p21g_*`
   即可（private 是文件域；短名不解析——首编译曾报 Unknown identifier）。
3. **affdep ↔ 非平行桥的反向钥匙**是 `linearIndepOn_id_insert`
   （Mathlib LinearIndependent/Lemmas.lean:614）：
   `LinearIndepOn K id (insert x s) ↔ LinearIndepOn K id s ∧ x ∉ span K s`；
   正向造件链照抄 W1 `p21g_affdep4_coplanar`（:9272）的
   `rw [affineIndependent_set_iff_linearIndependent_vsub …, hdiff, himg]`。
4. **API 雷区**：
   - `Submodule.mem_span_singleton` 的存在式方向是 `c • 生成元 = 成员`
     （不是成员 = c • 生成元）；
   - `smul_zero`（a • 0）与 `zero_smul`（0 • a）别混；
   - `rw` 尾自动 rfl 是 reducible 域，普通 def（如 `hl`）要显式 `rfl` 或
     用 `congrArg` 项式收口（见 p21h_eta_bridge 尾）；
   - 文档注释 `/-! -/`、`/-- -/` 不能挂在 `#print` 命令前，用 `/- -/`；
   - 注释里也禁 `sorry` 子串——写 axiom 审计注释时用"上游债 axiom"措辞
     （本波初版即被此刮过）。
5. **W3 解析核完成后的升级路径**：若 W3 把 `cell3_from_ineq` 改为无条件
   真件（或 cell3_bank 落地），W2 收官件只需把 `hc3` 槽换为
   `cell3_from_ineq_thm (proj_cell3_bank hnl)` 的实例化调用，陈述可同步
   去掉 `hc3` 槽升级为无条件件；几何部分一字不动。
6. **可复用件**：`p21h_eta_y_swap`/`p21h_radv_sqrt` 对任意三角形
   (u0,u1,u2) 成立，W4 若需 3 面外接圆半径可直接复用（W2 namespace 内）。
