# DELIVERY — bodyclosed-w5b（W5b：定向协调 + 边×边 aff_ge 九块装配 + 平面退化缺口交付）

- 日期：2026-11-02。发车基线 HEAD = **e80d0e1d**；交付时仓库 HEAD 已前移至 **b0beeffb**（续212；
  `git diff e80d0e1d..HEAD --stat -- lean/Kepler/Text/ClosedSyKit.lean` 实测**空**，本车道文件自
  基线未动）——kit 已**对最新 HEAD 重放**：`git apply --check` PASS（对当前干净工作树实测）。
- 主仓 tracked 零改动（本车道文件全程不在脏表）。工作副本 `/tmp/bcw5b/`（自建，未触其它车道 scratch）。
- **文件边界**：只动 `lean/Kepler/Text/ClosedSyKit.lean`，**纯插入 634 行、0 删除**（`git apply --stat`：
  `1 file changed, 634 insertions(+)`）。`CLOSED_SY_cs` 区、`_cs` 八件、G-B1、`w3cs_*` 19 件、`w5cs_*`
  7 件逐字未动（diff 无删除行，insertions 634 / deletions 0）。
- **import 零追加**：全部新件由既有闭包承载（`cross_cross_eq_smul_sub_smul'`/`dot_cross_self`/
  `cross_anticomm`/`mul_right_cancel₀`/`norm_sub_sq_real` 等全部经 LocalAuto1/SphereKit/LocalAuto4/
  Mathlib 四条既有 import 可达）；未追加 LA5/LA9/LA11/Planarity 任何一条 → **无新环风险，BFS 复核免做**
  （闭包集合与 W5a 完全一致）。
- 探针单进程串行 + `nice -n 19` + `script` pty 日志（`p0/p0b/p0c/p2/p3/p4/full/ax.log`，读时 `tr -d '\r'`）。

## 1. 三缺口状态

| 缺口 | 状态 | 交付件 |
|---|---|---|
| **缺口 1 定向协调定理**（HOL :660-874 v3 系数树，严格分支） | ✅ **完整交付**（含直接/交换两个引擎定向） | `w5bcs_coord`（Pi 侧恒等式）+ `w5bcs_sign_split`（私有，纯实线性符号分岔）+ `w5bcs_false_of_limit_wall_swap`（5a 引擎的交换定向孪生，公开）+ **`w5bcs_planar_of_mem_affGt_inter`**（顶石） |
| **缺口 2 平面退化分支**（φ(y1)=φ(z1)=0，HOL :677-837 对应物） | ⏸ **精确陈述 + 归约路径交付**（本波最大缺口，未 discharge） | 顶石的结论**恰好**把 gt∩gt 块归约到该情形；精确陈述与可用数据清单见 §4，归约分析见 Evidence §2.3 |
| **缺口 3 边×边 aff_ge 交装配**（9 块） | ✅ **完整交付**（边-顶点层按任务指令以显式假设参数化 = W4 接口面） | **`w5bcs_affGe_inter_eq_or_planar`**（统一前提形） |

全部 7 件公开件 RC=0、零 sorry、`#print axioms` 标准三（§3 原文）；3 件私有件
（`w5bcs_row_fin` 已删、改用同文件既有私有 `bcw2b_row_fin_cs`；`w5bcs_cross_skew_dot`、
`w5bcs_sign_split`）同样零 sorry。

## 2. 产出引理精确陈述清单（供 W6/W7 零改形消费；全部 `Kepler.Text` 内公开）

```lean
-- 服务件（Pi 侧正定 + V3 系数抽取 + 共线引理）
theorem w5bcs_dot_self_ne {v : Fin 3 → ℝ} (hv : v ≠ 0) : (v ⬝ᵥ v) ≠ 0

theorem w5bcs_coeff_of_mem_affGt {v w x : V3} (hv : v ≠ 0) (hw : w ≠ 0)
    (hx : x ∈ affGt ({0} : Set V3) ({v, w} : Set V3)) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ x = c • v + d • w

theorem w5bcs_collinear_of_eq_zero {y z : V3} {α β : ℝ} (hβ : 0 < β)
    (h : (0:V3) = α • y + β • z) : Collinear3 (0:V3) y z

-- 缺口 1 核心：定向协调恒等式（Pi 侧；无正性前提、只要 x ≠ 0）
theorem w5bcs_coord {y z y1 z1 x : Fin 3 → ℝ} {a b c d : ℝ}
    (hx1 : x = c • y1 + d • z1) (hx2 : x = a • y + b • z) (hx0 : x ≠ 0) :
    a * (crossProduct y z ⬝ᵥ y1) = d * (crossProduct y1 z1 ⬝ᵥ z)

-- 5a 引擎的交换定向孪生（wall 前提为 ψ 系符号翻转形；公开供 W6 定向复用）
theorem w5bcs_false_of_limit_wall_swap {k : ℕ} {d : ℝ} {s : Finset ℕ}
    {a b : ℕ → ℕ → ℝ} {J : Finset (Finset ℕ)} {f : ℕ → ℕ}
    (hsys : stableSystem_cs k d s a b J f) (hs : s = Finset.Iic (k - 1))
    (hf : f = fun j => (1 + j) % k)
    {u : ℕ → FinVec k 3} {L : FinVec k 3}
    (humem : ∀ n, u n ∈ SYset_cs k a b)
    (huto : Filter.Tendsto u Filter.atTop (nhds L))
    (hL : L ∈ BSY1body_cs k a b)
    {i i' : Fin k} (hii : i ≠ i') (hiz : i ≠ finNext i')
    (hzi : finNext i ≠ i') (hzz : finNext i ≠ finNext i')
    (w1 : 0 < -((crossProduct (WithLp.ofLp (vecmatsV3_p4 L i') : Fin 3 → ℝ)
        (WithLp.ofLp (vecmatsV3_p4 L (finNext i')) : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp (vecmatsV3_p4 L (finNext i)) : Fin 3 → ℝ)))
    (w2 : 0 < (crossProduct (WithLp.ofLp (vecmatsV3_p4 L i') : Fin 3 → ℝ)
        (WithLp.ofLp (vecmatsV3_p4 L (finNext i')) : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp (vecmatsV3_p4 L i) : Fin 3 → ℝ))
    (w3 : 0 < -((crossProduct (WithLp.ofLp (vecmatsV3_p4 L i) : Fin 3 → ℝ)
        (WithLp.ofLp (vecmatsV3_p4 L (finNext i)) : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp (vecmatsV3_p4 L i') : Fin 3 → ℝ)))
    (w4 : 0 < (crossProduct (WithLp.ofLp (vecmatsV3_p4 L i) : Fin 3 → ℝ)
        (WithLp.ofLp (vecmatsV3_p4 L (finNext i)) : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp (vecmatsV3_p4 L (finNext i')) : Fin 3 → ℝ)) : False

-- 缺口 1 顶石：双开扇交点 ⟹ 平面退化关系（严格定向被 5a 引擎 + 孪生反驳）
theorem w5bcs_planar_of_mem_affGt_inter {k : ℕ} {d : ℝ} {s : Finset ℕ}
    {a b : ℕ → ℕ → ℝ} {J : Finset (Finset ℕ)} {f : ℕ → ℕ}
    (hsys : stableSystem_cs k d s a b J f) (hs : s = Finset.Iic (k - 1))
    (hf : f = fun j => (1 + j) % k)
    {u : ℕ → FinVec k 3} {L : FinVec k 3}
    (humem : ∀ n, u n ∈ SYset_cs k a b)
    (huto : Filter.Tendsto u Filter.atTop (nhds L))
    (hL : L ∈ BSY1body_cs k a b)
    {i i' : Fin k} (hii : i ≠ i') (hiz : i ≠ finNext i')
    (hzi : finNext i ≠ i') (hzz : finNext i ≠ finNext i')
    (x : V3)
    (hx1 : x ∈ affGt ({0} : Set V3)
      ({vecmatsV3_p4 L i, vecmatsV3_p4 L (finNext i)} : Set V3))
    (hx2 : x ∈ affGt ({0} : Set V3)
      ({vecmatsV3_p4 L i', vecmatsV3_p4 L (finNext i')} : Set V3)) :
    (crossProduct (WithLp.ofLp (vecmatsV3_p4 L i) : Fin 3 → ℝ)
        (WithLp.ofLp (vecmatsV3_p4 L (finNext i)) : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp (vecmatsV3_p4 L i') : Fin 3 → ℝ) = 0
    ∧ (crossProduct (WithLp.ofLp (vecmatsV3_p4 L i) : Fin 3 → ℝ)
        (WithLp.ofLp (vecmatsV3_p4 L (finNext i)) : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp (vecmatsV3_p4 L (finNext i')) : Fin 3 → ℝ) = 0

-- 缺口 3 装配：9 块收口（hEV1/hEV2 = 边-顶点层，W4 (S-G) 接口面）
theorem w5bcs_affGe_inter_eq_or_planar {k : ℕ} {d : ℝ} {s : Finset ℕ}
    {a b : ℕ → ℕ → ℝ} {J : Finset (Finset ℕ)} {f : ℕ → ℕ}
    (hsys : stableSystem_cs k d s a b J f) (hs : s = Finset.Iic (k - 1))
    (hf : f = fun j => (1 + j) % k)
    {u : ℕ → FinVec k 3} {L : FinVec k 3}
    (humem : ∀ n, u n ∈ SYset_cs k a b)
    (huto : Filter.Tendsto u Filter.atTop (nhds L))
    (hL : L ∈ BSY1body_cs k a b)
    {i i' : Fin k} (hii : i ≠ i') (hiz : i ≠ finNext i')
    (hzi : finNext i ≠ i') (hzz : finNext i ≠ finNext i')
    (hEV1 : ∀ w : V3, w ∈ ({vecmatsV3_p4 L i, vecmatsV3_p4 L (finNext i)} : Set V3) →
      ∀ x : V3, x ∈ affGt ({0} : Set V3)
        ({vecmatsV3_p4 L i', vecmatsV3_p4 L (finNext i')} : Set V3) →
        x ∈ affGe ({0} : Set V3) ({w} : Set V3) → x = 0)
    (hEV2 : ∀ w : V3, w ∈ ({vecmatsV3_p4 L i', vecmatsV3_p4 L (finNext i')} : Set V3) →
      ∀ x : V3, x ∈ affGt ({0} : Set V3)
        ({vecmatsV3_p4 L i, vecmatsV3_p4 L (finNext i)} : Set V3) →
        x ∈ affGe ({0} : Set V3) ({w} : Set V3) → x = 0) :
    affGe ({0} : Set V3)
        ({vecmatsV3_p4 L i, vecmatsV3_p4 L (finNext i)} : Set V3)
      ∩ affGe ({0} : Set V3)
        ({vecmatsV3_p4 L i', vecmatsV3_p4 L (finNext i')} : Set V3)
      = ({0} : Set V3)
    ∨ ((crossProduct (WithLp.ofLp (vecmatsV3_p4 L i) : Fin 3 → ℝ)
        (WithLp.ofLp (vecmatsV3_p4 L (finNext i)) : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp (vecmatsV3_p4 L i') : Fin 3 → ℝ) = 0
      ∧ (crossProduct (WithLp.ofLp (vecmatsV3_p4 L i) : Fin 3 → ℝ)
        (WithLp.ofLp (vecmatsV3_p4 L (finNext i)) : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp (vecmatsV3_p4 L (finNext i')) : Fin 3 → ℝ) = 0)
```

私有件（同文件内可见、零 sorry）：`w5bcs_sign_split`（纯实线性符号分岔：协调恒等式 +
两关系 ⟹ (φ1=0∧φ2=0) ∨ (++定向四符号) ∨ (--定向四符号)）、`w5bcs_cross_skew_dot`
（`(q×p)·t = −((p×q)·t)`，交换定向的记账件）。

W6/W7 消费方式（fan7 互斥边情形的收口）：
```lean
rcases w5bcs_affGe_inter_eq_or_planar hsys hs hf humem huto hL hii hiz hzi hzz hEV1 hEV2 with heq | hpl
· -- heq : affGe e1 ∩ affGe e2 = {0}，即 fan7 该对边实例
· -- hpl : 平面退化残差 → 唯一残余面 = 缺口 2（§4）
```
`hEV1/hEV2` 的供给：W4 落库后其 fan7 的边×顶点实例直接 substitute；W4 缺位时按 HOL
:780-874 的自举（`aff_ge_1_1_subset_aff_ge_fan` + THY6/YEU 实例）或独立干涉计数补。
另：**共享端点情形**（W5 §3.2，`{y,z}∩{y1,z1} = {y}/{z}`）不在本波三缺口内——
它同样存在平面残差（z,z1 独立时 gt∩gt 由系数比较收敛到共享射线，但四点共面时
归约到缺口 2），故与本波同构地留待缺口 2 discharge 后一并收口（W4/W6 面）。

## 3. `#print axioms` 原文（WorkAx.lean，RC=0）

```
'Kepler.Text.w5bcs_dot_self_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5bcs_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5bcs_coeff_of_mem_affGt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5bcs_collinear_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5bcs_false_of_limit_wall_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5bcs_planar_of_mem_affGt_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5bcs_affGe_inter_eq_or_planar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5cs_false_of_limit_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5cs_false_of_sign_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CLOSED_SY_cs' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.bcw2b_bodyClosed_of_SYset_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.closedSy_cs_of_limitTransfer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

新增 7/7 标准三；`CLOSED_SY_cs` 债根未动（仍恰含 sorryAx，唯一 sorry）；W3/W5a 承重面复核不变。

## 4. 残余缺口（缺口 2 的精确交付）

**精确陈述**（W6/W7 或下波；纯点态、无序列前提）：

```lean
theorem w5bcs_false_of_planar_inter {y z y1 z1 x : V3}
    (hnc1 : ¬ Collinear3 (0:V3) y z) (hnc2 : ¬ Collinear3 (0:V3) y1 z1)
    (hann : y ∈ ballAnnulus ∧ z ∈ ballAnnulus ∧ y1 ∈ ballAnnulus ∧ z1 ∈ ballAnnulus)
    (hadj1 : ‖y - z‖ ≤ cstab_p4) (hadj2 : ‖y1 - z1‖ ≤ cstab_p4)
    (hsep : ∀ v w : V3, v ≠ w → v ∈ ({y, z, y1, z1} : Set V3) →
      w ∈ ({y, z, y1, z1} : Set V3) → (2:ℝ) ≤ ‖v - w‖)
    (hpl1 : (crossProduct (WithLp.ofLp y : Fin 3 → ℝ) (WithLp.ofLp z : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp y1 : Fin 3 → ℝ) = 0)   -- φ(y1) = 0（y1 在平面 {0,y,z} 内）
    (hpl2 : (crossProduct (WithLp.ofLp y : Fin 3 → ℝ) (WithLp.ofLp z : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp z1 : Fin 3 → ℝ) = 0)   -- φ(z1) = 0
    (hx1 : x ∈ affGt ({0} : Set V3) ({y, z} : Set V3))
    (hx2 : x ∈ affGt ({0} : Set V3) ({y1, z1} : Set V3)) : False
```

- 供挂数据已全部在闭合内：`hann` ← `hL.1`；`hadj*` ← `w3cs_row_adj_cstab`（Fin 渲染
  `bcw2b_row_fin_cs` 换行，样板 = `w5bcs_affGe_inter_eq_or_planar` 的 `hadj`）；`hsep` ←
  `w3cs_two_le_row_of_BSY1body`（样板 = 同定理的 `htwo`）；`hpl*` ←
  `w5bcs_planar_of_mem_affGt_inter` 顶石。证法（HOL :677-837 对应物）：四射线共面过 0、
  两开扇扇形交叠 ⟹ 角序交错 ⟹ 弦-射线干涉计数（内插点极径 ∈ [1.32, 2.52] 极化下界 +
  交错弦 < 2 反驳 2-分离）。
- **本波实测过的两条弯路**（Evidence §2.3）：(a) 边-顶点层（gt×ray）**不能**由
  annulus+分离+邻接数据独立反驳（构造性反例搜索 + 三角不等式上界分析均不封口）——HOL
  本身就是用 fan7 边×顶点实例自举的，故本波按任务指令参数化为 `hEV1/hEV2`；(b) 缺口 2
  的 p-内插点论证中 `min(‖y−y1‖,‖y−z1‖) ≤ ‖y−p‖` 方向错误（凸函数在弦上内点取值可同时
  小于两端）——正确路线是角序交错后的弦-射线干涉，即 HOL 原路。

## 5. EV32 编译实录

- 整文件（`/tmp/bcw5b/Work.lean`，1669 行 = 原 1035 + 新 634 正文/空行）：
  `LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt) nice -n 19 script -q full.log lean Work.lean`
  → **RC=0**；警告仅两条**既有**：`:48 d 未引用`（原文件既有）、`:131 declaration uses
  'sorry'`（= CLOSED_SY_cs 本体，唯一债根）。新件零新警告。
- **sorry 计数 = 恰 1**（`grep -n sorry`：:23 注释、:136 体、:236 注释 —— 与 W5a 交付时逐字相同）。
- `git apply --check` PASS；`git apply --stat`：
  `lean/Kepler/Text/ClosedSyKit.lean | 634 +++++… 1 file changed, 634 insertions(+)`
  —— 只许文件 ✓、纯新增 0 删除 ✓、对最新 HEAD（b0beeffb）重放 ✓（文件自 e80d0e1d 未被
  任何提交触及，`git diff e80d0e1d..HEAD --stat -- <kit文件>` 实测空）。
- import 区逐字未动（零追加）。

## 6. 预算

探针/编译调用 ≈ 30 次（p0 1 + p0b 3 + p0c 4 + p2 5 + p3 8 + p4 7 + 整文件 3 + axioms 1，
含重试）；bash 调用总数 ≈ 45/120；wall ≈ 2h35m/3h。缺口 1/3 全交付，缺口 2 以精确
陈述 + 归约交付；按本速率，缺口 2（HOL :677-837 当量）+ 共享端点情形（W5 §3.2）约需
再一波（估 300-600 行 Lean）。
