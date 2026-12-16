# DELIVERY — bodyclosed-w5（W5：S-H 边×边，cross-dot 符号墙）

- 日期：2026-11-02。发车基线 HEAD = **fff56883**；交付时仓库 HEAD 已前移至 **7bdfa659**（并行车道落库；`fff56883..HEAD` 无任何触及 `lean/Kepler/Text/ClosedSyKit.lean` 的提交，`git log fff56883..HEAD -- <kit文件>` 实测空）——kit 已**对最新 HEAD 重放**：`git apply --check` PASS（对当前干净工作树实测）。
- 主仓 tracked 零改动（本车道文件 `git status` 全程不在脏表；现存脏项 `docs/e2e-reachability-map.tsv` 为其它车道/编排者并行活动，非本车道产生）。工作副本 `/tmp/bcw5/`（自建，未触其它车道 scratch）。
- **文件边界**：只动 `lean/Kepler/Text/ClosedSyKit.lean`，**纯插入 337 行、0 删除**（`git apply --stat`：`1 file changed, 337 insertions(+)`）。`CLOSED_SY_cs` 区（:116-148）、`_cs` 八件、G-B1、`w3cs_*` 19 件逐字未动（diff 无删除行实证，`grep -c '^<' = 0`）。
- **import 零追加**：W5 全部所需件经复核在既有闭包——引擎消耗的 `condition_cross_dot_4point`/`aff_gt_1_2_cross_dotr_4point`/`aff_gt_subset_aff_ge`/`aff_ge_eq_aff_gt_union_aff_ge`/`origin_is_not_aff_gt_fan`/`decomposition_planar_by_angle_fan` 全在 **LA5 闭包**（`PlanarityAuto10`/`Planarity` 经 LocalAuto5 可达；python BFS：LocalAuto5 闭包 43 模块、不含 LocalAuto18/23/24/27 ✓），且关键转移件 **LA4 已有现成 Lean 版 `CROSS_DOT_SEQUENTIALLY`**（LocalAuto4:648，`CLOSED_SY_cs` 本就 import LA4）——LA5/LA9/LA11/Planarity 四个许可追加**一个都不需要**，零新环风险。
- 探针单进程串行 + `nice -n 19` + `script` pty 日志（`p0.log`/`p0b.log`/`full.log`/`ax.log`，读时 `tr -d '\r'`）。

## 1. 5a/5b 状态

| 波 | 状态 | 内容 |
|---|---|---|
| **5a** | ✅ **完整交付**（7 件公开件，RC=0，全标准三） | 对偶四组符号墙引擎 + 序列转移 + 统一前提形包装 |
| **5b** | ⏸ **精确陈述 + 缺口**（预算不够，未落任何含 sorry 的新件） | aff_gt 交→符号墙的逐点推导（§3 缺口 1/2）+ 边×边 aff_ge 装配（§3 缺口 3） |

## 2. 产出引理精确陈述清单（供 W6/W7 零改形消费；全部 `Kepler.Text` 内公开、`w5cs_` 前缀、零 sorry、`#print axioms` 标准三）

```lean
-- 服务件
theorem w5cs_tendsto_pos_eventual {g : ℕ → ℝ} {c : ℝ}
    (hg : Filter.Tendsto g Filter.atTop (nhds c)) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < g n

theorem w5cs_eventual_ne {f g : ℕ → V3} {x y : V3}
    (hf : Filter.Tendsto f Filter.atTop (nhds x))
    (hg : Filter.Tendsto g Filter.atTop (nhds y))
    (hxy : x ≠ y) : ∃ N : ℕ, ∀ n ≥ N, f n ≠ g n

theorem w5cs_affGe_empty (x : V3) : affGe {x} ∅ = {x}
   -- Planarity 私有 affGe_empty_singleton 的公开孪生（HOL AFF_GE_EQ_AFFINE_HULL+AFFINE_HULL_SING）

theorem w5cs_cond4 (y z v u : V3) (hnc : ¬ Collinear3 (0:V3) v u)
    (h1 : 0 < (crossProduct (WithLp.ofLp (y - 0 : V3) : Fin 3 → ℝ)
        (WithLp.ofLp (z - 0 : V3) : Fin 3 → ℝ)) ⬝ᵥ (WithLp.ofLp (u - 0 : V3) : Fin 3 → ℝ))
    (h2 : 0 < -((crossProduct (WithLp.ofLp (y - 0 : V3) : Fin 3 → ℝ)
        (WithLp.ofLp (z - 0 : V3) : Fin 3 → ℝ)) ⬝ᵥ (WithLp.ofLp (v - 0 : V3) : Fin 3 → ℝ))) :
    (WithLp.toLp 2 (crossProduct
        (crossProduct (WithLp.ofLp (y - 0 : V3) : Fin 3 → ℝ) (WithLp.ofLp (z - 0 : V3) : Fin 3 → ℝ))
        (crossProduct (WithLp.ofLp (v - 0 : V3) : Fin 3 → ℝ) (WithLp.ofLp (u - 0 : V3) : Fin 3 → ℝ))) + 0 : V3)
      ∈ affGt ({0} : Set V3) ({v, u} : Set V3)
   -- condition_cross_dot_4point 在原点的显式壳（have-lets 已展开；W6/W7 勿直接消费 PlanarityAuto10 原件——裸 coercion 会发散，见 Evidence §3.1）

theorem w5cs_tendsto_cross_dot {k : ℕ} {u : ℕ → FinVec k 3} {L : FinVec k 3}
    (hu : Filter.Tendsto u Filter.atTop (nhds L)) (p q r : Fin k) :
    Filter.Tendsto (fun n => (crossProduct (WithLp.ofLp (vecmatsV3_p4 (u n) p) : Fin 3 → ℝ)
        (WithLp.ofLp (vecmatsV3_p4 (u n) q) : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp (vecmatsV3_p4 (u n) r) : Fin 3 → ℝ)) Filter.atTop
      (nhds ((crossProduct (WithLp.ofLp (vecmatsV3_p4 L p) : Fin 3 → ℝ)
        (WithLp.ofLp (vecmatsV3_p4 L q) : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp (vecmatsV3_p4 L r) : Fin 3 → ℝ)))
   -- HOL CROSS_DOT_SEQUENTIALLY（dih2k.hl:1467）的 Fin 行渲染

-- 5a 核心（点状引擎，HOL WJSCPRO:1385-1490 去分支重构）
theorem w5cs_false_of_sign_wall {y z y1 z1 : V3}
    (hf7 : affGe ({0} : Set V3) ({y, z} : Set V3) ∩ affGe ({0} : Set V3) ({y1, z1} : Set V3)
        = affGe ({0} : Set V3) (({y, z} : Set V3) ∩ {y1, z1}))
    (hdisj : ({y, z} : Set V3) ∩ {y1, z1} = ∅)
    (hnc1 : ¬ Collinear3 (0:V3) y z) (hnc2 : ¬ Collinear3 (0:V3) y1 z1)
    (wall1 : 0 < (crossProduct (WithLp.ofLp y1 : Fin 3 → ℝ) (WithLp.ofLp z1 : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp z : Fin 3 → ℝ))
    (wall2 : 0 < -((crossProduct (WithLp.ofLp y1 : Fin 3 → ℝ) (WithLp.ofLp z1 : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp y : Fin 3 → ℝ)))
    (wall3 : 0 < (crossProduct (WithLp.ofLp z : Fin 3 → ℝ) (WithLp.ofLp y : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp z1 : Fin 3 → ℝ))
    (wall4 : 0 < -((crossProduct (WithLp.ofLp z : Fin 3 → ℝ) (WithLp.ofLp y : Fin 3 → ℝ)) ⬝ᵥ
      (WithLp.ofLp y1 : Fin 3 → ℝ))) : False
   -- wall1∧wall2：边 {y1,z1} 横跨平面 {0,y,z}（y1 在 (y×z) 正侧）；wall3∧wall4：边 {y,z}
   -- 横跨平面 {0,y1,z1}（z 在 (y1×z1) 正侧）；两次 w5cs_cond4 的三重积经 cross_anticomm
   -- 相同，公共点 ∈ 两个开扇 ∩ = affGe ∅ = {0}，与 origin_is_not_aff_gt_fan 矛盾

-- 5a 顶石（统一前提形：L、u、∀ n, u n ∈ SYset_cs、Tendsto、L ∈ BSY1body_cs——与 W3 §2.1 hC2_W7 前提逐字一致）
theorem w5cs_false_of_limit_wall {k : ℕ} {d : ℝ} {s : Finset ℕ}
    {a b : ℕ → ℕ → ℝ} {J : Finset (Finset ℕ)} {f : ℕ → ℕ}
    (hsys : stableSystem_cs k d s a b J f) (hs : s = Finset.Iic (k - 1))
    (hf : f = fun j => (1 + j) % k)
    {u : ℕ → FinVec k 3} {L : FinVec k 3}
    (humem : ∀ n, u n ∈ SYset_cs k a b)
    (huto : Filter.Tendsto u Filter.atTop (nhds L))
    (hL : L ∈ BSY1body_cs k a b)
    {i i' : Fin k} (hii : i ≠ i') (hiz : i ≠ finNext i')
    (hzi : finNext i ≠ i') (hzz : finNext i ≠ finNext i')
    (wall1 … wall4 : <同引擎、各点换为 vecmatsV3_p4 L …>) : False
```

W6/W7 消费方式：取 `u n ∈ SYset` 的大量级 `N`（`obtain` 链在 `w5cs_false_of_limit_wall` 体内即样板）——`fan7` at `u N` 由 `(humem N).2.1.1.2.2.2.2.2 _ (Or.inl hE1m) _ (Or.inl hE2m)` 抽出（`hE1m : {v i, v (finNext i)} ∈ E_SY_p4 … := ⟨i, Set.mem_univ i, rfl⟩`）；`¬Collinear3 0 …` 由 `NONPARALLEL_BALL_ANNULUS`（吃 `w3cs_two_le_next_fin` + `hup`，`hup` = `w3cs_row_adj_cstab` 在 `u N` 的实例 + `bcw2b_row_fin_cs` 换行渲染）。

## 3. 缺口清单（5b 未竟面，全部**无 sorry 落地**——以精确陈述交付）

1. **严格分支的 wall-推导（HOL :660-874 的 v3 系数树）**：从
   `v3 ∈ affGt {0} e1 ∩ affGt {0} e2`（即 `v3 = a•y+b•z = c•y1+d•z1`，a,b,c,d > 0）
   推出引擎四 wall。要点（本波已完成的数学重构，W6 可直接实现）：
   - φ(v3) = 0 = c·φ(y1)+d·φ(z1)（φ = (y×z)·）、ψ(v3) = 0 = a·ψ(y)+b·ψ(z)
     （ψ = (y1×z1)·）给出两对反号关系（各自三分：正/反/双零）；
   - **定向协调定理**（本波数值实验 + 三重积推导双重确认）：φ(y1)≠0 时
     `b·φ(y1) = d·ψ(z)`（由 v3 = t·(n1×n2)、n1×n2 的两种三重积展开
     `q·y1 = ‖y1‖²φ(z1)−(y1·z1)φ(y1)` 等四式比较系数），故只有
     (++/--)-组合可实现，引擎按 φ-定向取 (y1,z1) 或交换后逐例喂入；
   - φ(y1) = φ(z1) = 0 的**平面退化分支**：全部四点共面过 0，符号墙为零，
     序列引擎失效。逐点反驳需要量化角-弦论证（弦 ≥ 2 × 邻接 ≤ cstab=3.01 ×
     半径 ≤ 2.52 的四射线交错干涉计数，HOL :677-837 对应物）——**本波最大缺口**，
     估计 60-100 行。
2. **共享端点情形**（HOL :1519 的 `{y,z}∩{y1,z1} = {y}/{z}` 两分支 + wrap 站
   :2215/:2250）：aff_ge 交 = 共享射线，需 edge-vertex 层 + 
   `decomposition_planar_by_angle_fan`（Planarity:4203 已在闭包）。Fin 渲染下
   HOL 的 ℕ-wrap 站由 `finNext` 定义性吸收（W3 p2 探针：`(finNext i).val+1 =
   (i.val+1)%k+1` 经 rfl），无附加工作。
3. **边×边 aff_ge 交装配**（fan7 边-边层的收口）：`affGe e1 ∩ affGe e2 =
   {0}`（互斥情形）由 `aff_ge_eq_aff_gt_union_aff_ge`×2 分布成 9 块：gt∩gt（=
   本波引擎+缺口 1）、gt∩ray 与 ray∩gt（X≠0 ⟹ 端点 ∈ 对面开扇 ⟹ edge-vertex
   层推端点 = 0）、ray∩ray（`VEC0_BALL_ANNULUS`）——edge-vertex 层为 W4 (S-G)
   接口面，其缺失时以显式假设参数化即可装配。
4. W4 对齐：`$S/bodyclosed-w4/DELIVERY.md` 交付时不存在（发车时已查），按任务
   指令自 HOL :1291 起切界如上；本波未产出 `w4cs_*` 可消费面，与 W4 无陈述冲突
   （`w5cs_*` 全部自足）。若 W4 的 fan7 已含边-边层，本波 5a 引擎仍是其内部的
   唯一序列依赖件，可直接替换该层。

## 4. `#print axioms` 原文（WorkAx.lean，RC=0）

```
'Kepler.Text.w5cs_tendsto_pos_eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5cs_eventual_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5cs_affGe_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5cs_cond4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5cs_false_of_sign_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5cs_tendsto_cross_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w5cs_false_of_limit_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CLOSED_SY_cs' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.bcw2b_bodyClosed_of_SYset_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_tendsto_row_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_two_le_row_of_BSY1body' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.closedSy_cs_of_limitTransfer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

新增 7/7 标准三；`CLOSED_SY_cs` 债根未动（仍恰含 sorryAx，唯一 sorry）；W3 承重面复核不变。

## 5. EV32 编译实录

- 整文件（`/tmp/bcw5/Work.lean`，1031 行 = 原 698 + 新 333 正文 + 空行）：
  `LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt) nice -n 19 script -q full.log lean Work.lean`
  → **RC=0**；警告仅两条：`:48 d 未引用`（原文件既有）、`:131 declaration uses 'sorry'`
  （= CLOSED_SY_cs 本体，唯一债根）。
- **sorry 计数 = 恰 1**（`grep -n sorry`：:23 注释、:136 体、:236 注释）。
- `git apply --check` PASS；`git apply --stat`：
  `lean/Kepler/Text/ClosedSyKit.lean | 337 +++++… 1 file changed, 337 insertions(+)`
  —— 只许文件 ✓、纯新增 ✓、对最新 HEAD（7bdfa659）重放 ✓。
- 无 `set_option maxHeartbeats` 泄漏问题：两处 `maxHeartbeats … in` 均按规置
  于 docstring 之前、声明局部（`w5cs_cond4`、`w5cs_false_of_sign_wall`）。

## 6. 预算

探针 5 发（p0/p0b + min 系 3 发内联迭代）+ 整文件编译 8 发 + axioms 1 发 ≈ 14 次
编译调用（bash 调用总数 ~52/120）；wall ≈ 2h20m/3h。5b 两缺口（§3.1 平面分支、
§3.3 装配）按本速率约再需一整波（~400-700 行 HOL 当量）。
