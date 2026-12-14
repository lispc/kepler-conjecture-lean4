/-
  Port of the HOL Light Flyspeck `Conforming.hl` top-level theorems, batch 4
  HOL provenance: /dev/shm/kepler-ref/flyspeck/text_formalization/fan/Conforming.hl, Conforming.hl, lean/scripts/conforming.hl, reference/flyspeck/text_formalization/fan/Conforming.hl, sphere.hl
-/

import Kepler.Text.PlanarityAuto16
import Kepler.Text.ConformingDefs
import Kepler.Text.ConformingAuto3

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom
open Kepler.Text.Fan
open Complex
open Filter
open Classical
open scoped Topology

/-! ## `radial_norm` 的基本封闭性（Conforming.hl:859-886） -/

/-- HOL Conforming.hl :859-863 `RADIAL_EMPTY`

HOL 原文：
```
!r v0:real^N. radial_norm r v0 {}
```

编码说明（缺口）：HOL 陈述对一般 `real^N`，仓库 `radialNorm`
（Kepler/Geom/Volume.lean:27）只对 `V3` 定义，故此处限定 `V3`
（不引入新定义）。`radial_norm` ↔ `radialNorm`；`{}` ↔ `∅`。

证明思路：`radialNorm r v0 ∅` 展开为两条合取。第一支 `∅ ⊆ ball v0 r`
用 `Set.empty_subset`。第二支前提 `v0 + u ∈ ∅` 为假，用 `False.elim` /
`Set.not_mem_empty` 收口。

候选已有引理：
- `radialNorm`（Kepler/Geom/Volume.lean:27）
- `Set.empty_subset`（Mathlib/Data/Set/Basic.lean）
- `Set.not_mem_empty`（Mathlib/Data/Set/Basic.lean）
- 缺口：HOL 的 `real^N` 一般维度未覆盖；`radial_norm` 仅 `V3` 版 -/
theorem RADIAL_EMPTY (r : ℝ) (v0 : V3) :
    radialNorm r v0 (∅ : Set V3) := by
  refine ⟨Set.empty_subset _, ?_⟩
  intro u hu
  exact (Set.notMem_empty (x := v0 + u) hu).elim

/-- HOL Conforming.hl :864-874 `RADIAL_UNIONS`

HOL 原文：
```
!r v0 f:(real^N->bool)->bool.
        FINITE f /\ (!s. s IN f ==> radial_norm r v0 s)
        ==> (radial_norm r v0 (UNIONS f))
```

编码说明（缺口）：HOL 陈述对一般 `real^N`，仓库 `radialNorm` 只对
`V3` 定义，故此处限定 `V3`（不引入新定义）。`FINITE f` ↔ `f.Finite`
（`Set.Finite`）；`UNIONS f` ↔ `⋃₀ f`（`Set.sUnion`）。

证明思路：对有限集 `f` 作 `Set.Finite.induction_on`（HOL
`FINITE_INDUCT_STRONG`）。空集情形用 `RADIAL_EMPTY`（`sUnion ∅ = ∅`）；
插入情形 `⋃₀ insert s f = s ∪ ⋃₀ f`，用归纳假设与 `RADIAL_UNION`
（ConformingAuto3.lean:588，HOL `RADIAL_UNION`）。

候选已有引理：
- `RADIAL_EMPTY`（本文件上文，HOL :859）
- `RADIAL_UNION`（Kepler/Text/ConformingAuto3.lean:588，HOL :852）
- `Set.Finite.induction_on`（Mathlib/Data/Set/Finite/Basic.lean:716）
- `Set.sUnion_empty`、`Set.sUnion_insert`（Mathlib/Data/Set/Basic.lean）
- 缺口：HOL 的 `real^N` 一般维度未覆盖；`radial_norm` 仅 `V3` 版 -/
theorem RADIAL_UNIONS (r : ℝ) (v0 : V3) (f : Set (Set V3))
    (hfin : f.Finite) (h : ∀ s ∈ f, radialNorm r v0 s) :
    radialNorm r v0 (⋃₀ f) := by
  refine Set.Finite.induction_on
    (motive := fun s _ => (∀ t ∈ s, radialNorm r v0 t) → radialNorm r v0 (⋃₀ s))
    f hfin ?_ ?_ h
  · intro _
    rw [Set.sUnion_empty]
    exact RADIAL_EMPTY r v0
  · intro a s _ _ ih hins
    rw [Set.sUnion_insert]
    have ha : radialNorm r v0 a := hins a (Set.mem_insert a s)
    have hs : radialNorm r v0 (⋃₀ s) :=
      ih fun t ht => hins t (Set.mem_insert_of_mem a ht)
    refine ⟨Set.union_subset ha.1 hs.1, ?_⟩
    intro u hu t ht htu
    rcases hu with hu | hu
    · exact Or.inl (ha.2 u hu t ht htu)
    · exact Or.inr (hs.2 u hu t ht htu)

/-- HOL Conforming.hl :875-886 `RADIAL_UNIV`

HOL 原文：
```
!r x. r> &0 ==> radial_norm r x ((:real^N) INTER normball x r)
```

编码说明（缺口）：HOL 陈述对一般 `real^N`，仓库 `radialNorm` 只对
`V3` 定义，故此处限定 `V3`（不引入新定义）。`(:real^N)` ↔ `Set.univ`；
`normball x r` ↔ `Metric.ball x r`；`r > &0` ↔ `0 < r`。

证明思路：展开 `radialNorm`。第一支 `Set.univ ∩ ball x r ⊆ ball x r`
用 `Set.inter_subset_right`。第二支设 `x + u ∈ Set.univ ∩ ball x r`，
由 `Metric.mem_ball` 得 `dist (x+u) x < r`，即 `‖u‖ < r`；对 `t > 0`
计算 `dist (x + t • u) x = ‖t • u‖ = t * ‖u‖`，由 `t * ‖u‖ < r` 直接
落入球（HOL 用 `aff_normball`，仓库未移植，改用 `Metric.mem_ball` +
`norm_smul` 直接验证）。

候选已有引理：
- `radialNorm`（Kepler/Geom/Volume.lean:27）
- `Metric.mem_ball`、`Metric.mem_ball_comm`（Mathlib/Topology/MetricSpace/Basic.lean）
- `norm_smul`、`Real.norm_eq_abs`（Mathlib/Analysis/Normed/...）
- `dist_eq_norm`（Mathlib/Analysis/Normed/Group/Basic.lean）
- 缺口：HOL `aff_normball`（vol1.hl:569）未移植；`real^N` 一般维度未覆盖 -/
theorem RADIAL_UNIV (r : ℝ) (x : V3) (hr : r > 0) :
    radialNorm r x (Set.univ ∩ Metric.ball x r) := by
  refine ⟨Set.inter_subset_right, ?_⟩
  intro u _ t ht htu
  refine ⟨Set.mem_univ _, ?_⟩
  have hsub : (x + t • u) - x = t • u := by abel
  rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht]
  exact htu

/-! ## 半空间与球的径向性（Conforming.hl:887-943） -/

/-- HOL Conforming.hl :887-913 `RADIAL_AFF_GE_1_2`

HOL 原文：
```
!x u v r.
     (DISJOINT {(x:real^B)} {u,v} /\ (r > &0) ) ==>
     radial_norm r x (aff_ge {x} {u,v} INTER normball x r)
```

编码说明（缺口）：HOL 陈述在 2 维仿射平面 `real^B` 上，仓库
`affGe`（Kepler/Geom/Aff.lean:42）与 `radialNorm`
（Kepler/Geom/Volume.lean:27）只对 `V3` 定义，故此处限定 `V3`
（不引入新定义）。`DISJOINT` ↔ `Disjoint`；`aff_ge` ↔ `affGe`；
`normball` ↔ `Metric.ball`。

证明思路：展开 `radialNorm`。第一支用 `Set.inter_subset_right`。第二支
设 `x + u' ∈ affGe {x} {u,v} ∩ ball x r`，用
`mem_affGe_singleton_pair`（TopologyFan.lean:2019，HOL `AFF_GE_1_2`）把
`x + u'` 写成 `t1 • x + t2 • u + t3 • v`（`t2,t3 ≥ 0`）；对 `t > 0`
构造系数 `1 + t*t1 - t`、`t*t2`、`t*t3`（均为非负、和为 `1`），并计算
`(1 + t*t1 - t) • x + (t*t2) • u + (t*t3) • v = x + t • u'`；落入球的部分
用球的凸性或 `Metric.mem_ball` + `norm_smul`（HOL 用 `aff_normball`，仓库
未移植）。

候选已有引理：
- `mem_affGe_singleton_pair`（Kepler/Text/TopologyFan.lean:2019，HOL `AFF_GE_1_2`）
- `radialNorm`（Kepler/Geom/Volume.lean:27）
- `Metric.mem_ball`、`norm_smul`（Mathlib）
- `Real.le_mul_of_one_le_left`、`mul_nonneg`（Mathlib，用于系数非负）
- 缺口：HOL `aff_normball` 未移植；`real^B`（2 维）未覆盖 -/
/- 若 `y ∈ aff_ge {x} {u,v}`，则从 `x` 出发沿 `y` 方向的射线（参数 `t ≥ 0`）
仍在该半空间中：`(1-t)•x + t•y ∈ aff_ge {x} {u,v}`。退化情形 `u = v` 用
`mem_affGe_singleton`，非退化情形用 `mem_affGe_singleton_pair`。 -/
private theorem affGe_pair_star {x u v y : V3}
    (hdisj : Disjoint ({x} : Set V3) {u, v})
    (hy : y ∈ affGe ({x} : Set V3) {u, v}) (t : ℝ) (ht : 0 ≤ t) :
    (1 - t) • x + t • y ∈ affGe ({x} : Set V3) {u, v} := by
  have hxu : x ≠ u := Set.disjoint_iff_forall_ne.mp hdisj rfl (Or.inl rfl)
  have hxv : x ≠ v := Set.disjoint_iff_forall_ne.mp hdisj rfl (Or.inr rfl)
  by_cases huv : u = v
  · rw [← huv] at hy ⊢
    have hp : ({u, u} : Set V3) = {u} := by ext z; simp
    rw [hp] at hy ⊢
    obtain ⟨a, b, hb, hab, hyeq⟩ := (mem_affGe_singleton hxu).mp hy
    refine (mem_affGe_singleton hxu).mpr
      ⟨(1 - t) + t * a, t * b, mul_nonneg ht hb, ?_, ?_⟩
    · nlinarith
    · rw [hyeq]; module
  · obtain ⟨t1, t2, t3, ht2, ht3, hsum, hyeq⟩ :=
      (mem_affGe_singleton_pair hdisj huv).mp hy
    refine (mem_affGe_singleton_pair hdisj huv).mpr
      ⟨(1 - t) + t * t1, t * t2, t * t3, mul_nonneg ht ht2,
        mul_nonneg ht ht3, ?_, ?_⟩
    · nlinarith
    · rw [hyeq]; module

theorem RADIAL_AFF_GE_1_2 (x u v : V3) (r : ℝ)
    (hdisj : Disjoint ({x} : Set V3) {u, v}) (hr : r > 0) :
    radialNorm r x (affGe ({x} : Set V3) {u, v} ∩ Metric.ball x r) := by
  refine ⟨Set.inter_subset_right, ?_⟩
  intro u' hu' t ht htu'
  rw [Set.mem_inter_iff] at hu'
  obtain ⟨hge, _hball⟩ := hu'
  refine ⟨?_, ?_⟩
  · have hstar := affGe_pair_star hdisj hge t (le_of_lt ht)
    have heq : (1 - t) • x + t • (x + u') = x + t • u' := by module
    rw [← heq]
    exact hstar
  · rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (x + t • u') - x = t • u' := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact htu'

/-! ## 交集与球（Conforming.hl:944-957） -/

/-! ## `xfan` 的并集分解与径向性（Conforming.hl:958-1007） -/

/-- HOL Conforming.hl :958-985 `XFAN_INTER_BALL_UNIONS`

HOL 原文：
```
!x:real^N V E.
xfan(x,V,E) INTER normball x r= UNIONS {y | ?e. e IN E /\ y = (aff_ge {x} e) INTER normball x r}
```

编码说明：HOL 中 `r` 为自由变量（`prove` 隐式全称化），此处显式列为
参数。`xfan` ↔ `xfan`（Kepler/Text/Fan.lean:154）；`normball` ↔
`Metric.ball`；`UNIONS {y | ?e. e IN E /\ y = f e}` ↔ `⋃ e ∈ E, f e`
（`Set.iUnion`）；`aff_ge` ↔ `affGe`。

证明思路：先用 `XFAN_EQ_UNIONS_AFF_GE_1_2`（ConformingAuto3.lean:306）
把 `xfan x V E` 写成 `⋃ e ∈ E, affGe {x} e`，再对集合等式用
`Set.ext`（HOL `EXTENSION`）与 `Set.mem_inter_iff`、`Set.mem_iUnion`、
`Set.mem_setOf_eq` 逐点化简；两个方向分别取/消去见证 `e ∈ E`。

候选已有引理：
- `XFAN_EQ_UNIONS_AFF_GE_1_2`（Kepler/Text/ConformingAuto3.lean:306，HOL :746）
- `xfan`（Kepler/Text/Fan.lean:154）
- `Set.ext`、`Set.mem_iUnion`、`Set.mem_inter_iff`（Mathlib/Data/Set/Basic.lean）
- 缺口：无（`r` 由隐式全称改为显式参数） -/
theorem XFAN_INTER_BALL_UNIONS (x : V3) (V : Set V3) (E : Set (Set V3)) (r : ℝ) :
    xfan x V E ∩ Metric.ball x r =
      ⋃ e ∈ E, (affGe ({x} : Set V3) e ∩ Metric.ball x r) := by
  ext v
  simp only [xfan, Set.mem_inter_iff, Set.mem_iUnion,
    Set.mem_setOf_eq, exists_prop]
  tauto

/-- HOL Conforming.hl :986-1007 `RADIAL_XFAN_INTER_BALL`

HOL 原文：
```
!(x:real^3) (V:real^3->bool) (E:(real^3->bool)->bool) r.
FAN (x,V,E) /\ r> &0 ==>  radial_norm r x  (xfan (x,V,E) INTER normball x r)
```

编码说明：`FAN (x,V,E)` ↔ `FAN x V E`（Kepler/Text/Fan.lean:56）；
`xfan` ↔ `xfan`；`normball` ↔ `Metric.ball`；`radial_norm` ↔
`radialNorm`。

证明思路：用 `XFAN_INTER_BALL_UNIONS`（本文件上文，HOL :958）把
`xfan ∩ ball` 写成 `⋃ e ∈ E, (affGe {x} e ∩ ball x r)`，再用
`RADIAL_UNIONS`（本文件上文，HOL :864）；有限性来自
`setEdgesFiniteFan`（Fan.lean:851，HOL `set_edges_is_finite_fan`）；对
每个 `e ∈ E` 用 `expand_edge_graph_fan`（TopologyFan.lean:3212）写成
`e = {v,w}`，再用 `RADIAL_AFF_GE_1_2`（本文件上文，HOL :887）；其中
`Disjoint {x} {v,w}` 由 `FAN` 的 `remark1_fan` 互异性分量
`edge_ne_of_fan`（Fan.lean:1039）给出。

候选已有引理：
- `XFAN_INTER_BALL_UNIONS`（本文件上文，HOL :958）
- `RADIAL_UNIONS`（本文件上文，HOL :864）
- `RADIAL_AFF_GE_1_2`（本文件上文，HOL :887）
- `setEdgesFiniteFan`（Kepler/Text/Fan.lean:851，HOL `set_edges_is_finite_fan`）
- `expand_edge_graph_fan`（Kepler/Text/TopologyFan.lean:3212）
- `edge_ne_of_fan`（Kepler/Text/Fan.lean:1039，HOL `remark1_fan` 互异性分量）
- 缺口：HOL `remark1_fan`、`FINITE_IMAGE` 未以该名移植 -/
theorem RADIAL_XFAN_INTER_BALL (x : V3) (V : Set V3) (E : Set (Set V3)) (r : ℝ)
    (hfan : FAN x V E) (hr : r > 0) :
    radialNorm r x (xfan x V E ∩ Metric.ball x r) := by
  rw [XFAN_INTER_BALL_UNIONS, ← Set.sUnion_image]
  refine RADIAL_UNIONS r x _ ((setEdgesFiniteFan hfan).image _) ?_
  intro s hs
  rcases hs with ⟨e, he, rfl⟩
  obtain ⟨v, w, rfl⟩ := expand_edge_graph_fan hfan he
  refine RADIAL_AFF_GE_1_2 x v w r ?_ hr
  have hsubV : ⋃₀ E ⊆ V := hfan.1
  have hxV : x ∉ V := hfan.2.2.2.1
  have hvV : v ∈ V := hsubV (Set.mem_sUnion.mpr ⟨{v, w}, he, by simp⟩)
  have hwV : w ∈ V := hsubV (Set.mem_sUnion.mpr ⟨{v, w}, he, by simp⟩)
  rw [Set.disjoint_iff_forall_ne]
  intro a ha b hb
  rw [Set.mem_singleton_iff] at ha
  subst ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
  rcases hb with rfl | rfl
  · exact fun hxv => hxV (hxv.symm ▸ hvV)
  · exact fun hxw => hxV (hxw.symm ▸ hwV)

/-! ## `yfan` 的径向性与立体角（Conforming.hl:1008-1036） -/

/-- HOL Conforming.hl :1008-1023 `RADIAL_NORM_YFAN_INTER_BALL`

HOL 原文：
```
!x:real^3 V E r.
FAN(x,V,E) /\ r> &0
==> radial_norm r x ( (yfan (x,V,E)) INTER normball x r)
```

编码说明：`FAN(x,V,E)` ↔ `FAN x V E`；`yfan` ↔ `yfan`
（Kepler/Text/Fan.lean:158）；`normball` ↔ `Metric.ball`；
`radial_norm` ↔ `radialNorm`。

证明思路：把 `yfan = univ \ xfan` 代入，并用
`(univ \ xfan) ∩ ball = (univ ∩ ball) \ (xfan ∩ ball)`
（HOL `SET_RULE`）。由 `RADIAL_UNIV`（本文件上文，HOL :875）得
`radialNorm r x (univ ∩ ball x r)`，由 `RADIAL_XFAN_INTER_BALL`
（本文件上文，HOL :986）得 `radialNorm r x (xfan ∩ ball x r)`，再对
差集用 `RADIAL_DIFF`（ConformingAuto3.lean:545，HOL :815）；子集关系
`xfan ∩ ball ⊆ univ ∩ ball` 由 `Set.inter_subset_right` 与
`Set.subset_univ` 给出。

候选已有引理：
- `RADIAL_UNIV`（本文件上文，HOL :875）
- `RADIAL_XFAN_INTER_BALL`（本文件上文，HOL :986）
- `RADIAL_DIFF`（Kepler/Text/ConformingAuto3.lean:545，HOL :815）
- `yfan`（Kepler/Text/Fan.lean:158）
- `Set.diff_inter`、`Set.inter_subset_right`、`Set.subset_univ`（Mathlib/Data/Set/Basic.lean）
- 缺口：无 -/
private theorem radialNorm_diff (r : ℝ) (v0 : V3) (A B : Set V3)
    (hA : radialNorm r v0 A) (hB : radialNorm r v0 B) (_hsub : A ⊆ B) :
    radialNorm r v0 (B \ A) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    exact hB.1 hy.1
  · intro u hu t ht htu
    have hBmem : v0 + t • u ∈ B := hB.2 u hu.1 t ht htu
    have hu_norm : ‖u‖ < r := by
      have h := hB.1 hu.1
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] at h
      exact h
    refine ⟨hBmem, ?_⟩
    intro hAt
    have htu' : t⁻¹ * ‖t • u‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← mul_assoc,
        inv_mul_cancel₀ (ne_of_gt ht), one_mul]
      exact hu_norm
    have hAu : v0 + u ∈ A := by
      have h := hA.2 (t • u) hAt t⁻¹ (inv_pos.mpr ht) htu'
      simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht)] using h
    exact hu.2 hAu

theorem RADIAL_NORM_YFAN_INTER_BALL (x : V3) (V : Set V3) (E : Set (Set V3)) (r : ℝ)
    (hfan : FAN x V E) (hr : r > 0) :
    radialNorm r x (yfan x V E ∩ Metric.ball x r) := by
  have hset : yfan x V E ∩ Metric.ball x r =
      (Set.univ ∩ Metric.ball x r) \ (xfan x V E ∩ Metric.ball x r) := by
    ext v
    simp only [yfan, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, true_and]
    tauto
  rw [hset]
  refine radialNorm_diff r x (xfan x V E ∩ Metric.ball x r)
    (Set.univ ∩ Metric.ball x r)
    (RADIAL_XFAN_INTER_BALL x V E r hfan hr)
    (RADIAL_UNIV r x hr) ?_
  intro v hv
  exact ⟨Set.mem_univ _, hv.2⟩

/-- HOL Conforming.hl :1024-1036 `SOLID_ANGLE_YFAN`

HOL 原文：
```
!x:real^3 V E.
FAN (x,V,E) ==>  sol x (yfan (x,V,E))= &4 * pi
```

编码说明：`FAN (x,V,E)` ↔ `FAN x V E`；`yfan` ↔ `yfan`；HOL
`sol x C` ↔ `Kepler.Geom.sol x C`（Kepler/Geom/Volume.lean:36）；
`&4 * pi` ↔ `4 * Real.pi`。

证明思路：取半径 `r = 1 > 0`，由 `RADIAL_NORM_YFAN_INTER_BALL`
（本文件上文，HOL :1008）得 `radialNorm 1 x (yfan ∩ ball x 1)`，由
`MESURABLE_YFAN_INTER_BALL`（ConformingAuto3.lean:499）得可测性，再用
`sol_spec`（Volume.lean:171）把 `sol x (yfan)` 写成
`3 * volume.real (yfan ∩ ball x 1) / 1 ^ 3`；由
`MEASURE_YFAN_INTER_BALL`（ConformingAuto3.lean:454）得
`volume.real (yfan ∩ ball x 1) = (4/3) * π * 1 ^ 3`；最后 `ring` 收口。

候选已有引理：
- `RADIAL_NORM_YFAN_INTER_BALL`（本文件上文，HOL :1008）
- `MESURABLE_YFAN_INTER_BALL`（Kepler/Text/ConformingAuto3.lean:499，HOL :800）
- `MEASURE_YFAN_INTER_BALL`（Kepler/Text/ConformingAuto3.lean:454，HOL :786）
- `sol_spec`（Kepler/Geom/Volume.lean:171，HOL `sol`）
- `sol`（Kepler/Geom/Volume.lean:36）
- 缺口：无 -/
theorem SOLID_ANGLE_YFAN (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) :
    sol x (yfan x V E) = 4 * Real.pi := by
  have hrad : radialNorm 1 x (yfan x V E ∩ Metric.ball x 1) :=
    RADIAL_NORM_YFAN_INTER_BALL x V E 1 hfan (by norm_num)
  have hmeas : MeasurableSet (yfan x V E ∩ Metric.ball x 1) :=
    MESURABLE_YFAN_INTER_BALL x V E 1 hfan (by norm_num)
  rw [sol_spec (by norm_num : (0 : ℝ) < 1) hmeas hrad,
      MEASURE_YFAN_INTER_BALL x V E 1 hfan (by norm_num : (0 : ℝ) ≤ 1)]
  ring
