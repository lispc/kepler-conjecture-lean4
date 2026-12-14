/-
Kepler.Text.Local.LA35.HkirpepCore — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.EjrcfjdLunar

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## HKIRPEP 链：月牙扇「两半圆」结构定理（非共线性最后一块）

HOL 依赖链（local_lemmas.hl 除注明外）：
`HKIRPEP`(local_lemmas.hl:6027) ← `HALP_CIRCLE_IS_INTERSECTION`(ll:5653) ←
`LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100`(ll:5534) ←
`LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT`(ll:4726，体约 810 行) ←
`LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`(ll:4222) + `HALF_CIRCULAR_IN_PLANE`(ll:4431)。

本块渲染架构（自底向上，件名 `hk` 前缀 + `_p35`）：

- **前沿 A** `hkOzqvsff_p35`：HOL `OZQVSFF`(ll:2056) 抽象渲染——凸局部扇内
  离轴顶点处内角平角 + 两邻居落轴平面（平面成员以系数形渲染：离轴时
  `span {u, v}` 即平面 `{0, u, v, w}` 的线性基）。KCHMAMG 同级深水件，
  本波定型陈述、本体待 Wave 2；
- **前沿 B** `hkAzimMono_p35`：HOL `FIRST_AZIM_CYCLE_EQ_RHO_NODE`(ll:1204)
  + `RHO_NODE1_MONO_WITH_AZIM`(ll:4557) + 终点平角（azim 沿对径轨道段
  单调 + b 端平角 π），打包为 Lunar 轨道段方位角单调前沿（azim 循环
  工具箱，KCHMAMG(ll:3197) 四件套同级），本体待 Wave 2；
- **前沿 C** `hkAzimCone_p35`：平面扇 dial 区间 ↦ 开锥的桥（dial 以 a-向
  为零点、e-定向计：dial(x) ∈ (0, π) ⟺ x 的 g-系数严格正；线性代数 +
  AzimSpec 构造），本体待 Wave 2；
- **件1** `hkInteriorAnglePi_p35`（= LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI 外壳）：
  轴点情形 fan7 射线分离杀（HOL `FAN_IMP_NOT_IN_AFF_GE` ll:4034 面替代）
  + 离轴情形套前沿 A；π 与两邻居系数结论全闭（模前沿 A）；
- **件2** `hkHalfCircularPlane_p35`（= HALF_CIRCULAR_IN_PLANE）：对径轨道段
  平面化归纳（b 在轴上 ⟹ 平面含整条轴，b 免费落平面），全闭（模件1）；
- **件3** `hkHalfCircleSubsetCone_p35`（= GT100 形 = SUBSET_AFF_GT + i≠0,1）：
  最小命中指标 i₀ 的 2 ≤ 界 + 件2 平面化 + 前沿 B 单调 + 前沿 C 桥，
  模三前沿闭；HALP_CIRCLE_IS_INTERSECTION 的反向包含（aff_gt ∩ V ⊆ 轨道段）
  经核验不被 NL `hHK` 界面消费，未渲染；
- **件5** `hkHKIRPEP_p35`（= HKIRPEP 的轨道-锥两半 = NL `hHK` 界面逐字）：
  件3 双定向 + 锥换生成元/换锚系数搬运（AFF_GT 换生成元三件的逐系数
  替代，全闭）；
- **件6** `hkSliceNoncollinearFull_p35`（public 终件）：件5 出 hHK 喂
  `nlSliceNoncollinear_p35`（M1g 已闭），模三前沿闭。

命名对照：`lunar` ↦ `Lunar`、`rho_node1` ↦ `rhoNode1`、`ivs_rho_node1` ↦
`ivsRhoNode1`、`aff_gt` ↦ `affGt`、`interior_angle1` ↦ `interiorAngle1`、
`ITER` ↦ `Function.iterate`、`azim` ↦ Kepler.Geom 同名。
零 sorry；既有行零改动（纯文末追加）。 -/

-- ===== 前沿件（Prop 级陈述定型；本体闭待 Wave 2） =====

/-- 前沿 A：HOL `OZQVSFF`（local_lemmas.hl:2056）抽象渲染。前提映射：
`convex_local_fan` ↦ 前两参；`{u,v,w} SUBSET V` ↦ 三顶点 ∈ V；
`plane P ∧ {0,u,v,w} SUBSET P` ↦ w = c•v（c<0）+ u 离轴（u ≠ 0 ∧
¬Collinear3 0 v u；离轴时 P = plane{0,u,v}，span{u,v} 系数形承载）；
`{u,w} INTER aff {0,v} = {}` ↦ u ∉ {v,w} + 离轴前提（0 ∉ V 面）；
`aff {v,0} INTER conv0 {w,u} ≠ {}` ↦ 0 ∈ conv0{v,w}（w = c•v, c<0 直出）。
结论：内角平角 + ρu、ιu ∈ span{u,v}。 -/
def hkOzqvsff_p35 : Prop :=
  ∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)},
    ConvexLocalFan V E FF → (∀ z ∈ V, (EE_p3 z E).ncard = 2) →
    ∀ v w u : V3, v ∈ V → w ∈ V → u ∈ V → u ≠ v → u ≠ w →
      (∃ c : ℝ, c < 0 ∧ w = c • v) → u ≠ (0:V3) →
      ¬ Collinear3 (0:V3) v u →
      interiorAngle1 0 FF u = Real.pi ∧
        (∃ ω s : ℝ, rhoNode1 FF u = ω • u + s • v) ∧
        (∃ ω s : ℝ, ivsRhoNode1 FF u = ω • u + s • v)

/-- 前沿 B：Lunar 对径轨道段的方位角单调（HOL `RHO_NODE1_MONO_WITH_AZIM`
ll:4557 轨道段窗口形 + `FIRST_AZIM_CYCLE_EQ_RHO_NODE` ll:1204 + 终点平角
`azim 0 e a b = π`；e 为轨道平面法向，HOL `v cross rho_node1 FF v`）。 -/
def hkAzimMono_p35 : Prop :=
  ∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)},
    ConvexLocalFan V E FF → (∀ z ∈ V, (EE_p3 z E).ncard = 2) →
    ∀ a b : V3, a ∈ V → b ∈ V → a ≠ b → Lunar a b V E →
      Collinear ℝ ({(0:V3), a, b} : Set V3) →
      ∀ n : ℕ, n < V.ncard → (rhoNode1 FF)^[n] a = b → 2 ≤ n →
      ∃ e : V3,
        (∀ k m : ℕ, k < m → m ≤ n →
          azim (0:V3) e a ((rhoNode1 FF)^[k] a) < azim (0:V3) e a ((rhoNode1 FF)^[m] a)) ∧
        azim (0:V3) e a b = Real.pi

/-- 前沿 C：平面扇 dial 区间 ↦ 开锥桥（HOL ll:4726 收口面
`azim ∈ (0, π) ⟺ aff_gt {0,v} {ρv}` 的独立渲染；e-定向的 dial 以 a-向
为零点，平面点 x = μ•a + ν•g 的 dial ∈ (0, π) 即 ν > 0）。 -/
def hkAzimCone_p35 : Prop :=
  ∀ (e a g x : V3) (μ ν : ℝ),
    ¬ Collinear3 (0:V3) a g →
    x = μ • a + ν • g →
    0 < azim (0:V3) e a x → azim (0:V3) e a x < Real.pi →
    0 < azim (0:V3) e a g → azim (0:V3) e a g < Real.pi →
    x ∈ affGt ({(0:V3), a} : Set V3) ({g} : Set V3)

-- ===== 私有小件 =====

/-- 闭射线成员的充分系数条件（`Affsign` 逐系数直构；v = 0 退化案分立，
v = 0 时 z = 0、取 f ≡ 1）。 -/
private theorem hkMemAffGeRayIn_p35 {v z : V3} {β : ℝ} (hβ : 0 ≤ β) (hz : z = β • v) :
    z ∈ affGe ({(0:V3)} : Set V3) ({v} : Set V3) := by
  have hfin : ({(0:V3)} ∪ {v} : Set V3).Finite :=
    (Set.finite_singleton (0:V3)).union (Set.finite_singleton v)
  have h2 : hfin.toFinset = insert (0:V3) ({v} : Finset V3) := by
    ext q
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    first | tauto | skip
  by_cases hv0' : v = (0:V3)
  · subst hv0'
    have hz0 : z = (0:V3) := by rw [hz, smul_zero]
    subst hz0
    refine ⟨fun _ => (1:ℝ), hfin, ?_, ?_, ?_⟩
    · rw [h2, Finset.insert_eq_of_mem (by simp), Finset.sum_singleton]
      simp
    · intro q hq
      rw [Set.mem_singleton_iff] at hq
      rw [hq]
      linarith
    · rw [h2, Finset.insert_eq_of_mem (by simp), Finset.sum_singleton]
  · have hne0 : (0:V3) ∉ ({v} : Finset V3) := by
      intro hq
      exact hv0' (Finset.mem_singleton.mp hq).symm
    refine ⟨fun w => if w = v then β else (1:ℝ) - β, hfin, ?_, ?_, ?_⟩
    · rw [hz, h2, Finset.sum_insert hne0, Finset.sum_singleton]
      simp [hv0']
    · intro q hq
      rw [Set.mem_singleton_iff] at hq
      rw [hq]
      simp [hβ]
    · rw [h2, Finset.sum_insert hne0, Finset.sum_singleton, if_pos (rfl : v = v),
        if_neg (show ¬((0:V3) = v) from fun hc => hv0' hc.symm)]
      linarith

/-- 退化锥（空目标集）只含原点。 -/
private theorem hkAffGeEmptyZero_p35 (z : V3) :
    z ∈ affGe ({(0:V3)} : Set V3) (∅ : Set V3) → z = (0:V3) := by
  rintro ⟨f, hfin, hsum, -, -⟩
  have h2 : hfin.toFinset = ({(0:V3)} : Finset V3) := by
    ext q
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [h2] at hsum
  simpa using hsum

/-- fan7 射线分离（HOL `FAN_IMP_NOT_IN_AFF_GE` ll:4034 消费面替代）：
相异 V-点不同处原点出发的同一闭射线。 -/
theorem hkFan7RayKill_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {x y : V3} (hfan : ConvexLocalFan V E FF) (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y)
    (hy0 : y ≠ (0:V3)) (hray : ∃ β : ℝ, 0 ≤ β ∧ y = β • x) : False := by
  have hfan7 := hfan.1.1.2.2.2.2.2
  have hm1 : ({x} : Set V3) ∈ E ∪ {s : Set V3 | ∃ v ∈ V, s = {v}} :=
    Set.mem_union_right _ ⟨x, hx, rfl⟩
  have hm2 : ({y} : Set V3) ∈ E ∪ {s : Set V3 | ∃ v ∈ V, s = {v}} :=
    Set.mem_union_right _ ⟨y, hy, rfl⟩
  have h7 : affGe ({(0:V3)} : Set V3) ({x} : Set V3) ∩
      affGe ({(0:V3)} : Set V3) ({y} : Set V3) =
      affGe ({(0:V3)} : Set V3) (∅ : Set V3) := by
    have h := hfan7 {x} hm1 {y} hm2
    have hempty : ({x} ∩ {y} : Set V3) = (∅ : Set V3) := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨rfl, -⟩, ⟨rfl, -⟩⟩
        exact absurd rfl hxy
      · rintro hq
        exact absurd hq (Set.notMem_empty q)
    rw [hempty] at h
    exact h
  obtain ⟨βr, hβr, hybr⟩ := hray
  have hymem : y ∈ affGe ({(0:V3)} : Set V3) ({x} : Set V3) ∩
      affGe ({(0:V3)} : Set V3) ({y} : Set V3) :=
    ⟨hkMemAffGeRayIn_p35 (v := x) (z := y) (β := βr) hβr hybr,
      hkMemAffGeRayIn_p35 (v := y) (z := y) (β := (1:ℝ)) (by norm_num) (by simp)⟩
  exact hy0 (hkAffGeEmptyZero_p35 y (by rw [← h7]; exact hymem))

/-- ρ 在 V 上单射（轨道周期计数：M1g `nlCardTwoHalfCircle_p35` 同法）。 -/
private theorem hkRhoInj_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {x y : V3} (hx : x ∈ V) (hy : y ∈ V)
    (h : rhoNode1 FF x = rhoNode1 FF y) : x = y := by
  have h0V : (0:V3) ∉ V := hfanL.1.2.2.2.1
  obtain ⟨p, hp0, hper, hdis, hset, -⟩ := kchOrbitCycle_p35 (kchOrbitMapV_p35 hfanL hEE2) hx
  have hyO : y ∈ ({(rhoNode1 FF)^[k] x | k < p} : Set V3) := by rw [hset]; exact hy
  obtain ⟨m, hm, hmx⟩ := hyO
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    simpa using hmx
  · have hge : rhoNode1 FF x = (rhoNode1 FF)^[m + 1] x := by
      rw [← hmx] at h
      rw [Function.iterate_succ_apply']
      exact h
    rcases Nat.lt_or_ge (m + 1) p with hmp | hmp
    · exact absurd hge (hdis 1 (m + 1) (by omega) hmp)
    · have hm1 : m + 1 = p := by omega
      have hry : rhoNode1 FF y = (rhoNode1 FF)^[m + 1] x := by
        rw [← hmx, Function.iterate_succ_apply']
      rw [hm1, hper] at hry
      have hkit := nlLunarKitA1_p35 hfanL hEE2 hx h0V
      exact absurd (h.trans hry) hkit.1

/-- FF 的 dart 由次坐标唯一（HOL `PRE_IVS_RHO_NODE1_DETE`/`IVS_RHO_IDD`
消费面）：ρ 在 V 上单射 + kchRhoDet 直出。 -/
private theorem hkIvsDet_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {a z : V3} (hd : (z, a) ∈ FF) : ivsRhoNode1 FF a = z := by
  obtain ⟨-, hivdart, hrhoiv, hivV, -, -⟩ := lfVertKit_p35 hfanL hEE2
    (kchDartInV_p35 hfanL hd).2
  have hzy : rhoNode1 FF z = rhoNode1 FF (ivsRhoNode1 FF a) :=
    (kchRhoDet_p35 hfanL hEE2 hd).trans (kchRhoDet_p35 hfanL hEE2 hivdart).symm
  exact (hkRhoInj_p35 hfanL hEE2 (kchDartInV_p35 hfanL hd).1 hivV hzy).symm

-- ===== 件1（HOL LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI ll:4222 外壳） =====

set_option maxHeartbeats 400000 in
/-- 件1：凸局部扇 + hEE2 + 对径对 (v,w) + 第三顶点 u ∈ V ∖ {v,w} ⟹
u 处内角平角且 ρu、ιu 落 span{u, v}（轴平面系数形）。轴点情形 fan7 射线
分离杀（HOL 外壳 `v IN aff {u,0}` 案分）；离轴情形套前沿 A。 -/
theorem hkInteriorAnglePi_p35 (hOZ : hkOzqvsff_p35) {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v w u : V3} (hfan : ConvexLocalFan V E FF)
    (hEE2 : ∀ z ∈ V, (EE_p3 z E).ncard = 2)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hcol : Collinear ℝ ({(0:V3), v, w} : Set V3))
    (hu : u ∈ V) (huv : u ≠ v) (huw : u ≠ w) :
    interiorAngle1 0 FF u = Real.pi ∧
      (∃ ω s : ℝ, rhoNode1 FF u = ω • u + s • v) ∧
      (∃ ω s : ℝ, ivsRhoNode1 FF u = ω • u + s • v) := by
  have h0V : (0:V3) ∉ V := hfan.1.1.2.2.2.1
  have hv0 : v ≠ (0:V3) := fun he => h0V (by rw [← he]; exact hv)
  obtain ⟨c, hcw⟩ := (collinear3_iff_smul hv0).mp hcol
  have hcw' : w = c • v := by simp only [sub_zero] at hcw; exact hcw
  have hc0 : c < 0 := by
    by_cases h : (0:ℝ) ≤ c
    · exact (hkFan7RayKill_p35 hfan hv hw hwv (fun he => h0V (by rw [← he]; exact hw))
        ⟨c, h, hcw'⟩).elim
    · exact lt_of_not_ge h
  have hu0 : u ≠ (0:V3) := fun he => h0V (by rw [← he]; exact hu)
  by_cases hcolU : Collinear3 (0:V3) v u
  · -- 轴点情形：u 与 v 同线，fan7 射线分离杀（正/负半线两案）
    obtain ⟨t, htu⟩ := (collinear3_iff_smul hv0).mp hcolU
    have htu' : u = t • v := by simp only [sub_zero] at htu; exact htu
    by_cases ht : (0:ℝ) ≤ t
    · exact (hkFan7RayKill_p35 hfan hv hu (Ne.symm huv) hu0 ⟨t, ht, htu'⟩).elim
    · have hcne : c ≠ 0 := ne_of_lt hc0
      have hsc : (1:ℝ) / c * c = 1 := by field_simp
      have hvw : v = (1 / c) • w := by
        rw [hcw', ← mul_smul, hsc, one_smul]
      have hβ2 : (0:ℝ) ≤ t / c := by
        have hring : t / c = -t / -c := by ring
        rw [hring]
        exact div_nonneg (le_of_lt (by linarith : (0:ℝ) < -t))
          (le_of_lt (by linarith : (0:ℝ) < -c))
      have hureq : u = (t / c) • w := by
        rw [htu', hvw, ← mul_smul]
        exact congrArg (fun q : ℝ => q • w) (by ring)
      exact (hkFan7RayKill_p35 hfan hw hu (Ne.symm huw) hu0
        ⟨t / c, hβ2, hureq⟩).elim
  · exact hOZ hfan hEE2 v w u hv hw hu huv huw ⟨c, hc0, hcw'⟩ hu0 hcolU

-- ===== 件2（HOL HALF_CIRCULAR_IN_PLANE ll:4431） =====

set_option maxHeartbeats 400000 in
/-- 件2：对径轨道段平面化。b 在轴上 ⟹ 平面 aff{0,v,ρv} 含整条轴，b 免费
落平面；归纳步 = 件1 步进引擎（ρz ∈ span{z, v}）+ 轨道窗口两两相异。 -/
theorem hkHalfCircularPlane_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF) (hEE2 : ∀ z ∈ V, (EE_p3 z E).ncard = 2)
    (hv : v ∈ V) (hw : w ∈ V)
    (hstep : ∀ z ∈ V, z ≠ v → z ≠ w → ∃ ω s : ℝ, rhoNode1 FF z = ω • z + s • v)
    (n : ℕ) (hn : n < V.ncard) (hnW : (rhoNode1 FF)^[n] v = w) :
    ∀ m ≤ n, ∃ μ ν : ℝ, (rhoNode1 FF)^[m] v = μ • v + ν • rhoNode1 FF v := by
  have hfanL := hfan.1
  obtain ⟨p, hp0, hper, hdis, hset, hpV⟩ := kchOrbitCycle_p35 (kchOrbitMapV_p35 hfanL hEE2) hv
  have hnp : n < p := by rw [← hpV]; exact hn
  have hmemV : ∀ k : ℕ, k < p → (rhoNode1 FF)^[k] v ∈ V := by
    intro k hk
    rw [← hset]
    exact ⟨k, hk, rfl⟩
  intro m hm
  induction m with
  | zero => exact ⟨1, 0, by simp⟩
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · rw [show m + 1 = 1 from by omega, Function.iterate_one]
      exact ⟨0, 1, by simp⟩
    · have hmn : m < n := by omega
      have hmV : (rhoNode1 FF)^[m] v ∈ V := hmemV m (by omega)
      have hmv : (rhoNode1 FF)^[m] v ≠ v := fun he =>
        hdis 0 m hm0 (by omega) (by rw [Function.iterate_zero]; exact he.symm)
      have hmw : (rhoNode1 FF)^[m] v ≠ w := fun he =>
        hdis m n hmn hnp (he.trans hnW.symm)
      obtain ⟨ω, s, hz⟩ := hstep _ hmV hmv hmw
      obtain ⟨μ, ν, hμν⟩ := ih (Nat.le_of_succ_le hm)
      refine ⟨ω * μ + s, ω * ν, ?_⟩
      rw [Function.iterate_succ_apply', hz, hμν]
      module

-- ===== 件3（HOL LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT ll:4726 + GT100 ll:5534） =====

set_option maxHeartbeats 400000 in
/-- 件3（GT100 形）：Lunar 对径对的最小命中指标 i₀ 满足 `2 ≤ i₀ < V.ncard`
（i₀ = 1 案 = LOCAL_FAN_CHARACTER_OF_RHO_NODE2 面，kchChar 同族杀），
且中途迭代全落开锥 affGt {0, a} {ρa}（件2 平面化 + 前沿 B 单调 + 前沿 C 桥）。 -/
theorem hkHalfCircleSubsetCone_p35 (hOZ : hkOzqvsff_p35) (hMono : hkAzimMono_p35)
    (hCone : hkAzimCone_p35) {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {a b : V3} (hfan : ConvexLocalFan V E FF) (hEE2 : ∀ z ∈ V, (EE_p3 z E).ncard = 2)
    (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hcol : Collinear ℝ ({(0:V3), a, b} : Set V3)) (hL : Lunar a b V E) :
    ∃ i : ℕ, 2 ≤ i ∧ i < V.ncard ∧ (rhoNode1 FF)^[i] a = b ∧
      ∀ l : ℕ, 0 < l → l < i →
        (rhoNode1 FF)^[l] a ∈ affGt ({(0:V3), a} : Set V3) {rhoNode1 FF a} := by
  have hfanL := hfan.1
  have h0V : (0:V3) ∉ V := hfanL.1.2.2.2.1
  obtain ⟨i₀, hi₀c, hi₀W, hi₀min⟩ := nlPointPresented_p35 hfanL hEE2 ha hb
  have hkitA1 := nlLunarKitA1_p35 hfanL hEE2 ha h0V
  have hi₀2 : 2 ≤ i₀ := by
    rcases Nat.lt_trichotomy i₀ 2 with h | h | h
    · rcases Nat.eq_zero_or_pos i₀ with h0 | h0
      · rw [show i₀ = 0 from h0, Function.iterate_zero] at hi₀W
        exact absurd hi₀W hab
      · have h1 : i₀ = 1 := by omega
        rw [h1, Function.iterate_one] at hi₀W
        rw [← hi₀W] at hcol
        exact absurd hcol hkitA1.2.2
    · exact Nat.le_of_eq h.symm
    · exact Nat.le_of_lt h
  have hstep : ∀ z ∈ V, z ≠ a → z ≠ b → ∃ ω s : ℝ, rhoNode1 FF z = ω • z + s • a := by
    intro z hz hza hzb
    exact (hkInteriorAnglePi_p35 hOZ hfan hEE2 ha hb hab hcol hz hza hzb).2.1
  have hplane := hkHalfCircularPlane_p35 hfan hEE2 ha hb hstep i₀ hi₀c hi₀W
  obtain ⟨e, hmono, hpi⟩ := hMono hfan hEE2 a b ha hb hab hL hcol i₀ hi₀c hi₀W hi₀2
  have hz0 : azim (0:V3) e a ((rhoNode1 FF)^[0] a) = 0 := by
    rw [Function.iterate_zero_apply]
    exact azim_self (0:V3) e a
  refine ⟨i₀, hi₀2, hi₀c, hi₀W, ?_⟩
  intro l hl hli
  obtain ⟨μ, ν, hxcoef⟩ := hplane l (Nat.le_of_lt hli)
  have hxp : 0 < azim (0:V3) e a ((rhoNode1 FF)^[l] a) := by
    have h3 := hmono 0 l hl (Nat.le_of_lt hli)
    rwa [hz0] at h3
  have hxl : azim (0:V3) e a ((rhoNode1 FF)^[l] a) < Real.pi := by
    have h2 := hmono l i₀ hli (le_refl i₀)
    rwa [hi₀W, hpi] at h2
  have hgp : 0 < azim (0:V3) e a (rhoNode1 FF a) := by
    have h3 := hmono 0 1 (by norm_num) (by omega)
    rwa [hz0, Function.iterate_one] at h3
  have hgl : azim (0:V3) e a (rhoNode1 FF a) < Real.pi := by
    have h2 := hmono 1 i₀ (by omega) (le_refl i₀)
    rwa [Function.iterate_one, hi₀W, hpi] at h2
  exact hCone e a (rhoNode1 FF a) ((rhoNode1 FF)^[l] a) μ ν hkitA1.2.2 hxcoef hxp hxl hgp hgl

-- ===== 件5（HOL HKIRPEP ll:6027 轨道-锥两半 = NL hHK 界面逐字） =====

set_option maxHeartbeats 400000 in
/-- 件5：HKIRPEP 渲染件的 hHK 界面形（与 `nlLunarKillAt_p35`/
`nlSliceNoncollinear_p35` 的 `hHK` 逐字对齐）。i-半 = 件3 在 (a,b) 定向；
j-半 = 件3 在 (b,a) 定向 + 锥换生成元/换锚系数搬运：
ιa = ρ^[j-1] b（件由次坐标唯一）落 {0,b}-锥 ⟹ ρb 由 ιa 系数反解 ⟹
b = c•a 吸锚换位（全闭，AFF_GT 换生成元三件的逐系数替代）。 -/
theorem hkHKIRPEP_p35 (hOZ : hkOzqvsff_p35) (hMono : hkAzimMono_p35)
    (hCone : hkAzimCone_p35) {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : ConvexLocalFan V E FF) (hEE2 : ∀ z ∈ V, (EE_p3 z E).ncard = 2) :
    ∀ a b : V3, a ∈ V → b ∈ V → a ≠ b →
      Collinear ℝ ({(0:V3), a, b} : Set V3) → Lunar a b V E →
      ∃ i j : ℕ,
        2 ≤ i ∧ i < V.ncard ∧ (rhoNode1 FF)^[i] a = b ∧
        (∀ l : ℕ, 0 < l → l < i →
          (rhoNode1 FF)^[l] a ∈ affGt ({(0:V3), a} : Set V3) {rhoNode1 FF a}) ∧
        2 ≤ j ∧ j < V.ncard ∧ (rhoNode1 FF)^[j] b = a ∧
        (∀ l : ℕ, 0 < l → l < j →
          (rhoNode1 FF)^[l] b ∈ affGt ({(0:V3), a} : Set V3) {ivsRhoNode1 FF a}) := by
  intro a b ha hb hab hcol hL
  obtain ⟨i, hi2, hic, hiW, hicon⟩ :=
    hkHalfCircleSubsetCone_p35 hOZ hMono hCone hfan hEE2 ha hb hab hcol hL
  have hsubBA : ({b, a} : Set V3) ⊆ V := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h1 | h1
    · rw [h1]; exact hb
    · rw [h1]; exact ha
  have hcolBA : Collinear ℝ ({(0:V3), b, a} : Set V3) :=
    hcol.subset (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto)
  have hLBA : Lunar b a V E := ⟨hL.1, hsubBA, Ne.symm hL.2.2.1, hcolBA⟩
  obtain ⟨j, hj2, hjc, hjW, hjcon⟩ :=
    hkHalfCircleSubsetCone_p35 hOZ hMono hCone hfan hEE2 hb ha (Ne.symm hab) hcolBA hLBA
  refine ⟨i, j, hi2, hic, hiW, hicon, hj2, hjc, hjW, ?_⟩
  intro l hl hlj
  have hfanL := hfan.1
  have h0V : (0:V3) ∉ V := hfanL.1.2.2.2.1
  have ha0 : a ≠ (0:V3) := fun he => h0V (by rw [← he]; exact ha)
  have hb0 : b ≠ (0:V3) := fun he => h0V (by rw [← he]; exact hb)
  have hkitB := nlLunarKitA1_p35 hfanL hEE2 hb h0V
  -- ιa = ρ^[j-1] b（件由次坐标唯一）
  have hitV : (rhoNode1 FF)^[j - 1] b ∈ V := kchIterInV_p35 hfanL hEE2 hb (j - 1)
  have hdartJ : ((rhoNode1 FF)^[j - 1] b, (rhoNode1 FF)^[j] b) ∈ FF := by
    have hkit := (lfVertKit_p35 hfanL hEE2 hitV).1
    have heq : rhoNode1 FF ((rhoNode1 FF)^[j - 1] b) = (rhoNode1 FF)^[j] b := by
      have hexp : (rhoNode1 FF)^[j] b = (rhoNode1 FF)^[j - 1 + 1] b := by
        rw [show (j - 1) + 1 = j from by omega]
      rw [hexp, Function.iterate_succ_apply']
    rw [heq] at hkit
    exact hkit
  have hivJ : ivsRhoNode1 FF a = (rhoNode1 FF)^[j - 1] b := by
    have h1 := hkIvsDet_p35 hfanL hEE2 hdartJ
    rwa [hjW] at h1
  -- ιa ∈ {0,b}-锥（j-1 中途点）
  have himem : ivsRhoNode1 FF a ∈ affGt ({(0:V3), b} : Set V3) {rhoNode1 FF b} := by
    rw [hivJ]
    exact hjcon (j - 1) (by omega) (by omega)
  -- 系数搬运（换生成元 + 换锚，全闭）
  obtain ⟨β, δ, hβ, hxcoef⟩ :=
    nlMemAffGtPair1_p35 (v0 := (0:V3)) (v1 := b) (x := rhoNode1 FF b)
      (Ne.symm hb0) hkitB.2.1 hkitB.1 |>.mp (hjcon l hl hlj)
  obtain ⟨β₀, δ₀, hβ₀, hicoef⟩ :=
    nlMemAffGtPair1_p35 (v0 := (0:V3)) (v1 := b) (x := rhoNode1 FF b)
      (Ne.symm hb0) hkitB.2.1 hkitB.1 |>.mp himem
  have hxc : (rhoNode1 FF)^[l] b = β • rhoNode1 FF b + δ • b := by
    simpa only [sub_zero] using hxcoef
  have hic2 : ivsRhoNode1 FF a = β₀ • rhoNode1 FF b + δ₀ • b := by
    simpa only [sub_zero] using hicoef
  obtain ⟨c, hbc⟩ : ∃ c : ℝ, b = c • a := by
    obtain ⟨c, hc⟩ := (collinear3_iff_smul ha0).mp hcol
    exact ⟨c, by simpa only [sub_zero] using hc⟩
  obtain ⟨hdartA, -, hrhoiv, hivV, -, -⟩ := lfVertKit_p35 hfanL hEE2 ha
  have hkitA := nlLunarKitA1_p35 hfanL hEE2 ha h0V
  have hiva0 : ivsRhoNode1 FF a ≠ (0:V3) := fun he => h0V (by rw [← he]; exact hivV)
  have hivane : ivsRhoNode1 FF a ≠ a := by
    intro he
    rw [he] at hrhoiv
    exact hkitA.1 hrhoiv
  rw [nlMemAffGtPair1_p35 (v0 := (0:V3)) (v1 := a) (x := ivsRhoNode1 FF a)
    (Ne.symm ha0) hiva0 hivane]
  have hβ₀ne : β₀ ≠ 0 := ne_of_gt hβ₀
  have hbp : ∀ q : ℝ, (q / β₀) * β₀ = q := fun q => div_mul_cancel₀ q hβ₀ne
  have hsc2 : (β / β₀) * δ₀ * c + (δ - β * δ₀ / β₀) * c = δ * c := by
    have hX : (β / β₀) * δ₀ * c = β * δ₀ * c / β₀ := by ring
    have hY : (δ - β * δ₀ / β₀) * c = δ * c - β * δ₀ * c / β₀ := by ring
    rw [hX, hY]
    linarith
  have hcomb : ((β / β₀) * δ₀ * c) • a + ((δ - β * δ₀ / β₀) * c) • a = (δ * c) • a := by
    have h2 := congrArg (fun q : ℝ => q • a) hsc2
    rw [add_smul] at h2
    exact h2
  refine ⟨β / β₀, (δ - β * δ₀ / β₀) * c, div_pos hβ hβ₀, ?_⟩
  simp only [sub_zero]
  rw [hxc, hic2, hbc, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, hbp β, ← mul_smul,
    add_assoc, hcomb]

-- ===== 件6（public 终件） =====

set_option maxHeartbeats 400000 in
/-- 终件（public）：根五前提 + `hEE2` + HKIRPEP 链（前沿 A/B/C 输入）⟹
切片非共线全形 `∀ z ∈ {v,w}, ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t`。
= `nlSliceNoncollinear_p35`（M1g 已闭）消费本车道 `hkHKIRPEP_p35` 的 hHK
渲染件；三前沿关闭即非共线性全链闭。 -/
theorem hkSliceNoncollinearFull_p35 (hOZ : hkOzqvsff_p35) (hMono : hkAzimMono_p35)
    (hCone : hkAzimCone_p35) {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 (0:V3) z t :=
  nlSliceNoncollinear_p35 hfan hv hw hwv hsub hEE2
    (hkHKIRPEP_p35 hOZ hMono hCone hfan hEE2)

-- ===== merged block: lane W2 (续145 M1j 合并, 编排者) =====

-- ===== 车道 W2 (ejrcfjd-dw-W2-slice-w1, 2026-10-28)：W3 切片窗口槽（基/对角 dart）
-- ===== + W4 四装配前提件 + F2→hcore 桥 + 对角边 hanti NL 件 + 四 hnw 实例化。

/-- **W3 切片窗口槽·基 dart**（抽象 (a, b) 形）：半面
`HS.face (a, ρa)` = 闭合 dart `(b, a)` ∪ ρ-轨道截段（N = 首次命中 b 的
下标，F2/FR 合龙形 `hcore` 逐字）时，基 dart `(a, ρa)` 的窗口槽：
c = b、k = N+1、ρ = 原轨道前缀；`EE_p3 a (ePrime …) = {ρa, b}`；方位界 =
W1 的界限制到前缀（N < V.ncard）。 -/
theorem w3SliceBase_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {HS : Hypermap (V3 × V3)} {a b : V3} {N : ℕ}
    (hfan : ConvexLocalFan V E FF) (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {a, b} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnc : ∀ z ∈ ({a, b} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t)
    (hcore : HS.face (a, rhoNode1 FF a) = insert (b, a)
        {d : V3 × V3 | ∃ n < N, d = ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a)} ∧
      (rhoNode1 FF)^[N] a = b ∧ ∀ n < N, (rhoNode1 FF)^[n] a ≠ b) :
    W4AsmWindowSlot_p35 V (E ∪ {{a, b}}) (HS.face (a, rhoNode1 FF a))
      (a, rhoNode1 FF a) := by
  obtain ⟨hfv, hNhit, hNmin⟩ := hcore
  have hlf : LocalFan V E FF := hfan.1
  obtain ⟨A1, A2, A3, A4, A5, A6⟩ := lfVertKit_p35 hlf hEE2 ha
  obtain ⟨B1, -, -, -, -, -⟩ := lfVertKit_p35 hlf hEE2 hb
  have h0V : (0:V3) ∉ V := hlf.1.2.2.2.1
  have ha0 : a ≠ 0 := fun hc => h0V (hc ▸ ha)
  have hncA : ∀ t ∈ V, t ≠ a → ¬ Collinear3 0 a t := hnc a (by simp)
  have hiterV : ∀ m : ℕ, (rhoNode1 FF)^[m] a ∈ V := kchIterInV_p35 hlf hEE2 ha
  have hdiag : ({a, b} : Set V3) ∉ E := diagNotEdge_p35 hfan ha hb hab hsub
  have hb1 : ¬ Collinear3 0 a (rhoNode1 FF a) :=
    kchDartNonColl_p35 (V := V) (E := E) (FF := FF) hlf
      (d := (a, rhoNode1 FF a)) A1
  have hρa : rhoNode1 FF a ≠ a := by
    intro hc
    have hnc2 := kchDartNonColl_p35 (V := V) (E := E) (FF := FF) hlf
      (d := (a, rhoNode1 FF a)) A1
    rw [hc] at hnc2
    exact hnc2 (collinear3_pair_right (v0 := (0:V3)) (v1 := a) (x := a) rfl)
  have hρab : rhoNode1 FF a ≠ b := by
    intro hc
    have hE : ({a, rhoNode1 FF a} : Set V3) ∈ E := kchDartInE_p35 hlf A1
    rw [hc] at hE
    exact hdiag hE
  -- N 的界
  have hN1 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with hc | hc
    · rw [hc] at hNhit
      exact absurd (show (rhoNode1 FF)^[0] a = b from hNhit) hab
    · exact hc
  have hN2 : 2 ≤ N := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hN1) with h1 | h2
    · rw [← h1] at hNhit
      have hE : ({a, rhoNode1 FF a} : Set V3) ∈ E := kchDartInE_p35 hlf A1
      rw [show rhoNode1 FF a = (rhoNode1 FF)^[Nat.succ 0] a from rfl, hNhit] at hE
      exact absurd hE hdiag
    · exact h2
  obtain ⟨p, hp0, hpx, hdis, himg, hcard⟩ :=
    kchOrbitCycle_p35 (f := rhoNode1 FF) (kchOrbitMapV_p35 hlf hEE2) ha
  have hNp : N < p := by
    by_contra hge
    have hge := Nat.le_of_not_gt hge
    have hmod := kchPeriodMod_p35 (rhoNode1 FF) hpx N
    have hlt : N % p < N := lt_of_lt_of_le (Nat.mod_lt _ hp0) hge
    have hzmod : (rhoNode1 FF)^[N % p] a = b := by rw [← hmod]; exact hNhit
    exact hNmin (N % p) hlt hzmod
  -- 面成员
  have hBAfv : (b, a) ∈ HS.face (a, rhoNode1 FF a) := by
    rw [hfv]
    exact Set.mem_insert_iff.mpr (Or.inl rfl)
  have horbmem : ∀ n < N, ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a)
      ∈ HS.face (a, rhoNode1 FF a) := by
    intro n hn
    rw [hfv]
    refine Set.mem_insert_of_mem _ ?_
    simp only [Set.mem_setOf_eq]
    exact ⟨n, hn, rfl⟩
  -- EE 支
  have hEEp : EE_p3 a (ePrime_p3 (E ∪ {{a, b}}) (HS.face (a, rhoNode1 FF a)))
      = ({rhoNode1 FF a, b} : Set V3) := by
    have hE1 : ({a, rhoNode1 FF a} : Set V3) ∈ E := kchDartInE_p35 hlf A1
    have hE2 : ({b, a} : Set V3) ∈ (E ∪ {{a, b}} : Set (Set V3)) :=
      Set.mem_union_right E (by rw [Set.pair_comm b a]; simp)
    ext z
    have hL : z ∈ EE_p3 a (ePrime_p3 (E ∪ {{a, b}})
        (HS.face (a, rhoNode1 FF a))) ↔ z ∈ ({rhoNode1 FF a, b} : Set V3) := by
      simp only [EE_p3, Set.mem_setOf_eq]
      constructor
      · intro hz
        simp only [ePrime_p3, Set.mem_setOf_eq] at hz
        obtain ⟨x0, y0, hxy0, hE0, hd0⟩ := hz
        have hzE' : ({a, z} : Set V3) ∈ (E ∪ {{a, b}} : Set (Set V3)) := by
          rw [hxy0]; exact hE0
        have hzoE' : ({a, z} : Set V3) ∈ E ∨ ({a, z} : Set V3) ∈ {{a, b}} := hzE'
        rcases hzoE' with hE1' | hE1'
        · -- {a, z} ∈ E：z ∈ EE_p3 a E = {ρa, ιa}
          have hzE : z ∈ EE_p3 a E := hE1'
          rw [A5] at hzE
          rcases Set.mem_insert_iff.mp hzE with h' | h'
          · exact Or.inl h'   -- z = ρa ✓
          · -- z = ιa：面上 dart 两支分解排除
            exfalso
            rw [hfv] at hd0
            rcases Set.mem_insert_iff.mp hd0 with hdc | hdc
            · -- 闭合 dart (b, a)：{a, ιa} = {b, a}
              have hm21 : x0 = b := congrArg Prod.fst hdc
              have hm22 : y0 = a := congrArg Prod.snd hdc
              rw [hm21, hm22] at hxy0
              -- hxy0 : ({a, z} : Set V3) = ({b, a} : Set V3)
              rw [h'] at hxy0
              -- hxy0 : ({a, ιa} : Set V3) = ({b, a} : Set V3)
              have hmem : ivsRhoNode1 FF a ∈ ({b, a} : Set V3) := by
                rw [← hxy0]; simp
              rcases Set.mem_insert_iff.mp hmem with hq | hq
              · -- ιa = b：a = ρ ιa = ρ b ⟹ {b, ρb} = {a, b} ∈ E 矛盾
                exfalso
                have hab2 : a = rhoNode1 FF b := by rw [← A3, hq]
                have hE : ({b, rhoNode1 FF b} : Set V3) ∈ E :=
                  kchDartInE_p35 hlf B1
                rw [← hab2] at hE
                rw [Set.pair_comm b a] at hE
                exact hdiag hE
              · -- ιa = a：{a, a} = {b, a} ⟹ b = a 矛盾
                exfalso
                rw [hq] at hxy0
                have hmem2 : b ∈ ({a, a} : Set V3) := by rw [hxy0]; simp
                rcases Set.mem_insert_iff.mp hmem2 with hq2 | hq2
                · exact hab hq2.symm
                · exact hab hq2.symm
            · -- 轨道 dart：a ∈ {ρ^[m]a, ρ^[m+1]a} 的端点分析
              obtain ⟨m, hm, hm2⟩ := hdc
              have hm21 : x0 = (rhoNode1 FF)^[m] a := congrArg Prod.fst hm2
              have hm22 : y0 = (rhoNode1 FF)^[m + 1] a := congrArg Prod.snd hm2
              rw [hm21, hm22, h'] at hxy0
              -- hxy0 : ({a, ιa} : Set V3) = ({ρ^[m]a, ρ^[m+1]a} : Set V3)
              have hmem : a ∈ ({(rhoNode1 FF)^[m] a, (rhoNode1 FF)^[m + 1] a} : Set V3) := by
                rw [← hxy0]; simp
              rcases Set.mem_insert_iff.mp hmem with hq | hq
              · -- ρ^[m]a = a ⟹ m = 0 ⟹ dart = (a, ρa) ⟹ ιa ∈ {a, ρa} 矛盾
                have hm0 : m = 0 := by
                  by_contra hm0
                  exact hdis 0 m (by omega) (by omega) hq
                rw [hm0, show (rhoNode1 FF)^[0] a = a from rfl,
                    Nat.zero_add, Function.iterate_one] at hxy0
                have hmem3 : ivsRhoNode1 FF a ∈ ({a, rhoNode1 FF a} : Set V3) := by
                  rw [← hxy0]
                  simp
                rcases Set.mem_insert_iff.mp hmem3 with hq2 | hq2
                · -- ιa = a：{a, a} = {a, ρa} ⟹ ρa = a 矛盾
                  exfalso
                  rw [hq2] at hxy0
                  have hmem6 : rhoNode1 FF a ∈ ({a, rhoNode1 FF a} : Set V3) :=
                    Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
                  rw [← hxy0] at hmem6
                  rcases Set.mem_insert_iff.mp hmem6 with hq3 | hq3
                  · exact hρa hq3
                  · exact hρa hq3
                · exact A6 hq2.symm
              · -- ρ^[m+1]a = a，1 ≤ m+1 ≤ N < p，矛盾
                exact hdis 0 (m + 1) (by omega) (by omega) hq
        · -- {a, z} = {a, b}：z = b
          have hzab : ({a, z} : Set V3) = ({a, b} : Set V3) :=
            Set.mem_singleton_iff.mp hE1'
          have hzm : z ∈ ({a, b} : Set V3) := by
            rw [← hzab]
            simp
          rcases Set.mem_insert_iff.mp hzm with h' | h'
          · exfalso
            rw [h'] at hzab
            have hmem : b ∈ ({a, a} : Set V3) := by rw [hzab]; simp
            rcases Set.mem_insert_iff.mp hmem with hq | hq
            · exact hab hq.symm
            · exact hab hq.symm
          · exact Or.inr h'
      · intro hz
        rcases Set.mem_insert_iff.mp hz with h | h
        · -- z = ρa：经 dart (a, ρa) 落面
          refine ⟨a, rhoNode1 FF a, by rw [h], Set.mem_union_left _ hE1, ?_⟩
          exact horbmem 0 hN1
        · -- z = b：经闭合 dart (b, a) 落面
          refine ⟨b, a, by rw [h]; exact Set.pair_comm a b, hE2, hBAfv⟩
    exact hL
  refine ⟨b, N + 1, fun n => (rhoNode1 FF)^[n] a, hEEp, hρab, by omega, rfl,
    (by rw [show N + 1 - 1 = N from by omega]; exact hNhit), ?_, ha0, hb1, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- 覆盖
    intro z hz
    simp only [vPrime_p3, Set.mem_setOf_eq] at hz
    obtain ⟨hzV, y, hy⟩ := hz
    rw [hfv] at hy
    rcases Set.mem_insert_iff.mp hy with hc | hc
    · refine ⟨N, by omega, ?_⟩
      show (rhoNode1 FF)^[N] a = z
      rw [hNhit]
      exact (congrArg Prod.fst hc).symm
    · obtain ⟨m, hm, hm2⟩ := hc
      exact ⟨m, by omega, (congrArg Prod.fst hm2).symm⟩
  · -- 内点非共线
    intro i h0i hik
    exact hncA ((rhoNode1 FF)^[i] a) (hiterV i)
      (fun hc => hdis 0 i h0i (by omega) hc.symm)
  · -- 内点非零
    intro i h0i hik
    exact fun hc => h0V (hc ▸ hiterV i)
  · -- 内点方位界
    intro i h0i hik
    exact wSectorAt_p35 hfan hEE2 ha ((rhoNode1 FF)^[i] a) (hiterV i)
  · -- 逐 dart 支
    intro i hik
    have hxk := lfVertKit_p35 hlf hEE2 (hiterV i)
    have hdartFF : ((rhoNode1 FF)^[i] a, (rhoNode1 FF)^[i + 1] a) ∈ FF := by
      have h1 := hxk.1
      rw [show rhoNode1 FF ((rhoNode1 FF)^[i] a)
          = (rhoNode1 FF)^[i + 1] a from by
            rw [Eq.symm (Function.iterate_succ_apply' (rhoNode1 FF) i a),
              Nat.succ_eq_add_one]] at h1
      exact h1
    have hncD := kchDartNonColl_p35 hlf hdartFF
    exact ⟨hncD, wDartSector_p35 hfan hEE2 hdartFF a ha⟩
  · -- 成员
    intro j hj
    simp only [vPrime_p3, Set.mem_setOf_eq]
    refine ⟨hiterV j, ?_⟩
    rcases Nat.lt_or_ge j N with h | h
    · rw [hfv]
      exact ⟨(rhoNode1 FF)^[j + 1] a, Set.mem_insert_of_mem _ ⟨j, h, rfl⟩⟩
    · have hjN : j = N := le_antisymm (by omega) h
      rw [hjN, hNhit]
      rw [hfv]; exact ⟨a, Set.mem_insert_iff.mpr (Or.inl rfl)⟩
  · -- 步 dart
    intro i hik
    rw [hfv]
    exact Set.mem_insert_of_mem _ ⟨i, by omega, rfl⟩

set_option linter.unusedVariables false in
/-- **W3 切片窗口槽·对角 dart**（抽象 (a, b) 形）：同 `w3SliceBase_p35` 的
半面与 hcore 下，对角 dart `(b, a)` 的窗口槽：c = `ιb`（= ρ^[N-1] a，前像
唯一）、k = N+1、walk = b ↦ a ↦ ρa ↦ … ↦ ιb；`EE_p3 b (ePrime …) =
{a, ιb}`；方位界 = W2 在 b 处单调 + `azimAddTriple_p35` 做减法（θ_a =
`azim 0 b ρb a`）；逐 dart 界：i = 0 支 = `azimAxis_p35` 轴零、i = 1 支 =
`azim_self`、其余 = 原扇逐 dart 闭扇。 -/
theorem w3SliceDiag_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {HS : Hypermap (V3 × V3)} {a b : V3} {N : ℕ}
    (hfan : ConvexLocalFan V E FF) (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {a, b} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnc : ∀ z ∈ ({a, b} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t)
    (hnotcirc : ¬ Circular V E)
    (hcore : HS.face (a, rhoNode1 FF a) = insert (b, a)
        {d : V3 × V3 | ∃ n < N, d = ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a)} ∧
      (rhoNode1 FF)^[N] a = b ∧ ∀ n < N, (rhoNode1 FF)^[n] a ≠ b) :
    W4AsmWindowSlot_p35 V (E ∪ {{a, b}}) (HS.face (a, rhoNode1 FF a)) (b, a) := by
  obtain ⟨hfv, hNhit, hNmin⟩ := hcore
  have hlf : LocalFan V E FF := hfan.1
  obtain ⟨A1, -, -, -, -, -⟩ := lfVertKit_p35 hlf hEE2 ha
  obtain ⟨B1, B2, B3, B4, B5, B6⟩ := lfVertKit_p35 hlf hEE2 hb
  have h0V : (0:V3) ∉ V := hlf.1.2.2.2.1
  have ha0 : a ≠ 0 := fun hc => h0V (hc ▸ ha)
  have hb0 : b ≠ 0 := fun hc => h0V (hc ▸ hb)
  have hncB : ∀ t ∈ V, t ≠ b → ¬ Collinear3 0 b t := hnc b (by simp)
  have hiterV : ∀ m : ℕ, (rhoNode1 FF)^[m] a ∈ V := kchIterInV_p35 hlf hEE2 ha
  have hdiag : ({a, b} : Set V3) ∉ E := diagNotEdge_p35 hfan ha hb hab hsub
  have hba : ¬ Collinear3 0 b a := hncB a ha hab
  have hbrb : ¬ Collinear3 0 b (rhoNode1 FF b) :=
    kchDartNonColl_p35 (V := V) (E := E) (FF := FF) hlf
      (d := (b, rhoNode1 FF b)) B1
  have hρbb : rhoNode1 FF b ≠ b := by
    intro hc
    have hnc2 := kchDartNonColl_p35 (V := V) (E := E) (FF := FF) hlf
      (d := (b, rhoNode1 FF b)) B1
    rw [hc] at hnc2
    exact hnc2 (collinear3_pair_right (v0 := (0:V3)) (v1 := b) (x := b) rfl)
  have hρba : rhoNode1 FF b ≠ a := by
    intro hc
    have hE : ({b, rhoNode1 FF b} : Set V3) ∈ E := kchDartInE_p35 hlf B1
    rw [hc] at hE
    rw [Set.pair_comm b a] at hE
    exact hdiag hE
  have hιba : ivsRhoNode1 FF b ≠ a := by
    intro hc
    have h1 : b = rhoNode1 FF a := by rw [← hc]; exact B3.symm
    have hE : ({a, rhoNode1 FF a} : Set V3) ∈ E := kchDartInE_p35 hlf A1
    rw [← h1] at hE
    exact hdiag hE
  -- N 的界
  have hN1 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with hc | hc
    · rw [hc] at hNhit
      exact absurd (show (rhoNode1 FF)^[0] a = b from hNhit) hab
    · exact hc
  have hN2 : 2 ≤ N := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hN1) with h1 | h2
    · rw [← h1] at hNhit
      have hE : ({a, rhoNode1 FF a} : Set V3) ∈ E := kchDartInE_p35 hlf A1
      rw [show rhoNode1 FF a = (rhoNode1 FF)^[Nat.succ 0] a from rfl, hNhit] at hE
      exact absurd hE hdiag
    · exact h2
  obtain ⟨p, hp0, hpx, hdis, -, hcard⟩ :=
    kchOrbitCycle_p35 (f := rhoNode1 FF) (kchOrbitMapV_p35 hlf hEE2) ha
  have hNp : N < p := by
    by_contra hge
    have hge := Nat.le_of_not_gt hge
    have hmod := kchPeriodMod_p35 (rhoNode1 FF) hpx N
    have hlt : N % p < N := lt_of_lt_of_le (Nat.mod_lt _ hp0) hge
    have hzmod : (rhoNode1 FF)^[N % p] a = b := by rw [← hmod]; exact hNhit
    exact hNmin (N % p) hlt hzmod
  -- ιb = ρ^[N-1] a（前像唯一）
  have hpre : ivsRhoNode1 FF b = (rhoNode1 FF)^[N - 1] a := by
    have h1 : rhoNode1 FF ((rhoNode1 FF)^[N - 1] a) = b := by
      rw [(Function.iterate_succ_apply' (rhoNode1 FF) (N - 1) a).symm,
        show Nat.succ (N - 1) = N from by omega, hNhit]
    exact wRhoPreimEq_p35 hlf hEE2 B4 (hiterV (N - 1)) B3 h1
  -- a 在 b 轨道中的前像下标 m（= pB - N）
  obtain ⟨pB, hpB0, hpBx, hdisB, himgB, hcardB⟩ :=
    kchOrbitCycle_p35 (f := rhoNode1 FF) (kchOrbitMapV_p35 hlf hEE2) hb
  have hmO : a ∈ ({x_1 | ∃ n < pB, (rhoNode1 FF)^[n] b = x_1} : Set V3) := by
    rw [himgB]; exact ha
  obtain ⟨m, hm1, hma⟩ : ∃ m, m < pB ∧ (rhoNode1 FF)^[m] b = a := by
    simpa using hmO
  have hmN : m + N = pB := by
    have hma' : (rhoNode1 FF)^[m] b = a := hma
    have h1 : (rhoNode1 FF)^[N + m] b = b := by
      rw [Function.iterate_add_apply (rhoNode1 FF) N m b, hma']; exact hNhit
    have hge : pB ≤ N + m := by
      rcases Nat.lt_or_ge (N + m) pB with h | h
      · exact absurd h1 (Ne.symm (hdisB 0 (N + m) (by omega) h))
      · exact h
    have hNpB : N < pB := by
      have hpc : p = pB := hcard.symm.trans hcardB
      omega
    have hlt : N + m < 2 * pB := by omega
    have hkey : (rhoNode1 FF)^[N + m - pB] b = b :=
      kchOrbitKey_p35 (kchOrbitMapV_p35 hlf hEE2) hb hge (by rw [hpBx, h1])
    have hzero : N + m - pB = 0 := by
      by_cases hpos : 0 < N + m - pB
      · exact absurd hkey.symm (hdisB 0 (N + m - pB) hpos (by omega))
      · omega
    omega
  have hma' : (rhoNode1 FF)^[m] b = a := hma
  -- 对角方位界（W2 在 b 处单调 + azimAddTriple_p35 减法）
  have hdiagBnd : ∀ j : ℕ, 1 ≤ j → j < N →
      0 ≤ azim 0 b a ((rhoNode1 FF)^[j] a) ∧
      azim 0 b a ((rhoNode1 FF)^[j] a) ≤ Real.pi := by
    intro j hj1 hjN
    have hjz : (rhoNode1 FF)^[j] a = (rhoNode1 FF)^[m + j] b := by
      rw [Nat.add_comm m j, Function.iterate_add_apply (rhoNode1 FF) j m b, ← hma']
    have hmono := w2OrigMono_p35 hfan hEE2 hb hncB hnotcirc (i := m) (j := m + j)
      (by omega) (by rw [hcardB]; omega)
    rw [hma'] at hmono
    have hle : azim 0 b (rhoNode1 FF b) a
        ≤ azim 0 b (rhoNode1 FF b) ((rhoNode1 FF)^[j] a) := by
      rw [hjz]; exact hmono
    have hbrz : ¬ Collinear3 0 b ((rhoNode1 FF)^[j] a) :=
      hncB _ (hiterV j) (fun hc => hNmin j hjN hc)
    have hadd := azimAddTriple_p35 (x := (0:V3)) (v := b) (u := rhoNode1 FF b)
      (w1 := a) (w2 := (rhoNode1 FF)^[j] a) hb0 hbrb hba hbrz hle
    have hsec := wSectorAt_p35 hfan hEE2 hb ((rhoNode1 FF)^[j] a) (hiterV j)
    refine ⟨?_, ?_⟩
    · linarith
    · linarith [hadd, hle, hsec.1, hsec.2, azim_nonneg 0 b (rhoNode1 FF b) a]
  -- 面成员
  have hBAfv : (b, a) ∈ HS.face (a, rhoNode1 FF a) := by
    rw [hfv]
    exact Set.mem_insert_iff.mpr (Or.inl rfl)
  have horbmem : ∀ n < N, ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a)
      ∈ HS.face (a, rhoNode1 FF a) := by
    intro n hn
    rw [hfv]
    refine Set.mem_insert_of_mem _ ?_
    simp only [Set.mem_setOf_eq]
    exact ⟨n, hn, rfl⟩
  have hIbfv : (ivsRhoNode1 FF b, b) ∈ HS.face (a, rhoNode1 FF a) := by
    have hmem : ((rhoNode1 FF)^[N - 1] a, (rhoNode1 FF)^[N - 1 + 1] a)
        ∈ HS.face (a, rhoNode1 FF a) := horbmem (N - 1) (by omega)
    rw [show (N - 1) + 1 = N from by omega, ← hpre, hNhit] at hmem
    exact hmem
  -- 对角 walk
  set walkD : ℕ → V3 := fun i => if i = 0 then b else (rhoNode1 FF)^[i - 1] a
    with hwd
  have hw0 : walkD 0 = b := rfl
  have hwS : ∀ i : ℕ, walkD (i + 1) = (rhoNode1 FF)^[i] a := by
    intro i
    simp only [hwd, if_neg (Nat.succ_ne_zero i), Nat.succ_sub_one]
  have hwS0 : walkD 1 = (rhoNode1 FF)^[0] a := hwS 0
  -- EE 支
  have hEEp : EE_p3 b (ePrime_p3 (E ∪ {{a, b}}) (HS.face (a, rhoNode1 FF a)))
      = ({a, ivsRhoNode1 FF b} : Set V3) := by
    have hE2 : ({b, a} : Set V3) ∈ (E ∪ {{a, b}} : Set (Set V3)) :=
      Set.mem_union_right E (by rw [Set.pair_comm b a]; simp)
    ext z
    have hL : z ∈ EE_p3 b (ePrime_p3 (E ∪ {{a, b}})
        (HS.face (a, rhoNode1 FF a))) ↔ z ∈ ({a, ivsRhoNode1 FF b} : Set V3) := by
      simp only [EE_p3, Set.mem_setOf_eq]
      constructor
      · intro hz
        simp only [ePrime_p3, Set.mem_setOf_eq] at hz
        obtain ⟨x0, y0, hxy0, hE0, hd0⟩ := hz
        have hzE' : ({b, z} : Set V3) ∈ (E ∪ {{a, b}} : Set (Set V3)) := by
          rw [hxy0]; exact hE0
        have hzoE' : ({b, z} : Set V3) ∈ E ∨ ({b, z} : Set V3) ∈ {{a, b}} := hzE'
        rcases hzoE' with hE1' | hE1'
        · -- {b, z} ∈ E：z ∈ EE_p3 b E = {ρb, ιb}
          have hzE : z ∈ EE_p3 b E := hE1'
          rw [B5] at hzE
          rcases Set.mem_insert_iff.mp hzE with h' | h'
          · -- z = ρb：排除
            exfalso
            rw [hfv] at hd0
            rcases Set.mem_insert_iff.mp hd0 with hdc | hdc
            · -- 闭合 dart (b, a)：{b, ρb} = {b, a} ⟹ ρb ∈ {b, a} 矛盾
              have hm21 : x0 = b := congrArg Prod.fst hdc
              have hm22 : y0 = a := congrArg Prod.snd hdc
              rw [hm21, hm22, h'] at hxy0
              have hmem : rhoNode1 FF b ∈ ({b, a} : Set V3) := by
                rw [← hxy0]; simp
              rcases Set.mem_insert_iff.mp hmem with hq | hq
              · exact hρbb hq
              · exact hρba hq
            · -- 轨道 dart：{b, ρb} = {ρ^[mm]a, ρ^[mm+1]a} 双端点分析
              obtain ⟨mm, hmm, hm2⟩ := hdc
              have hm21 : x0 = (rhoNode1 FF)^[mm] a := congrArg Prod.fst hm2
              have hm22 : y0 = (rhoNode1 FF)^[mm + 1] a := congrArg Prod.snd hm2
              rw [hm21, hm22, h'] at hxy0
              have hmemB : b ∈ ({(rhoNode1 FF)^[mm] a, (rhoNode1 FF)^[mm + 1] a} : Set V3) := by
                rw [← hxy0]; simp
              rcases Set.mem_insert_iff.mp hmemB with hqB | hqB
              · exact hNmin mm hmm hqB.symm
              · -- ρ^[mm+1]a = b：mm+1 = N（否则 hNmin）
                have hmeq : mm + 1 = N := by
                  by_contra hne
                  rcases Nat.lt_or_ge (mm + 1) N with hltN | hgeN
                  · exact hNmin (mm + 1) hltN hqB.symm
                  · omega
                have hmemR : rhoNode1 FF b
                    ∈ ({(rhoNode1 FF)^[mm] a, (rhoNode1 FF)^[mm + 1] a} : Set V3) := by
                  rw [← hxy0]; simp
                rw [show mm = N - 1 from by omega, ← hpre,
                    show (N - 1) + 1 = N from by omega, hNhit] at hmemR
                rcases Set.mem_insert_iff.mp hmemR with hqR | hqR
                · exact B6 hqR
                · exact hρbb hqR
          · exact Or.inr h'   -- z = ιb ✓
        · -- {b, z} = {a, b}：z = a
          have hzab : ({b, z} : Set V3) = ({a, b} : Set V3) :=
            Set.mem_singleton_iff.mp hE1'
          have hzm : z ∈ ({a, b} : Set V3) := by
            rw [← hzab]
            simp
          rcases Set.mem_insert_iff.mp hzm with h' | h'
          · exact Or.inl h'
          · exfalso
            rw [h'] at hzab
            have hmem : a ∈ ({a, b} : Set V3) := Set.mem_insert_iff.mpr (Or.inl rfl)
            rw [← hzab] at hmem
            rcases Set.mem_insert_iff.mp hmem with hq | hq
            · exact hab hq
            · exact hab hq
      · intro hz
        rcases Set.mem_insert_iff.mp hz with h | h
        · -- z = a：经闭合 dart (b, a) 落面
          refine ⟨b, a, by rw [h], hE2, hBAfv⟩
        · -- z = ιb：经 dart (ιb, b) 落面
          refine ⟨ivsRhoNode1 FF b, b,
            by rw [h, Set.pair_comm b (ivsRhoNode1 FF b)],
            Set.mem_union_left {{a, b}} (kchDartInE_p35 hlf B2), hIbfv⟩
    exact hL
  have hNN1 : N + 1 - 1 = N := by omega
  have hNne0 : ¬(N = 0) := by omega
  have hwalkN : walkD (N + 1 - 1) = ivsRhoNode1 FF b := by
    rw [hNN1]
    simp only [hwd, if_neg hNne0]
    exact hpre.symm
  refine ⟨ivsRhoNode1 FF b, N + 1, walkD, hEEp, Ne.symm hιba, by omega, hw0,
    hwalkN, ?_, hb0, hba, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 覆盖
    intro z hz
    simp only [vPrime_p3, Set.mem_setOf_eq] at hz
    obtain ⟨hzV, y, hy⟩ := hz
    rw [hfv] at hy
    rcases Set.mem_insert_iff.mp hy with hc | hc
    · refine ⟨0, by omega, ?_⟩
      rw [hw0]
      exact (congrArg Prod.fst hc).symm
    · obtain ⟨mm, hmm, hm2⟩ := hc
      refine ⟨mm + 1, by omega, ?_⟩
      rw [hwS]
      exact (congrArg Prod.fst hm2).symm
  · -- 内点非共线
    intro i h0i hik
    rcases i with _ | i'
    · omega
    · rw [hwS]
      rcases Nat.eq_zero_or_pos i' with h0 | h0
      · rw [h0, Function.iterate_zero]
        exact hba
      · exact hncB _ (hiterV i') (fun hc => hNmin i' (by omega) hc)
  · -- 内点非零
    intro i h0i hik
    rcases i with _ | i'
    · omega
    · rw [hwS]
      rcases Nat.eq_zero_or_pos i' with h0 | h0
      · rw [h0, Function.iterate_zero]
        exact ha0
      · exact fun hc => h0V (hc ▸ hiterV i')
  · -- 内点方位界
    intro i h0i hik
    rcases i with _ | i'
    · omega
    · rw [hwS]
      rcases Nat.eq_zero_or_pos i' with h0 | h0
      · rw [h0, Function.iterate_zero]
        show 0 ≤ azim 0 b a a ∧ azim 0 b a a ≤ Real.pi
        rw [azim_self]
        exact ⟨le_refl _, le_of_lt Real.pi_pos⟩
      · exact hdiagBnd i' (by omega) (by omega)
  · -- 逐 dart 支
    intro i hik
    rcases i with _ | s
    · rw [hw0, hwS0, Function.iterate_zero]
      show ¬ Collinear3 0 b a ∧ 0 ≤ azim 0 b a b ∧ azim 0 b a b ≤ Real.pi
      have hz0 : azim 0 b a b = 0 :=
        azimAxis_p35 (collinear3_pair_right (v0 := (0:V3)) (v1 := b) (x := b) rfl)
      refine ⟨hba, ?_, ?_⟩
      · rw [hz0]
      · rw [hz0]; exact le_of_lt Real.pi_pos
    · simp only [hwS]
      have hdartFF : ((rhoNode1 FF)^[s] a, (rhoNode1 FF)^[s + 1] a) ∈ FF := by
        have h1 := (lfVertKit_p35 hlf hEE2 (hiterV s)).1
        rw [show rhoNode1 FF ((rhoNode1 FF)^[s] a)
            = (rhoNode1 FF)^[s + 1] a from by
              rw [Eq.symm (Function.iterate_succ_apply' (rhoNode1 FF) s a),
                Nat.succ_eq_add_one]] at h1
        exact h1
      have hncD := kchDartNonColl_p35 hlf hdartFF
      exact ⟨hncD, wDartSector_p35 hfan hEE2 hdartFF b hb⟩
  · -- 成员
    intro j hj
    simp only [vPrime_p3, Set.mem_setOf_eq]
    rcases j with _ | j'
    · rw [hw0]
      exact ⟨hb, a, hBAfv⟩
    · rw [hwS]
      refine ⟨hiterV j', (rhoNode1 FF)^[j' + 1] a, horbmem j' ?_⟩
      omega
  · -- 步 dart
    intro i hik
    rcases i with _ | s
    · rw [hw0, hwS0, Function.iterate_zero]
      exact hBAfv
    · simp only [hwS]
      rw [hfv]
      exact Set.mem_insert_of_mem _ ⟨s, by omega, rfl⟩

set_option linter.unusedVariables false in
/-- **W4 装配前提 hdUU**（U 面基 dart `dU := (v, ρv)`）：`EJRCFJD_W4_ASSEMBLY_NOWRAP_p35`
的 `hdUU` 槽逐字形。 -/
theorem w4SlotUU_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3) (NU : ℕ) (HS : Hypermap (V3 × V3))
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnc : ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t)
    (hcoreU : HS.face (v, rhoNode1 FF v) = insert (w, v)
        {d : V3 × V3 | ∃ n < NU, d = ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)} ∧
      (rhoNode1 FF)^[NU] v = w ∧ ∀ n < NU, (rhoNode1 FF)^[n] v ≠ w) :
    (v, rhoNode1 FF v) ∈ HS.face (v, rhoNode1 FF v) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v))
        (v, rhoNode1 FF v) := by
  obtain ⟨hfvU, hNUhit, hNUmin⟩ := hcoreU
  have hNU1 : 0 < NU := by
    rcases Nat.eq_zero_or_pos NU with hc | hc
    · rw [hc] at hNUhit
      exact absurd (show (rhoNode1 FF)^[0] v = w from hNUhit) hwv
    · exact hc
  refine ⟨?_, w3SliceBase_p35 hfan hv hw hwv hsub hEE2 hnc ⟨hfvU, hNUhit, hNUmin⟩⟩
  rw [hfvU]
  refine Set.mem_insert_of_mem _ ?_
  simp only [Set.mem_setOf_eq]
  exact ⟨0, hNU1, rfl⟩

set_option linter.unusedVariables false in
/-- **W4 装配前提 hdWU**（U 面对角 dart `dW := (w, v)`）。 -/
theorem w4SlotWU_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3) (NU : ℕ) (HS : Hypermap (V3 × V3))
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnc : ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t)
    (hnotcirc : ¬ Circular V E)
    (hcoreU : HS.face (v, rhoNode1 FF v) = insert (w, v)
        {d : V3 × V3 | ∃ n < NU, d = ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)} ∧
      (rhoNode1 FF)^[NU] v = w ∧ ∀ n < NU, (rhoNode1 FF)^[n] v ≠ w) :
    (w, v) ∈ HS.face (v, rhoNode1 FF v) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) (w, v) := by
  obtain ⟨hfvU, hNUhit, hNUmin⟩ := hcoreU
  refine ⟨?_, w3SliceDiag_p35 hfan hv hw hwv hsub hEE2 hnc hnotcirc
    ⟨hfvU, hNUhit, hNUmin⟩⟩
  rw [hfvU]; exact Set.mem_insert_iff.mpr (Or.inl rfl)

set_option linter.unusedVariables false in
/-- **W4 装配前提 hdUW**（W 面基 dart `dU' := (w, ρw)`）：换序实例化。 -/
theorem w4SlotUW_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3) (NW : ℕ) (HS : Hypermap (V3 × V3))
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnc : ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t)
    (hcoreW : HS.face (w, rhoNode1 FF w) = insert (v, w)
        {d : V3 × V3 | ∃ n < NW, d = ((rhoNode1 FF)^[n] w, (rhoNode1 FF)^[n + 1] w)} ∧
      (rhoNode1 FF)^[NW] w = v ∧ ∀ n < NW, (rhoNode1 FF)^[n] w ≠ v) :
    (w, rhoNode1 FF w) ∈ HS.face (w, rhoNode1 FF w) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w))
        (w, rhoNode1 FF w) := by
  have hnc' : ∀ z ∈ ({w, v} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t := by
    intro z hz t ht hne
    rcases Set.mem_insert_iff.mp hz with h | h
    · exact hnc z (Or.inr h) t ht hne
    · exact hnc z (Or.inl h) t ht hne
  have hsub' : ∀ x ∈ FF, affGt ({0} : Set V3) {w, v} ⊆ wedgeInFanGt_p3 x E := by
    intro x hx y hy
    rw [Set.pair_comm w v] at hy
    exact hsub x hx hy
  obtain ⟨hfvW, hNWhit, hNWmin⟩ := hcoreW
  have hNW1 : 0 < NW := by
    rcases Nat.eq_zero_or_pos NW with hc | hc
    · rw [hc] at hNWhit
      exact absurd (show (rhoNode1 FF)^[0] w = v from hNWhit) (Ne.symm hwv)
    · exact hc
  refine ⟨?_, w3SliceBase_p35 hfan hw hv (Ne.symm hwv) hsub' hEE2 hnc'
    ⟨hfvW, hNWhit, hNWmin⟩⟩
  rw [hfvW]
  refine Set.mem_insert_of_mem _ ?_
  simp only [Set.mem_setOf_eq]
  exact ⟨0, hNW1, rfl⟩

set_option linter.unusedVariables false in
/-- **W4 装配前提 hdWW**（W 面对角 dart `dW' := (v, w)`）：换序实例化。 -/
theorem w4SlotWW_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3) (NW : ℕ) (HS : Hypermap (V3 × V3))
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnc : ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t)
    (hnotcirc : ¬ Circular V E)
    (hcoreW : HS.face (w, rhoNode1 FF w) = insert (v, w)
        {d : V3 × V3 | ∃ n < NW, d = ((rhoNode1 FF)^[n] w, (rhoNode1 FF)^[n + 1] w)} ∧
      (rhoNode1 FF)^[NW] w = v ∧ ∀ n < NW, (rhoNode1 FF)^[n] w ≠ v) :
    (v, w) ∈ HS.face (w, rhoNode1 FF w) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) (v, w) := by
  have hnc' : ∀ z ∈ ({w, v} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t := by
    intro z hz t ht hne
    rcases Set.mem_insert_iff.mp hz with h | h
    · exact hnc z (Or.inr h) t ht hne
    · exact hnc z (Or.inl h) t ht hne
  have hsub' : ∀ x ∈ FF, affGt ({0} : Set V3) {w, v} ⊆ wedgeInFanGt_p3 x E := by
    intro x hx y hy
    rw [Set.pair_comm w v] at hy
    exact hsub x hx hy
  obtain ⟨hfvW, hNWhit, hNWmin⟩ := hcoreW
  refine ⟨?_, w3SliceDiag_p35 hfan hw hv (Ne.symm hwv) hsub' hEE2 hnc' hnotcirc
    ⟨hfvW, hNWhit, hNWmin⟩⟩
  rw [hfvW]; exact Set.mem_insert_iff.mpr (Or.inl rfl)

/-- **对角边 hanti NL 件**：`-s ∉ affGt {0} {s, t}`——开锥成员的严格正系数
把 t 渲染成 s 的非零实数倍（`triMemAffGt_p35` 展开 + `collinear3_iff_smul`
反向），与 `¬ Collinear3 0 s t` 矛盾。供 hnw 实例化的对角闭合边支。 -/
theorem w2NegNotAffGt_p35 {s t : V3} (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hst : s ≠ t)
    (hnc : ¬ Collinear3 0 s t) :
    (-s : V3) ∉ affGt ({(0:V3)} : Set V3) ({s, t} : Set V3) := by
  intro hmem
  obtain ⟨β, γ, hβ, hγ, hz⟩ := (triMemAffGt_p35 (v0 := (0:V3)) (x := s) (y := t)
    hs0 ht0 hst).mp hmem
  simp only [sub_zero] at hz
  -- hz : -s = β • s + γ • t
  have h2 : γ • t = (-1 - β) • s := by
    have hc3 : γ • t + ((β + 1) • s) = (0:V3) := by
      rw [add_smul, one_smul]
      calc γ • t + (β • s + s) = (β • s + γ • t) + s := by abel
        _ = (-s) + s := by rw [hz]
        _ = 0 := by abel
    have hc4 : (-1 - β) • s + (β + 1) • s = (0:V3) := by
      rw [← add_smul,
        show ((-1:ℝ) - β + (β + 1) : ℝ) = 0 from by ring, zero_smul]
    have hstep1 : γ • t = -((β + 1) • s) := eq_neg_iff_add_eq_zero.mpr hc3
    have hc5 : (β + 1) • s + ((-1 - β) • s) = (0:V3) := by
      rw [add_comm]; exact hc4
    have hstep2 : (β + 1) • s = -((-1 - β) • s) := eq_neg_iff_add_eq_zero.mpr hc5
    rw [hstep1, hstep2, neg_neg]
  have h3 : ((1:ℝ)/γ) • (γ • t) = ((1:ℝ)/γ) • ((-1 - β) • s) := by rw [h2]
  rw [smul_smul, one_div, inv_mul_cancel₀ hγ.ne', one_smul, smul_smul] at h3
  -- h3 : t = ((1/γ) * (-1 - β)) • s
  have hcol : Collinear3 0 s t :=
    (collinear3_iff_smul (v := (0:V3)) (w := s) (w1 := t) hs0).mpr
      ⟨(-1 - β) / γ, by rw [h3, sub_zero, sub_zero, inv_mul_eq_div]⟩
  exact hnc hcol

/-- **F2→hcore 桥**：`f2FaceCore_p35`（FR 面 ∃N 形）的重排——orchestrator
一行 `obtain ⟨NU, hcoreU⟩ := w2CoreOfF2_p35 hfan.1 hEE2 hv hw hwv hsub hdiag
HS hHS` 即得 W3/W4/hnw 件的 hcore 合取形。 -/
theorem w2CoreOfF2_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfanL : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hdiag : ({v, w} : Set V3) ∉ E)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS) :
    ∃ NU : ℕ, HS.face (v, rhoNode1 FF v) = insert (w, v)
        {d : V3 × V3 | ∃ n < NU, d = ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)} ∧
      (rhoNode1 FF)^[NU] v = w ∧ ∀ n < NU, (rhoNode1 FF)^[n] v ≠ w := by
  obtain ⟨N, -, hNhit, hNmin, hface⟩ :=
    f2FaceCore_p35 hfanL hEE2 hv hw hwv hsub hdiag HS hHS
  exact ⟨N, hface, hNhit, hNmin⟩

/-- **hnw 核·基 dart**（抽象 (a, b) 形）：切片窗口槽体（任意 c k ρ）+
hcore 面刻画 ⟹ hnowrap 冻结形。hanti：面 dart 两支——轨道 dart 的边 ∈ E
（`ncHantiOfNotCircular_p35`），对角闭合 dart 的边 {a, b}
（`w2NegNotAffGt_p35` 非共线排除）。 -/
theorem w2NwBase_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {HS : Hypermap (V3 × V3)} {a b : V3} {N : ℕ}
    (hfan : ConvexLocalFan V E FF) (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {a, b} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnc : ∀ z ∈ ({a, b} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t)
    (hnotcirc : ¬ Circular V E)
    (hcore : HS.face (a, rhoNode1 FF a) = insert (b, a)
        {d : V3 × V3 | ∃ n < N, d = ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a)} ∧
      (rhoNode1 FF)^[N] a = b ∧ ∀ n < N, (rhoNode1 FF)^[n] a ≠ b) :
    ∀ c : V3, ∀ k : ℕ, ∀ ρ : ℕ → V3,
      nwWindowBody_p35 V (E ∪ {{a, b}}) (HS.face (a, rhoNode1 FF a))
        (a, rhoNode1 FF a) c k ρ →
      ∀ i : ℕ, i + 1 < k →
        ¬(azim 0 a (rhoNode1 FF a) (ρ i) = Real.pi ∧
          azim 0 a (rhoNode1 FF a) (ρ (i + 1)) = 0) := by
  obtain ⟨hface, hNhit, -⟩ := hcore
  have hlf : LocalFan V E FF := hfan.1
  have h0V : (0:V3) ∉ V := hlf.1.2.2.2.1
  have ha0 : a ≠ 0 := fun hc => h0V (hc ▸ ha)
  have hb0 : b ≠ 0 := fun hc => h0V (hc ▸ hb)
  have hiterV : ∀ m : ℕ, (rhoNode1 FF)^[m] a ∈ V := kchIterInV_p35 hlf hEE2 ha
  have hncA : ¬ Collinear3 0 a b := hnc a (by simp) b hb (Ne.symm hab)
  -- 基 dart 落面需 0 < N（N = 0 与 hab 矛盾）
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with hc | hc
    · rw [hc] at hNhit
      exact absurd (show (rhoNode1 FF)^[0] a = b from hNhit) hab
    · exact hc
  have hAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{a, b}} : Set (Set V3)) :=
    crFanAug_p35 hfan ha hb hab hsub hEE2
  have hsub' : HS.face (a, rhoNode1 FF a) ⊆ dartsOfHyp_p3 (E ∪ {{a, b}}) V := by
    intro d hd
    rw [hface] at hd
    rcases Set.mem_insert_iff.mp hd with hc | hc
    · rw [hc]
      refine Set.mem_union_left _ ?_
      simp only [ordPairs_p3, Set.mem_setOf_eq]
      exact Set.mem_union_right E (Set.mem_singleton_iff.mpr (Set.pair_comm b a))
    · obtain ⟨n, hn, hdrt⟩ := hc
      rw [hdrt]
      refine Set.mem_union_left _ ?_
      simp only [ordPairs_p3, Set.mem_setOf_eq]
      refine Set.mem_union_left _ ?_
      have hxk := lfVertKit_p35 hlf hEE2 (hiterV n)
      have hdartFF : ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a) ∈ FF := by
        have h1 := hxk.1
        rw [show rhoNode1 FF ((rhoNode1 FF)^[n] a)
            = (rhoNode1 FF)^[n + 1] a from by
              rw [Eq.symm (Function.iterate_succ_apply' (rhoNode1 FF) n a),
                Nat.succ_eq_add_one]] at h1
        exact h1
      exact kchDartInE_p35 hlf hdartFF
  have hpa : (a, rhoNode1 FF a) ∈ HS.face (a, rhoNode1 FF a) := by
    rw [hface]
    refine Set.mem_insert_of_mem _ ?_
    simp only [Set.mem_setOf_eq]
    exact ⟨0, hN0, rfl⟩
  intro c k ρ hbod
  obtain ⟨hEE, hpc, hk2, hr0, hlast, hvert, hv0, hbp2, hvx, hvx0, hbnds, hdart,
    hrV, hstep⟩ := hbod
  refine nwNoWrapOfWindow_p35 (V := V) (E' := (E ∪ {{a, b}} : Set (Set V3)))
    (fv := HS.face (a, rhoNode1 FF a)) (p := (a, rhoNode1 FF a)) (c := c)
    (k := k) (ρ := ρ) hAug hsub' hpa
    ⟨hEE, hpc, hk2, hr0, hlast, hvert, hv0, hbp2, hvx, hvx0, hbnds, hdart, hrV,
      hstep⟩ ?_
  intro i hik hmem
  have hd := hstep i hik
  rw [hface] at hd
  rcases Set.mem_insert_iff.mp hd with hc | hc
  · -- 对角闭合 dart (b, a)：边 {a, b}（NL 件）
    have hfx : ρ i = b := congrArg Prod.fst hc
    have hsy : ρ (i + 1) = a := congrArg Prod.snd hc
    rw [hfx, hsy, Set.pair_comm b a] at hmem
    exact w2NegNotAffGt_p35 ha0 hb0 hab hncA hmem
  · -- 轨道 dart：边 ∈ E
    obtain ⟨n, hn, hdrt⟩ := hc
    have hfx : ρ i = (rhoNode1 FF)^[n] a := congrArg Prod.fst hdrt
    have hsy : ρ (i + 1) = (rhoNode1 FF)^[n + 1] a := congrArg Prod.snd hdrt
    rw [hfx, hsy] at hmem
    have hxk := lfVertKit_p35 hlf hEE2 (hiterV n)
    have hdartFF : ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a) ∈ FF := by
      have h1 := hxk.1
      rw [show rhoNode1 FF ((rhoNode1 FF)^[n] a)
          = (rhoNode1 FF)^[n + 1] a from by
            rw [Eq.symm (Function.iterate_succ_apply' (rhoNode1 FF) n a),
              Nat.succ_eq_add_one]] at h1
      exact h1
    exact ncHantiOfNotCircular_p35 hnotcirc ha ha0 (kchDartInE_p35 hlf hdartFF) hmem

set_option linter.unusedVariables false in
/-- **hnw 核·对角 dart**（抽象 (a, b) 形）：同 `w2NwBase_p35` 前提下，对角
dart `(b, a)` 的 hnowrap 冻结形。hanti：对角闭合 dart 的边 {b, a}
（NL 件，negated 点 = b）与轨道 dart 的边 ∈ E。 -/
theorem w2NwDiag_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {HS : Hypermap (V3 × V3)} {a b : V3} {N : ℕ}
    (hfan : ConvexLocalFan V E FF) (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {a, b} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnc : ∀ z ∈ ({a, b} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t)
    (hnotcirc : ¬ Circular V E)
    (hcore : HS.face (a, rhoNode1 FF a) = insert (b, a)
        {d : V3 × V3 | ∃ n < N, d = ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a)} ∧
      (rhoNode1 FF)^[N] a = b ∧ ∀ n < N, (rhoNode1 FF)^[n] a ≠ b) :
    ∀ c : V3, ∀ k : ℕ, ∀ ρ : ℕ → V3,
      nwWindowBody_p35 V (E ∪ {{a, b}}) (HS.face (a, rhoNode1 FF a)) (b, a) c k ρ →
      ∀ i : ℕ, i + 1 < k →
        ¬(azim 0 b a (ρ i) = Real.pi ∧ azim 0 b a (ρ (i + 1)) = 0) := by
  obtain ⟨hface, -, -⟩ := hcore
  have hlf : LocalFan V E FF := hfan.1
  have h0V : (0:V3) ∉ V := hlf.1.2.2.2.1
  have ha0 : a ≠ 0 := fun hc => h0V (hc ▸ ha)
  have hb0 : b ≠ 0 := fun hc => h0V (hc ▸ hb)
  have hiterV : ∀ m : ℕ, (rhoNode1 FF)^[m] a ∈ V := kchIterInV_p35 hlf hEE2 ha
  have hncB : ¬ Collinear3 0 b a := hnc b (by simp) a ha hab
  have hAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{a, b}} : Set (Set V3)) :=
    crFanAug_p35 hfan ha hb hab hsub hEE2
  have hsub' : HS.face (a, rhoNode1 FF a) ⊆ dartsOfHyp_p3 (E ∪ {{a, b}}) V := by
    intro d hd
    rw [hface] at hd
    rcases Set.mem_insert_iff.mp hd with hc | hc
    · rw [hc]
      refine Set.mem_union_left _ ?_
      simp only [ordPairs_p3, Set.mem_setOf_eq]
      exact Set.mem_union_right E (Set.mem_singleton_iff.mpr (Set.pair_comm b a))
    · obtain ⟨n, hn, hdrt⟩ := hc
      rw [hdrt]
      refine Set.mem_union_left _ ?_
      simp only [ordPairs_p3, Set.mem_setOf_eq]
      refine Set.mem_union_left _ ?_
      have hxk := lfVertKit_p35 hlf hEE2 (hiterV n)
      have hdartFF : ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a) ∈ FF := by
        have h1 := hxk.1
        rw [show rhoNode1 FF ((rhoNode1 FF)^[n] a)
            = (rhoNode1 FF)^[n + 1] a from by
              rw [Eq.symm (Function.iterate_succ_apply' (rhoNode1 FF) n a),
                Nat.succ_eq_add_one]] at h1
        exact h1
      exact kchDartInE_p35 hlf hdartFF
  have hpd : (b, a) ∈ HS.face (a, rhoNode1 FF a) := by
    rw [hface]
    exact Set.mem_insert_iff.mpr (Or.inl rfl)
  intro c k ρ hbod
  obtain ⟨hEE, hpc, hk2, hr0, hlast, hvert, hv0, hbp2, hvx, hvx0, hbnds, hdart,
    hrV, hstep⟩ := hbod
  refine nwNoWrapOfWindow_p35 (V := V) (E' := (E ∪ {{a, b}} : Set (Set V3)))
    (fv := HS.face (a, rhoNode1 FF a)) (p := (b, a)) (c := c) (k := k) (ρ := ρ)
    hAug hsub' hpd
    ⟨hEE, hpc, hk2, hr0, hlast, hvert, hv0, hbp2, hvx, hvx0, hbnds, hdart, hrV,
      hstep⟩ ?_
  intro i hik hmem
  have hd := hstep i hik
  rw [hface] at hd
  rcases Set.mem_insert_iff.mp hd with hc | hc
  · -- 对角闭合 dart (b, a)：边 {b, a}（NL 件，negated = b）
    have hfx : ρ i = b := congrArg Prod.fst hc
    have hsy : ρ (i + 1) = a := congrArg Prod.snd hc
    rw [hfx, hsy] at hmem
    exact w2NegNotAffGt_p35 hb0 ha0 (Ne.symm hab) hncB hmem
  · -- 轨道 dart：边 ∈ E
    obtain ⟨n, hn, hdrt⟩ := hc
    have hfx : ρ i = (rhoNode1 FF)^[n] a := congrArg Prod.fst hdrt
    have hsy : ρ (i + 1) = (rhoNode1 FF)^[n + 1] a := congrArg Prod.snd hdrt
    rw [hfx, hsy] at hmem
    have hxk := lfVertKit_p35 hlf hEE2 (hiterV n)
    have hdartFF : ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a) ∈ FF := by
      have h1 := hxk.1
      rw [show rhoNode1 FF ((rhoNode1 FF)^[n] a)
          = (rhoNode1 FF)^[n + 1] a from by
            rw [Eq.symm (Function.iterate_succ_apply' (rhoNode1 FF) n a),
              Nat.succ_eq_add_one]] at h1
      exact h1
    exact ncHantiOfNotCircular_p35 hnotcirc hb hb0 (kchDartInE_p35 hlf hdartFF) hmem

/-- **hnw 实例 hdUU**（U 面基 dart `dU := (v, ρv)`）：装配 `hnwUU` 槽逐字形。 -/
theorem w2NwUU_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3) (NU : ℕ) (HS : Hypermap (V3 × V3))
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnc : ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t)
    (hnotcirc : ¬ Circular V E)
    (hcoreU : HS.face (v, rhoNode1 FF v) = insert (w, v)
        {d : V3 × V3 | ∃ n < NU, d = ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)} ∧
      (rhoNode1 FF)^[NU] v = w ∧ ∀ n < NU, (rhoNode1 FF)^[n] v ≠ w) :
    ∀ c : V3, ∀ k : ℕ, ∀ ρ : ℕ → V3,
      nwWindowBody_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v))
        (v, rhoNode1 FF v) c k ρ →
      ∀ i : ℕ, i + 1 < k →
        ¬(azim 0 (v, rhoNode1 FF v).1 (v, rhoNode1 FF v).2 (ρ i) = Real.pi ∧
          azim 0 (v, rhoNode1 FF v).1 (v, rhoNode1 FF v).2 (ρ (i + 1)) = 0) :=
  w2NwBase_p35 hfan hv hw hwv hsub hEE2 hnc hnotcirc hcoreU

/-- **hnw 实例 hdWU**（U 面对角 dart `dW := (w, v)`）：装配 `hnwWU` 槽逐字形。 -/
theorem w2NwWU_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3) (NU : ℕ) (HS : Hypermap (V3 × V3))
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnc : ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t)
    (hnotcirc : ¬ Circular V E)
    (hcoreU : HS.face (v, rhoNode1 FF v) = insert (w, v)
        {d : V3 × V3 | ∃ n < NU, d = ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)} ∧
      (rhoNode1 FF)^[NU] v = w ∧ ∀ n < NU, (rhoNode1 FF)^[n] v ≠ w) :
    ∀ c : V3, ∀ k : ℕ, ∀ ρ : ℕ → V3,
      nwWindowBody_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) (w, v) c k ρ →
      ∀ i : ℕ, i + 1 < k →
        ¬(azim 0 (w, v).1 (w, v).2 (ρ i) = Real.pi ∧
          azim 0 (w, v).1 (w, v).2 (ρ (i + 1)) = 0) :=
  w2NwDiag_p35 hfan hv hw hwv hsub hEE2 hnc hnotcirc hcoreU

/-- **hnw 实例 hdUW**（W 面基 dart `dU' := (w, ρw)`）：换序实例化。 -/
theorem w2NwUW_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3) (NW : ℕ) (HS : Hypermap (V3 × V3))
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnc : ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t)
    (hnotcirc : ¬ Circular V E)
    (hcoreW : HS.face (w, rhoNode1 FF w) = insert (v, w)
        {d : V3 × V3 | ∃ n < NW, d = ((rhoNode1 FF)^[n] w, (rhoNode1 FF)^[n + 1] w)} ∧
      (rhoNode1 FF)^[NW] w = v ∧ ∀ n < NW, (rhoNode1 FF)^[n] w ≠ v) :
    ∀ c : V3, ∀ k : ℕ, ∀ ρ : ℕ → V3,
      nwWindowBody_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w))
        (w, rhoNode1 FF w) c k ρ →
      ∀ i : ℕ, i + 1 < k →
        ¬(azim 0 (w, rhoNode1 FF w).1 (w, rhoNode1 FF w).2 (ρ i) = Real.pi ∧
          azim 0 (w, rhoNode1 FF w).1 (w, rhoNode1 FF w).2 (ρ (i + 1)) = 0) := by
  have hnc' : ∀ z ∈ ({w, v} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t := by
    intro z hz t ht hne
    rcases Set.mem_insert_iff.mp hz with h | h
    · exact hnc z (Or.inr h) t ht hne
    · exact hnc z (Or.inl h) t ht hne
  have hsub' : ∀ x ∈ FF, affGt ({0} : Set V3) {w, v} ⊆ wedgeInFanGt_p3 x E := by
    intro x hx y hy
    rw [Set.pair_comm w v] at hy
    exact hsub x hx hy
  exact w2NwBase_p35 hfan hw hv (Ne.symm hwv) hsub' hEE2 hnc' hnotcirc hcoreW

/-- **hnw 实例 hdWW**（W 面对角 dart `dW' := (v, w)`）：换序实例化。 -/
theorem w2NwWW_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3) (NW : ℕ) (HS : Hypermap (V3 × V3))
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnc : ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t)
    (hnotcirc : ¬ Circular V E)
    (hcoreW : HS.face (w, rhoNode1 FF w) = insert (v, w)
        {d : V3 × V3 | ∃ n < NW, d = ((rhoNode1 FF)^[n] w, (rhoNode1 FF)^[n + 1] w)} ∧
      (rhoNode1 FF)^[NW] w = v ∧ ∀ n < NW, (rhoNode1 FF)^[n] w ≠ v) :
    ∀ c : V3, ∀ k : ℕ, ∀ ρ : ℕ → V3,
      nwWindowBody_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) (v, w) c k ρ →
      ∀ i : ℕ, i + 1 < k →
        ¬(azim 0 (v, w).1 (v, w).2 (ρ i) = Real.pi ∧
          azim 0 (v, w).1 (v, w).2 (ρ (i + 1)) = 0) := by
  have hnc' : ∀ z ∈ ({w, v} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t := by
    intro z hz t ht hne
    rcases Set.mem_insert_iff.mp hz with h | h
    · exact hnc z (Or.inr h) t ht hne
    · exact hnc z (Or.inl h) t ht hne
  have hsub' : ∀ x ∈ FF, affGt ({0} : Set V3) {w, v} ⊆ wedgeInFanGt_p3 x E := by
    intro x hx y hy
    rw [Set.pair_comm w v] at hy
    exact hsub x hx hy
  exact w2NwDiag_p35 hfan hw hv (Ne.symm hwv) hsub' hEE2 hnc' hnotcirc hcoreW

-- DISCHARGES（车道 W2，2026-10-28）：
-- W3 `w3SliceBase_p35` / `w3SliceDiag_p35`（切片窗口槽，抽象 (a,b) 形，W 前沿
--   草稿 652 行闭出：hzab/Or.inr、hIbfv ←hpre+hNhit、hqB.symm、hmemR 四步 rw、
--   hρbb/hρba 分支、hzab-b 分支、ιb-落面 pair_comm、hNU1/hNW1 界、kchOrbitKey 桥）；
-- W4 `w4SlotUU_p35` / `w4SlotWU_p35` / `w4SlotUW_p35` / `w4SlotWW_p35`
--   （四装配前提逐字形，dart 已钉死）；
-- 桥 `w2CoreOfF2_p35`（f2FaceCore_p35 ∃N 形 → hcore 合取形）；
-- NL `w2NegNotAffGt_p35`（对角边 hanti：-s ∉ affGt {0} {s,t}）；
-- hnw `w2NwBase_p35` / `w2NwDiag_p35`（抽象核）+ `w2NwUU/WU/UW/WW_p35`
--   （四装配 hnw 槽逐字形：nwNoWrapOfWindow_p35 + 切片窗口体 + 两支 hanti）。

-- ===== merged block: lane HK2 (续146 M1k 合并, 编排者) =====

-- ===== merged block: lane HK2 (ejrcfjd-dw-HK2-front-w1, 三前沿闭) =====

end Kepler.Text
