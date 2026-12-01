import Kepler.Text.TameLp
import Kepler.Nli.Kc.AzimBridge

/-!
  Kepler/Nli/KcArithKit — lane `kc-arithkit-batch0-w1`（2026-12-01，Batch 0）。

  Kc `ineq_table`（HOL `KCBLRQC.vhl:637-662` 的 20 条原子引理）的 Lean 助件层
  + 24 条 `LP_DATA_ARITH` 行的参数化装配模板（`KCBLRQC.vhl:741-878` 的
  `get_b_tame_ineq` 线性和，逐行系数见
  `~/c17_backup/lane_snapshots/kc-tame-ineq-recon-w1/logs/lp_data_analysis.txt`）。

  **定位**：纯新增 kit，零接线。不替换 `NliKcblrqcSplit.lean` / `Nli.lean`
  的任何债务陈述；24 条模板的输出形与 `NliKcblrqcSplit` 对应声明一致（Batch
  1/2 照 `WIRING.md` 接线即可）。

  ## 原子层（20 条 `ineq_table` 项）

  定义（忠实镜像 HOL `a_azim`/`a_tau`，`KCBLRQC.vhl:21-29`）：
  - `kcAzim3/4/5`、`kcTau3/4/5` = node 上按 face 基数分层的 dart 集上的
    `azimDart` / `tauVEF∘face` **均值**（分母 = 该 dart 集的 `ncard`）。
  - 类型方程 `typeOfNode = (p,q,r)` 经树内 `NODE_TYPE_lemma`（Part01:909）+
    `JGTDEBU4` 化为 dart 集基数 = p/q/r；经 `ncard_mul_mean` 得
    `p·ā = Σ`（HOL `a_sum_mul` 同职）。

  | `ineq_table` 键 | Lean | 状态 |
  |---|---|---|
  | `anglesum_lo` | `kcAnglesumLo` | 证（`anglesum_eq` + π 界） |
  | `anglesum_hi` | `kcAnglesumHi` | 证 |
  | `tausum` | `kcTausum` | 证（dart→face 单射和转写 + face 分层分割） |
  | `tausum_tri` | `kcTausumTri` | 证（同上单分层） |
  | `tausum_hi` | `kcTausumHi` | 条件证：`LpTau`（HOL `lp_tau`）→ `≤ 1.541`；`lpTau_of_tame9a` 给 Tame9a 供给桥 |
  | `azimp_lo` | 行模板假设 | 机器 `5735387903`（`nliKcblrqcAzimTriLo` 仍 sorry） |
  | `azimp_hi` | `kcAzim3_hi` | 证（`kcAzimTriHi` 已闭，5490182221） |
  | `azimq_lo` | `kcAzim4_lo` | 证（`kcAzimNontri` 已闭，2570626711） |
  | `azimr_lo` | `kcAzim5_lo` | 证（同上；r>0 支） |
  | `azimq_hi` | `kcAzim4_hi` | 证（`FullySurrounded` → 均值 ≤ 3.141593） |
  | `azimr_hi` | `kcAzim5_hi` | 证（同上；lp_data 未消费） |
  | `taup_lo` | `kcTau3_nonneg` | 证（`ineq_tau3_tauVEF_std`） |
  | `tauq_lo` | `kcTau4_lo` | 证（`ineq_tau4_tauVEF_std`，需 q>0） |
  | `taur_lo` | `kcTau5_lo_of_tame9a` | 条件证：`Tame9a` 假设（上游 `fully_surrounded_perimeter_bound` 在库 sorry）；行模板中作显式假设 |
  | `case50` | 行模板假设 | 机器 `4652969746 1/2` |
  | `p1`/`p2`/`p3` | 行模板假设 | 机器 `3296257235`/`8519146937`/`4667071578` |
  | `q3`/`q4` | 行模板假设 | `3287695934` + `quad_nonlinear_v10` / `3862621143 side` |

  行模板共 24 条（17 条 r=0 + 6 条 r>0 `False` + 1 条 `(5,0,1)` 三角和），
  每条 = 该行 `get_b_tame_ineq` 的精确有理线性组合（系数逐字照
  `KCBLRQC.vhl:689-738`），组合的末步 `linarith` 只做纯算术。

  信任：零 `axiom` / `sorry` / `admit` / `native_decide`；代表性定理
  `#print axioms` = `[propext, Classical.choice, Quot.sound]`。
-/

set_option autoImplicit false

namespace Kepler.Nli.KcArithKit

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

noncomputable section

/-! ## 1. `setSum` 通用助件（有限和 / 均值） -/

/-- 有限集逐点下界 ⟹ `c * ncard ≤ setSum`（HOL `SUM_BOUND_GEN` 下界形）。 -/
theorem setSum_ge_const_mul {α : Type*} {s : Set α} {f : α → ℝ} (c : ℝ)
    (hs : s.Finite) (h : ∀ x ∈ s, c ≤ f x) : c * (s.ncard : ℝ) ≤ setSum s f := by
  rw [setSum, dif_pos hs, Set.ncard_eq_toFinset_card s hs]
  have h1 : ∑ x ∈ hs.toFinset, (c : ℝ) ≤ ∑ x ∈ hs.toFinset, f x :=
    Finset.sum_le_sum fun x hx => h x ((Set.Finite.mem_toFinset hs).mp hx)
  have h2 : ∑ x ∈ hs.toFinset, (c : ℝ) = c * (hs.toFinset.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rwa [h2] at h1

/-- 有限集逐点上界 ⟹ `setSum ≤ c * ncard`。 -/
theorem setSum_le_const_mul {α : Type*} {s : Set α} {f : α → ℝ} (c : ℝ)
    (hs : s.Finite) (h : ∀ x ∈ s, f x ≤ c) : setSum s f ≤ c * (s.ncard : ℝ) := by
  rw [setSum, dif_pos hs, Set.ncard_eq_toFinset_card s hs]
  have h1 : ∑ x ∈ hs.toFinset, f x ≤ ∑ x ∈ hs.toFinset, (c : ℝ) :=
    Finset.sum_le_sum fun x hx => h x ((Set.Finite.mem_toFinset hs).mp hx)
  have h2 : ∑ x ∈ hs.toFinset, (c : ℝ) = c * (hs.toFinset.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rwa [h2] at h1

/-- 有限集上 `setSum` 非负（逐点非负）。 -/
theorem setSum_nonneg {α : Type*} {s : Set α} {f : α → ℝ}
    (hs : s.Finite) (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ setSum s f := by
  rw [setSum, dif_pos hs]
  exact Finset.sum_nonneg fun x hx => h x ((Set.Finite.mem_toFinset hs).mp hx)

/-- 子集 + 逐点非负 ⟹ `setSum` 单调（HOL `SUM_SUBSET_SIMPLE` 形）。 -/
theorem setSum_le_setSum_of_subset {α : Type*} {s t : Set α} {f : α → ℝ}
    (hsub : t ⊆ s) (hs : s.Finite) (h : ∀ x ∈ s, 0 ≤ f x) : setSum t f ≤ setSum s f := by
  have ht : t.Finite := hs.subset hsub
  rw [setSum, dif_pos ht, setSum, dif_pos hs]
  have hst : ht.toFinset ⊆ hs.toFinset := fun x hx =>
    (Set.Finite.mem_toFinset hs).mpr (hsub ((Set.Finite.mem_toFinset ht).mp hx))
  exact Finset.sum_le_sum_of_subset_of_nonneg hst fun x hx _ =>
    h x ((Set.Finite.mem_toFinset hs).mp hx)

/-- HOL `a_sum_mul`（`KCBLRQC.vhl:32`）：`ncard s * (sum s f / ncard s) = sum s f`。 -/
theorem ncard_mul_mean {α : Type*} (s : Set α) (f : α → ℝ) (hs : s.Finite) :
    (s.ncard : ℝ) * (setSum s f / (s.ncard : ℝ)) = setSum s f := by
  by_cases h0 : s.ncard = 0
  · have hempty : s = ∅ := (Set.ncard_eq_zero hs).mp h0
    subst hempty
    simp [setSum]
  · have hn : (s.ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    exact mul_div_cancel₀ _ hn

/-- 均值下界（分母非零版）。 -/
theorem mean_ge_of_forall {α : Type*} {s : Set α} {f : α → ℝ} {c : ℝ}
    (hs : s.Finite) (hns : s.ncard ≠ 0) (h : ∀ x ∈ s, c ≤ f x) :
    c ≤ setSum s f / (s.ncard : ℝ) := by
  have hle := setSum_ge_const_mul c hs h
  have hn : (0:ℝ) < (s.ncard : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hns
  rw [le_div_iff₀ hn]
  exact hle

/-- 均值非负（分母可为 0）。 -/
theorem mean_nonneg {α : Type*} {s : Set α} {f : α → ℝ}
    (hs : s.Finite) (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ setSum s f / (s.ncard : ℝ) :=
  div_nonneg (setSum_nonneg hs h) (Nat.cast_nonneg _)

/-- 均值上界（分母可为 0，常数非负）。 -/
theorem mean_le_of_forall {α : Type*} {s : Set α} {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hs : s.Finite) (h : ∀ x ∈ s, f x ≤ c) :
    setSum s f / (s.ncard : ℝ) ≤ c := by
  by_cases h0 : s.ncard = 0
  · rw [h0, Nat.cast_zero, div_zero]; exact hc
  · have hle := setSum_le_const_mul c hs h
    have hn : (0:ℝ) < (s.ncard : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_iff₀ hn]
    exact hle

/-- 单射像上的和转写：`Σ_{x∈s} w(fx) = Σ_{y∈f''s} w y`。 -/
theorem setSum_image_of_injOn {α β : Type*} [DecidableEq β] {s : Set α} (f : α → β)
    {w : β → ℝ} (hs : s.Finite) (hinj : Set.InjOn f s) :
    setSum s (fun x => w (f x)) = setSum (f '' s) w := by
  have hfin : (f '' s).Finite := hs.image f
  rw [setSum, dif_pos hs, setSum, dif_pos hfin, hs.toFinset_image f hfin]
  exact (Finset.sum_image (f := w) (g := f) (s := hs.toFinset) fun x hx y hy hxy =>
    hinj ((Set.Finite.mem_toFinset hs).mp hx) ((Set.Finite.mem_toFinset hs).mp hy) hxy).symm

/-! ## 2. node 的 face 基数分层 dart 集与均值定义 -/

/-- 三角面 dart 集（HOL `{y | y IN node H d /\ CARD (face H y) = 3}`）。 -/
abbrev triDarts {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) : Set α :=
  {y | y ∈ H.node d ∧ (H.face y).ncard = 3}

/-- 四边形面 dart 集。 -/
abbrev quadDarts {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) : Set α :=
  {y | y ∈ H.node d ∧ (H.face y).ncard = 4}

/-- 例外面（card ≥ 5）dart 集。 -/
abbrev excDarts {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) : Set α :=
  {y | y ∈ H.node d ∧ 5 ≤ (H.face y).ncard}

/-- Kc 的 `hypermap_of_fan (V,ESTD V)`（= `hypermapOfFanTl` 重标版）。 -/
abbrev kcH (V : Set V3) (hfan : FAN 0 V (ESTD V)) : Hypermap (V3 × V3) :=
  hypermapOfFanTl V (ESTD V) hfan

/-- HOL `a_azim (=3)`：三角 dart 集上的 `azimDart` 均值。 -/
noncomputable def kcAzim3 (V : Set V3) (hfan : FAN 0 V (ESTD V)) (d : V3 × V3) : ℝ :=
  setSum (triDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y) /
    ((triDarts (kcH V hfan) d).ncard : ℝ)

/-- HOL `a_azim (=4)`。 -/
noncomputable def kcAzim4 (V : Set V3) (hfan : FAN 0 V (ESTD V)) (d : V3 × V3) : ℝ :=
  setSum (quadDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y) /
    ((quadDarts (kcH V hfan) d).ncard : ℝ)

/-- HOL `a_azim (<= 5)`。 -/
noncomputable def kcAzim5 (V : Set V3) (hfan : FAN 0 V (ESTD V)) (d : V3 × V3) : ℝ :=
  setSum (excDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y) /
    ((excDarts (kcH V hfan) d).ncard : ℝ)

/-- HOL `a_tau (=3)`：三角 dart 集上的 `tauVEF∘face` 均值。 -/
noncomputable def kcTau3 (V : Set V3) (hfan : FAN 0 V (ESTD V)) (d : V3 × V3) : ℝ :=
  setSum (triDarts (kcH V hfan) d)
      (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) /
    ((triDarts (kcH V hfan) d).ncard : ℝ)

/-- HOL `a_tau (=4)`。 -/
noncomputable def kcTau4 (V : Set V3) (hfan : FAN 0 V (ESTD V)) (d : V3 × V3) : ℝ :=
  setSum (quadDarts (kcH V hfan) d)
      (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) /
    ((quadDarts (kcH V hfan) d).ncard : ℝ)

/-- HOL `a_tau (<= 5)`。 -/
noncomputable def kcTau5 (V : Set V3) (hfan : FAN 0 V (ESTD V)) (d : V3 × V3) : ℝ :=
  setSum (excDarts (kcH V hfan) d)
      (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) /
    ((excDarts (kcH V hfan) d).ncard : ℝ)

/-! ## 3. dart 集基础事实（有限性 / 分割 / 单射和转写） -/

section DartFacts

variable {α : Type*} [DecidableEq α]

/-- node 轨道有限。 -/
theorem node_finite (H : Hypermap α) (d : α) : (H.node d).Finite :=
  orbitMap_finite H.nodeMap_permutes d

/-- `y ∈ node d` 且 `d ∈ darts` ⟹ `y ∈ darts`（`NODE_SUBSET_DART_OF_FAN` 形）。 -/
theorem node_mem_darts (H : Hypermap α) {d y : α}
    (hd : d ∈ H.darts) (hy : y ∈ H.node d) : y ∈ H.darts :=
  H.node_subset_darts hd hy

theorem triDarts_finite (H : Hypermap α) (d : α) : (triDarts H d).Finite :=
  (node_finite H d).subset fun _ hy => hy.1

theorem quadDarts_finite (H : Hypermap α) (d : α) : (quadDarts H d).Finite :=
  (node_finite H d).subset fun _ hy => hy.1

theorem excDarts_finite (H : Hypermap α) (d : α) : (excDarts H d).Finite :=
  (node_finite H d).subset fun _ hy => hy.1

/-- face 在 node 上单射（`SIMPLE_HYPERMAP_IMP_FACE_INJ`）⟹ dart 集的像和转写。 -/
theorem setSum_dartClass_eq_faceClass (H : Hypermap α) (hs : H.Simple) {d : α}
    (hd : d ∈ H.darts) (P : ℕ → Prop) (w : Set α → ℝ) :
    setSum {y | y ∈ H.node d ∧ P (H.face y).ncard} (fun y => w (H.face y))
      = setSum {f | f ∈ setOfFaceMeetingNode H d ∧ P f.ncard} w := by
  have hinj : Set.InjOn (fun y => H.face y) (H.node d) := faceInjOn_of_node hs d hd
  have heq : (fun y => H.face y) '' {y | y ∈ H.node d ∧ P (H.face y).ncard}
      = {f | f ∈ setOfFaceMeetingNode H d ∧ P f.ncard} := by
    ext f
    constructor
    · rintro ⟨y, ⟨hyn, hp⟩, rfl⟩
      exact ⟨⟨y, H.node_subset_darts (x := d) hd hyn, rfl, hyn⟩, hp⟩
    · rintro ⟨⟨y, -, rfl, hyn⟩, hp⟩
      exact ⟨y, ⟨hyn, hp⟩, rfl⟩
  have hsfin : ({y | y ∈ H.node d ∧ P (H.face y).ncard} : Set α).Finite :=
    (node_finite H d).subset fun _ hy => hy.1
  rw [← heq]
  exact setSum_image_of_injOn (fun y => H.face y) hsfin
    (hinj.mono fun _ hy => hy.1)

/-- node 按 face 基数分层（所有面 card ≥ 3 时）。 -/
theorem node_eq_classes (H : Hypermap α) (d : α)
    (hcard3 : ∀ y ∈ H.node d, 3 ≤ (H.face y).ncard) :
    H.node d = triDarts H d ∪ (quadDarts H d ∪ excDarts H d) := by
  ext y
  simp only [triDarts, quadDarts, excDarts, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · intro hy
    have h3 := hcard3 y hy
    by_cases hc3 : (H.face y).ncard = 3
    · exact Or.inl ⟨hy, hc3⟩
    by_cases hc4 : (H.face y).ncard = 4
    · exact Or.inr (Or.inl ⟨hy, hc4⟩)
    · exact Or.inr (Or.inr ⟨hy, by omega⟩)
  · rintro (⟨hy, -⟩ | ⟨hy, -⟩ | ⟨hy, -⟩) <;> exact hy

/-- face-meeting 面按基数分层（所有面 card ≥ 3 时）。 -/
theorem faceMeeting_eq_classes (H : Hypermap α) (d : α)
    (hcard3 : ∀ y ∈ H.node d, 3 ≤ (H.face y).ncard) :
    setOfFaceMeetingNode H d
      = {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 3}
        ∪ ({f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 4}
          ∪ {f | f ∈ setOfFaceMeetingNode H d ∧ 5 ≤ f.ncard}) := by
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_union]
  constructor
  · intro hf
    obtain ⟨y, hy, hfeq, hyn⟩ := hf
    have hf' : f ∈ setOfFaceMeetingNode H d := ⟨y, hy, hfeq, hyn⟩
    have h3 : 3 ≤ f.ncard := hfeq ▸ hcard3 y hyn
    by_cases hc3 : f.ncard = 3
    · exact Or.inl ⟨hf', hc3⟩
    by_cases hc4 : f.ncard = 4
    · exact Or.inr (Or.inl ⟨hf', hc4⟩)
    · exact Or.inr (Or.inr ⟨hf', by omega⟩)
  · rintro (⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩) <;> exact hf

end DartFacts

/-! ## 4. 类型方程 → dart 集基数桥 -/

/-- `d ∈ dart_of_fan` ⟹ `d ∈ H.darts`（孤立点 `(v,v)` 支被 `Contravening` 的
surrounded 合取排除）。 -/
theorem dartOfFan_mem_darts (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V)) :
    d ∈ (kcH V hfan).darts := by
  rw [dartOfFan] at hd
  rcases hd with h | h
  · simp only [Set.mem_setOf_eq] at h
    obtain ⟨hdd, hv, hempty⟩ := h
    exfalso
    have hmem : (d.1, d.1) ∈ dartOfFan V (ESTD V) := by
      show (d.1, d.1) ∈ ({d : V3 × V3 | d.1 = d.2 ∧ d.1 ∈ V ∧
        setOfEdge d.1 V (ESTD V) = ∅} ∪ dart1OfFan V (ESTD V))
      exact Or.inl ⟨rfl, hv, hempty⟩
    have hlt := hc.2.2.2.2.2.1 d.1 hv (d.1, d.1) hmem rfl
    have h2pi : azimDart V (ESTD V) (d.1, d.1) = 2 * Real.pi := by
      simp [azimDart]
    rw [h2pi] at hlt
    linarith [Real.pi_pos]
  · exact mem_dartsTl h

/-- 类型方程第一分量 = 三角 dart 集基数（`NODE_TYPE_lemma` 折算）。 -/
theorem triDarts_ncard_eq (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) :
    (triDarts (kcH V hfan) d).ncard = p := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hN := NODE_TYPE_lemma (kcH V hfan) d (JGTDEBU4 V hc hfan) hHd
  have hp : (typeOfNode (kcH V hfan) d).1 = p := by rw [htype]
  rw [← hp]
  simpa using (congrArg Prod.fst hN).symm

/-- 类型方程第二分量 = 四边形 dart 集基数。 -/
theorem quadDarts_ncard_eq (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) :
    (quadDarts (kcH V hfan) d).ncard = q := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hN := NODE_TYPE_lemma (kcH V hfan) d (JGTDEBU4 V hc hfan) hHd
  have hq : (typeOfNode (kcH V hfan) d).2.1 = q := by rw [htype]
  rw [← hq]
  simpa using (congrArg (fun t => t.2.1) hN).symm

/-- 类型方程第三分量 = 例外面 dart 集基数。 -/
theorem excDarts_ncard_eq (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) :
    (excDarts (kcH V hfan) d).ncard = r := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hN := NODE_TYPE_lemma (kcH V hfan) d (JGTDEBU4 V hc hfan) hHd
  have hr : (typeOfNode (kcH V hfan) d).2.2 = r := by rw [htype]
  rw [← hr]
  simpa using (congrArg (fun t => t.2.2) hN).symm

/-! ## 5. `ineq_table` 原子层 -/

/-- node 上所有面 card ≥ 3（`Contravening` => surrounded => 边数 ≥ 3）。 -/
theorem face_card_ge_three (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) :
    ∀ y ∈ (kcH V hfan).node d, 3 ≤ ((kcH V hfan).face y).ncard := by
  intro y hy
  have hcard : ∀ v ∈ V, 3 ≤ (setOfEdge v V (ESTD V)).ncard := fun v hv =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (hc.2.2.2.2.2.1 v hv)
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hyd : y ∈ (kcH V hfan).darts := node_mem_darts (kcH V hfan) hHd hy
  exact CARD_FACE_GE_3_TL hfan (dartsTl_mem hyd) hcard

/-- HOL `anglesum`（`KCBLRQC.vhl:76-88`）：`p·āaz3 + q·āaz4 + r·āaz5 = 2π`。 -/
theorem anglesum_eq (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) :
    (p : ℝ) * kcAzim3 V hfan d + (q : ℝ) * kcAzim4 V hfan d +
        (r : ℝ) * kcAzim5 V hfan d = 2 * Real.pi := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hcard3 := face_card_ge_three (V := V) (hfan := hfan) (hc := hc) (d := d) hd
  have hN3 := triDarts_ncard_eq V hfan hc hd p q r htype
  have hN4 := quadDarts_ncard_eq V hfan hc hd p q r htype
  have hN5 := excDarts_ncard_eq V hfan hc hd p q r htype
  have hf3 := triDarts_finite (kcH V hfan) d
  have hf4 := quadDarts_finite (kcH V hfan) d
  have hf5 := excDarts_finite (kcH V hfan) d
  -- 均值乘基数 = dart 集和
  have hsc3 : (p : ℝ) * kcAzim3 V hfan d
      = setSum (triDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y) := by
    rw [kcAzim3]
    simpa [hN3] using
      ncard_mul_mean (triDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y) hf3
  have hsc4 : (q : ℝ) * kcAzim4 V hfan d
      = setSum (quadDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y) := by
    rw [kcAzim4]
    simpa [hN4] using
      ncard_mul_mean (quadDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y) hf4
  have hsc5 : (r : ℝ) * kcAzim5 V hfan d
      = setSum (excDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y) := by
    rw [kcAzim5]
    simpa [hN5] using
      ncard_mul_mean (excDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y) hf5
  -- 分割 + 不交求和
  have hd34 : Disjoint (triDarts (kcH V hfan) d) (quadDarts (kcH V hfan) d) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have h := hy1.2.symm.trans hy2.2
    omega
  have hd35 : Disjoint (triDarts (kcH V hfan) d) (excDarts (kcH V hfan) d) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have h1 := hy1.2
    have h2 := hy2.2
    omega
  have hd45 : Disjoint (quadDarts (kcH V hfan) d) (excDarts (kcH V hfan) d) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have h1 := hy1.2
    have h2 := hy2.2
    omega
  have hd3_45 : Disjoint (triDarts (kcH V hfan) d)
      (quadDarts (kcH V hfan) d ∪ excDarts (kcH V hfan) d) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rcases hy2 with hy2 | hy2
    · exact (Set.disjoint_left.mp hd34) hy1 hy2
    · exact (Set.disjoint_left.mp hd35) hy1 hy2
  have hsplit : setSum (triDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y)
        + (setSum (quadDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y)
          + setSum (excDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y))
      = setSum ((kcH V hfan).node d) (fun y => azimDart V (ESTD V) y) := by
    rw [← setSum_union_disjoint hd45 hf4 hf5,
      ← setSum_union_disjoint hd3_45 hf3 (hf4.union hf5),
      ← node_eq_classes (kcH V hfan) d hcard3]
  have h2pi : setSum ((kcH V hfan).node d) (fun y => azimDart V (ESTD V) y)
      = 2 * Real.pi :=
    SUM_AZIM_DART_NODE_TL hfan (dartsTl_mem hHd)
      (hc.2.2.2.2.2.1 d.1 (dartOfFan_fst_mem hfan hd))
  calc (p : ℝ) * kcAzim3 V hfan d + (q : ℝ) * kcAzim4 V hfan d +
        (r : ℝ) * kcAzim5 V hfan d
      = setSum (triDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y)
        + (setSum (quadDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y)
          + setSum (excDarts (kcH V hfan) d) (fun y => azimDart V (ESTD V) y)) := by
        rw [hsc3, hsc4, hsc5]; ring
    _ = setSum ((kcH V hfan).node d) (fun y => azimDart V (ESTD V) y) := hsplit
    _ = 2 * Real.pi := h2pi

/-- HOL `anglesum_lo`（`:92-96`）：`6.28318 ≤ p·āaz3 + q·āaz4 + r·āaz5`。 -/
theorem kcAnglesumLo (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) :
    (6.28318 : ℝ) ≤ (p : ℝ) * kcAzim3 V hfan d + (q : ℝ) * kcAzim4 V hfan d +
      (r : ℝ) * kcAzim5 V hfan d := by
  have h := anglesum_eq V hfan hc d hd p q r htype
  have hpi : (6.28318 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_d6]
  linarith

/-- HOL `anglesum_hi`（`:98-102`）：`p·āaz3 + q·āaz4 + r·āaz5 ≤ 6.28319`。 -/
theorem kcAnglesumHi (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) :
    (p : ℝ) * kcAzim3 V hfan d + (q : ℝ) * kcAzim4 V hfan d +
        (r : ℝ) * kcAzim5 V hfan d ≤ (6.28319 : ℝ) := by
  have h := anglesum_eq V hfan hc d hd p q r htype
  have hpi : 2 * Real.pi < (6.28319 : ℝ) := by linarith [Real.pi_lt_d6]
  linarith

/-- HOL `tausum_eq`（`:104-131`）：`p·āτ3 + q·āτ4 + r·āτ5 = Σ face-meeting τ`。 -/
theorem kcTausum (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) :
    (p : ℝ) * kcTau3 V hfan d + (q : ℝ) * kcTau4 V hfan d +
        (r : ℝ) * kcTau5 V hfan d
      = setSum (setOfFaceMeetingNode (kcH V hfan) d)
          (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hsimple : (kcH V hfan).Simple := JGTDEBU4 V hc hfan
  have hcard3 := face_card_ge_three (V := V) (hfan := hfan) (hc := hc) (d := d) hd
  have hN3 := triDarts_ncard_eq V hfan hc hd p q r htype
  have hN4 := quadDarts_ncard_eq V hfan hc hd p q r htype
  have hN5 := excDarts_ncard_eq V hfan hc hd p q r htype
  have hf3 := triDarts_finite (kcH V hfan) d
  have hf4 := quadDarts_finite (kcH V hfan) d
  have hf5 := excDarts_finite (kcH V hfan) d
  -- 均值乘基数 = dart 集和
  have hsc3 : (p : ℝ) * kcTau3 V hfan d
      = setSum (triDarts (kcH V hfan) d)
          (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) := by
    rw [kcTau3]
    simpa [hN3] using ncard_mul_mean (triDarts (kcH V hfan) d)
      (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) hf3
  have hsc4 : (q : ℝ) * kcTau4 V hfan d
      = setSum (quadDarts (kcH V hfan) d)
          (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) := by
    rw [kcTau4]
    simpa [hN4] using ncard_mul_mean (quadDarts (kcH V hfan) d)
      (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) hf4
  have hsc5 : (r : ℝ) * kcTau5 V hfan d
      = setSum (excDarts (kcH V hfan) d)
          (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) := by
    rw [kcTau5]
    simpa [hN5] using ncard_mul_mean (excDarts (kcH V hfan) d)
      (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) hf5
  -- dart 集和 → face 分层和
  have hface3 : setSum (triDarts (kcH V hfan) d)
        (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y))
      = setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 3}
          (fun f => tauVEF_p2 V (ESTD V) f) :=
    setSum_dartClass_eq_faceClass (kcH V hfan) hsimple hHd (fun n => n = 3)
      (fun f => tauVEF_p2 V (ESTD V) f)
  have hface4 : setSum (quadDarts (kcH V hfan) d)
        (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y))
      = setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 4}
          (fun f => tauVEF_p2 V (ESTD V) f) :=
    setSum_dartClass_eq_faceClass (kcH V hfan) hsimple hHd (fun n => n = 4)
      (fun f => tauVEF_p2 V (ESTD V) f)
  have hface5 : setSum (excDarts (kcH V hfan) d)
        (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y))
      = setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ 5 ≤ f.ncard}
          (fun f => tauVEF_p2 V (ESTD V) f) :=
    setSum_dartClass_eq_faceClass (kcH V hfan) hsimple hHd (fun n => 5 ≤ n)
      (fun f => tauVEF_p2 V (ESTD V) f)
  -- face-meeting 分割
  have hd34 : Disjoint {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 3}
      {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 4} := by
    rw [Set.disjoint_left]
    intro f h1 h2
    have := h1.2.symm.trans h2.2
    omega
  have hd35 : Disjoint {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 3}
      {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ 5 ≤ f.ncard} := by
    rw [Set.disjoint_left]
    intro f h1 h2
    have h1c := h1.2
    have h2c := h2.2
    omega
  have hd45 : Disjoint {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 4}
      {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ 5 ≤ f.ncard} := by
    rw [Set.disjoint_left]
    intro f h1 h2
    have h1c := h1.2
    have h2c := h2.2
    omega
  have hd3_45 : Disjoint {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 3}
      ({f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 4}
        ∪ {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ 5 ≤ f.ncard}) := by
    rw [Set.disjoint_left]
    intro f h1 h2
    rcases h2 with h2 | h2
    · exact (Set.disjoint_left.mp hd34) h1 h2
    · exact (Set.disjoint_left.mp hd35) h1 h2
  have hFMfin : (setOfFaceMeetingNode (kcH V hfan) d).Finite :=
    (kcH V hfan).faceSet_finite.subset fun f hf => by
      obtain ⟨y, hy, rfl, -⟩ := hf
      exact ⟨y, hy, rfl⟩
  have hc3fin : ({f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 3} :
      Set (Set (V3 × V3))).Finite := hFMfin.subset fun f hf => hf.1
  have hc4fin : ({f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 4} :
      Set (Set (V3 × V3))).Finite := hFMfin.subset fun f hf => hf.1
  have hc5fin : ({f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ 5 ≤ f.ncard} :
      Set (Set (V3 × V3))).Finite := hFMfin.subset fun f hf => hf.1
  have hsplit : setSum (setOfFaceMeetingNode (kcH V hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f)
      = setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 3}
          (fun f => tauVEF_p2 V (ESTD V) f)
        + (setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 4}
            (fun f => tauVEF_p2 V (ESTD V) f)
          + setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ 5 ≤ f.ncard}
              (fun f => tauVEF_p2 V (ESTD V) f)) := by
    conv_lhs => rw [faceMeeting_eq_classes (kcH V hfan) d hcard3]
    rw [setSum_union_disjoint hd3_45 hc3fin (hc4fin.union hc5fin),
      setSum_union_disjoint hd45 hc4fin hc5fin]
  calc (p : ℝ) * kcTau3 V hfan d + (q : ℝ) * kcTau4 V hfan d +
        (r : ℝ) * kcTau5 V hfan d
      = setSum (triDarts (kcH V hfan) d)
          (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y))
        + (setSum (quadDarts (kcH V hfan) d)
            (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y))
          + setSum (excDarts (kcH V hfan) d)
              (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y))) := by
        rw [hsc3, hsc4, hsc5]; ring
    _ = setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 3}
          (fun f => tauVEF_p2 V (ESTD V) f)
        + (setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 4}
            (fun f => tauVEF_p2 V (ESTD V) f)
          + setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ 5 ≤ f.ncard}
              (fun f => tauVEF_p2 V (ESTD V) f)) := by
        rw [hface3, hface4, hface5]
    _ = setSum (setOfFaceMeetingNode (kcH V hfan) d)
          (fun f => tauVEF_p2 V (ESTD V) f) := hsplit.symm

/-- HOL `tausum_triangles`（`:133-153`）：`p·āτ3 = Σ_{card=3} τ`。 -/
theorem kcTausumTri (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) :
    (p : ℝ) * kcTau3 V hfan d
      = setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 3}
          (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hsimple : (kcH V hfan).Simple := JGTDEBU4 V hc hfan
  have hN3 := triDarts_ncard_eq V hfan hc hd p q r htype
  have hf3 := triDarts_finite (kcH V hfan) d
  have hsc3 : (p : ℝ) * kcTau3 V hfan d
      = setSum (triDarts (kcH V hfan) d)
          (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) := by
    rw [kcTau3]
    simpa [hN3] using ncard_mul_mean (triDarts (kcH V hfan) d)
      (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) hf3
  rw [hsc3]
  exact setSum_dartClass_eq_faceClass (kcH V hfan) hsimple hHd (fun n => n = 3)
    (fun f => tauVEF_p2 V (ESTD V) f)

/-- HOL `lp_tau`（`lp_ineqs_proofs.vhl:25`）：face 集上 tauVEF 非负。 -/
def LpTau (V : Set V3) (hfan : FAN 0 V (ESTD V)) : Prop :=
  ∀ f ∈ (kcH V hfan).faceSet, 0 ≤ tauVEF_p2 V (ESTD V) f

/-- HOL `tausum_upper_bound`（`:159-175`）：`Σ face-meeting τ ≤ 1.541`（经
`LpTau` —— HOL 的 `contravening_lp_tau` 在本树未移植，作显式前提）。 -/
theorem kcTausumHi (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hlp : LpTau V hfan) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) :
    setSum (setOfFaceMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f)
      ≤ 1.541 := by
  have hsub : setOfFaceMeetingNode (kcH V hfan) d ⊆ (kcH V hfan).faceSet := by
    intro f hf
    obtain ⟨y, hy, rfl, -⟩ := hf
    exact ⟨y, hy, rfl⟩
  have hmono := setSum_le_setSum_of_subset hsub (kcH V hfan).faceSet_finite hlp
  have hupper := sum_tauVEF_upper_bound V (ESTD V) hfan
    (contravening_lp_fan_of_fan V hfan hc).2.1 (le_of_lt hc.2.2.1)
  have h4pi : 4 * Real.pi - 20 * sol0 < (1.541 : ℝ) := by
    simpa [tgt] using four_pi_sub_20_sol0_lt_tgt
  linarith

/-- `lp_tau` 的 `Tame9a` 供给桥（HOL `tame_9a` ⇒ face 上 τ ≥ 0；`ineq_tauK` 枚举）。 -/
theorem lpTau_of_tame9a (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hmain : lp_main_estimate) (h9a : Tame9a (kcH V hfan)) : LpTau V hfan := by
  intro f hf
  obtain ⟨y, hy, hfeq⟩ := hf
  rw [← hfeq]
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan_of_fan V hfan hc
  obtain ⟨h3, h6⟩ := h9a y hy
  by_cases hc3 : ((kcH V hfan).face y).ncard = 3
  · exact ineq_tau3_tauVEF_std V hlpfan hmain.2.1 y
      (Set.mem_setOf_eq.mpr ⟨hy, hc3⟩)
  by_cases hc4 : ((kcH V hfan).face y).ncard = 4
  · exact le_trans (by norm_num) (ineq_tau4_tauVEF_std V hlpfan hmain.1 y
      (Set.mem_setOf_eq.mpr ⟨hy, hc4⟩))
  by_cases hc5 : ((kcH V hfan).face y).ncard = 5
  · exact le_trans (by norm_num) (ineq_tau5_tauVEF_std V hlpfan hmain.1 y
      (Set.mem_setOf_eq.mpr ⟨hy, hc5⟩))
  · have hc6 : ((kcH V hfan).face y).ncard = 6 := by omega
    exact le_trans (by norm_num) (ineq_tau6_tauVEF_std V hlpfan hmain.1 y
      (Set.mem_setOf_eq.mpr ⟨hy, hc6⟩))

/-- HOL `taup_lo`（`:377-388`）：`0 ≤ āτ3`。 -/
theorem kcTau3_nonneg (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hmain : lp_main_estimate) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) :
    0 ≤ kcTau3 V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  rw [kcTau3]
  refine mean_nonneg (triDarts_finite (kcH V hfan) d) ?_
  intro y hy
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan_of_fan V hfan hc
  exact ineq_tau3_tauVEF_std V hlpfan hmain.2.1 y
    (Set.mem_setOf_eq.mpr ⟨node_mem_darts (kcH V hfan) hHd hy.1, hy.2⟩)

/-- HOL `tauq_lo`（`:390-405`）：`0.206 ≤ āτ4`（q > 0）。 -/
theorem kcTau4_lo (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hmain : lp_main_estimate) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (p q r : ℕ) (htype : typeOfNode (kcH V hfan) d = (p, q, r)) (hq : 0 < q) :
    (0.206 : ℝ) ≤ kcTau4 V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hN4 := quadDarts_ncard_eq V hfan hc hd p q r htype
  have hns : (quadDarts (kcH V hfan) d).ncard ≠ 0 := by rw [hN4]; omega
  rw [kcTau4]
  refine mean_ge_of_forall (quadDarts_finite (kcH V hfan) d) hns ?_
  intro y hy
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan_of_fan V hfan hc
  exact ineq_tau4_tauVEF_std V hlpfan hmain.1 y
    (Set.mem_setOf_eq.mpr ⟨node_mem_darts (kcH V hfan) hHd hy.1, hy.2⟩)

/-- HOL `taur_lo`（`:407-432`）：`0.4819 ≤ āτ5`（r > 0；消费 `Tame9a`
—— `CRTTXAT` 上游 `fully_surrounded_perimeter_bound` 在库 sorry，故以
`Tame9a` 显式供给）。 -/
theorem kcTau5_lo_of_tame9a (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (hmain : lp_main_estimate) (h9a : Tame9a (kcH V hfan))
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) (hr : 0 < r) :
    (0.4819 : ℝ) ≤ kcTau5 V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hN5 := excDarts_ncard_eq V hfan hc hd p q r htype
  have hns : (excDarts (kcH V hfan) d).ncard ≠ 0 := by rw [hN5]; omega
  rw [kcTau5]
  refine mean_ge_of_forall (excDarts_finite (kcH V hfan) d) hns ?_
  intro y hy
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan_of_fan V hfan hc
  obtain ⟨-, h6⟩ := h9a y (node_mem_darts (kcH V hfan) hHd hy.1)
  have h5 : ((kcH V hfan).face y).ncard = 5 ∨
      ((kcH V hfan).face y).ncard = 6 := by
    have h5' := hy.2
    omega
  rcases h5 with h5 | h5
  · exact ineq_tau5_tauVEF_std V hlpfan hmain.1 y
      (Set.mem_setOf_eq.mpr ⟨node_mem_darts (kcH V hfan) hHd hy.1, h5⟩)
  · exact le_trans (by norm_num) (ineq_tau6_tauVEF_std V hlpfan hmain.1 y
      (Set.mem_setOf_eq.mpr ⟨node_mem_darts (kcH V hfan) hHd hy.1, h5⟩))

/-- HOL `azimp_hi`（`:235-255`）：`āaz3 ≤ 1.9`（`kcAzimTriHi` 已闭）。 -/
theorem kcAzim3_hi (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) :
    kcAzim3 V hfan d ≤ 1.9 := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  rw [kcAzim3]
  refine mean_le_of_forall (c := 1.9) (by norm_num)
    (triDarts_finite (kcH V hfan) d) ?_
  intro y hy
  have hyd : y ∈ dartOfFan V (ESTD V) :=
    Set.mem_union_right _ (dartsTl_mem (node_mem_darts (kcH V hfan) hHd hy.1))
  exact le_trans (le_of_lt (Kepler.Nli.Kc.kcAzimTriHi V hfan y hc hyd hy.2))
    (by norm_num)

/-- HOL `azimq_lo`（`:269-296`）：`1.15 ≤ āaz4`（q > 0；`kcAzimNontri` 已闭）。 -/
theorem kcAzim4_lo (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) (hq : 0 < q) :
    (1.15 : ℝ) ≤ kcAzim4 V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hN4 := quadDarts_ncard_eq V hfan hc hd p q r htype
  have hns : (quadDarts (kcH V hfan) d).ncard ≠ 0 := by rw [hN4]; omega
  rw [kcAzim4]
  refine mean_ge_of_forall (quadDarts_finite (kcH V hfan) d) hns ?_
  intro y hy
  have hyd : y ∈ dartOfFan V (ESTD V) :=
    Set.mem_union_right _ (dartsTl_mem (node_mem_darts (kcH V hfan) hHd hy.1))
  exact le_of_lt (Kepler.Nli.Kc.kcAzimNontri V hfan y hc hyd
    (by
      have h4 : ((hypermapOfFanTl V (ESTD V) hfan).face y).ncard = 4 := hy.2
      omega))

/-- HOL `azimr_lo`（`:298-323`）：`1.15 ≤ āaz5`（r > 0；`kcAzimNontri` 已闭）。 -/
theorem kcAzim5_lo (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) (hr : 0 < r) :
    (1.15 : ℝ) ≤ kcAzim5 V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hN5 := excDarts_ncard_eq V hfan hc hd p q r htype
  have hns : (excDarts (kcH V hfan) d).ncard ≠ 0 := by rw [hN5]; omega
  rw [kcAzim5]
  refine mean_ge_of_forall (excDarts_finite (kcH V hfan) d) hns ?_
  intro y hy
  have hyd : y ∈ dartOfFan V (ESTD V) :=
    Set.mem_union_right _ (dartsTl_mem (node_mem_darts (kcH V hfan) hHd hy.1))
  exact le_of_lt (Kepler.Nli.Kc.kcAzimNontri V hfan y hc hyd
    (by
      have h5 : 5 ≤ ((hypermapOfFanTl V (ESTD V) hfan).face y).ncard := hy.2
      omega))

/-- HOL `azimq_hi_approx`（`:345-347`）：`āaz4 ≤ 3.141593`（`FullySurrounded`）。 -/
theorem kcAzim4_hi (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) :
    kcAzim4 V hfan d ≤ 3.141593 := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hfs : FullySurrounded V (ESTD V) := (contravening_lp_fan_of_fan V hfan hc).2.1
  rw [kcAzim4]
  refine le_trans (mean_le_of_forall (c := Real.pi) (le_of_lt Real.pi_pos)
    (quadDarts_finite (kcH V hfan) d) ?_) (by linarith [Real.pi_lt_d6])
  intro y hy
  have hyd : y ∈ dartOfFan V (ESTD V) :=
    Set.mem_union_right _ (dartsTl_mem (node_mem_darts (kcH V hfan) hHd hy.1))
  exact le_of_lt (hfs y hyd)

/-- HOL `azimr_hi`（`:349-363`）：`āaz5 ≤ 3.141593`（lp_data 未消费）。 -/
theorem kcAzim5_hi (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) :
    kcAzim5 V hfan d ≤ 3.141593 := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hfs : FullySurrounded V (ESTD V) := (contravening_lp_fan_of_fan V hfan hc).2.1
  rw [kcAzim5]
  refine le_trans (mean_le_of_forall (c := Real.pi) (le_of_lt Real.pi_pos)
    (excDarts_finite (kcH V hfan) d) ?_) (by linarith [Real.pi_lt_d6])
  intro y hy
  have hyd : y ∈ dartOfFan V (ESTD V) :=
    Set.mem_union_right _ (dartsTl_mem (node_mem_darts (kcH V hfan) hHd hy.1))
  exact le_of_lt (hfs y hyd)

/-- HOL `aux_ineq`（`KCBLRQC.vhl:497-518`）折算：card 分层 dart 集 `s` 上逐 dart
`0 ≤ τ(face y) + a·azim y + b` ⟹ 均值组合非负
（`0 ≤ T/n + a·(A/n) + b`）。机器原子 `p1/p2/p3/case50/q3/q4`（以及任何同形
未来证书）从逐 dart 区间不等式接到均值假设的**接线桥**：
`p1` = (a=0.626, b=-0.77)，`p2` = (a=-0.259, b=0.32)，`p3` = (a=-0.507, b=0.724)，
`case50` = (a=0, b=-0.04)，`q3` = (a=0.7573, b=-1.433)，`q4` = (a=-0.453, b=0.777)。 -/
theorem mean_combo_of_forall (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (s : Set (V3 × V3)) (a b : ℝ) (hs : s.Finite) (hns : s.ncard ≠ 0)
    (h : ∀ y ∈ s, 0 ≤ tauVEF_p2 V (ESTD V) ((kcH V hfan).face y) +
      a * azimDart V (ESTD V) y + b) :
    0 ≤ setSum s (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) /
          (s.ncard : ℝ)
        + a * (setSum s (fun y => azimDart V (ESTD V) y) / (s.ncard : ℝ)) + b := by
  have hn : (0:ℝ) < (s.ncard : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hns
  have hsum : setSum s (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y) +
        a * azimDart V (ESTD V) y + b)
      = setSum s (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y))
        + a * setSum s (fun y => azimDart V (ESTD V) y) + b * (s.ncard : ℝ) := by
    simp only [setSum, dif_pos hs]
    rw [Set.ncard_eq_toFinset_card s hs, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hb : ∑ x ∈ hs.toFinset, b = b * (hs.toFinset.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hb]
  have hnonneg : 0 ≤ setSum s (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y) +
      a * azimDart V (ESTD V) y + b) := setSum_nonneg hs h
  rw [hsum] at hnonneg
  have heq : setSum s (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) /
          (s.ncard : ℝ)
        + a * (setSum s (fun y => azimDart V (ESTD V) y) / (s.ncard : ℝ)) + b
      = (setSum s (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y))
        + a * setSum s (fun y => azimDart V (ESTD V) y) + b * (s.ncard : ℝ)) /
          (s.ncard : ℝ) := by
    field_simp
  rw [heq]
  exact div_nonneg hnonneg hn.le

end

/-! ## 6. 24 行参数化装配模板

  每条定理 = 该行 `get_b_tame_ineq` 的精确线性组合（`KCBLRQC.vhl:689-738`
  的系数逐字照抄），输入 = 尚未落库的机器证书原子假设，输出 = 该行目标
  （与 `NliKcblrqcSplit` 对应声明同形；本 kit 不替换该文件）。 -/

/-- 行 `(4,0,0)`：`0.259·anglesum_lo + 4·p2 − tausum`；`bTame 4 0 = 0.347 ≤ Στ`。 -/
theorem kcRowR0_4_0 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (4, 0, 0))
    (hP2 : (-0.32 : ℝ) ≤ kcTau3 V hfan d - 0.259 * kcAzim3 V hfan d) :
    bTame 4 0 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumLo V hfan hc d hd 4 0 0 htype
  have htau := kcTausum V hfan hc d hd 4 0 0 htype
  norm_num at hang htau
  have hb : bTame 4 0 = (0.347 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(5,0,0)`：`case50 − tausum`；`bTame 5 0 = 0.04 ≤ Στ`。 -/
theorem kcRowR0_5_0 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (5, 0, 0))
    (hCase50 : (0.04 : ℝ) ≤ 5 * kcTau3 V hfan d) :
    bTame 5 0 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have htau := kcTausum V hfan hc d hd 5 0 0 htype
  norm_num at htau
  have hb : bTame 5 0 = (0.04 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(6,0,0)`：`0.626·anglesum_hi + 6·p1 − tausum`。 -/
theorem kcRowR0_6_0 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (6, 0, 0))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d) :
    bTame 6 0 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 6 0 0 htype
  have htau := kcTausum V hfan hc d hd 6 0 0 htype
  norm_num at hang htau
  have hb : bTame 6 0 = (0.686 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(7,0,0)`：`0.626·anglesum_hi + 7·p1 − tausum`。 -/
theorem kcRowR0_7_0 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (7, 0, 0))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d) :
    bTame 7 0 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 7 0 0 htype
  have htau := kcTausum V hfan hc d hd 7 0 0 htype
  norm_num at hang htau
  have hb : bTame 7 0 = (1.450 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(0,4,0)`：`0.7573·anglesum_hi + 4·q3 − tausum`。 -/
theorem kcRowR0_0_4 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (0, 4, 0))
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d) :
    bTame 0 4 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 0 4 0 htype
  have htau := kcTausum V hfan hc d hd 0 4 0 htype
  norm_num at hang htau
  have hb : bTame 0 4 = (0.97 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(0,5,0)`：`0.7573·anglesum_hi + 5·q3 − tausum`。 -/
theorem kcRowR0_0_5 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (0, 5, 0))
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d) :
    bTame 0 5 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 0 5 0 htype
  have htau := kcTausum V hfan hc d hd 0 5 0 htype
  norm_num at hang htau
  have hb : bTame 0 5 = (1.541 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(4,1,0)`：`0.626·anglesum_hi + 4·p1 + 0.8266·q3 + 0.1734·tauq_lo
+ 1.582e-5·azimq_lo − tausum`。 -/
theorem kcRowR0_4_1 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (4, 1, 0))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d) :
    bTame 4 1 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 4 1 0 htype
  have htau := kcTausum V hfan hc d hd 4 1 0 htype
  norm_num at hang htau
  have htq := kcTau4_lo V hfan hc hmain d hd 4 1 0 htype (by norm_num)
  have haq := kcAzim4_lo V hfan hc d hd 4 1 0 htype (by norm_num)
  have hb : bTame 4 1 = (0.366 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(5,1,0)`：`0.626·anglesum_hi + 5·p1 + 0.8266·q3 + 0.1734·tauq_lo
+ 1.582e-5·azimq_lo − tausum`。 -/
theorem kcRowR0_5_1 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (5, 1, 0))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d) :
    bTame 5 1 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 5 1 0 htype
  have htau := kcTausum V hfan hc d hd 5 1 0 htype
  norm_num at hang htau
  have htq := kcTau4_lo V hfan hc hmain d hd 5 1 0 htype (by norm_num)
  have haq := kcAzim4_lo V hfan hc d hd 5 1 0 htype (by norm_num)
  have hb : bTame 5 1 = (1.136 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(3,2,0)`：`0.626·anglesum_hi + 3·p1 + 1.6532·q3 + 0.3468·tauq_lo
+ 3.164e-5·azimq_lo − tausum`。 -/
theorem kcRowR0_3_2 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (3, 2, 0))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d) :
    bTame 3 2 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 3 2 0 htype
  have htau := kcTausum V hfan hc d hd 3 2 0 htype
  norm_num at hang htau
  have htq := kcTau4_lo V hfan hc hmain d hd 3 2 0 htype (by norm_num)
  have haq := kcAzim4_lo V hfan hc d hd 3 2 0 htype (by norm_num)
  have hb : bTame 3 2 = (0.817 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(2,3,0)`：`0.7573·anglesum_hi + 2·p1 + 3·q3 + 0.2626·azimp_lo − tausum`。 -/
theorem kcRowR0_2_3 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (2, 3, 0))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d)
    (hAzPlo : (0.852 : ℝ) ≤ kcAzim3 V hfan d) :
    bTame 2 3 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 2 3 0 htype
  have htau := kcTausum V hfan hc d hd 2 3 0 htype
  norm_num at hang htau
  have hb : bTame 2 3 = (1.2851 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(1,4,0)`：`0.7573·anglesum_hi + 1·p1 + 4·q3 + 0.1313·azimp_lo − tausum`。 -/
theorem kcRowR0_1_4 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (1, 4, 0))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d)
    (hAzPlo : (0.852 : ℝ) ≤ kcAzim3 V hfan d) :
    bTame 1 4 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 1 4 0 htype
  have htau := kcTausum V hfan hc d hd 1 4 0 htype
  norm_num at hang htau
  have hb : bTame 1 4 = (1.541 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(3,3,0)`：`0.7573·anglesum_hi + 3·p1 + 3·q3 + 0.3939·azimp_lo − tausum`。 -/
theorem kcRowR0_3_3 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (3, 3, 0))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d)
    (hAzPlo : (0.852 : ℝ) ≤ kcAzim3 V hfan d) :
    bTame 3 3 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 3 3 0 htype
  have htau := kcTausum V hfan hc d hd 3 3 0 htype
  norm_num at hang htau
  have hb : bTame 3 3 = (1.541 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(4,2,0)`：`0.7573·anglesum_hi + 4·p1 + 2·q3 + 0.5252·azimp_lo − tausum`。 -/
theorem kcRowR0_4_2 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (4, 2, 0))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d)
    (hAzPlo : (0.852 : ℝ) ≤ kcAzim3 V hfan d) :
    bTame 4 2 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 4 2 0 htype
  have htau := kcTausum V hfan hc d hd 4 2 0 htype
  norm_num at hang htau
  have hb : bTame 4 2 = (1.541 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(6,1,0)`：`0.7573·anglesum_hi + 6·p1 + 1·q3 + 0.7878·azimp_lo − tausum`。 -/
theorem kcRowR0_6_1 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (6, 1, 0))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d)
    (hAzPlo : (0.852 : ℝ) ≤ kcAzim3 V hfan d) :
    bTame 6 1 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 6 1 0 htype
  have htau := kcTausum V hfan hc d hd 6 1 0 htype
  norm_num at hang htau
  have hb : bTame 6 1 = (1.541 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(3,1,0)`：`0.259·anglesum_lo + 3·p2 + 0.572·q4 + 0.428·tauq_lo
+ 1.16e-4·azimq_lo − tausum`。 -/
theorem kcRowR0_3_1 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (3, 1, 0))
    (hP2 : (-0.32 : ℝ) ≤ kcTau3 V hfan d - 0.259 * kcAzim3 V hfan d)
    (hQ4 : (-0.777 : ℝ) ≤ kcTau4 V hfan d - 0.453 * kcAzim4 V hfan d) :
    bTame 3 1 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumLo V hfan hc d hd 3 1 0 htype
  have htau := kcTausum V hfan hc d hd 3 1 0 htype
  norm_num at hang htau
  have htq := kcTau4_lo V hfan hc hmain d hd 3 1 0 htype (by norm_num)
  have haq := kcAzim4_lo V hfan hc d hd 3 1 0 htype (by norm_num)
  have hb : bTame 3 1 = (0.311 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(2,1,0)`：`0.453·anglesum_lo + 0.435·p2 + 1.565·p3 + 1·q4
+ 1.2e-4·azimp_lo − tausum`。 -/
theorem kcRowR0_2_1 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (2, 1, 0))
    (hP2 : (-0.32 : ℝ) ≤ kcTau3 V hfan d - 0.259 * kcAzim3 V hfan d)
    (hP3 : (-0.724 : ℝ) ≤ kcTau3 V hfan d - 0.507 * kcAzim3 V hfan d)
    (hQ4 : (-0.777 : ℝ) ≤ kcTau4 V hfan d - 0.453 * kcAzim4 V hfan d)
    (hAzPlo : (0.852 : ℝ) ≤ kcAzim3 V hfan d) :
    bTame 2 1 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumLo V hfan hc d hd 2 1 0 htype
  have htau := kcTausum V hfan hc d hd 2 1 0 htype
  norm_num at hang htau
  have hb : bTame 2 1 = (0.797 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `(1,2,0)`：`0.453·anglesum_lo + 0.218·p2 + 0.782·p3 + 2·q4
+ 6.4e-5·azimp_hi − tausum`。 -/
theorem kcRowR0_1_2 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (1, 2, 0))
    (hP2 : (-0.32 : ℝ) ≤ kcTau3 V hfan d - 0.259 * kcAzim3 V hfan d)
    (hP3 : (-0.724 : ℝ) ≤ kcTau3 V hfan d - 0.507 * kcAzim3 V hfan d)
    (hQ4 : (-0.777 : ℝ) ≤ kcTau4 V hfan d - 0.453 * kcAzim4 V hfan d) :
    bTame 1 2 ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumLo V hfan hc d hd 1 2 0 htype
  have htau := kcTausum V hfan hc d hd 1 2 0 htype
  norm_num at hang htau
  have haphi := kcAzim3_hi V hfan hc d hd
  have hb : bTame 1 2 = (0.656 : ℝ) := by norm_num [bTame, tgt]
  rw [hb]
  linarith

/-- 行 `False (3,0,3)`：`0.626·anglesum_hi + 3·p1 + 1.878·azimr_lo
+ 3·taur_lo + tausum_hi − tausum` ⇒ `False`。 -/
theorem kcRowFalse_3_0_3 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (3, 0, 3))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hTauR : (0.4819 : ℝ) ≤ kcTau5 V hfan d)
    (hTauHi : setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) ≤ 1.541) : False := by
  have hang := kcAnglesumHi V hfan hc d hd 3 0 3 htype
  have htau := kcTausum V hfan hc d hd 3 0 3 htype
  norm_num at hang htau
  have har := kcAzim5_lo V hfan hc d hd 3 0 3 htype (by norm_num)
  linarith

/-- 行 `False (4,0,2)`：`0.626·anglesum_hi + 4·p1 + 1.252·azimr_lo
+ 2·taur_lo + tausum_hi − tausum` ⇒ `False`。 -/
theorem kcRowFalse_4_0_2 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (4, 0, 2))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hTauR : (0.4819 : ℝ) ≤ kcTau5 V hfan d)
    (hTauHi : setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) ≤ 1.541) : False := by
  have hang := kcAnglesumHi V hfan hc d hd 4 0 2 htype
  have htau := kcTausum V hfan hc d hd 4 0 2 htype
  norm_num at hang htau
  have har := kcAzim5_lo V hfan hc d hd 4 0 2 htype (by norm_num)
  linarith

/-- 行 `False (6,0,1)`：`0.626·anglesum_hi + 6·p1 + 0.626·azimr_lo
+ 1·taur_lo + tausum_hi − tausum` ⇒ `False`。 -/
theorem kcRowFalse_6_0_1 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (6, 0, 1))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hTauR : (0.4819 : ℝ) ≤ kcTau5 V hfan d)
    (hTauHi : setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) ≤ 1.541) : False := by
  have hang := kcAnglesumHi V hfan hc d hd 6 0 1 htype
  have htau := kcTausum V hfan hc d hd 6 0 1 htype
  norm_num at hang htau
  have har := kcAzim5_lo V hfan hc d hd 6 0 1 htype (by norm_num)
  linarith

/-- 行 `False (3,1,2)`：`0.7573·anglesum_hi + 3·p1 + 1·q3 + 0.3939·azimp_lo
+ 1.5146·azimr_lo + 2·taur_lo + tausum_hi − tausum` ⇒ `False`。 -/
theorem kcRowFalse_3_1_2 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (3, 1, 2))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d)
    (hAzPlo : (0.852 : ℝ) ≤ kcAzim3 V hfan d)
    (hTauR : (0.4819 : ℝ) ≤ kcTau5 V hfan d)
    (hTauHi : setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) ≤ 1.541) : False := by
  have hang := kcAnglesumHi V hfan hc d hd 3 1 2 htype
  have htau := kcTausum V hfan hc d hd 3 1 2 htype
  norm_num at hang htau
  have har := kcAzim5_lo V hfan hc d hd 3 1 2 htype (by norm_num)
  linarith

/-- 行 `False (3,2,1)`：`0.7573·anglesum_hi + 3·p1 + 2·q3 + 0.3939·azimp_lo
+ 0.7573·azimr_lo + 1·taur_lo + tausum_hi − tausum` ⇒ `False`。 -/
theorem kcRowFalse_3_2_1 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (3, 2, 1))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d)
    (hAzPlo : (0.852 : ℝ) ≤ kcAzim3 V hfan d)
    (hTauR : (0.4819 : ℝ) ≤ kcTau5 V hfan d)
    (hTauHi : setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) ≤ 1.541) : False := by
  have hang := kcAnglesumHi V hfan hc d hd 3 2 1 htype
  have htau := kcTausum V hfan hc d hd 3 2 1 htype
  norm_num at hang htau
  have har := kcAzim5_lo V hfan hc d hd 3 2 1 htype (by norm_num)
  linarith

/-- 行 `False (4,1,1)`：`0.626·anglesum_hi + 4·p1 + 0.827·q3 + 0.626·azimr_lo
+ 0.173·tauq_lo + 2.871e-4·azimq_hi + 1·taur_lo + tausum_hi − tausum`
⇒ `False`。 -/
theorem kcRowFalse_4_1_1 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (4, 1, 1))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d)
    (hQ3 : (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d)
    (hTauR : (0.4819 : ℝ) ≤ kcTau5 V hfan d)
    (hTauHi : setSum (setOfFaceMeetingNode (kcH V hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) ≤ 1.541) : False := by
  have hang := kcAnglesumHi V hfan hc d hd 4 1 1 htype
  have htau := kcTausum V hfan hc d hd 4 1 1 htype
  norm_num at hang htau
  have har := kcAzim5_lo V hfan hc d hd 4 1 1 htype (by norm_num)
  have htq := kcTau4_lo V hfan hc hmain d hd 4 1 1 htype (by norm_num)
  have haq := kcAzim4_hi V hfan hc d hd
  linarith

/-- 行 `(5,0,1)`（精确形）：`0.626·anglesum_hi + 5·p1 + 0.626·azimr_lo
+ tausum − tausum_tri − tausum` ⇒ `0.636623 ≤ Σ_{card=3} τ`。
余量 `+2.3e-5`（组合值 `0.63662306...`）。 -/
theorem kcRowTausum501_exact (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (5, 0, 1))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d) :
    (0.636623 : ℝ) ≤ setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧
        f.ncard = 3} (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hang := kcAnglesumHi V hfan hc d hd 5 0 1 htype
  have htau := kcTausum V hfan hc d hd 5 0 1 htype
  norm_num at hang htau
  have htri := kcTausumTri V hfan hc d hd 5 0 1 htype
  norm_num at htri
  have har := kcAzim5_lo V hfan hc d hd 5 0 1 htype (by norm_num)
  linarith

/-- 行 `(5,0,1)`（目标形 = `NliKcblrqcSplit.nliKcblrqcTausum501` 同形）：
`0.6366 ≤ Σ_{card=3} τ`。 -/
theorem kcRowTausum501 (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (5, 0, 1))
    (hP1 : (0.77 : ℝ) ≤ kcTau3 V hfan d + 0.626 * kcAzim3 V hfan d) :
    (0.6366 : ℝ) ≤ setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧
        f.ncard = 3} (fun f => tauVEF_p2 V (ESTD V) f) :=
  le_trans (by norm_num) (kcRowTausum501_exact hmain V hfan hc d hd htype hP1)

end Kepler.Nli.KcArithKit
