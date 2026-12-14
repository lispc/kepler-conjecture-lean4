/-
  Kepler.Text.TameCorrFloor — `tame_correspondence_iso` 三波施工的 **W3 第一波**：
  HOL provenance: WMLNYMD.hl, reference/flyspeck/text_formalization/tame/WMLNYMD.hl, tame_defs2.hl
-/

import Kepler.Text.TameLp
import Kepler.Graphs.StaticPeel.SquanderConsts
import Kepler.Text.ListKit

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace Kepler.Text.TameCorrFloor

open Classical
open Kepler.Text (Hypermap setSum dTame tgt)
open Kepler.Text.TameLp
open Kepler.Assembly (GoodList)
open Kepler.Graphs (squanderFace squanderVertex squanderTarget excessTCount)

/-! ## §0 本地载体（HOL WMLNYMD.hl:875-:896 / tame_defs2.hl:688） -/

/-- HOL `nsum = iterate (+)`（`hol-light-nat/iterate.ml:758-759`）：有限集上求
`f` 的和，无限集约定 0（与 `Kepler.Text.setSum` 同款 junk-value 约定）。 -/
noncomputable def nsum {α : Type*} (s : Set α) (f : α → ℕ) : ℕ :=
  if h : s.Finite then ∑ x ∈ h.toFinset, f x else 0

/-- HOL `nfloor`（WMLNYMD.hl:875 的 `new_specification`）：`⌊x * d⌋₊`。
规格（`&n <= x * &d ∧ x * &d < &n + &1`）由 `nfloorExists` 钉死。 -/
noncomputable def nfloor (d : ℕ) (x : ℝ) : ℕ := ⌊x * (d : ℝ)⌋₊

/-- HOL `wt_floor`（WMLNYMD.hl:878）逐字：
`if (CARD f) > 4 then squanderFace (CARD f) else nfloor 10000 (w f)`。 -/
noncomputable def wtFloor {α : Type*} (w : Set α → ℝ) (f : Set α) : ℕ :=
  if 4 < f.ncard then squanderFace f.ncard else nfloor 10000 (w f)

/-- HOL `adm_1_floor`（WMLNYMD.hl:881）逐字。 -/
def Adm1Floor {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℕ) : Prop :=
  ∀ x ∈ H.darts, squanderFace (H.face x).ncard ≤ w (H.face x)

/-- HOL `adm_2_floor`（WMLNYMD.hl:884）逐字。 -/
def Adm2Floor {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℕ) : Prop :=
  ∀ x ∈ H.darts, (setOfExceptionalMeetingNode H x).ncard = 0 →
    squanderVertex (setOfTrianglesMeetingNode H x).ncard
        (setOfQuadrilateralsMeetingNode H x).ncard ≤
      nsum (setOfFaceMeetingNode H x) w

/-- HOL `adm_3_floor`（WMLNYMD.hl:890）逐字。 -/
def Adm3Floor {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℕ) : Prop :=
  ∀ x ∈ H.darts, typeOfNode H x = (5, 0, 1) →
    excessTCount ≤ nsum (setOfTrianglesMeetingNode H x) w

/-- `vertextypes_explicit` 结论的 15 元容许表（HOL WMLNYMD.hl:1105-1120 逐项；
纯语法缩写，`vertextypesExplicit` 的陈述仍写逐字析取）。 -/
def isVertexType (p q : ℕ) : Prop :=
  (p, q) = (0, 3) ∨ (p, q) = (0, 4) ∨ (p, q) = (1, 2) ∨ (p, q) = (1, 3) ∨
    (p, q) = (2, 1) ∨ (p, q) = (2, 2) ∨ (p, q) = (2, 3) ∨ (p, q) = (3, 1) ∨
    (p, q) = (3, 2) ∨ (p, q) = (4, 0) ∨ (p, q) = (4, 1) ∨ (p, q) = (5, 0) ∨
    (p, q) = (5, 1) ∨ (p, q) = (6, 0) ∨ (p, q) = (7, 0)

/-- `isVertexType` 的 List 形（`b_tame_explicit`/`squanderVertex_explicit` 的
默认支与表值逐项核对、以及 `adm_2_floor_adm_2` 的表算术用）。 -/
def vertexPairs : List (ℕ × ℕ) :=
  [(0, 3), (0, 4), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2),
    (4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (7, 0)]

private theorem isVertexType_iff_mem {p q : ℕ} :
    isVertexType p q ↔ (p, q) ∈ vertexPairs := by
  unfold isVertexType
  simp [vertexPairs]

/-! ## §1 求和助手（`setSum` / `nsum` 换装件） -/

private theorem nsum_eq_sum {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℕ) :
    nsum s f = ∑ x ∈ hs.toFinset, f x := by
  rw [nsum, dif_pos hs]

private theorem nsum_cast_real {α : Type*} {s : Set α} (f : α → ℕ) :
    (nsum s f : ℝ) = setSum s (fun x => (f x : ℝ)) := by
  by_cases hs : s.Finite
  · rw [nsum_eq_sum hs, setSum, dif_pos hs, Nat.cast_sum]
  · rw [nsum, dif_neg hs, setSum, dif_neg hs]
    norm_num

private theorem setSum_le_of_subset {α : Type*} {S T : Set α} {f : α → ℝ}
    (hsub : S ⊆ T) (hf : ∀ x ∈ T, 0 ≤ f x) (hT : T.Finite) :
    setSum S f ≤ setSum T f := by
  have hS : S.Finite := hT.subset hsub
  rw [setSum, dif_pos hS, setSum, dif_pos hT]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_iff.2 fun x hx => hT.mem_toFinset.2 (hsub (hS.mem_toFinset.1 hx)))
    (fun x hx _ => hf x (hT.mem_toFinset.1 hx))

private theorem setSum_le {α : Type*} {s : Set α} (hs : s.Finite) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : setSum s f ≤ setSum s g := by
  rw [setSum, dif_pos hs, setSum, dif_pos hs]
  exact Finset.sum_le_sum fun x hx => h x (hs.mem_toFinset.1 hx)

private theorem setSum_mul_const {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → ℝ) (c : ℝ) :
    setSum s (fun x => f x * c) = setSum s f * c := by
  rw [setSum, dif_pos hs, setSum, dif_pos hs, Finset.sum_mul]

private theorem setSum_add_one {α : Type*} {s : Set α} (hs : s.Finite)
    (g : α → ℕ) :
    setSum s (fun f => (g f : ℝ) + 1) = (nsum s g : ℝ) + (s.ncard : ℝ) := by
  have h1 : setSum s (fun f => (g f : ℝ) + 1) =
      setSum s (fun f => (g f : ℝ)) + setSum s (fun _ => (1 : ℝ)) := by
    rw [setSum, dif_pos hs, setSum, dif_pos hs, setSum, dif_pos hs,
      Finset.sum_add_distrib]
  have hc : setSum s (fun _ => (1 : ℝ)) = (s.ncard : ℝ) := by
    have hcard : hs.toFinset.card = s.ncard :=
      (Set.ncard_eq_toFinset_card s hs).symm
    rw [setSum, dif_pos hs, Finset.sum_const]
    simp only [nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  rw [h1, ← nsum_cast_real (s := s) (f := g), ← hc]

/-! ## §2 face/node 集合面助手（`faceSet` 成员表示、子集、有限性） -/

private theorem mem_faceSet_iff {α : Type*} [DecidableEq α] {H : Hypermap α}
    {f : Set α} :
    f ∈ H.faceSet ↔ ∃ x ∈ H.darts, H.face x = f := by
  simp only [Kepler.Text.Hypermap.faceSet, Kepler.Text.setOfOrbits,
    Kepler.Text.Hypermap.face, Set.mem_setOf_eq]

private theorem setOfFaceMeetingNode_subset_faceSet {α : Type*} [DecidableEq α]
    (H : Hypermap α) (x : α) : setOfFaceMeetingNode H x ⊆ H.faceSet := by
  rintro F ⟨y, hy, rfl, _⟩
  exact (Kepler.Text.Hypermap.mem_darts_iff_face_mem H y).mp hy

/-! ## §3 floor 机制（WMLNYMD.hl:844-:1303，G6 18 件） -/

/-- HOL `wt_floor_nn`（WMLNYMD.hl:898）。 -/
theorem wtFloorNN {α : Type*} [DecidableEq α] {H : Hypermap α} {w : Set α → ℝ} {x : α}
    (hx : x ∈ H.darts) (hw : Adm1 H w) : 0 ≤ w (H.face x) := by
  have hd : 0 ≤ dTame (H.face x).ncard := by
    unfold dTame
    split_ifs <;> norm_num [tgt]
  have hle := hw x hx
  linarith

/-- HOL `FINITE_set_of_face_meeting_node`（WMLNYMD.hl:1005）。 -/
theorem finiteSetOfFaceMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    (setOfFaceMeetingNode H x).Finite :=
  (Kepler.Text.Hypermap.faceSet_finite H).subset
    (setOfFaceMeetingNode_subset_faceSet H x)

/-- HOL `FINITE_set_of_n_meeting_node`（WMLNYMD.hl:1020）。 -/
theorem finiteSetOfNMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    (setOfTrianglesMeetingNode H x).Finite ∧
      (setOfQuadrilateralsMeetingNode H x).Finite ∧
        (setOfExceptionalMeetingNode H x).Finite := by
  have hF := finiteSetOfFaceMeetingNode H x
  refine ⟨hF.subset ?_, hF.subset ?_, hF.subset ?_⟩
  · rintro F ⟨y, hy, rfl, _, hyx⟩
    exact ⟨y, hy, rfl, hyx⟩
  · rintro F ⟨y, hy, rfl, _, hyx⟩
    exact ⟨y, hy, rfl, hyx⟩
  · rintro F ⟨y, hy, rfl, _, hyx⟩
    exact ⟨y, hy, rfl, hyx⟩

/-- `faceSet` 上的 `w` 非负（`adm_1` 的直接推论；WMLNYMD.hl:996-:1000
`SUM_SUBSET_SIMPLE` 的非负前提）。 -/
private theorem faceSet_nonneg {α : Type*} [DecidableEq α] {H : Hypermap α}
    {w : Set α → ℝ} (hw : Adm1 H w) : ∀ f ∈ H.faceSet, 0 ≤ w f := by
  intro f hf
  obtain ⟨x, hx, rfl⟩ := (mem_faceSet_iff (H := H) (f := f)).mp hf
  exact wtFloorNN hx hw

/-! ## §4 sum/BIJ 助手（WMLNYMD.hl:1305-:1358，G7 4 件） -/

/-- `nfloor` 的规格上界（HOL `nfloor` 的 `x*d < &n + 1`，WMLNYMD.hl:876）。 -/
private theorem le_nfloor_add_one (d : ℕ) (x : ℝ) :
    x * (d : ℝ) ≤ (nfloor d x : ℝ) + 1 := by
  unfold nfloor
  exact le_of_lt (Nat.lt_floor_add_one (x * (d : ℝ)))

/-! ## §5 显式常数表（WMLNYMD.hl:1052-:1135） -/

/-- `b_tame` 不在 15 元容许表上时为 `tgt`（`b_tame_explicit` 默认支的独立形态）。 -/
private theorem bTame_eq_tgt_of_not_mem {p q : ℕ} (h : (p, q) ∉ vertexPairs) :
    bTame p q = tgt := by
  have hnt : ¬ isVertexType p q := fun hv => h (isVertexType_iff_mem.mp hv)
  have e03 : ¬(p = 0 ∧ q = 3) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e04 : ¬(p = 0 ∧ q = 4) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e12 : ¬(p = 1 ∧ q = 2) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e13 : ¬(p = 1 ∧ q = 3) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e21 : ¬(p = 2 ∧ q = 1) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e22 : ¬(p = 2 ∧ q = 2) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e23 : ¬(p = 2 ∧ q = 3) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e31 : ¬(p = 3 ∧ q = 1) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e32 : ¬(p = 3 ∧ q = 2) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e40 : ¬(p = 4 ∧ q = 0) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e41 : ¬(p = 4 ∧ q = 1) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e50 : ¬(p = 5 ∧ q = 0) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e51 : ¬(p = 5 ∧ q = 1) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e60 : ¬(p = 6 ∧ q = 0) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  have e70 : ¬(p = 7 ∧ q = 0) := by
    rintro ⟨rfl, rfl⟩; exact hnt (by unfold isVertexType; simp)
  unfold bTame
  rw [if_neg e03, if_neg e04, if_neg e12, if_neg e13, if_neg e21, if_neg e22, if_neg e23,
    if_neg e31, if_neg e32, if_neg e40, if_neg e41, if_neg e50, if_neg e51, if_neg e60,
    if_neg e70]

/-- 容许表上的顶点表算术（WMLNYMD.hl:1216-:1222 的逐值 `REAL_ARITH`）：
`squanderVertex p q + p + q <= b_tame p q * 10000`（15 元逐项核对，全部取等）。 -/
private theorem svAddLeBTameMul {p q : ℕ} (hp : (p, q) ∈ vertexPairs) :
    (squanderVertex p q : ℝ) + (p : ℝ) + (q : ℝ) ≤ bTame p q * 10000 := by
  simp only [vertexPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals norm_num [squanderVertex, bTame]

/-- HOL `vertextypes_explicit`（WMLNYMD.hl:1098）。 -/
theorem vertextypesExplicit {α : Type*} [DecidableEq α] (H : Hypermap α)
    (w : Set α → ℝ) (x : α) (p q : ℕ) (htw : totalWeight H w < tgt)
    (h9 : Tame9a H) (h1 : Adm1 H w) (h2 : Adm2 H w) (hx : x ∈ H.darts)
    (hexc : (setOfExceptionalMeetingNode H x).ncard = 0)
    (hp : (setOfTrianglesMeetingNode H x).ncard = p)
    (hq : (setOfQuadrilateralsMeetingNode H x).ncard = q) :
    (p, q) = (0, 3) ∨ (p, q) = (0, 4) ∨ (p, q) = (1, 2) ∨ (p, q) = (1, 3) ∨
      (p, q) = (2, 1) ∨ (p, q) = (2, 2) ∨ (p, q) = (2, 3) ∨ (p, q) = (3, 1) ∨
      (p, q) = (3, 2) ∨ (p, q) = (4, 0) ∨ (p, q) = (4, 1) ∨ (p, q) = (5, 0) ∨
      (p, q) = (5, 1) ∨ (p, q) = (6, 0) ∨ (p, q) = (7, 0) := by
  by_contra hcon
  have hnot : (p, q) ∉ vertexPairs := fun hm => hcon (isVertexType_iff_mem.mpr hm)
  have hbt : bTame p q = tgt := bTame_eq_tgt_of_not_mem hnot
  have h2x : bTame p q ≤ setSum (setOfFaceMeetingNode H x) w := by
    have h := h2 x hx hexc
    rwa [hp, hq] at h
  have hle1 : setSum (setOfFaceMeetingNode H x) w ≤ totalWeight H w :=
    setSum_le_of_subset (setOfFaceMeetingNode_subset_faceSet H x)
      (faceSet_nonneg (H := H) (w := w) h1) (Kepler.Text.Hypermap.faceSet_finite H)
  have hfin : bTame p q ≤ totalWeight H w := h2x.trans hle1
  rw [hbt] at hfin
  linarith

/-! ## §6 容许表上的 floor 桥（WMLNYMD.hl:1137-:1303） -/

/-- HOL `no_except_empty`（WMLNYMD.hl:1137）。 -/
theorem noExceptEmpty {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α)
    (h : (setOfExceptionalMeetingNode H x).ncard = 0) :
    setOfExceptionalMeetingNode H x = ∅ :=
  (Set.ncard_eq_zero (s := setOfExceptionalMeetingNode H x)
    (finiteSetOfNMeetingNode H x).2.2).mp h

/-- HOL `no_except_wfloor`（WMLNYMD.hl:1148）。 -/
theorem noExceptWfloor {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ)
    (x : α) (hexc : (setOfExceptionalMeetingNode H x).ncard = 0) (hx : x ∈ H.darts) :
    wtFloor w (H.face x) = nfloor 10000 (w (H.face x)) := by
  have hemp : setOfExceptionalMeetingNode H x = ∅ := noExceptEmpty H x hexc
  unfold wtFloor
  rw [if_neg]
  intro hc
  have hmem : H.face x ∈ setOfExceptionalMeetingNode H x :=
    ⟨x, hx, rfl, by omega, Kepler.Text.Hypermap.mem_node_self H x⟩
  rw [hemp] at hmem
  exact hmem

/-- HOL `set_of_exceptional_meeting_node_identity`（WMLNYMD.hl:1172，
HOL 原文 `x IN dart H /\ y IN node H x ==> ...`）。 -/
theorem setOfExceptionalMeetingNodeIdentity {α : Type*} [DecidableEq α]
    (H : Hypermap α) {x y : α} (_hx : x ∈ H.darts) (hy : y ∈ H.node x) :
    setOfExceptionalMeetingNode H x = setOfExceptionalMeetingNode H y := by
  have hnode : H.node x = H.node y := Kepler.Text.Hypermap.node_eq_of_mem H hy
  ext F
  simp only [setOfExceptionalMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨z, hz, hF, h5, hzx⟩
    exact ⟨z, hz, hF, h5, by rwa [hnode] at hzx⟩
  · rintro ⟨z, hz, hF, h5, hzy⟩
    exact ⟨z, hz, hF, h5, by rwa [← hnode] at hzy⟩

/-- HOL `set_of_n_meeting_node_union`（WMLNYMD.hl:1031）。 -/
theorem setOfNMeetingNodeUnion {α : Type*} [DecidableEq α] {H : Hypermap α} {x : α}
    (h9 : Tame9a H) :
    setOfFaceMeetingNode H x =
      setOfTrianglesMeetingNode H x ∪ setOfQuadrilateralsMeetingNode H x ∪
        setOfExceptionalMeetingNode H x := by
  ext F
  simp only [setOfFaceMeetingNode, setOfTrianglesMeetingNode,
    setOfQuadrilateralsMeetingNode, setOfExceptionalMeetingNode, Set.mem_setOf_eq,
    Set.mem_union]
  constructor
  · rintro ⟨y, hy, rfl, hyx⟩
    have hcard := h9 y hy
    have : (H.face y).ncard = 3 ∨ (H.face y).ncard = 4 ∨ 5 ≤ (H.face y).ncard := by
      omega
    rcases this with h | h | h
    · exact Or.inl (Or.inl ⟨y, hy, rfl, h, hyx⟩)
    · exact Or.inl (Or.inr ⟨y, hy, rfl, h, hyx⟩)
    · exact Or.inr ⟨y, hy, rfl, h, hyx⟩
  · intro h
    rcases h with (⟨y, hy, rfl, _, hyx⟩ | ⟨y, hy, rfl, _, hyx⟩) |
      ⟨y, hy, rfl, _, hyx⟩
    · exact ⟨y, hy, rfl, hyx⟩
    · exact ⟨y, hy, rfl, hyx⟩
    · exact ⟨y, hy, rfl, hyx⟩

/-- HOL `adm_2_floor_adm_2`（WMLNYMD.hl:1181）。 -/
theorem adm2FloorAdm2 {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ)
    (h9 : Tame9a H) (h1 : Adm1 H w) (h2 : Adm2 H w) (htw : totalWeight H w < tgt) :
    Adm2Floor H (wtFloor w) := by
  intro x hx hexc
  have hvt : isVertexType (setOfTrianglesMeetingNode H x).ncard
      (setOfQuadrilateralsMeetingNode H x).ncard :=
    vertextypesExplicit H w x (setOfTrianglesMeetingNode H x).ncard
      (setOfQuadrilateralsMeetingNode H x).ncard htw h9 h1 h2 hx hexc rfl rfl
  have hmem : ((setOfTrianglesMeetingNode H x).ncard,
      (setOfQuadrilateralsMeetingNode H x).ncard) ∈ vertexPairs :=
    isVertexType_iff_mem.mp hvt
  have htab := svAddLeBTameMul hmem
  have h2x : bTame (setOfTrianglesMeetingNode H x).ncard
        (setOfQuadrilateralsMeetingNode H x).ncard ≤
      setSum (setOfFaceMeetingNode H x) w := h2 x hx hexc
  have h2r : bTame (setOfTrianglesMeetingNode H x).ncard
        (setOfQuadrilateralsMeetingNode H x).ncard * 10000 ≤
      setSum (setOfFaceMeetingNode H x) w * 10000 :=
    mul_le_mul_of_nonneg_right h2x (by norm_num)
  have hSfin : (setOfFaceMeetingNode H x).Finite := finiteSetOfFaceMeetingNode H x
  have hsum_le : setSum (setOfFaceMeetingNode H x) w * 10000 ≤
      (nsum (setOfFaceMeetingNode H x) (wtFloor w) : ℝ) +
        ((setOfFaceMeetingNode H x).ncard : ℝ) := by
    rw [← setSum_mul_const hSfin w 10000]
    calc setSum (setOfFaceMeetingNode H x) (fun f => w f * 10000)
        ≤ setSum (setOfFaceMeetingNode H x)
            (fun f => (wtFloor w f : ℝ) + 1) := by
          refine setSum_le hSfin ?_
          intro f hf
          obtain ⟨y, hy, rfl, hyx⟩ := hf
          have hexcy : (setOfExceptionalMeetingNode H y).ncard = 0 := by
            rw [← setOfExceptionalMeetingNodeIdentity H hx hyx]
            exact hexc
          have hwf : wtFloor w (H.face y) = nfloor 10000 (w (H.face y)) :=
            noExceptWfloor H w y hexcy hy
          rw [hwf]
          exact le_nfloor_add_one 10000 (w (H.face y))
      _ = (nsum (setOfFaceMeetingNode H x) (wtFloor w) : ℝ) +
            ((setOfFaceMeetingNode H x).ncard : ℝ) :=
          setSum_add_one hSfin (wtFloor w)
  have hcard : (setOfFaceMeetingNode H x).ncard ≤
      (setOfTrianglesMeetingNode H x).ncard +
        (setOfQuadrilateralsMeetingNode H x).ncard := by
    have hunion := setOfNMeetingNodeUnion (H := H) (x := x) h9
    have hemp : setOfExceptionalMeetingNode H x = ∅ := noExceptEmpty H x hexc
    rw [hunion, hemp, Set.union_empty]
    exact Set.ncard_union_le _ _
  have hcardR : ((setOfFaceMeetingNode H x).ncard : ℝ) ≤
      ((setOfTrianglesMeetingNode H x).ncard : ℝ) +
        ((setOfQuadrilateralsMeetingNode H x).ncard : ℝ) := by
    exact_mod_cast hcard
  have hgoalR : (squanderVertex (setOfTrianglesMeetingNode H x).ncard
      (setOfQuadrilateralsMeetingNode H x).ncard : ℝ) ≤
      (nsum (setOfFaceMeetingNode H x) (wtFloor w) : ℝ) := by
    linarith
  exact Nat.cast_le.mp hgoalR

/-- HOL `adm_3_floor_adm_3`（WMLNYMD.hl:1246）。 -/
theorem adm3FloorAdm3 {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ)
    (h9 : Tame9a H) (h1 : Adm1 H w) (h3 : Adm3 H w) : Adm3Floor H (wtFloor w) := by
  intro x hx htype
  have h3x : aTame ≤ setSum (setOfTrianglesMeetingNode H x) w := h3 x hx htype
  have h5 : (setOfTrianglesMeetingNode H x).ncard = 5 := by
    have h := htype
    simp only [Kepler.Text.TameLp.typeOfNode, Prod.mk.injEq] at h
    exact h.1
  have hSfin : (setOfTrianglesMeetingNode H x).Finite :=
    (finiteSetOfNMeetingNode H x).1
  have hsum_le : setSum (setOfTrianglesMeetingNode H x) w * 10000 ≤
      (nsum (setOfTrianglesMeetingNode H x) (wtFloor w) : ℝ) +
        ((setOfTrianglesMeetingNode H x).ncard : ℝ) := by
    rw [← setSum_mul_const hSfin w 10000]
    calc setSum (setOfTrianglesMeetingNode H x) (fun f => w f * 10000)
        ≤ setSum (setOfTrianglesMeetingNode H x)
            (fun f => (wtFloor w f : ℝ) + 1) := by
          refine setSum_le hSfin ?_
          intro f hf
          obtain ⟨y, hy, rfl, hc3, _⟩ := hf
          have hwf : wtFloor w (H.face y) = nfloor 10000 (w (H.face y)) := by
            unfold wtFloor
            rw [if_neg]
            omega
          rw [hwf]
          exact le_nfloor_add_one 10000 (w (H.face y))
      _ = (nsum (setOfTrianglesMeetingNode H x) (wtFloor w) : ℝ) +
            ((setOfTrianglesMeetingNode H x).ncard : ℝ) :=
          setSum_add_one hSfin (wtFloor w)
  have h6300 : (6300 : ℝ) ≤ setSum (setOfTrianglesMeetingNode H x) w * 10000 := by
    have ha : aTame = 0.63 := rfl
    have h63 : (6300 : ℝ) = 0.63 * 10000 := by norm_num
    nlinarith
  have h5R : ((setOfTrianglesMeetingNode H x).ncard : ℝ) = 5 := by
    exact_mod_cast h5
  have hgoalR : (excessTCount : ℝ) ≤
      (nsum (setOfTrianglesMeetingNode H x) (wtFloor w) : ℝ) := by
    have he : (excessTCount : ℝ) = 6295 := by
      unfold excessTCount
      norm_num
    linarith
  exact Nat.cast_le.mp hgoalR

end Kepler.Text.TameCorrFloor
