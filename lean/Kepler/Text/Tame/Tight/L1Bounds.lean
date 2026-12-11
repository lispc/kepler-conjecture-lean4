/-
Kepler 2.0 `S7` Text-Side `L1` Vertex-Star Bounds (`Kepler.Text.Tame.Tight.L1Bounds`).

Zero-new-NLI proofs of the 5 pure-`KcArithKit` `r ≥ 1` rules directly on
`kcH V hfan = hypermapOfFanTl V (ESTD V) hfan`:
- `(2, 0, 1)`: tri sum ≥ 1734 (`p2` + `anglesum_lo` + `kcAzim5_hi`)
- `(3, 1, 1)`: tri+quad sum ≥ 3164 (`p1` + `q3` + `kcTau4_lo` + `anglesum_hi` + `kcAzim5_lo`)
- `(2, 2, 1)`: tri+quad sum ≥ 7667 (`p1` + `q3` + `kcTau4_lo` + `anglesum_hi` + `kcAzim5_lo`)
- `(2, 1, 2)`: tri+quad sum ≥ 2664 (`p1` + `q3` + `kcTau4_lo` + `anglesum_hi` + `kcAzim5_lo`)
- `(1, 3, 1)`: IMPOSSIBLE (`False`, via `p1` + `q3` + `kcAtomAzPlo` + `kcAzim5_lo` + `kcTau5_lo` + `kcTausumHi`)

Plus reusable face-partition helpers (`setOfTQMeetingNode`, `setOfPentMeetingNode`,
`setOfHexMeetingNode`) and the zero-floor-loss `S_le4 + S_gt4` sum combiner.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
import Kepler.Text.Tame.Tight.FloorUnif
import Kepler.Nli.Kc.BatchAPBridge
import Kepler.Nli.Kc.KcQ3PerDartNoLp
import Kepler.Nli.Kc.Q3Q4RowWiring

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.Tame.Tight

open Classical
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Nli.KcArithKit
open Kepler.Nli.Kc.BatchAPBridge (kcAtomP1 kcAtomP2)
open Kepler.Nli.Kc.Q3Q4NoLp (kcQ3PerDart_uncond)
open Kepler.Nli.KcQuadBridge (kcQ3_mean)
open Kepler.Nli.Kc.Q3Q4RowWiring (kcAtomAzPlo)
open Kepler.Text.TameCorrFloor (nsum Adm1Floor finiteSetOfFaceMeetingNode finiteSetOfNMeetingNode)
open Kepler.Graphs (squanderFace squanderTarget)

/-- Faces of length ≤ 4 (triangles and quadrilaterals) meeting node `d`. -/
def setOfTQMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) : Set (Set α) :=
  {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard ≤ 4}

/-- Pentagons (length = 5) meeting node `d`. -/
def setOfPentMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) : Set (Set α) :=
  {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 5}

/-- Hexagons (length = 6) meeting node `d`. -/
def setOfHexMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) : Set (Set α) :=
  {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 6}

theorem setOfTriangles_eq_filter {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    setOfTrianglesMeetingNode H d = {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 3} := by
  ext f
  simp only [setOfTrianglesMeetingNode, setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h3, hny⟩; exact ⟨⟨y, hy, rfl, hny⟩, h3⟩
  · rintro ⟨⟨y, hy, rfl, hny⟩, h3⟩; exact ⟨y, hy, rfl, h3, hny⟩

theorem setOfQuads_eq_filter {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    setOfQuadrilateralsMeetingNode H d = {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 4} := by
  ext f
  simp only [setOfQuadrilateralsMeetingNode, setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h4, hny⟩; exact ⟨⟨y, hy, rfl, hny⟩, h4⟩
  · rintro ⟨⟨y, hy, rfl, hny⟩, h4⟩; exact ⟨y, hy, rfl, h4, hny⟩

theorem setOfExcept_eq_filter {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    setOfExceptionalMeetingNode H d = {f | f ∈ setOfFaceMeetingNode H d ∧ 5 ≤ f.ncard} := by
  ext f
  simp only [setOfExceptionalMeetingNode, setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h4, hny⟩; exact ⟨⟨y, hy, rfl, hny⟩, by omega⟩
  · rintro ⟨⟨y, hy, rfl, hny⟩, h5⟩; exact ⟨y, hy, rfl, by omega, hny⟩

theorem finite_setOfTQMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    (setOfTQMeetingNode H d).Finite :=
  (finiteSetOfFaceMeetingNode H d).subset fun _ hf => hf.1

theorem finite_setOfPentMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    (setOfPentMeetingNode H d).Finite :=
  (finiteSetOfFaceMeetingNode H d).subset fun _ hf => hf.1

theorem finite_setOfHexMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    (setOfHexMeetingNode H d).Finite :=
  (finiteSetOfFaceMeetingNode H d).subset fun _ hf => hf.1

/-- `q * kcTau4` equals the sum of `tauVEF_p2` over all quadrilateral faces meeting `d`. -/
theorem kcTausumQuad (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) :
    (q : ℝ) * kcTau4 V hfan d =
      setSum {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 4}
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hsimple : (kcH V hfan).Simple := JGTDEBU4 V hc hfan
  have hN4 := quadDarts_ncard_eq V hfan hc hd p q r htype
  have hf4 := quadDarts_finite (kcH V hfan) d
  have hsc4 : (q : ℝ) * kcTau4 V hfan d =
      setSum (quadDarts (kcH V hfan) d) (fun y => tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)) := by
    rw [← hN4]; exact ncard_mul_mean (quadDarts (kcH V hfan) d) _ hf4
  rw [hsc4]
  exact setSum_dartClass_eq_faceClass (kcH V hfan) hsimple hHd (fun n => n = 4)
    (fun f => tauVEF_p2 V (ESTD V) f)

/-- `setOfTQMeetingNode` is the disjoint union of triangles and quadrilaterals (given `Tame9a`). -/
theorem setOfTQ_eq_union {α : Type*} [DecidableEq α] (H : Hypermap α) (h9 : Tame9a H) (d : α) :
    setOfTQMeetingNode H d =
      setOfTrianglesMeetingNode H d ∪ setOfQuadrilateralsMeetingNode H d := by
  ext f
  rw [setOfTriangles_eq_filter, setOfQuads_eq_filter]
  simp only [setOfTQMeetingNode, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hf, hle4⟩
    obtain ⟨y, hy, rfl, hny⟩ := hf
    have hge3 : 3 ≤ (H.face y).ncard := (h9 y hy).1
    have hcases : (H.face y).ncard = 3 ∨ (H.face y).ncard = 4 := by omega
    rcases hcases with h3 | h4
    · exact Or.inl ⟨⟨y, hy, rfl, hny⟩, h3⟩
    · exact Or.inr ⟨⟨y, hy, rfl, hny⟩, h4⟩
  · rintro (⟨hf, h3⟩ | ⟨hf, h4⟩)
    · exact ⟨hf, by omega⟩
    · exact ⟨hf, by omega⟩

theorem setOfTQ_ncard (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (h9 : Tame9a (kcH V hfan)) (d : V3 × V3) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) :
    (setOfTQMeetingNode (kcH V hfan) d).ncard = p + q := by
  rw [setOfTQ_eq_union (kcH V hfan) h9 d]
  have hdisj : Disjoint (setOfTrianglesMeetingNode (kcH V hfan) d)
      (setOfQuadrilateralsMeetingNode (kcH V hfan) d) := by
    rw [Set.disjoint_left, setOfTriangles_eq_filter, setOfQuads_eq_filter]
    intro f h3 h4; simp only [Set.mem_setOf_eq] at h3 h4; omega
  have hfin := finiteSetOfNMeetingNode (kcH V hfan) d
  rw [Set.ncard_union_eq hdisj hfin.1 hfin.2.1]
  unfold typeOfNode at htype
  have h1 := (Prod.mk.inj htype).1
  have h2 := (Prod.mk.inj (Prod.mk.inj htype).2).1
  omega

/-- Sum of `tauVEF_p2` over all faces of length `≤ 4` meeting `d` equals `p * kcTau3 + q * kcTau4`. -/
theorem kcTausumTQ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (h9 : Tame9a (kcH V hfan)) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (p q r : ℕ) (htype : typeOfNode (kcH V hfan) d = (p, q, r)) :
    (p : ℝ) * kcTau3 V hfan d + (q : ℝ) * kcTau4 V hfan d =
      setSum (setOfTQMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f) := by
  rw [kcTausumTri V hfan hc d hd p q r htype, kcTausumQuad V hfan hc d hd p q r htype]
  rw [setOfTQ_eq_union (kcH V hfan) h9 d, setOfTriangles_eq_filter, setOfQuads_eq_filter]
  have hfin3 : ({f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 3}).Finite :=
    (finiteSetOfFaceMeetingNode _ _).subset fun _ hf => hf.1
  have hfin4 : ({f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 4}).Finite :=
    (finiteSetOfFaceMeetingNode _ _).subset fun _ hf => hf.1
  have hdisj : Disjoint {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 3}
      {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 4} := by
    rw [Set.disjoint_left]; intro f h3 h4; simp only [Set.mem_setOf_eq] at h3 h4; omega
  have hun : ({f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 3} ∪
      {f | f ∈ setOfFaceMeetingNode (kcH V hfan) d ∧ f.ncard = 4}).Finite := hfin3.union hfin4
  rw [setSum, dif_pos hfin3, setSum, dif_pos hfin4, setSum, dif_pos hun]
  have hto : hun.toFinset = hfin3.toFinset ∪ hfin4.toFinset := by
    ext f; simp
  have hdisjF : Disjoint hfin3.toFinset hfin4.toFinset := by
    rw [Finset.disjoint_left]; intro f hf3 hf4
    exact Set.disjoint_left.mp hdisj (hfin3.mem_toFinset.mp hf3) (hfin4.mem_toFinset.mp hf4)
  rw [hto, Finset.sum_union hdisjF]

/-- Zero-floor-loss combiner: if `B_tq ≤ nsum (setOfTQMeetingNode H d) (wtFloorUnif w)`
and `Adm1Floor H (wtFloorUnif w)` and `Tame9a H`, then adding `r5` pentagons and `r6` hexagons
gives `B_tq + 4819 * r5 + 7120 * r6 ≤ nsum (setOfFaceMeetingNode H d) (wtFloorUnif w)`. -/
theorem nsum_faceMeeting_ge_tq_add_pent_hex {α : Type*} [DecidableEq α] (H : Hypermap α)
    (w : Set α → ℕ) (hadm1 : Adm1Floor H w) (d : α) {B_tq : ℕ}
    (hB : B_tq ≤ nsum (setOfTQMeetingNode H d) w) :
    B_tq + 4819 * (setOfPentMeetingNode H d).ncard + 7120 * (setOfHexMeetingNode H d).ncard ≤
      nsum (setOfFaceMeetingNode H d) w := by
  have hfinF := finiteSetOfFaceMeetingNode H d
  have hfinTQ := finite_setOfTQMeetingNode H d
  have hfinP := finite_setOfPentMeetingNode H d
  have hfinH := finite_setOfHexMeetingNode H d
  have hdisj_TQ_P : Disjoint hfinTQ.toFinset hfinP.toFinset := by
    rw [Finset.disjoint_left]; intro f h1 h2
    have a := (hfinTQ.mem_toFinset.mp h1).2
    have b := (hfinP.mem_toFinset.mp h2).2
    omega
  have hdisj_TQP_H : Disjoint (hfinTQ.toFinset ∪ hfinP.toFinset) hfinH.toFinset := by
    rw [Finset.disjoint_left]; intro f h1 h2
    have c := (hfinH.mem_toFinset.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have a := (hfinTQ.mem_toFinset.mp h1).2; omega
    · have b := (hfinP.mem_toFinset.mp h1).2; omega
  have hsub : (hfinTQ.toFinset ∪ hfinP.toFinset) ∪ hfinH.toFinset ⊆ hfinF.toFinset := by
    intro f hf
    rw [hfinF.mem_toFinset]
    rcases Finset.mem_union.mp hf with hf | hf
    · rcases Finset.mem_union.mp hf with hf | hf
      · exact (hfinTQ.mem_toFinset.mp hf).1
      · exact (hfinP.mem_toFinset.mp hf).1
    · exact (hfinH.mem_toFinset.mp hf).1
  have hsum_le := Finset.sum_le_sum_of_subset (f := w) hsub
  rw [Finset.sum_union hdisj_TQP_H, Finset.sum_union hdisj_TQ_P] at hsum_le
  have hP_ge : 4819 * (setOfPentMeetingNode H d).ncard ≤ ∑ f ∈ hfinP.toFinset, w f := by
    have hcard : hfinP.toFinset.card = (setOfPentMeetingNode H d).ncard :=
      (Set.ncard_eq_toFinset_card _ hfinP).symm
    calc 4819 * (setOfPentMeetingNode H d).ncard
        = ∑ _f ∈ hfinP.toFinset, 4819 := by rw [Finset.sum_const, smul_eq_mul, hcard, Nat.mul_comm]
      _ ≤ ∑ f ∈ hfinP.toFinset, w f := by
        refine Finset.sum_le_sum fun f hf => ?_
        obtain ⟨⟨y, hy, rfl, _⟩, h5⟩ := hfinP.mem_toFinset.mp hf
        have h1 := hadm1 y hy
        rw [h5, show squanderFace 5 = 4819 by decide] at h1
        exact h1
  have hH_ge : 7120 * (setOfHexMeetingNode H d).ncard ≤ ∑ f ∈ hfinH.toFinset, w f := by
    have hcard : hfinH.toFinset.card = (setOfHexMeetingNode H d).ncard :=
      (Set.ncard_eq_toFinset_card _ hfinH).symm
    calc 7120 * (setOfHexMeetingNode H d).ncard
        = ∑ _f ∈ hfinH.toFinset, 7120 := by rw [Finset.sum_const, smul_eq_mul, hcard, Nat.mul_comm]
      _ ≤ ∑ f ∈ hfinH.toFinset, w f := by
        refine Finset.sum_le_sum fun f hf => ?_
        obtain ⟨⟨y, hy, rfl, _⟩, h6⟩ := hfinH.mem_toFinset.mp hf
        have h1 := hadm1 y hy
        rw [h6, show squanderFace 6 = 7120 by decide] at h1
        exact h1
  rw [nsum, dif_pos hfinTQ] at hB
  rw [nsum, dif_pos hfinF]
  omega

/-- Same zero-floor-loss combiner starting from triangles only (used for `(2,0,1)`, `(4,0,1)`, `(5,0,1)`). -/
theorem nsum_faceMeeting_ge_tri_add_pent_hex {α : Type*} [DecidableEq α] (H : Hypermap α)
    (w : Set α → ℕ) (hadm1 : Adm1Floor H w) (d : α) {B_tri : ℕ}
    (hB : B_tri ≤ nsum (setOfTrianglesMeetingNode H d) w) :
    B_tri + 4819 * (setOfPentMeetingNode H d).ncard + 7120 * (setOfHexMeetingNode H d).ncard ≤
      nsum (setOfFaceMeetingNode H d) w := by
  have hle_tq : nsum (setOfTrianglesMeetingNode H d) w ≤ nsum (setOfTQMeetingNode H d) w := by
    have hfinT := (finiteSetOfNMeetingNode H d).1
    have hfinTQ := finite_setOfTQMeetingNode H d
    rw [nsum, dif_pos hfinT, nsum, dif_pos hfinTQ]
    refine Finset.sum_le_sum_of_subset fun f hf => ?_
    rw [hfinTQ.mem_toFinset]
    have hmem := hfinT.mem_toFinset.mp hf
    rw [setOfTriangles_eq_filter] at hmem
    have h3 : f.ncard = 3 := hmem.2
    exact ⟨hmem.1, by omega⟩
  exact nsum_faceMeeting_ge_tq_add_pent_hex H w hadm1 d (le_trans hB hle_tq)

/-! ## The 5 Pure-`KcArithKit` `L1` Vertex-Star Rules (`0` new NLI) -/

/-- `(2, 0, 1)` triangle sum ≥ `1734` (`0.1736` real - 2 floor loss). -/
theorem l1_tri_2_0_1 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (2, 0, 1)) :
    1734 ≤ nsum (setOfTrianglesMeetingNode (kcH V hfan) d)
      (wtFloorUnif (fun f => tauVEF_p2 V (ESTD V) f)) := by
  have hlo := kcAnglesumLo V hfan hc d hd 2 0 1 htype
  have ha5 := kcAzim5_hi V hfan hc d hd
  have hp2 := kcAtomP2 hmain V hfan hc d hd 2 0 1 htype (by omega)
  have hsum := kcTausumTri V hfan hc d hd 2 0 1 htype
  have hreal : (1734 : ℝ) + ((setOfTrianglesMeetingNode (kcH V hfan) d).ncard : ℝ) ≤
      setSum (setOfTrianglesMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f) * 10000 := by
    have hcard : (setOfTrianglesMeetingNode (kcH V hfan) d).ncard = 2 := by
      unfold typeOfNode at htype; exact (Prod.mk.inj htype).1
    rw [hcard, setOfTriangles_eq_filter, ← hsum]
    norm_num at hlo ha5 hp2 ⊢
    linarith
  exact floor_sum_transfer (finiteSetOfNMeetingNode (kcH V hfan) d).1 _ hreal

/-- `(3, 1, 1)` tri+quad sum ≥ `3164` (`0.3168` real - 4 floor loss). -/
theorem l1_tq_3_1_1 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (h9 : Tame9a (kcH V hfan))
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (3, 1, 1)) :
    3164 ≤ nsum (setOfTQMeetingNode (kcH V hfan) d)
      (wtFloorUnif (fun f => tauVEF_p2 V (ESTD V) f)) := by
  have hhi := kcAnglesumHi V hfan hc d hd 3 1 1 htype
  have ha5 := kcAzim5_lo V hfan hc d hd 3 1 1 htype (by omega)
  have ht4 := kcTau4_lo V hfan hc hmain d hd 3 1 1 htype (by omega)
  have hp1 := kcAtomP1 hmain V hfan hc d hd 3 1 1 htype (by omega)
  have hq3 := kcQ3_mean V hfan hc hd htype (by omega) (kcQ3PerDart_uncond V hfan hmain hc hd)
  have hsum := kcTausumTQ V hfan hc h9 d hd 3 1 1 htype
  have hcard := setOfTQ_ncard V hfan hc h9 d 3 1 1 htype
  have hreal : (3164 : ℝ) + ((setOfTQMeetingNode (kcH V hfan) d).ncard : ℝ) ≤
      setSum (setOfTQMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f) * 10000 := by
    rw [hcard, ← hsum]
    norm_num at hhi ha5 ht4 hp1 hq3 ⊢
    linarith
  exact floor_sum_transfer (finite_setOfTQMeetingNode (kcH V hfan) d) _ hreal

/-- `(2, 2, 1)` tri+quad sum ≥ `7667` (`0.7671` real - 4 floor loss). -/
theorem l1_tq_2_2_1 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (h9 : Tame9a (kcH V hfan))
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (2, 2, 1)) :
    7667 ≤ nsum (setOfTQMeetingNode (kcH V hfan) d)
      (wtFloorUnif (fun f => tauVEF_p2 V (ESTD V) f)) := by
  have hhi := kcAnglesumHi V hfan hc d hd 2 2 1 htype
  have ha5 := kcAzim5_lo V hfan hc d hd 2 2 1 htype (by omega)
  have ht4 := kcTau4_lo V hfan hc hmain d hd 2 2 1 htype (by omega)
  have hp1 := kcAtomP1 hmain V hfan hc d hd 2 2 1 htype (by omega)
  have hq3 := kcQ3_mean V hfan hc hd htype (by omega) (kcQ3PerDart_uncond V hfan hmain hc hd)
  have hsum := kcTausumTQ V hfan hc h9 d hd 2 2 1 htype
  have hcard := setOfTQ_ncard V hfan hc h9 d 2 2 1 htype
  have hreal : (7667 : ℝ) + ((setOfTQMeetingNode (kcH V hfan) d).ncard : ℝ) ≤
      setSum (setOfTQMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f) * 10000 := by
    rw [hcard, ← hsum]
    norm_num at hhi ha5 ht4 hp1 hq3 ⊢
    linarith
  exact floor_sum_transfer (finite_setOfTQMeetingNode (kcH V hfan) d) _ hreal

/-- `(2, 1, 2)` tri+quad sum ≥ `2664` (`0.2667` real - 3 floor loss). -/
theorem l1_tq_2_1_2 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (h9 : Tame9a (kcH V hfan))
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (2, 1, 2)) :
    2664 ≤ nsum (setOfTQMeetingNode (kcH V hfan) d)
      (wtFloorUnif (fun f => tauVEF_p2 V (ESTD V) f)) := by
  have hhi := kcAnglesumHi V hfan hc d hd 2 1 2 htype
  have ha5 := kcAzim5_lo V hfan hc d hd 2 1 2 htype (by omega)
  have ht4 := kcTau4_lo V hfan hc hmain d hd 2 1 2 htype (by omega)
  have hp1 := kcAtomP1 hmain V hfan hc d hd 2 1 2 htype (by omega)
  have hq3 := kcQ3_mean V hfan hc hd htype (by omega) (kcQ3PerDart_uncond V hfan hmain hc hd)
  have hsum := kcTausumTQ V hfan hc h9 d hd 2 1 2 htype
  have hcard := setOfTQ_ncard V hfan hc h9 d 2 1 2 htype
  have hreal : (2664 : ℝ) + ((setOfTQMeetingNode (kcH V hfan) d).ncard : ℝ) ≤
      setSum (setOfTQMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f) * 10000 := by
    rw [hcard, ← hsum]
    norm_num at hhi ha5 ht4 hp1 hq3 ⊢
    linarith
  exact floor_sum_transfer (finite_setOfTQMeetingNode (kcH V hfan) d) _ hreal

/-- `(1, 3, 1)` is IMPOSSIBLE (`tau sum ≥ 1.7754 > 1.541 = tgt`). -/
theorem l1_false_1_3_1 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (h9 : Tame9a (kcH V hfan))
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (kcH V hfan) d = (1, 3, 1)) :
    False := by
  have hhi := kcAnglesumHi V hfan hc d hd 1 3 1 htype
  have ha3 := kcAtomAzPlo V hfan hc d hd 1 3 1 htype (by omega)
  have ha5 := kcAzim5_lo V hfan hc d hd 1 3 1 htype (by omega)
  have ht5 := kcTau5_lo_of_tame9a V hfan hc hmain h9 d hd 1 3 1 htype (by omega)
  have hp1 := kcAtomP1 hmain V hfan hc d hd 1 3 1 htype (by omega)
  have hq3 := kcQ3_mean V hfan hc hd htype (by omega) (kcQ3PerDart_uncond V hfan hmain hc hd)
  have hsum := kcTausum V hfan hc d hd 1 3 1 htype
  have hlp := lpTau_of_tame9a V hfan hc hmain h9
  have htot := kcTausumHi V hfan hc hlp d hd
  rw [← hsum] at htot
  norm_num at hhi ha3 ha5 ht5 hp1 hq3 htot
  linarith

end Kepler.Text.Tame.Tight
