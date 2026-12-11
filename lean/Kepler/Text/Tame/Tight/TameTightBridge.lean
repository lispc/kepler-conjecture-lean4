/-
Kepler 2.0 `S7` Hypermap-to-Graph Tightened-Tame Bridge
(`Kepler.Text.Tame.Tight.TameTightBridge`).

Transports `admissibleS7_hypermap` (for the single uniform-floor weight
`wtFloorUnif (fun f => tauVEF_p2 V (ESTD V) f)` on `kcH V hfan`) along
`hIsoFanHg : HypermapIso (hypermapOfFan 0 V (ESTD V) hfanV) Hg` and
`hHgIs : IsHypermapOfList g.fgraph Hg` to prove **`tameTightS7_of_contravening : tameTightS7 g`**
from the EXACT variables at `TextCapstone.lean:6096-6104`, with ZERO edits to
`Tame.lean` or `TextCapstone.lean` and ZERO new NLI!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
import Kepler.Text.Tame.Tight.VertexStarLP
import Kepler.TextCapstone

set_option autoImplicit false
set_option maxHeartbeats 2000000

attribute [-instance] Kepler.Text.dartDecEq2 Kepler.Text.dartDecEq3

namespace Kepler.Text.Tame.Tight

open Classical
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Nli.KcArithKit (kcH)
open Kepler.Assembly (listPairs listOfDarts findFaceDarts GoodList LpIneqs
  GoodGraphV4 IsHypermapOfList HypermapIso
  tameCorrespondenceIso)
open Kepler.Text.TameCorrFloor (facesAtList BIJ BIJNSUM sumnNsum nsum uniqFacesAtList
  Adm1Floor Adm2Floor Adm3Floor finiteSetOfFaceMeetingNode finiteSetOfNMeetingNode)
open Kepler.Text.TameCorrList (tame13aList admissible1List admissible2List admissible3List
  triList quadList exceptList vertextypeList facesAtV2 verticesSet2
  goodGraphPermEqFacesAt goodTypeFilter facesAt2List triListTri quadListQuad
  vertextypeListVertextype lengthFilterFacesAt lengthGoodFinalFilter)
open Kepler.Text.TameCorrNode (dartOf dartOf_fst dartOf_mem_listOfDarts findFaceDarts_dartOf)
open Kepler.Text.TameCorrNodeCard (dartOfCardFace)
open Kepler.Text.TameCorrCard (faceOfList)
open Kepler.Text.TameCorrFaceSet (facesOfList faceSetEqList uniqFacesOfList listPairs_ne_nil)
open Kepler.Text.TameCorrG4 (setOfNMeetingNode listPairs_fst)
open Kepler.Text.TameCorrG4b (cardSetOfNMeetingNodePqr typeOfNodeVertextype)
open Kepler.Text.TameCorrG5 (exists_face_of_mem_elements)
open Kepler.Text.TameCorrG3 (sumnFacesAt tame13aListTame13aLemma)
open Kepler.Text.TameCorrIso (HypIso isHypermapOfListTl_eq_canonical hypIso_surjOn
  hypIso_face_image hypIso_face_ncard)
open Kepler.Text.TameCorrIso2 (meetingNodeSet hypIso_meetingNode_image
  image_injOn_of_subset_darts preimage_image hypIso_faceSet_image)
open Kepler.Graphs (Graph Face Vertex fgraph triangle tri quad except vertextype
  squanderFace squanderTarget admissible tame)
open Kepler.Graphs.TameTight (triOrQuad pent hex squanderVertexS7
  admissibleTriS7 admissibleTQS7 admissibleTotS7 admissibleS7 tame13aS7 tameTightS7)

/-! ## §1 Nat-Weight Transport Along `HypIso` -/

private def natWeightPreimage {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (H : Hypermap α) (w : Set α → ℕ) : Set β → ℕ :=
  fun F => w {x : α | x ∈ H.darts ∧ f x ∈ F}

private theorem natWeightPreimage_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : Hypermap α} {G : Hypermap β} {f : α → β} (hiso : HypIso f H G)
    {S : Set α} (hS : S ⊆ ↑H.darts) (w : Set α → ℕ) :
    natWeightPreimage f H w (f '' S) = w S := by
  unfold natWeightPreimage
  rw [preimage_image hiso hS]

private theorem natWeightPreimage_face {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : Hypermap α} {G : Hypermap β} {f : α → β} (hiso : HypIso f H G)
    {x : α} (hx : x ∈ H.darts) (w : Set α → ℕ) :
    natWeightPreimage f H w (G.face (f x)) = w (H.face x) := by
  unfold natWeightPreimage
  rw [hypIso_face_image hiso hx, preimage_image hiso (Hypermap.face_subset_darts H hx)]

private theorem meetingNodeSet_subset_darts {α : Type*} [DecidableEq α]
    (H : Hypermap α) (P : ℕ → Prop) (x : α) :
    ∀ F ∈ meetingNodeSet H P x, F ⊆ ↑H.darts := by
  rintro F ⟨y, hy, rfl, _, _⟩
  exact Hypermap.face_subset_darts H hy

private theorem meetingNodeSet_finite {α : Type*} [DecidableEq α]
    (H : Hypermap α) (P : ℕ → Prop) (x : α) :
    (meetingNodeSet H P x).Finite :=
  (finiteSetOfFaceMeetingNode H x).subset fun _ ⟨y, hy, hF, _, hny⟩ => ⟨y, hy, hF, hny⟩

private theorem hypIso_meetingNode_ncard {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : Hypermap α} {G : Hypermap β} {f : α → β} (hiso : HypIso f H G)
    {x : α} (hx : x ∈ H.darts) (P : ℕ → Prop) :
    (meetingNodeSet G P (f x)).ncard = (meetingNodeSet H P x).ncard := by
  rw [hypIso_meetingNode_image hiso hx P]
  exact (image_injOn_of_subset_darts hiso (meetingNodeSet_subset_darts H P x)).ncard_image

private theorem hypIso_meetingNode_nsum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : Hypermap α} {G : Hypermap β} {f : α → β} (hiso : HypIso f H G)
    {x : α} (hx : x ∈ H.darts) (P : ℕ → Prop) (w : Set α → ℕ) :
    nsum (meetingNodeSet G P (f x)) (natWeightPreimage f H w) = nsum (meetingNodeSet H P x) w := by
  have hfin := meetingNodeSet_finite H P x
  have hinj := image_injOn_of_subset_darts hiso (meetingNodeSet_subset_darts H P x)
  have hbij : BIJ (fun F : Set α => f '' F) (meetingNodeSet H P x) (meetingNodeSet G P (f x)) := by
    rw [hypIso_meetingNode_image hiso hx P]
    exact ⟨fun F hF => Set.mem_image_of_mem _ hF, hinj, fun S hS => hS⟩
  have h1 := BIJNSUM (meetingNodeSet H P x) (meetingNodeSet G P (f x))
    (natWeightPreimage f H w) (fun F : Set α => f '' F) hfin hbij
  rw [← h1, nsum, dif_pos hfin, nsum, dif_pos hfin]
  refine Finset.sum_congr rfl fun F hF => ?_
  exact natWeightPreimage_image hiso (meetingNodeSet_subset_darts H P x F (hfin.mem_toFinset.mp hF)) w

private theorem hypIso_faceSet_nsum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : Hypermap α} {G : Hypermap β} {f : α → β} (hiso : HypIso f H G) (w : Set α → ℕ) :
    nsum G.faceSet (natWeightPreimage f H w) = nsum H.faceSet w := by
  have hfin : H.faceSet.Finite := H.faceSet_finite
  have hsub : ∀ F ∈ H.faceSet, F ⊆ ↑H.darts := by
    rintro F ⟨y, hy, rfl⟩; exact Hypermap.face_subset_darts H hy
  have hinj := image_injOn_of_subset_darts hiso hsub
  have hbij : BIJ (fun F : Set α => f '' F) H.faceSet G.faceSet := by
    rw [hypIso_faceSet_image hiso]
    exact ⟨fun F hF => Set.mem_image_of_mem _ hF, hinj, fun S hS => hS⟩
  have h1 := BIJNSUM H.faceSet G.faceSet (natWeightPreimage f H w)
    (fun F : Set α => f '' F) hfin hbij
  rw [← h1, nsum, dif_pos hfin, nsum, dif_pos hfin]
  refine Finset.sum_congr rfl fun F hF => ?_
  exact natWeightPreimage_image hiso (hsub F (hfin.mem_toFinset.mp hF)) w

-- Identifications between `meetingNodeSet` and our specialized meeting-node sets
private theorem meetingNodeSet_true {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    meetingNodeSet H (fun _ => True) x = setOfFaceMeetingNode H x := by
  ext F; simp [meetingNodeSet, setOfFaceMeetingNode]

private theorem meetingNodeSet_3 {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    meetingNodeSet H (fun n => n = 3) x = setOfTrianglesMeetingNode H x := by
  ext F; simp [meetingNodeSet, setOfTrianglesMeetingNode]

private theorem meetingNodeSet_4 {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    meetingNodeSet H (fun n => n = 4) x = setOfQuadrilateralsMeetingNode H x := by
  ext F; simp [meetingNodeSet, setOfQuadrilateralsMeetingNode]

private theorem meetingNodeSet_le4 {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    meetingNodeSet H (fun n => n ≤ 4) x = setOfTQMeetingNode H x := by
  ext F
  simp only [meetingNodeSet, setOfTQMeetingNode, setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h4, hny⟩; exact ⟨⟨y, hy, rfl, hny⟩, h4⟩
  · rintro ⟨⟨y, hy, rfl, hny⟩, h4⟩; exact ⟨y, hy, rfl, h4, hny⟩

private theorem meetingNodeSet_5 {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    meetingNodeSet H (fun n => n = 5) x = setOfPentMeetingNode H x := by
  ext F
  simp only [meetingNodeSet, setOfPentMeetingNode, setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h5, hny⟩; exact ⟨⟨y, hy, rfl, hny⟩, h5⟩
  · rintro ⟨⟨y, hy, rfl, hny⟩, h5⟩; exact ⟨y, hy, rfl, h5, hny⟩

private theorem meetingNodeSet_6 {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    meetingNodeSet H (fun n => n = 6) x = setOfHexMeetingNode H x := by
  ext F
  simp only [meetingNodeSet, setOfHexMeetingNode, setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h6, hny⟩; exact ⟨⟨y, hy, rfl, hny⟩, h6⟩
  · rintro ⟨⟨y, hy, rfl, hny⟩, h6⟩; exact ⟨y, hy, rfl, h6, hny⟩

private theorem meetingNodeSet_ge5 {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    meetingNodeSet H (fun n => 4 < n) x = setOfExceptionalMeetingNode H x := by
  ext F
  simp only [meetingNodeSet, setOfExceptionalMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h4, hny⟩; exact ⟨y, hy, rfl, by omega, hny⟩
  · rintro ⟨y, hy, rfl, h5, hny⟩; exact ⟨y, hy, rfl, by omega, hny⟩

/-! ## §2 `pent` / `hex` List-to-Graph Count & Sum Bridges -/

private theorem pentListPent {g : Graph} {v : Vertex} (hgg : GoodGraphV4 g)
    (hv : v ∈ verticesSet2 g) :
    ((facesAtList g.fgraph v).filter (fun l => l.length == 5)).length = pent g v := by
  rw [← facesAt2List hgg hv, List.filter_map, List.length_map]
  change ((facesAtV2 g v).filter (fun f => f.vertices.length == 5)).length = pent g v
  rw [lengthFilterFacesAt hgg hv (fun f => f.vertices.length == 5)]
  rw [← lengthGoodFinalFilter hgg hv (fun f => f.vertices.length == 5)]
  unfold pent; rfl

private theorem hexListHex {g : Graph} {v : Vertex} (hgg : GoodGraphV4 g)
    (hv : v ∈ verticesSet2 g) :
    ((facesAtList g.fgraph v).filter (fun l => l.length == 6)).length = hex g v := by
  rw [← facesAt2List hgg hv, List.filter_map, List.length_map]
  change ((facesAtV2 g v).filter (fun f => f.vertices.length == 6)).length = hex g v
  rw [lengthFilterFacesAt hgg hv (fun f => f.vertices.length == 6)]
  rw [← lengthGoodFinalFilter hgg hv (fun f => f.vertices.length == 6)]
  unfold hex; rfl

private theorem sum_filter_facesAt_eq_list {g : Graph} {v : Vertex} (hgg : GoodGraphV4 g)
    (hv : v ∈ verticesSet2 g) (P : ℕ → Bool) (w : List ℕ → ℕ) :
    (((facesAtList g.fgraph v).filter (fun l => P l.length)).map w).sum =
      (((g.facesAt v).filter (fun f => P f.vertices.length)).map (fun f => w f.vertices)).sum := by
  have hperm : ((facesAtV2 g v).filter (fun f => P f.vertices.length)).Perm
      ((g.facesAt v).filter (fun f => P f.vertices.length)) :=
    (goodGraphPermEqFacesAt hgg hv).filter _
  rw [goodTypeFilter hgg hv P, List.map_map]
  exact (hperm.map (fun f => w f.vertices)).sum_eq

private theorem card_filter_eq_ncard_meeting {L : fgraph ℕ} (hL : GoodList L)
    (hgn : GoodListNodesTl L hL) {v : ℕ} {f : List ℕ} (hfL : f ∈ L) (hfv : v ∈ f)
    (P : ℕ → Prop) [DecidablePred P] :
    ((facesAtList L v).filter (fun l => decide (P l.length))).length =
      (meetingNodeSet (hypermapOfList L hL) P (dartOf f v)).ncard := by
  have hdD : dartOf f v ∈ listOfDarts L := dartOf_mem_listOfDarts hfL hfv
  have hbij := setOfNMeetingNode hL hgn (dartOf f v) hdD P
  rw [dartOf_fst f v] at hbij
  have hnod : ((facesAtList L v).filter (fun l => decide (P l.length))).Nodup :=
    List.Nodup.filter _ (uniqFacesAtList hL v)
  have himg : (fun l : List ℕ => {e : ℕ × ℕ | e ∈ listPairs l}) ''
      {l : List ℕ | l ∈ (facesAtList L v).filter (fun l => decide (P l.length))} =
      meetingNodeSet (hypermapOfList L hL) P (dartOf f v) := by
    ext F
    constructor
    · rintro ⟨l, hl, rfl⟩; exact hbij.1 l hl
    · intro hF; obtain ⟨l, hl, rfl⟩ := hbij.2.2 F hF; exact ⟨l, hl, rfl⟩
  have hnc_img : (meetingNodeSet (hypermapOfList L hL) P (dartOf f v)).ncard =
      ({l : List ℕ | l ∈ (facesAtList L v).filter (fun l => decide (P l.length))}).ncard := by
    rw [← himg]; exact hbij.2.1.ncard_image
  rw [hnc_img]
  have hcoe : {l : List ℕ | l ∈ (facesAtList L v).filter (fun l => decide (P l.length))} =
      ↑((facesAtList L v).filter (fun l => decide (P l.length))).toFinset := by
    ext l; simp
  rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod]

private theorem sum_filter_eq_nsum_meeting {L : fgraph ℕ} (hL : GoodList L)
    (hgn : GoodListNodesTl L hL) {v : ℕ} {f : List ℕ} (hfL : f ∈ L) (hfv : v ∈ f)
    (P : ℕ → Prop) [DecidablePred P] (wL : Set (ℕ × ℕ) → ℕ) :
    (((facesAtList L v).filter (fun l => decide (P l.length))).map
        (fun l => wL {d : ℕ × ℕ | d ∈ listPairs l})).sum =
      nsum (meetingNodeSet (hypermapOfList L hL) P (dartOf f v)) wL := by
  have hdD : dartOf f v ∈ listOfDarts L := dartOf_mem_listOfDarts hfL hfv
  have hbij := setOfNMeetingNode hL hgn (dartOf f v) hdD P
  rw [dartOf_fst f v] at hbij
  have hnod : ((facesAtList L v).filter (fun l => decide (P l.length))).Nodup :=
    List.Nodup.filter _ (uniqFacesAtList hL v)
  rw [sumnNsum _ _ hnod]
  exact BIJNSUM _ _ wL _ (List.finite_toSet _) hbij

/-! ## §3 Master Theorem: `tameTightS7_of_contravening` -/

/-- **Zero-New-NLI `S7` Tightened-Tame Bridge (`tameTightS7_of_contravening`)**:
Given the exact contravening fan and graph-correspondence data at `TextCapstone.lean:6096-6104`,
proves **`tameTightS7 g`** with ZERO edits to `Tame.lean` or `TextCapstone.lean` and ZERO new NLI! -/
theorem tameTightS7_of_contravening
    (V : Set V3) (hfanV : FAN 0 V (ESTD V)) (hcV : Contravening V)
    (hkcblrqc : KcblrqcIneqDef) (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    (htpH : Kepler.Assembly.TamePlanarHypermap (hypermapOfFan 0 V (ESTD V) hfanV))
    (g : Graph) (hgg4 : GoodGraphV4 g) (Hg : Hypermap (ℕ × ℕ))
    (hHgIs : IsHypermapOfList g.fgraph Hg)
    (hIsoFanHg : HypermapIso (hypermapOfFan 0 V (ESTD V) hfanV) Hg) :
    tameTightS7 g := by
  -- 1. Legacy 5 conditions (`tame9a..tame12o`) come straight from `tameCorrespondenceIso`
  have htame : tame g := tameCorrespondenceIso g _ _ hgg4 htpH hIsoFanHg hHgIs
  refine ⟨htame.1, htame.2.1, htame.2.2.1, htame.2.2.2.1, htame.2.2.2.2.1, ?_⟩
  -- 2. Bridge `hIsoFanHg` to `HypIso f (kcH V hfanV) (hypermapOfList g.fgraph hgg4.1)`
  set H := kcH V hfanV
  set HL := hypermapOfList g.fgraph hgg4.1
  have hHgIs' : IsHypermapOfListTl g.fgraph Hg :=
    ⟨hHgIs.darts_eq, hHgIs.edgeMap_eq, hHgIs.nodeMap_eq, hHgIs.faceMap_eq⟩
  have hEq : Hg = HL := isHypermapOfListTl_eq_canonical (hL := hgg4.1) hHgIs'
  rw [hEq] at hIsoFanHg
  obtain ⟨f, hbij, hcomm⟩ := hIsoFanHg
  have hdarts_tl : (↑(@Hypermap.darts (V3 × V3) Kepler.Text.dartDecEq3 H) : Set (V3 × V3)) =
      ↑(hypermapOfFan 0 V (ESTD V) hfanV).darts := congrArg SetLike.coe (@dartsTl_eq V (ESTD V) hfanV)
  have hedge_tl := @edgeMapTl_eq V (ESTD V) hfanV
  have hnode_tl := @nodeMapTl_eq V (ESTD V) hfanV
  have hface_tl := @faceMapTl_eq V (ESTD V) hfanV
  have hbij_tl : Set.BijOn f (↑(@Hypermap.darts (V3 × V3) Kepler.Text.dartDecEq3 H)) ↑HL.darts := by
    rw [hdarts_tl]; exact hbij
  have hcomm_tl : ∀ x ∈ @Hypermap.darts (V3 × V3) Kepler.Text.dartDecEq3 H,
      HL.edgeMap (f x) = f ((@Hypermap.edgeMap (V3 × V3) Kepler.Text.dartDecEq3 H) x) ∧
      HL.nodeMap (f x) = f ((@Hypermap.nodeMap (V3 × V3) Kepler.Text.dartDecEq3 H) x) ∧
      HL.faceMap (f x) = f ((@Hypermap.faceMap (V3 × V3) Kepler.Text.dartDecEq3 H) x) := by
    intro x hx
    have hx' : x ∈ (hypermapOfFan 0 V (ESTD V) hfanV).darts := by
      have hxS : x ∈ (↑(@Hypermap.darts (V3 × V3) Kepler.Text.dartDecEq3 H) : Set (V3 × V3)) := hx
      rw [hdarts_tl] at hxS; exact hxS
    have hc := hcomm x hx'
    refine ⟨?_, ?_, ?_⟩
    · exact hc.1.trans (congrArg f (congrFun (congrArg DFunLike.coe hedge_tl) x).symm)
    · exact hc.2.1.trans (congrArg f (congrFun (congrArg DFunLike.coe hnode_tl) x).symm)
    · exact hc.2.2.trans (congrArg f (congrFun (congrArg DFunLike.coe hface_tl) x).symm)
  letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  have hiso : HypIso f H HL := ⟨hbij_tl, hcomm_tl⟩
  -- 3. Obtain uniform-floor `S7` hypermap admissibility on `H = kcH V hfanV`
  have htp_kc : TameLp.TamePlanarHypermap H := MQMSMAB' V hcV hfanV hmain hkcblrqc
  obtain ⟨hadm1H, hadm2H, hadm3H, htotH, htri201H, htri401H, htq311H, htq221H, htq212H, htotS7H⟩ :=
    admissibleS7_hypermap V hfanV hcV hkcblrqc hlpineq hmain htp_kc
  set wH : Set (V3 × V3) → ℕ := wtFloorUnif (fun F => tauVEF_p2 V (ESTD V) F)
  -- 4. Transport `wH` along `hiso` to `wL` on `HL`
  set wL : Set (ℕ × ℕ) → ℕ := natWeightPreimage f H wH
  -- 5. Convert `wL` to `wList : List ℕ → ℕ` on `L = g.fgraph` and `wFace : Face → ℕ` on `g`
  set L := g.fgraph
  have hL : GoodList L := hgg4.1
  have hgn : GoodListNodesTl L hL := hgg4.2.1 hL
  set wList : List ℕ → ℕ := fun l => wL {d : ℕ × ℕ | d ∈ listPairs l}
  -- Helper: given `y ∈ HL.darts`, pull back `x ∈ H.darts` with `f x = y`
  have hpull : ∀ y ∈ HL.darts, ∃ x ∈ H.darts, f x = y := fun y hy => by
    obtain ⟨x, hx, hfx⟩ := hypIso_surjOn hiso hy
    exact ⟨x, hx, hfx⟩
  -- Build legacy list-level admissibility for `wList` (mirrors `TameCorrG8`)
  have hadm1L : admissible1List wList L := by
    intro l hl
    have hlne : l ≠ [] := hL.2.1 l hl
    have hvmem : l.head hlne ∈ l := List.head_mem hlne
    have hdD : dartOf l (l.head hlne) ∈ listOfDarts L := dartOf_mem_listOfDarts hl hvmem
    have hdH : dartOf l (l.head hlne) ∈ HL.darts := List.mem_toFinset.mpr hdD
    obtain ⟨x, hx, hfx⟩ := hpull _ hdH
    have hface : HL.face (dartOf l (l.head hlne)) = {e : ℕ × ℕ | e ∈ listPairs l} := by
      rw [faceOfList hL hdD, findFaceDarts_dartOf hL hl hvmem]
    have hcard : (HL.face (dartOf l (l.head hlne))).ncard = l.length :=
      dartOfCardFace hL hl hvmem
    show squanderFace l.length ≤ wL {e : ℕ × ℕ | e ∈ listPairs l}
    rw [← hcard, ← hface, ← hfx, hypIso_face_ncard hiso hx,
        show wL (HL.face (f x)) = wH (H.face x) from natWeightPreimage_face hiso hx wH]
    exact hadm1H x hx
  have hadm2L : admissible2List wList L := by
    intro v hv hexc
    obtain ⟨l, hlL, hlv⟩ := exists_face_of_mem_elements hv
    have hdD : dartOf l v ∈ listOfDarts L := dartOf_mem_listOfDarts hlL hlv
    have hdH : dartOf l v ∈ HL.darts := List.mem_toFinset.mpr hdD
    obtain ⟨x, hx, hfx⟩ := hpull _ hdH
    have hpqr := cardSetOfNMeetingNodePqr hL hgn (dartOf l v) hdD
    rw [dartOf_fst l v] at hpqr
    have hexc_x : (setOfExceptionalMeetingNode H x).ncard = 0 := by
      have h1 := hypIso_meetingNode_ncard hiso hx (fun n => 4 < n)
      rw [meetingNodeSet_ge5, meetingNodeSet_ge5, hfx, hpqr.2.2] at h1
      omega
    have ht_eq : (setOfTrianglesMeetingNode H x).ncard = triList L v := by
      have h1 := hypIso_meetingNode_ncard hiso hx (fun n => n = 3)
      rw [meetingNodeSet_3, meetingNodeSet_3, hfx, hpqr.1] at h1; exact h1.symm
    have hq_eq : (setOfQuadrilateralsMeetingNode H x).ncard = quadList L v := by
      have h1 := hypIso_meetingNode_ncard hiso hx (fun n => n = 4)
      rw [meetingNodeSet_4, meetingNodeSet_4, hfx, hpqr.2.1] at h1; exact h1.symm
    have h2 := hadm2H x hx hexc_x
    rw [ht_eq, hq_eq] at h2
    have hsum : ((facesAtList L v).map wList).sum = nsum (setOfFaceMeetingNode H x) wH := by
      have h1 := sum_filter_eq_nsum_meeting hL hgn hlL hlv (fun _ => True) wL
      simp only [decide_true, List.filter_true] at h1
      rw [h1, ← hfx, hypIso_meetingNode_nsum hiso hx (fun _ => True) wH, meetingNodeSet_true]
    rw [hsum]; exact h2
  have hadm3L : admissible3List wList L := by
    intro v hv hvt
    obtain ⟨l, hlL, hlv⟩ := exists_face_of_mem_elements hv
    have hdD : dartOf l v ∈ listOfDarts L := dartOf_mem_listOfDarts hlL hlv
    have hdH : dartOf l v ∈ HL.darts := List.mem_toFinset.mpr hdD
    obtain ⟨x, hx, hfx⟩ := hpull _ hdH
    have htypeL : typeOfNode HL (dartOf l v) = (5, 0, 1) := by
      rw [typeOfNodeVertextype hL hgn (dartOf l v) hdD, dartOf_fst l v]; exact hvt
    have htypeH : typeOfNode H x = (5, 0, 1) := by
      have h3 := hypIso_meetingNode_ncard hiso hx (fun n => n = 3)
      have h4 := hypIso_meetingNode_ncard hiso hx (fun n => n = 4)
      have hE := hypIso_meetingNode_ncard hiso hx (fun n => 4 < n)
      rw [meetingNodeSet_3, meetingNodeSet_3, hfx] at h3
      rw [meetingNodeSet_4, meetingNodeSet_4, hfx] at h4
      rw [meetingNodeSet_ge5, meetingNodeSet_ge5, hfx] at hE
      unfold typeOfNode at htypeL ⊢; rw [← h3, ← h4, ← hE]; exact htypeL
    have h3 := hadm3H x hx htypeH
    have hsum : (((facesAtList L v).filter (fun l => l.length == 3)).map wList).sum =
        nsum (setOfTrianglesMeetingNode H x) wH := by
      have h1 := sum_filter_eq_nsum_meeting hL hgn hlL hlv (fun n => n = 3) wL
      have hfil : (facesAtList L v).filter (fun l => decide (l.length = 3)) =
          (facesAtList L v).filter (fun l => l.length == 3) := rfl
      rw [← hfil, h1, ← hfx, hypIso_meetingNode_nsum hiso hx (fun n => n = 3) wH, meetingNodeSet_3]
    rw [hsum]; exact h3
  have htotL : (L.map wList).sum < squanderTarget := by
    have hLn : L.Nodup := List.Nodup.of_map listPairs (uniqFacesOfList hL)
    have hbijF : BIJ (fun l : List ℕ => {d : ℕ × ℕ | d ∈ listPairs l})
        {l : List ℕ | l ∈ L} HL.faceSet := by
      refine ⟨?_, ?_, ?_⟩
      · intro l hl
        simp only [Set.mem_setOf_eq] at hl
        rw [faceSetEqList hL]
        exact List.mem_map.mpr ⟨listPairs l, List.mem_map.mpr ⟨l, hl, rfl⟩, rfl⟩
      · intro l1 h1 l2 h2 heq
        simp only [Set.mem_setOf_eq] at h1 h2
        have hpl1ne : listPairs l1 ≠ [] := listPairs_ne_nil (hL.2.1 l1 h1)
        have hd : (listPairs l1).head hpl1ne ∈ listPairs l1 := List.head_mem hpl1ne
        have hd2 : (listPairs l1).head hpl1ne ∈ listPairs l2 := by
          have : (listPairs l1).head hpl1ne ∈ {d : ℕ × ℕ | d ∈ listPairs l1} := hd
          dsimp only at heq; rw [heq] at this; exact this
        have hfl := flatten_nodup_inj hL.1 (List.mem_map.mpr ⟨l1, h1, rfl⟩)
          (List.mem_map.mpr ⟨l2, h2, rfl⟩) hd hd2
        simpa [listPairs_fst] using congrArg (List.map Prod.fst) hfl
      · intro F hF
        rw [faceSetEqList hL] at hF
        obtain ⟨g', hg', hgF⟩ := List.mem_map.mp hF
        obtain ⟨l, hlL, rfl⟩ := List.mem_map.mp hg'
        exact ⟨l, hlL, by simpa using hgF⟩
    rw [sumnNsum L wList hLn]
    change nsum {x | x ∈ L} (wL ∘ fun l => {d : ℕ × ℕ | d ∈ listPairs l}) < squanderTarget
    rw [BIJNSUM _ _ wL _ (List.finite_toSet L) hbijF, hypIso_faceSet_nsum hiso wH]
    exact htotH
  -- Legacy `admissible wFace g ∧ total < squanderTarget` for the EXACT SAME witness `wFace`!
  set wFace : Face → ℕ := fun f => wList f.vertices
  have hadm_leg : admissible wFace g :=
    ⟨Kepler.Text.TameCorrG3.admissible1ListAdmissible1 hadm1L,
     Kepler.Text.TameCorrG3.admissible2ListAdmissible2 hgg4 hadm2L,
     Kepler.Text.TameCorrG3.admissible3ListAdmissible3 hgg4 hadm3L⟩
  have htot_g : (g.faces.map wFace).sum < squanderTarget := by
    have hmapeq : g.faces.map wFace = L.map wList := by
      show g.faces.map (fun f => wList f.vertices) = (g.faces.map Face.vertices).map wList
      rw [List.map_map]; rfl
    rw [hmapeq]; exact htotL
  -- Helper: pull any `v ∈ g.vertices` back to `x ∈ H.darts` with exact `typeOfNode` & `nsum`
  have hv_pull : ∀ v ∈ g.vertices,
      ∃ x ∈ H.darts,
        typeOfNode H x = vertextype g v ∧
        (setOfTrianglesMeetingNode H x).ncard = tri g v ∧
        (setOfQuadrilateralsMeetingNode H x).ncard = quad g v ∧
        (setOfPentMeetingNode H x).ncard = pent g v ∧
        (setOfHexMeetingNode H x).ncard = hex g v ∧
        nsum (setOfFaceMeetingNode H x) wH = ((g.facesAt v).map wFace).sum ∧
        nsum (setOfTrianglesMeetingNode H x) wH = (((g.facesAt v).filter triangle).map wFace).sum ∧
        nsum (setOfTQMeetingNode H x) wH = (((g.facesAt v).filter triOrQuad).map wFace).sum := by
    intro v hv
    have hv2 : v ∈ verticesSet2 g := hv
    have hvL : v ∈ elementsOfList L := by rw [← hgg4.2.2.2.2.2]; exact hv2
    obtain ⟨l, hlL, hlv⟩ := exists_face_of_mem_elements hvL
    have hdD : dartOf l v ∈ listOfDarts L := dartOf_mem_listOfDarts hlL hlv
    have hdH : dartOf l v ∈ HL.darts := List.mem_toFinset.mpr hdD
    obtain ⟨x, hx, hfx⟩ := hpull _ hdH
    have hc3 : (setOfTrianglesMeetingNode H x).ncard = tri g v := by
      have h1 := hypIso_meetingNode_ncard hiso hx (fun n => n = 3)
      rw [meetingNodeSet_3, meetingNodeSet_3, hfx] at h1
      have h2 := card_filter_eq_ncard_meeting hL hgn hlL hlv (fun n => n = 3)
      rw [meetingNodeSet_3] at h2
      have h3 := triListTri hgg4 hv2
      rw [← h1, ← h2, ← h3]; rfl
    have hc4 : (setOfQuadrilateralsMeetingNode H x).ncard = quad g v := by
      have h1 := hypIso_meetingNode_ncard hiso hx (fun n => n = 4)
      rw [meetingNodeSet_4, meetingNodeSet_4, hfx] at h1
      have h2 := card_filter_eq_ncard_meeting hL hgn hlL hlv (fun n => n = 4)
      rw [meetingNodeSet_4] at h2
      have h3 := quadListQuad hgg4 hv2
      rw [← h1, ← h2, ← h3]; rfl
    have hc5 : (setOfPentMeetingNode H x).ncard = pent g v := by
      have h1 := hypIso_meetingNode_ncard hiso hx (fun n => n = 5)
      rw [meetingNodeSet_5, meetingNodeSet_5, hfx] at h1
      have h2 := card_filter_eq_ncard_meeting hL hgn hlL hlv (fun n => n = 5)
      rw [meetingNodeSet_5] at h2
      have h3 := pentListPent hgg4 hv2
      rw [← h1, ← h2, ← h3]; rfl
    have hc6 : (setOfHexMeetingNode H x).ncard = hex g v := by
      have h1 := hypIso_meetingNode_ncard hiso hx (fun n => n = 6)
      rw [meetingNodeSet_6, meetingNodeSet_6, hfx] at h1
      have h2 := card_filter_eq_ncard_meeting hL hgn hlL hlv (fun n => n = 6)
      rw [meetingNodeSet_6] at h2
      have h3 := hexListHex hgg4 hv2
      rw [← h1, ← h2, ← h3]; rfl
    have htype : typeOfNode H x = vertextype g v := by
      have h3 := hypIso_meetingNode_ncard hiso hx (fun n => n = 3)
      have h4 := hypIso_meetingNode_ncard hiso hx (fun n => n = 4)
      have hE := hypIso_meetingNode_ncard hiso hx (fun n => 4 < n)
      rw [meetingNodeSet_3, meetingNodeSet_3, hfx] at h3
      rw [meetingNodeSet_4, meetingNodeSet_4, hfx] at h4
      rw [meetingNodeSet_ge5, meetingNodeSet_ge5, hfx] at hE
      have hvtL := typeOfNodeVertextype hL hgn (dartOf l v) hdD
      rw [dartOf_fst l v, vertextypeListVertextype hgg4 hv2] at hvtL
      unfold typeOfNode at hvtL ⊢; rw [← h3, ← h4, ← hE]; exact hvtL
    have hsAll : nsum (setOfFaceMeetingNode H x) wH = ((g.facesAt v).map wFace).sum := by
      have h1 := sum_filter_eq_nsum_meeting hL hgn hlL hlv (fun _ => True) wL
      simp only [decide_true, List.filter_true] at h1
      rw [← meetingNodeSet_true, ← hypIso_meetingNode_nsum hiso hx (fun _ => True) wH, hfx, ← h1]
      rw [← facesAt2List hgg4 hv2, List.map_map]
      exact sumnFacesAt hgg4 hv2 wFace
    have hsTri : nsum (setOfTrianglesMeetingNode H x) wH =
        (((g.facesAt v).filter triangle).map wFace).sum := by
      have h1 := sum_filter_eq_nsum_meeting hL hgn hlL hlv (fun n => n = 3) wL
      rw [← meetingNodeSet_3, ← hypIso_meetingNode_nsum hiso hx (fun n => n = 3) wH, hfx, ← h1]
      have hfil : (facesAtList L v).filter (fun l => decide (l.length = 3)) =
          (facesAtList L v).filter (fun l => l.length == 3) := rfl
      rw [hfil, sum_filter_facesAt_eq_list hgg4 hv2 (fun n => n == 3) wList]; rfl
    have hsTQ : nsum (setOfTQMeetingNode H x) wH =
        (((g.facesAt v).filter triOrQuad).map wFace).sum := by
      have h1 := sum_filter_eq_nsum_meeting hL hgn hlL hlv (fun n => n ≤ 4) wL
      rw [← meetingNodeSet_le4, ← hypIso_meetingNode_nsum hiso hx (fun n => n ≤ 4) wH, hfx, ← h1]
      rw [sum_filter_facesAt_eq_list hgg4 hv2 (fun n => decide (n ≤ 4)) wList]; rfl
    exact ⟨x, hx, htype, hc3, hc4, hc5, hc6, hsAll, hsTri, hsTQ⟩
  -- Assemble `tame13aS7 g` with witness `wFace`!
  refine ⟨wFace, ⟨hadm_leg, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, htot_g⟩
  · intro v hv hvt
    obtain ⟨x, hx, htype, _, _, _, _, _, hsTri, _⟩ := hv_pull v hv
    rw [← hsTri]; exact htri201H x hx (htype.trans hvt)
  · intro v hv hvt
    obtain ⟨x, hx, htype, _, _, _, _, _, hsTri, _⟩ := hv_pull v hv
    rw [← hsTri]; exact htri401H x hx (htype.trans hvt)
  · intro v hv hvt
    obtain ⟨x, hx, htype, _, _, _, _, _, _, hsTQ⟩ := hv_pull v hv
    rw [← hsTQ]; exact htq311H x hx (htype.trans hvt)
  · intro v hv hvt
    obtain ⟨x, hx, htype, _, _, _, _, _, _, hsTQ⟩ := hv_pull v hv
    rw [← hsTQ]; exact htq221H x hx (htype.trans hvt)
  · intro v hv hvt
    obtain ⟨x, hx, htype, _, _, _, _, _, _, hsTQ⟩ := hv_pull v hv
    rw [← hsTQ]; exact htq212H x hx (htype.trans hvt)
  · intro v hv
    obtain ⟨x, hx, _, hc3, hc4, hc5, hc6, hsAll, _, _⟩ := hv_pull v hv
    rw [← hsAll, ← hc3, ← hc4, ← hc5, ← hc6]
    exact htotS7H x hx

end Kepler.Text.Tame.Tight
