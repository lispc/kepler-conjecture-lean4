/-
  Kepler 2.0 Route B2 `StaticPeel` → `Assembly` / `DenseCore` Capstone Bridge
  (`Kepler.Graphs.StaticPeel.StaticCapstoneBridge`).

  Directly wires:
  - `Kepler.Text.TameLp.MQMSMAB'` (`TamePlanarHypermap (kcH V hfanV)`)
  - `Kepler.Text.Tame.Tight.admissibleS7_hypermap` (`S7` uniform-floor witness)
  - `Kepler.Text.Tame.Static.tamePlanarS7_to_staticFgraph` + `static_tame_classification_all_fgraph`
    (all 4 families `Tri ∪ Quad ∪ Pent ∪ Hex S7`, pure-kernel Iso-DAG)
  - `Kepler.Text.LP.DenseCore.tameTightS7_fgraph_iso_mem_s7` (pure `fgraph`-level S7 filter)
  directly into `Kepler.Assembly.StaticTameClassification Kepler.Text.LP.DenseCore.tameArchiveListsS7`
  and `Kepler.Assembly.textCapstone`, completely bypassing the legacy
  `JCAJYDU + Hypermap.Part02 + TameSpine + Tame.Reduction + PlaneGraphs + ProdCert/*IsoCert` stack!

  True Standard Three: `[propext, Classical.choice, Quot.sound]`, ZERO `sorry`,
  ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
import Kepler.TextCapstone
import Kepler.Text.Tame.Static.AllClassification
import Kepler.Text.Tame.Tight.VertexStarLP
import Kepler.LP.StaticBridge.S7FilterFgraph

set_option autoImplicit false
set_option maxHeartbeats 2000000

attribute [-instance] Kepler.Text.dartDecEq2 Kepler.Text.dartDecEq3

namespace Kepler.Graphs.StaticPeel

open Classical
open Kepler.Geom Kepler.Text Kepler.Text.Fan
open Kepler.Nli.KcArithKit (kcH)
open Kepler.Assembly (ESTD Contravening LpIneqs KcblrqcIneqDef
  HypermapIso IsHypermapOfList StaticTameClassification)
open Kepler.Graphs (fgraph inIso)
open Kepler.Text.Tame.Static
open Kepler.Text.Tame.Tight
open Kepler.Text.LP.DenseCore (tameArchiveListsS7 tameTightS7_fgraph_iso_mem_s7)

/-! ## §1 Field Unpacking: `TameLp.TamePlanarHypermap` → `StaticTamePlanarHypermap` -/

private theorem staticFaceMeeting_eq {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    StaticFaceMeetingNode H x = TameLp.setOfFaceMeetingNode H x := by
  ext F
  simp only [StaticFaceMeetingNode, StaticMeetingNodeSet, TameLp.setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, _, hyn⟩; exact ⟨y, hy, rfl, hyn⟩
  · rintro ⟨y, hy, rfl, hyn⟩; exact ⟨y, hy, rfl, trivial, hyn⟩

private theorem staticPentMeeting_eq {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    StaticPentMeetingNode H x = setOfPentMeetingNode H x := by
  ext F
  simp only [StaticPentMeetingNode, StaticMeetingNodeSet, setOfPentMeetingNode,
    TameLp.setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h5, hyn⟩; exact ⟨⟨y, hy, rfl, hyn⟩, h5⟩
  · rintro ⟨⟨y, hy, rfl, hyn⟩, h5⟩; exact ⟨y, hy, rfl, h5, hyn⟩

private theorem staticHexMeeting_eq {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    StaticHexMeetingNode H x = setOfHexMeetingNode H x := by
  ext F
  simp only [StaticHexMeetingNode, StaticMeetingNodeSet, setOfHexMeetingNode,
    TameLp.setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h6, hyn⟩; exact ⟨⟨y, hy, rfl, hyn⟩, h6⟩
  · rintro ⟨⟨y, hy, rfl, hyn⟩, h6⟩; exact ⟨y, hy, rfl, h6, hyn⟩

private theorem staticTQMeeting_eq {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    StaticTQMeetingNode H x = setOfTQMeetingNode H x := by
  ext F
  simp only [StaticTQMeetingNode, StaticMeetingNodeSet, setOfTQMeetingNode,
    TameLp.setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h4, hyn⟩; exact ⟨⟨y, hy, rfl, hyn⟩, h4⟩
  · rintro ⟨⟨y, hy, rfl, hyn⟩, h4⟩; exact ⟨y, hy, rfl, h4, hyn⟩

private theorem sc_squanderFace_eq' (n : Nat) :
    Kepler.Graphs.StaticCert.squanderFace n = Kepler.Graphs.squanderFace n := by
  unfold Kepler.Graphs.StaticCert.squanderFace Kepler.Graphs.squanderFace
  simp [Kepler.Graphs.StaticCert.squanderTarget, Kepler.Graphs.squanderTarget]

private theorem sc_squanderVertex_eq' (p q : Nat) :
    Kepler.Graphs.StaticCert.squanderVertex p q = Kepler.Graphs.squanderVertex p q := by
  unfold Kepler.Graphs.StaticCert.squanderVertex Kepler.Graphs.squanderVertex
  simp [Kepler.Graphs.StaticCert.squanderTarget, Kepler.Graphs.squanderTarget]

private theorem sc_squanderVertexS7_eq' (t q r5 r6 : Nat) :
    Kepler.Graphs.StaticCert.squanderVertexS7 t q r5 r6 =
      Kepler.Graphs.TameTight.squanderVertexS7 t q r5 r6 := by
  unfold Kepler.Graphs.StaticCert.squanderVertexS7 Kepler.Graphs.TameTight.squanderVertexS7
  dsimp only
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Nat.beq_eq, Nat.blt_eq, sc_squanderVertex_eq',
    Kepler.Graphs.StaticCert.squanderTarget, Kepler.Graphs.squanderTarget]
  by_cases h1 : r5 + r6 = 0
  · simp [h1]
  · simp only [if_neg h1]
    by_cases h2 : t + q + (r5 + r6) < 3 ∨ 6 < t + q + (r5 + r6)
    · simp [h2]
    · simp only [if_neg h2]
      have h3iff' : ∀ a b c : Prop, ((a ∧ b) ∧ c) ↔ (a ∧ b ∧ c) := fun _ _ _ => by tauto
      have hbool : ∀ a b c : Nat, ((Nat.beq a 5 = false ∨ Nat.beq b 0 = false) ∨ Nat.beq c 1 = false) ↔
          ¬(a = 5 ∧ b = 0 ∧ c = 1) := by
        intro a b c
        have hne : ∀ x y : Nat, (Nat.beq x y = false) ↔ x ≠ y := by
          intro x y; cases h : Nat.beq x y with
          | true => simp [Nat.beq_eq.mp h]
          | false => exact ⟨fun _ he => by subst he; simp at h, fun _ => rfl⟩
        rw [hne, hne, hne]; tauto
      simp only [h3iff', hbool]

/-- Unpack `TameLp.TamePlanarHypermap H` into `StaticTamePlanarHypermap H`. -/
theorem tameLpPlanar_to_staticTamePlanar {α : Type*} [DecidableEq α] {H : Hypermap α}
    (htp : TameLp.TamePlanarHypermap H) : StaticTamePlanarHypermap H := by
  obtain ⟨h1, h2, h3, h4, h5, h8, h9, h10, h11a, h11b, h12o, w, ⟨ha1, ha2, ha3⟩, htw⟩ := htp
  refine ⟨h1, h2, h3, h4, h5, h8, h9, h10, h11a, h11b, ?_, w, ⟨?_, ?_, ?_⟩, htw⟩
  · intro x hx
    exact ⟨fun h => (h12o x hx).1 h, fun h => (h12o x hx).2 h⟩
  · intro x hx
    exact ha1 x hx
  · intro x hx he0
    rw [staticFaceMeeting_eq]
    exact ha2 x hx he0
  · intro x hx hvt
    exact ha3 x hx hvt

/-- Package `VertexStarLP.admissibleS7_hypermap` directly into `AdmissibleS7Hypermap` on `kcH V hfan`. -/
theorem admissibleS7_to_staticAdmissibleS7
    (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hkcblrqc : KcblrqcIneqDef) (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    (htp : @TameLp.TamePlanarHypermap (V3 × V3) Kepler.Text.dartDecEq3 (kcH V hfan)) :
    ∃ wH : Set (V3 × V3) → ℕ,
      @AdmissibleS7Hypermap (V3 × V3) Kepler.Text.dartDecEq3 (kcH V hfan) wH := by
  letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  obtain ⟨hadm1, hadm2, hadm3, htot, htri201, htri401, htq311, htq221, htq212, htotS7⟩ :=
    admissibleS7_hypermap V hfan hc hkcblrqc hlpineq hmain htp
  refine ⟨wtFloorUnif (fun f => tauVEF_p2 V (ESTD V) f), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [sc_squanderFace_eq']; exact hadm1 x hx
  · intro x hx he0
    rw [sc_squanderVertex_eq', staticFaceMeeting_eq]
    exact hadm2 x hx he0
  · intro x hx hvt; exact hadm3 x hx hvt
  · intro x hx hvt; exact htri201 x hx hvt
  · intro x hx hvt; exact htri401 x hx hvt
  · intro x hx hvt; rw [staticTQMeeting_eq]; exact htq311 x hx hvt
  · intro x hx hvt; rw [staticTQMeeting_eq]; exact htq221 x hx hvt
  · intro x hx hvt; rw [staticTQMeeting_eq]; exact htq212 x hx hvt
  · intro x hx
    rw [sc_squanderVertexS7_eq', staticPentMeeting_eq, staticHexMeeting_eq, staticFaceMeeting_eq]
    exact htotS7 x hx
  · exact htot

/-! ## §2 `IsHypermapOfList L (HL L hL)` & Instance Transport -/

/-- `HL L hL` (`hypermapOfListStatic L hL`) satisfies `Kepler.Assembly.IsHypermapOfList L`. -/
theorem isHypermapOfList_HL (L : fgraph ℕ) (hL : Kepler.Assembly.GoodList L) :
    IsHypermapOfList L (HL L hL) where
  darts_eq := by
    ext d
    simp only [Finset.mem_coe, Set.mem_setOf_eq]
    exact mem_darts_HL_iff hL
  edgeMap_eq := fun d hd => edgeMap_HL hL ((mem_darts_HL_iff hL).mp hd)
  nodeMap_eq := fun d hd => nodeMap_HL hL ((mem_darts_HL_iff hL).mp hd)
  faceMap_eq := fun d hd => faceMap_HL hL ((mem_darts_HL_iff hL).mp hd)

/-- Transport `(kcH V hfan).Iso H'` (over `dartDecEq3`) to
`HypermapIso (hypermapOfFan 0 V (ESTD V) hfan) H'` (over `instDecidableEqProd`). -/
theorem kcH_iso_to_fanHypermapIso
    (V : Set V3) (hfan : FAN 0 V (ESTD V)) {H' : Hypermap (ℕ × ℕ)}
    (hiso : @Hypermap.Iso (V3 × V3) Kepler.Text.dartDecEq3 (ℕ × ℕ) _ (kcH V hfan) H') :
    HypermapIso (hypermapOfFan 0 V (ESTD V) hfan) H' := by
  obtain ⟨f, hbij, hcomm⟩ := hiso
  have hdarts_tl : (↑(@Hypermap.darts (V3 × V3) Kepler.Text.dartDecEq3 (kcH V hfan)) : Set (V3 × V3)) =
      ↑(hypermapOfFan 0 V (ESTD V) hfan).darts :=
    congrArg SetLike.coe (@TameLp.dartsTl_eq V (ESTD V) hfan)
  have hedge_tl := @TameLp.edgeMapTl_eq V (ESTD V) hfan
  have hnode_tl := @TameLp.nodeMapTl_eq V (ESTD V) hfan
  have hface_tl := @TameLp.faceMapTl_eq V (ESTD V) hfan
  refine ⟨f, hdarts_tl ▸ hbij, fun x hx => ?_⟩
  have hx_tl : x ∈ @Hypermap.darts (V3 × V3) Kepler.Text.dartDecEq3 (kcH V hfan) := by
    have hxS : x ∈ (↑(hypermapOfFan 0 V (ESTD V) hfan).darts : Set (V3 × V3)) := hx
    rw [← hdarts_tl] at hxS; exact hxS
  have hc := hcomm x hx_tl
  refine ⟨?_, ?_, ?_⟩
  · exact hc.1.trans (congrArg f (congrFun (congrArg DFunLike.coe hedge_tl) x))
  · exact hc.2.1.trans (congrArg f (congrFun (congrArg DFunLike.coe hnode_tl) x))
  · exact hc.2.2.trans (congrArg f (congrFun (congrArg DFunLike.coe hface_tl) x))

/-! ## §3 Master Route B2 `StaticPeel` S7 Tame-Classification Theorem -/

/-- **Route B2 `StaticPeel` End-to-End S7 Tame Classification (`static_tame_classification_s7`)**:
Directly maps any contravening fan `(V, ESTD V)` to a `GoodList` static `fgraph ℕ` `L`
with `IsHypermapOfList L (HL L hL)`, `HypermapIso (hypermapOfFan 0 V (ESTD V) hfan) (HL L hL)`,
and `inIso L {y | y ∈ tameArchiveListsS7}` — covering ALL 4 families (`Tri ∪ Quad ∪ Pent ∪ Hex S7`)
in True Standard Three with ZERO `PlaneGraphs`, ZERO `JCAJYDU`, ZERO `TameSpine`, ZERO `Reduction`,
ZERO `Hypermap.Part02`, and ZERO `ProdCert/*IsoCert`! -/
theorem static_tame_classification_s7 : StaticTameClassification tameArchiveListsS7 := by
  intro V hfanV hcV _htpFan hlpineq hmain hkcblrqc
  letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  have htp_kc : @TameLp.TamePlanarHypermap (V3 × V3) Kepler.Text.dartDecEq3 (kcH V hfanV) :=
    TameLp.MQMSMAB' V hcV hfanV hmain hkcblrqc
  have hstp : @StaticTamePlanarHypermap (V3 × V3) Kepler.Text.dartDecEq3 (kcH V hfanV) :=
    tameLpPlanar_to_staticTamePlanar htp_kc
  have hS7 : ∃ wH : Set (V3 × V3) → ℕ,
      @AdmissibleS7Hypermap (V3 × V3) Kepler.Text.dartDecEq3 (kcH V hfanV) wH :=
    admissibleS7_to_staticAdmissibleS7 V hfanV hcV hkcblrqc hlpineq hmain htp_kc
  have hmax6 : ∀ x ∈ (kcH V hfanV).darts, ((kcH V hfanV).face x).ncard ≤ 6 :=
    fun x hx => (hstp.2.2.2.2.2.2.1 x hx).2
  obtain ⟨L, hL, hUniq, hGN, hisoKc, hRest, htameL, _⟩ :=
    tamePlanarS7_to_staticFgraph hstp hS7 (maxFace := 6) hmax6
  have hinAll : inIso L {y | y ∈ Kepler.Assembly.tameArchiveLists} :=
    static_tame_classification_all_fgraph hUniq hGN hRest htameL
  have hinS7 : inIso L {y | y ∈ tameArchiveListsS7} :=
    tameTightS7_fgraph_iso_mem_s7 hL htameL hinAll
  exact ⟨L, hL, HL L hL, isHypermapOfList_HL L hL,
    kcH_iso_to_fanHypermapIso V hfanV hisoKc, hinS7⟩

#print axioms tameLpPlanar_to_staticTamePlanar
#print axioms admissibleS7_to_staticAdmissibleS7
#print axioms static_tame_classification_s7

end Kepler.Graphs.StaticPeel
