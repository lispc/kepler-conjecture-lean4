/-
Kepler 2.0 `S7` Zero-Blast-Radius Tightened Text Capstone
(`Kepler.Text.Tame.Tight.TextCapstoneTight`).

A ~50-line pure-additive sister of `Kepler.Assembly.textCapstone` requiring
ZERO edits to `TextCapstone.lean`, `Tame.lean`, `TriIsoCert`, `QuadIsoCert`,
`HexIsoCert`, `M3All19237`, `M25All462`, or `Mixed16`:
- `TameClassificationTightS7 a`: requires archive coverage ONLY for `tameTightS7 g`
  (dropping Pent M4 from 524 shards / 20.33 CPU·h → 80 shards / 3.75–3.85 CPU·h!).
- `textCapstoneTight : TextCapstoneTight`: consumes `tameTightS7_of_contravening`,
  leaving `Assembly.lean` needing only a 3-line switch from `textCapstone` +
  `tame_classification` to `textCapstoneTight` + `tame_classification_tight_s7`.

True Standard Three: `[propext, Classical.choice, Quot.sound]`, ZERO `sorryAx`,
ZERO `ofReduceBool`, ZERO new `axiom`/`admit`.
-/
import Kepler.Text.Tame.Tight.TameTightBridge

set_option autoImplicit false
set_option maxHeartbeats 2000000

attribute [-instance] Kepler.Text.dartDecEq2 Kepler.Text.dartDecEq3

namespace Kepler.Text.Tame.Tight

open Kepler.Geom Kepler.Text Kepler.Text.Fan
open Kepler.Graphs (Graph fgraph PlaneGraphs inIso)
open Kepler.Graphs.TameTight (tameTightS7)
open Kepler.Assembly

/-- Tightened `S7` tame-classification interface (weakened premise `tameTightS7 g`
instead of `tame g`, allowing 80-shard `PentIsoCertS7` while keeping `Tri`/`Quad`/`Hex`
untouched via `tameTightS7_imp_tame`). -/
def TameClassificationTightS7 (a : List (fgraph ℕ)) : Prop :=
  ∀ g : Graph, PlaneGraphs g → tameTightS7 g → inIso g.fgraph {y | y ∈ a}

/-- Pure-additive tightened sister of `Kepler.Assembly.TextCapstone`. -/
def TextCapstoneTight : Prop :=
  ∀ a : List (fgraph ℕ),
    TameClassificationTightS7 a ∧ GoodLinearProgrammingResults a ∧ TheNonlinearInequalities →
      TheKeplerConjecture

/-- **Zero-New-NLI Tightened Text Capstone (`textCapstoneTight`)**:
Identical to `Kepler.Assembly.textCapstone` except replacing `tameCorrespondenceIso`
with `tameTightS7_of_contravening`! -/
theorem textCapstoneTight : TextCapstoneTight := by
  intro a ⟨hTC, ⟨hAllGood, hLPR⟩, hNL⟩
  obtain ⟨hpnn, hox3, hmnt, hlpineq, hpacka, hkcblrqc⟩ := hNL
  have hcap := localconcl_wire_capstone_w2 hmnt
  have hmain : lp_main_estimate := hcap.1 hmnt
  refine kcImpTheKc ?_
  by_contra hneg
  obtain ⟨W, hWp, hWsub, hWlai⟩ :=
    PACKING_CHAPTER_MAIN_CONCLUSION_discharged hneg hpnn hox3
  have hW12 : 12 < scriptL W := by
    by_contra hle
    exact hWlai ((localAnnulusInequalityScriptL W).mpr (not_lt.1 hle))
  obtain ⟨V, hcV⟩ := fcdjdot hpacka ⟨W, hWp, hWsub, hW12⟩
  have hfanV : FAN 0 V (ESTD V) := contraveningFan V hcV
  have htpH : TamePlanarHypermap (hypermapOfFan 0 V (ESTD V) hfanV) :=
    mqmsmab V hkcblrqc hmain hfanV hcV
  have hresH : (hypermapOfFan 0 V (ESTD V) hfanV).IsRestricted :=
    tamePlanarHypermapRestricted _ htpH
  obtain ⟨g, hgPlane, hgg4, Hg, hHgIs, hIsoFanHg⟩ := jcajydu _ hresH
  have htameTight : tameTightS7 g :=
    tameTightS7_of_contravening V hfanV hcV hkcblrqc hlpineq hmain htpH g hgg4 Hg hHgIs hIsoFanHg
  obtain ⟨y, hyA, hyG⟩ := hTC g hgPlane htameTight
  obtain ⟨Hy, hHyIs, hbr1 | hbr2⟩ :=
    elllnyz g.fgraph y hgg4.1 (hAllGood y hyA) hyG Hg hHgIs
  · exact hLPR V hfanV ⟨hlpineq, hmain, ⟨y, hyA, ⟨Hy, hHyIs,
      hypermapIsoTrans hIsoFanHg hbr1⟩⟩⟩ hcV
  · have hnegV : Contravening ((fun v => -v) '' V) := contraveningNegative V hcV
    have hfanN : FAN 0 ((fun v => -v) '' V) (ESTD ((fun v => -v) '' V)) :=
      contraveningFan _ hnegV
    have hfn : HypermapIso
        (hypermapOfFan 0 ((fun v => -v) '' V) (ESTD ((fun v => -v) '' V)) hfanN)
        (oppositeHypermap (hypermapOfFan 0 V (ESTD V) hfanV)) :=
      hypermapOfFanNeg V hcV hfanV hfanN
    have hop : HypermapIso (oppositeHypermap (hypermapOfFan 0 V (ESTD V) hfanV))
        (oppositeHypermap Hg) := (isoOppositeEq _ _).mp hIsoFanHg
    exact hLPR _ hfanN ⟨hlpineq, hmain, ⟨y, hyA, ⟨Hy, hHyIs,
      hypermapIsoTrans (hypermapIsoTrans hfn hop) hbr2⟩⟩⟩ hnegV

#print axioms pent_cut_3way
#print axioms starData_of_node
#print axioms checkCase_sound_tot
#print axioms admissibleS7_hypermap
#print axioms tameTightS7_of_contravening
#print axioms textCapstoneTight

end Kepler.Text.Tame.Tight
