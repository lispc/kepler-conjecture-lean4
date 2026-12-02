/-
Kepler.Text.TaylorCert.PilotC549 — lane `taylor-cert-pilot-w1` (2026-12-02).

**Phase-1 end-to-end integration on the C549 93-node leaf** (`C549NLI0`,
`NLI6/C549/`, box `[4, 11469/2500]^6`, `dihatn_x - 1.893` with the root
negated, tags `atan`/`sqrt`/`inv`).

The Variant A certificate (`AffineData`/`CertA`, checker landed at `56311c8e9`)
is built from the **Lean-side root jet** of the landed leaf — the semantic fold
`Fold sStepC c549Cert.nodes []` — *not* from the generator's JSONL.  The
whole-box Hessian enclosure (`ValidA.h_mem`) is exactly the leaf's own
`HOL2JetN.e_mem` (`r.J.e_mem`), so the trust base is unchanged: no `axiom`,
no `sorry`, no `admit`, no `native_decide`; no new `set_option`.

Main results:

* `pilotValid`  : `ValidA r.f pilotBox (pilotData r)`;
* `pilotCheck`  : `tmCheckA (pilotCert r) = true`;
* `pilot_leaf_pos` / `pilot_leaf_pos_sRoot` : the positivity statement of
  `C549NLI0.leaf_pos`, obtained through `tmCheckA_sound`;
* `pilotSlack_eq` : the exact Lean-side slack equals the rational printed in
  the `C549NLI0` header (`0.25393418331904016` as `Float`);
* `badCenter_rejected` / `badWidth_rejected` / `badFint_rejected` /
  `badHint_rejected` / `forgedFintShape_rejected` : `tmCheckA = false` negative
  controls; `forgedFint_notValid` : `ValidA` rejection by the leaf's own
  positivity.

The leaf's `C549NLI0` file is imported read-only; nothing in it is changed.
-/
import Kepler.Text.TaylorCert.Affine
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI0

namespace Kepler.Text.TaylorCert
namespace PilotC549

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.C549NLI0
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI toQ_le dZero dZeroI)

set_option autoImplicit false

/-! ## The box and the Lean-side root jet -/

/-- The C549 leaf box as a `TaylorCert.Box` (endpoints from the leaf source). -/
def pilotBox : Box 6 := ⟨c549Lo, c549Hi⟩

/-- The semantic root jet type of the leaf (box, centre, widths of `ctxC`). -/
abbrev LeafJet := SJet ctxC.D ctxC.c ctxC.wQ

/-- The Variant A data, taken channel-by-channel from the leaf's root jet.
`Hint := r.X.e` is the leaf's own grid Hessian; only `j ≤ i` is read. -/
def pilotData (r : LeafJet) : AffineData 6 where
  c := c549Cq
  w := c549Wq
  fint := r.X.v
  gint := r.X.g
  Hint := r.X.e

/-- The Variant A certificate. -/
def pilotCert (r : LeafJet) : CertA 6 := ⟨pilotBox, pilotData r⟩

/-- `toJet` of the pilot data is literally the leaf's root jet. -/
theorem pilotToJet (r : LeafJet) : AffineData.toJet (pilotData r) = r.X := rfl

/-! ## The root jet is available as a theorem (not an assumption)

`C549NLI0` proves `checkNLI6 preC c549Cert = true`; the fold soundness inside
`checkNLI_sound` then extracts the semantic root.  `e_mem` on that root is the
leaf's `HOL2JetN.e_mem`, i.e. the whole-box Hessian inclusion, so no new
semantic obligation is introduced by the certificate.
-/

/-- Opaque carrier of the leaf's data fold (the fold the kernel decision of
`c549Check` evaluates).  Keeping it as a named definition stops the elaborator
from unfolding the 93-node `Fold` during unification; the kernel still sees
through it (`dataFold_eq` is `rfl`). -/
noncomputable def dataFold : Option (List (Jet 6)) :=
  Fold (evalStep c549Cert) c549Cert.nodes []

/-- `dataFold` is definitionally the leaf's data fold. -/
theorem dataFold_eq : dataFold = Fold (evalStep c549Cert) c549Cert.nodes [] := rfl

/-- The data fold succeeds on the leaf DAG; the semantic fold succeeds on the
same DAG; the semantic root's data is the data fold's root; and that data
passes the leaf's own `dSlackOk` (the kernel decision of `c549Check`). -/
theorem exists_dataRoot :
    ∃ (root : Jet 6) (rest : List (Jet 6)) (r : LeafJet) (rs : List LeafJet),
      dataFold = some (root :: rest) ∧
        Fold sStepC c549Cert.nodes [] = some (r :: rs) ∧
          r.X = root ∧ dSlackOk c549Wq r.X = true := by
  have hck : checkNLI preC c549Cert = true := by
    simpa only [checkNLI6] using c549Check
  unfold checkNLI at hck
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hck
  obtain ⟨⟨hshape, _hbox⟩, hterm⟩ := hck
  have hshape' : ∀ nd ∈ c549Cert.nodes, preC nd = true := List.all_eq_true.mp hshape
  generalize hroot : Fold (evalStep c549Cert) c549Cert.nodes [] = acc at hterm
  have hfold : dataFold = acc := by
    rw [dataFold_eq]
    exact hroot
  cases acc with
  | none => simp at hterm
  | some l =>
    cases l with
    | nil => simp at hterm
    | cons root rest =>
      simp only at hterm
      obtain ⟨prev', hprev', hmap⟩ :=
        fold_sound (evalStep c549Cert) sStepC preC hstepC c549Cert.nodes [] [] hshape' rfl
          (root :: rest) hroot
      cases prev' with
      | nil => simp at hmap
      | cons r rs =>
        have hmap' : r.X = root ∧ List.map (fun x => x.X) rs = rest := by
          simpa only [List.map_cons, List.cons.injEq] using hmap
        refine ⟨root, rest, r, rs, hfold, hprev', hmap'.1, ?_⟩
        rw [hmap'.1]
        exact hterm

/-- The semantic root is the one `sRoot` denotes. -/
theorem sRoot_eq {r : LeafJet} {rs : List LeafJet}
    (h : Fold sStepC c549Cert.nodes [] = some (r :: rs)) :
    sRoot c549Cert ctxC sStepC = r := by
  unfold sRoot
  rw [h]

/-! ## `ValidA`: the semantic bridge from the leaf's own `HOL2JetN` -/

/-- `(r.X.e i j).toQI` is the leaf's own whole-box Hessian interval on the
lower triangle. -/
theorem hint_toQI (r : LeafJet) (i j : Fin 6) (hij : j ≤ i) :
    (r.X.e i j).toQI = r.J.e i j hij := by
  have h1 : r.X.eL i j = r.X.e i j := by
    simp only [Jet.eL, dif_pos hij]
  have h2 : eLN r.J i j = r.J.e i j hij := by
    simp only [eLN, dif_pos hij]
  have h3 := r.ok.e i j
  rw [h1, h2] at h3
  exact h3.symm

/-- **`ValidA` from the leaf's root jet**: `f_mem`/`g_mem`/`h_mem` are
`r.J.v_mem`/`r.J.g_mem`/`r.J.e_mem` transported along `r.ok : JetEqN`. -/
theorem pilotValid (r : LeafJet) : ValidA r.f pilotBox (pilotData r) where
  f_mem := by
    have h : (r.X.v).toQI.mem (r.f cC) := by
      rw [← r.ok.v]
      exact r.J.v_mem
    have hc : (pilotData r).cR = cC := rfl
    rw [hc]
    exact h
  g_mem := by
    intro i
    have h : (r.X.g i).toQI.mem (partial1 i r.f cC) := by
      rw [← r.ok.g i]
      exact r.J.g_mem i
    have hc : (pilotData r).cR = cC := rfl
    rw [hc]
    exact h
  h_mem := by
    intro x hx i j hij
    have h := r.J.e_mem x hx i j hij
    simp only [pilotData]
    rw [hint_toQI r i j hij]
    exact h
  diff2c := r.J.diff2c

/-! ## `tmCheckA = true` on the same data -/

/-- Closed data with the pilot centre/widths and dummy value channels (used
only to evaluate the data-only checks `centerOk` / `widthOk`). -/
def pilotShape : AffineData 6 where
  c := c549Cq
  w := c549Wq
  fint := dZeroI
  gint := fun _ => dZeroI
  Hint := fun _ _ => dZeroI

/-- The leaf box passes the data check (`4 ≤ 11469/2500`). -/
theorem pilotBox_check : pilotBox.check = true := by decide

/-- The centre `21469/5000` lies in `[4, 11469/2500]`. -/
theorem pilotCenterOk_shape : centerOk pilotBox pilotShape = true := by decide

/-- The declared half-width `1469/5000` is exactly the box radius. -/
theorem pilotWidthOk_shape : widthOk pilotBox pilotShape = true := by decide

/-- `centerOk` only reads the centre; the pilot data has the same one. -/
theorem pilotCenterOk (r : LeafJet) : centerOk pilotBox (pilotData r) = true :=
  pilotCenterOk_shape

/-- `widthOk` only reads centre and widths; the pilot data has the same ones. -/
theorem pilotWidthOk (r : LeafJet) : widthOk pilotBox (pilotData r) = true :=
  pilotWidthOk_shape

/-- Non-emptiness of the carried intervals, from the leaf's own memberships
(`v_mem` / `g_mem` / `e_mem`); no value is recomputed. -/
theorem pilotIntervalsOk (r : LeafJet) : intervalsOk (pilotData r) = true := by
  unfold intervalsOk
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- `f_int` non-empty
    apply (toQ_le _ _).mpr
    have hmem := r.J.v_mem
    show ((r.X.v).toQI).lo ≤ ((r.X.v).toQI).hi
    rw [← r.ok.v]
    exact_mod_cast le_trans hmem.1 hmem.2
  · -- `g_int` non-empty
    refine allFin_eq_true.mpr ?_
    intro i
    apply (toQ_le _ _).mpr
    have hmem := r.J.g_mem i
    show ((r.X.g i).toQI).lo ≤ ((r.X.g i).toQI).hi
    rw [← r.ok.g i]
    exact_mod_cast le_trans hmem.1 hmem.2
  · -- read `H_int` entries non-empty
    refine allFin_eq_true.mpr ?_
    intro i
    refine allFin_eq_true.mpr ?_
    intro j
    by_cases hij : j ≤ i
    · rw [dif_pos hij]
      apply (toQ_le _ _).mpr
      have hmem := r.J.e_mem cC r.J.hc i j hij
      have heq := hint_toQI r i j hij
      show ((r.X.e i j).toQI).lo ≤ ((r.X.e i j).toQI).hi
      rw [heq]
      exact_mod_cast le_trans hmem.1 hmem.2
    · rw [dif_neg hij]

/-- **The Variant A checker passes** on the data built from the leaf's root
jet (the slack is the leaf's own `dSlackOk`, read through `Fold`). -/
theorem pilotCheck (r : LeafJet) (hslack : dSlackOk c549Wq r.X = true) :
    tmCheckA (pilotCert r) = true := by
  simp only [tmCheckA, Bool.and_eq_true]
  refine ⟨⟨⟨⟨pilotBox_check, pilotCenterOk r⟩, pilotWidthOk r⟩, pilotIntervalsOk r⟩, ?_⟩
  simp only [pilotCert]
  rw [pilotToJet]
  exact hslack

/-! ## The same positivity conclusion as the landed leaf -/

/-- **End to end**: `tmCheckA_sound` on the certificate built from the leaf's
root jet proves `r.f > 0` on the whole leaf box. -/
theorem pilot_leaf_pos (r : LeafJet) (hslack : dSlackOk c549Wq r.X = true) :
    ∀ x ∈ pilotBox.toSet, 0 < r.f x := by
  refine tmCheckA_sound (n := 6) (f := r.f) (cert := pilotCert r) ?_ ?_
  · exact pilotValid r
  · exact pilotCheck r hslack

/-- **Same statement as `C549NLI0.leaf_pos`**, proved through the Variant A
certificate path (no reference to the leaf's own proof term). -/
theorem pilot_leaf_pos_sRoot :
    ∀ x ∈ ctxC.D, 0 < (sRoot c549Cert ctxC sStepC).f x := by
  obtain ⟨root, rest, r, rs, hdata, hfold, hr, hslack⟩ := exists_dataRoot
  have hs : sRoot c549Cert ctxC sStepC = r := sRoot_eq hfold
  rw [hs]
  have hsl : dSlackOk c549Wq r.X = true := hslack
  exact pilot_leaf_pos r hsl

/-- The pilot conclusion restated in `leaf_pos`'s exact form. -/
theorem pilot_same_statement :
    ∀ x ∈ ctxC.D,
      0 < ((sRoot c549Cert ctxC sStepC : SJet ctxC.D ctxC.c ctxC.wQ)).f x :=
  pilot_leaf_pos_sRoot

/-! ## The exact slack of the certificate data -/

/-- The leaf's exact rational slack, read off the data fold:
`f_int.lo − (Σ_i w_i|g_i| + err/2)`. -/
noncomputable def pilotSlack : ℚ :=
  match dataFold with
  | some (root :: _) => root.v.lo.toQ - (dInfl c549Wq root).toQ
  | _ => 0

/-- The exact rational in the `C549NLI0` header (v2 kit semantics);
`(pilotSlackRef : ℚ)` cast to `Float` is `0.25393418331904016`. -/
def pilotSlackRef : ℚ :=
  (735089240382082731723550444501942754734176875638665181951184203430253915909009995997 : ℚ) /
    2894802230932904885589274625217197696331749616641014100986439600197828240998400000000

/-- **The Lean-side slack is exactly the generator/leaf-side rational.** -/
theorem pilotSlack_eq : pilotSlack = pilotSlackRef := by
  decide +kernel

/-- The slack is the certificate's slack at the semantic root: the data fold's
root is the semantic root's data (`exists_dataRoot`). -/
theorem pilotSlack_data :
    ∃ (r : LeafJet) (rs : List LeafJet),
      Fold sStepC c549Cert.nodes [] = some (r :: rs) ∧
        pilotSlack = (r.X.v).lo.toQ - (dInfl c549Wq r.X).toQ := by
  obtain ⟨root, rest, r, rs, hfold, hsem, hr, hslack⟩ := exists_dataRoot
  refine ⟨r, rs, hsem, ?_⟩
  unfold pilotSlack
  rw [hfold]
  show root.v.lo.toQ - (dInfl c549Wq root).toQ
      = (r.X.v).lo.toQ - (dInfl c549Wq r.X).toQ
  rw [hr]

/-- **One statement covering the numeric and the certificate sides**: the
extracted root's certificate passes `tmCheckA` and its exact slack is
`pilotSlackRef`. -/
theorem pilot_slack_certified :
    ∃ (r : LeafJet) (rs : List LeafJet),
      Fold sStepC c549Cert.nodes [] = some (r :: rs) ∧
        pilotSlack = (r.X.v).lo.toQ - (dInfl c549Wq r.X).toQ ∧
          tmCheckA (pilotCert r) = true := by
  obtain ⟨root, rest, r, rs, hfold, hsem, hr, hslack⟩ := exists_dataRoot
  refine ⟨r, rs, hsem, ?_, pilotCheck r hslack⟩
  unfold pilotSlack
  rw [hfold]
  show root.v.lo.toQ - (dInfl c549Wq root).toQ
      = (r.X.v).lo.toQ - (dInfl c549Wq r.X).toQ
  rw [hr]

/-! ## Negative controls -/

/-- Centre moved out of the box (`c = 6 ∉ [4, 11469/2500]`). -/
def dataBadCenter : AffineData 6 := { pilotShape with c := fun _ => (⟨6, 0⟩ : QR) }
theorem badCenter_rejected : tmCheckA ⟨pilotBox, dataBadCenter⟩ = false := by decide

/-- Declared half-width smaller than the true radius (`w = 0 < 1469/5000`). -/
def dataBadWidth : AffineData 6 := { pilotShape with w := fun _ => (⟨0, 0⟩ : QR) }
theorem badWidth_rejected : tmCheckA ⟨pilotBox, dataBadWidth⟩ = false := by decide

/-- Reversed `f_int` endpoints (`lo = 1 > hi = 0`). -/
def dataBadFint : AffineData 6 :=
  { pilotShape with fint := ⟨(⟨1, 0⟩ : QR), (⟨0, 0⟩ : QR)⟩ }
theorem badFint_rejected : tmCheckA ⟨pilotBox, dataBadFint⟩ = false := by decide

/-- Reversed Hessian endpoints on every entry (`lo = 1 > hi = 0`). -/
def dataBadHint : AffineData 6 :=
  { pilotShape with Hint := fun _ _ => ⟨(⟨1, 0⟩ : QR), (⟨0, 0⟩ : QR)⟩ }
theorem badHint_rejected : tmCheckA ⟨pilotBox, dataBadHint⟩ = false := by decide

/-- A forged `f_int` entirely negative (`[-2,-1]`): the slack check fails. -/
def dataForgedFintShape : AffineData 6 :=
  { pilotShape with fint := ⟨(⟨-2, 0⟩ : QR), (⟨-1, 0⟩ : QR)⟩ }
theorem forgedFintShape_rejected : tmCheckA ⟨pilotBox, dataForgedFintShape⟩ = false := by
  decide

/-- The same forgery on the leaf's own data: `ValidA` fails, because the leaf
value at the centre is positive (`pilot_leaf_pos`) while `f_int ≤ -1`. -/
def dataForgedFint (r : LeafJet) : AffineData 6 :=
  { pilotData r with fint := ⟨(⟨-2, 0⟩ : QR), (⟨-1, 0⟩ : QR)⟩ }

theorem forgedFint_notValid :
    ∃ (r : LeafJet) (rs : List LeafJet),
      Fold sStepC c549Cert.nodes [] = some (r :: rs) ∧
        ¬ ValidA r.f pilotBox (dataForgedFint r) := by
  obtain ⟨root, rest, r, rs, hfold, hsem, hr, hslack⟩ := exists_dataRoot
  refine ⟨r, rs, hsem, ?_⟩
  intro hV
  have hcR : (dataForgedFint r).cR = (pilotData r).cR := rfl
  have hmem := hV.f_mem
  rw [hcR] at hmem
  have hx : (pilotData r).cR ∈ pilotBox.toSet := by
    show cC ∈ ctxC.D
    exact r.J.hc
  have hpos : 0 < r.f (pilotData r).cR := pilot_leaf_pos r hslack _ hx
  have hcast : (((dataForgedFint r).fint.toQI).hi : ℝ) = -1 := by
    norm_num [dataForgedFint, pilotData, QI.toQI, QR.toQ]
  have hle : r.f (pilotData r).cR ≤ 0 := by linarith [hmem.2, hcast]
  linarith

/-! ## Axiom audit -/

#print axioms exists_dataRoot
#print axioms pilotSlack_eq
#print axioms pilotSlack_data
#print axioms pilot_slack_certified
#print axioms pilotValid
#print axioms pilotCheck
#print axioms pilot_leaf_pos
#print axioms pilot_leaf_pos_sRoot
#print axioms badCenter_rejected
#print axioms badWidth_rejected
#print axioms badFint_rejected
#print axioms badHint_rejected
#print axioms forgedFintShape_rejected
#print axioms forgedFint_notValid

end PilotC549
end Kepler.Text.TaylorCert
