/-
Kepler.Nli.T11Direct.K2Align — lane `t11-direct-20-close-w1` (2026-12-10).

Universal `d`-dimensional soundness & DAG alignment bridge connecting the
strictly zero-Mathlib `K2Core` checker (`d = 3` and `d = 4`) to
`PackedFuseSymK2` + `checkNLI_of_packedCheckK2` + `PadeMatan`:
1. Polymorphic `{d : Nat}` homomorphism `K2Core` → `Wt0Jet`/`Packed` (`coreLeaf_pos`).
2. Formal `QInterval.mem` proofs for all 5 tag-7 literals (including `litPi4 = π/4`).
3. Universal `checkTree_sound` for top-down guillotine cover trees with symmetry
   pruning and arbitrary disjunctive DAG tags.
4. Modular relative-offset `FoldC` alignment lemmas for `pushAff3`, `pushDelta`,
   `pushD4`, `pushRho`, `pushDih` (plain & Möbius `π/4`), `pushTaumFromSD`,
   `mkTaum3DDag`, `mk5405Dag4D`, `mk2314Dag4D`, `mkPade1Dag3D`,
   `mk7796Poly1Dag4D`, and `mk7796Poly2Dag4D`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
import Kepler.Nli.T11Direct.K2Core
import Kepler.Nli.T11Direct.PadeMatan
import Kepler.Nli.Has140.Has140MonoKit
import Kepler.Text.TaylorCert.PackedToNLI6TermK2

set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace Kepler.Nli.T11Direct.K2Align

open Kepler.Text
open Kepler.Nli.T11Direct.K2Core
open Kepler.Nli.T11Direct.PadeMatan
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI dZero dOne dTwo dZeroI dCst QR.toQ toQ_le toQ_lt toQ_mul toQ_add toQ_sub toQ_neg toQ_dZero)
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorSecond.NLI6.Has1Family
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace (coversJet coversJet_refl s1TagOK)
open Kepler.Text.TaylorCert.NliKit (litSJet mkCtx nliBox)

/-! ## 1. Polymorphic `{d : Nat}` embedding `K2Core` → `Wt0Jet` / `Packed` -/

def toQR (x : CQR) : QR := ⟨x.n, x.d⟩
def toQI (I : CQI) : QI := ⟨toQR I.lo, toQR I.hi⟩
def toPInt (x : CPInt) : PInt := ⟨x.n⟩
def toPQI (I : CPQI) : PQI := ⟨toPInt I.lo, toPInt I.hi⟩

def toPJet {d : Nat} (X : CPJet d) : PJet d :=
  ⟨toPQI X.v, fun i => toPQI (X.g i), fun i j => toPQI (X.e i j)⟩

noncomputable def cqrToR (x : CQR) : ℝ := ((toQR x).toQ : ℝ)

def litQI : Nat → QI
  | 0 => (toPQI litPi2).toQI
  | 1 => (toPQI litSol0).toQI
  | 2 => (toPQI litCLy).toQI
  | 3 => (toPQI litOnePlusC1Pi).toQI
  | 4 => (toPQI litPi4).toQI
  | _ => dZeroI

def litJet (d k : Nat) : Jet d := NLI6.dCst (litQI k)

def toNNode (d : Nat) (nd : CNode) : NNode d :=
  ⟨nd.op, nd.a, nd.b, toQR nd.p0, toQR nd.p1, toQR nd.p2, toQR nd.p3, 0, 0,
    if nd.op = 7 then litJet d nd.a else dZeroJet d⟩

private theorem toQR_add (a b : CQR) : toQR (a.add b) = (toQR a).add (toQR b) := rfl
private theorem toQR_le (a b : CQR) : a.le b = (toQR a).le (toQR b) := rfl
private theorem toPInt_le (a b : CPInt) : a.le b = (toPInt a).le (toPInt b) := rfl
private theorem toPInt_add (a b : CPInt) : toPInt (a.add b) = (toPInt a).add (toPInt b) := rfl
private theorem toPInt_sub (a b : CPInt) : toPInt (a.sub b) = (toPInt a).sub (toPInt b) := rfl
private theorem toPInt_neg (a : CPInt) : toPInt a.neg = (toPInt a).neg := rfl
private theorem toPInt_mulUp (a b : CPInt) : toPInt (a.mulUp b) = (toPInt a).mulUp (toPInt b) := rfl
private theorem toPQI_add (I J : CPQI) : toPQI (I.add J) = (toPQI I).add (toPQI J) := rfl
private theorem toPQI_mul (I J : CPQI) : toPQI (I.mul J) = (toPQI I).mul (toPQI J) := rfl

private theorem toQR_inv (a : CQR) : toQR a.inv = (toQR a).inv := by
  unfold CQR.inv QR.inv toQR; split_ifs <;> rfl

private theorem toQR_max (a b : CQR) : toQR (a.max b) = QR.max (toQR a) (toQR b) := by
  unfold CQR.max QR.max; rw [toQR_le]; split_ifs <;> rfl

private theorem toQR_min (a b : CQR) : toQR (a.min b) = QR.min (toQR a) (toQR b) := by
  unfold CQR.min QR.min; rw [toQR_le]; split_ifs <;> rfl

private theorem toQI_mul (I J : CQI) : toQI (I.mul J) = (toQI I).mul (toQI J) := by
  unfold CQI.mul QI.mul toQI; simp only [toQR_min, toQR_max]; rfl

private theorem toQI_inv (I : CQI) : toQI I.inv = (toQI I).inv := by
  unfold CQI.inv QI.inv toQI; simp only [toQR_min, toQR_max, toQR_inv]

private theorem toQI_scale (q : CQR) (I : CQI) : toQI (CQI.scale q I) = QI.scale (toQR q) (toQI I) :=
  toQI_mul ⟨q, q⟩ I

private theorem toQI_atanR (V : CQI) : toQR (CQI.atanR V) = atanR (toQI V) := by
  unfold CQI.atanR atanR; simp only [toQR_max]; rfl

private theorem toQI_atanSqMax (V : CQI) : toQR (CQI.atanSqMax V) = atanSqMax (toQI V) := by
  unfold CQI.atanSqMax atanSqMax; rw [← toQI_atanR]; rfl

private theorem toQI_atanSqMin (V : CQI) : toQR (CQI.atanSqMin V) = atanSqMin (toQI V) := by
  unfold CQI.atanSqMin atanSqMin
  have hcond : (V.lo.le cZero && cZero.le V.hi) = ((toQI V).lo.le dZero && dZero.le (toQI V).hi) := rfl
  rw [hcond]; split_ifs
  · rfl
  · rw [toQR_min]; rfl

private theorem toQI_atanFirstRaw (V : CQI) : toQI (CQI.atanFirstRaw V) = atanFirstRaw (toQI V) := by
  unfold CQI.atanFirstRaw atanFirstRaw
  change ({ lo := toQR (CQR.add cOne (CQI.atanSqMax V)).inv,
            hi := toQR (CQR.add cOne (CQI.atanSqMin V)).inv } : QI) =
         ({ lo := (QR.add dOne (atanSqMax (toQI V))).inv,
            hi := (QR.add dOne (atanSqMin (toQI V))).inv } : QI)
  rw [toQR_inv, toQR_inv, toQR_add, toQR_add, toQI_atanSqMax, toQI_atanSqMin]; rfl

private theorem toPInt_max (a b : CPInt) : toPInt (a.max b) = PInt.max (toPInt a) (toPInt b) := by
  unfold CPInt.max PInt.max; rw [toPInt_le]; split_ifs <;> rfl

private theorem toPInt_min (a b : CPInt) : toPInt (a.min b) = PInt.min (toPInt a) (toPInt b) := by
  unfold CPInt.min PInt.min; rw [toPInt_le]; split_ifs <;> rfl

private theorem toPInt_iabsUp (I : CPQI) : toPInt (CPQI.iabsUp I) = PInt.iabsUp (toPQI I) := by
  unfold CPQI.iabsUp PInt.iabsUp
  change toPInt (if I.hi.n ≤ -I.lo.n then ⟨-I.lo.n⟩ else ⟨I.hi.n⟩) =
    if I.hi.n ≤ -I.lo.n then ⟨-I.lo.n⟩ else ⟨I.hi.n⟩
  split_ifs <;> rfl

private theorem toPQI_pack (I : CQI) : toPQI (CPQI.pack I) = packQI (toQI I) := rfl

private theorem toPQI_mulS (I J : CPQI) : toPQI (I.mulS J) = (toPQI I).mulS (toPQI J) := by
  unfold CPQI.mulS PQI.mulS toPQI toPInt cPFloor pFloor cPCeil pCeil cPS pS
  split_ifs <;> rfl

private theorem toPQI_pInv (I : CPQI) : toPQI (cPInv I) = pInv (toPQI I) := by
  unfold cPInv pInv; rw [toPQI_pack, toQI_inv]; rfl

private theorem toPQI_pInvFirst (I : CPQI) : toPQI (cPInvFirst I) = pInvFirst (toPQI I) := by
  unfold cPInvFirst pInvFirst; rw [← toPQI_pInv]; rfl

private theorem toPQI_pInvSecond (I : CPQI) : toPQI (cPInvSecond I) = pInvSecond (toPQI I) := by
  unfold cPInvSecond pInvSecond; rw [← toPQI_pInv]; rfl

private theorem toPQI_pSqFactor (V : CQI) : toPQI (cPSqFactor V) = pSqFactor (toQI V) := by
  unfold cPSqFactor pSqFactor; rw [toPQI_pInv, toPQI_pack, toQI_scale]; rfl

private theorem toPQI_pSqFactorP (W : CPQI) : toPQI (cPSqFactorP W) = pSqFactorP (toPQI W) := by
  unfold cPSqFactorP pSqFactorP; rw [toPQI_pInv, toPQI_pack, toQI_scale]; rfl

private theorem toPQI_pSqSecond (V : CQI) (W : CPQI) :
    toPQI (cPSqSecond V W) = pSqSecond (toQI V) (toPQI W) := by
  unfold cPSqSecond pSqSecond; rw [← toPQI_pSqFactor, ← toPQI_pSqFactorP]; rfl

private theorem cPScaleTwoOK_eq (V : CQI) : cPScaleTwoOK V = pScaleTwoOK (toQI V) := by
  unfold cPScaleTwoOK pScaleTwoOK
  have hp : toPQI (CPQI.pack (CQI.scale cTwo V)) = packQI (QI.scale dTwo (toQI V)) := by
    rw [toPQI_pack, toQI_scale]; rfl
  change Wt0Jet.dInvOK (toPQI (CPQI.pack (CQI.scale cTwo V))).toQI = _
  rw [hp]

private theorem cPScaleTwoPOK_eq (W : CPQI) : cPScaleTwoPOK W = pScaleTwoPOK (toPQI W) := by
  unfold cPScaleTwoPOK pScaleTwoPOK
  have hp : toPQI (CPQI.pack (CQI.scale cTwo W.toCQI)) = packQI (QI.scale dTwo (toPQI W).toQI) := by
    rw [toPQI_pack, toQI_scale]; rfl
  change Wt0Jet.dInvOK (toPQI (CPQI.pack (CQI.scale cTwo W.toCQI))).toQI = _
  rw [hp]

private theorem toPJet_eL {d : Nat} (X : CPJet d) (i j : Fin d) :
    toPQI (X.eL i j) = (toPJet X).eL i j := by
  unfold CPJet.eL PJet.eL toPJet; split_ifs <;> rfl

private theorem foldl_toPInt {α : Type} (l : List α) (f : α → CPInt) (g : α → PInt)
    (hfg : ∀ a, toPInt (f a) = g a) (init : CPInt) :
    toPInt (l.foldl (fun acc a => acc.add (f a)) init) =
      l.foldl (fun acc a => acc.add (g a)) (toPInt init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    have h1 : toPInt (init.add (f a)) = (toPInt init).add (g a) := by rw [← hfg a]; rfl
    rw [ih (init.add (f a)), h1]

private theorem toPInt_cSum2 {d : Nat} (w : Fin d → CPInt) (X : CPJet d) :
    toPInt (cSum2 w X) = pSum2 (fun i => toPInt (w i)) (toPJet X) := by
  unfold cSum2 pSum2
  refine foldl_toPInt (List.finRange d) _ _ (fun i => ?_) ⟨0⟩
  change toPInt ((w i).mulUp (CPQI.iabsUp (X.g i))) = (toPInt (w i)).mulUp (PInt.iabsUp (toPQI (X.g i)))
  rw [toPInt_mulUp, toPInt_iabsUp]

private theorem toPInt_cErr {d : Nat} (w : Fin d → CPInt) (X : CPJet d) :
    toPInt (cErr w X) = pErr (fun i => toPInt (w i)) (toPJet X) := by
  unfold cErr pErr
  refine foldl_toPInt (List.finRange d) _ _ (fun i => ?_) ⟨0⟩
  have hinner : toPInt ((List.finRange d).foldl
      (fun racc j => racc.add ((w j).mulUp (CPQI.iabsUp (X.eL i j)))) ⟨0⟩) =
      (List.finRange d).foldl
      (fun racc j => racc.add ((toPInt (w j)).mulUp (PInt.iabsUp ((toPJet X).eL i j)))) ⟨0⟩ :=
    foldl_toPInt (List.finRange d) _ _ (fun j => by rw [toPInt_mulUp, toPInt_iabsUp, toPJet_eL]) ⟨0⟩
  rw [← hinner]; rfl

private theorem toPInt_cInfl {d : Nat} (w : Fin d → CPInt) (X : CPJet d) :
    toPInt (cInfl w X) = pInfl (fun i => toPInt (w i)) (toPJet X) := by
  unfold cInfl pInfl; rw [← toPInt_cSum2, ← toPInt_cErr]; rfl

private theorem toPQI_cVB {d : Nat} (w : Fin d → CPInt) (X : CPJet d) :
    toPQI (cVB w X) = pVB (fun i => toPInt (w i)) (toPJet X) := by
  unfold cVB pVB; rw [← toPInt_cInfl]; rfl

private theorem toPQI_cPB {d : Nat} (w : Fin d → CPInt) (X : CPJet d) (i : Fin d) :
    toPQI (cPB w X i) = pPB (fun i => toPInt (w i)) (toPJet X) i := by
  unfold cPB pPB
  have hinner : toPInt ((List.finRange d).foldl
      (fun acc k => acc.add ((w k).mulUp (CPQI.iabsUp (X.eL i k)))) ⟨0⟩) =
      (List.finRange d).foldl
      (fun acc k => acc.add ((toPInt (w k)).mulUp (PInt.iabsUp ((toPJet X).eL i k)))) ⟨0⟩ :=
    foldl_toPInt (List.finRange d) _ _ (fun k => by rw [toPInt_mulUp, toPInt_iabsUp, toPJet_eL]) ⟨0⟩
  dsimp only; rw [← hinner]; rfl

private theorem toPQI_cAtanPolyP (k m : Nat) (U : CPQI) :
    toPQI (cAtanPolyP k m U) = atanPolyP k m (toPQI U) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp only [cAtanPolyP, atanPolyP]; rw [← ih (k + 1)]; rfl

private theorem toPInt_cAtanLoPoly (s : CPInt) : toPInt (cAtanLoPoly s) = pAtanLoPoly (toPInt s) := by
  unfold cAtanLoPoly pAtanLoPoly
  change (toPQI (CPQI.mul ⟨s, s⟩ (cAtanPolyP 0 10 (CPQI.mul ⟨s, s⟩ ⟨s, s⟩)))).lo = _
  rw [toPQI_mul, toPQI_cAtanPolyP, toPQI_mul]; rfl

private theorem toPInt_cAtanHiPoly (s : CPInt) : toPInt (cAtanHiPoly s) = pAtanHiPoly (toPInt s) := by
  unfold cAtanHiPoly pAtanHiPoly
  change (toPQI (CPQI.mul ⟨s, s⟩ (cAtanPolyP 0 9 (CPQI.mul ⟨s, s⟩ ⟨s, s⟩)))).hi = _
  rw [toPQI_mul, toPQI_cAtanPolyP, toPQI_mul]; rfl

private theorem toPInt_cAtanLoPt (q : CPInt) : toPInt (cAtanLoPt q) = pAtanLoPt (toPInt q) := by
  unfold cAtanLoPt pAtanLoPt cAtanLoB4 pAtanLoB4
  have hc1 : cOne.le q.toCQR = dOne.le (toPInt q).toQR := rfl
  have hc2 : cZero.le q.toCQR = dZero.le (toPInt q).toQR := rfl
  have hc3 : cOne.neg.le q.toCQR = (QR.neg dOne).le (toPInt q).toQR := rfl
  rw [hc1, hc2, hc3]; split_ifs
  · rw [toPInt_sub, toPInt_cAtanHiPoly]; rfl
  · exact toPInt_cAtanLoPoly q
  · rw [toPInt_neg, toPInt_cAtanHiPoly]; rfl
  · rw [toPInt_sub, toPInt_cAtanLoPoly]; rfl

private theorem toPInt_cAtanHiPt (q : CPInt) : toPInt (cAtanHiPt q) = pAtanHiPt (toPInt q) := by
  unfold cAtanHiPt pAtanHiPt cAtanHiB4 pAtanHiB4
  have hc1 : cOne.le q.toCQR = dOne.le (toPInt q).toQR := rfl
  have hc2 : cZero.le q.toCQR = dZero.le (toPInt q).toQR := rfl
  have hc3 : cOne.neg.le q.toCQR = (QR.neg dOne).le (toPInt q).toQR := rfl
  rw [hc1, hc2, hc3]; split_ifs
  · rw [toPInt_sub, toPInt_cAtanLoPoly]; rfl
  · exact toPInt_cAtanHiPoly q
  · rw [toPInt_neg, toPInt_cAtanLoPoly]; rfl
  · rw [toPInt_sub, toPInt_cAtanHiPoly]; rfl

private theorem toPQI_cAtanValuePX (V : CPQI) :
    toPQI (cAtanValuePX V) = pAtanValuePX (toPQI V) := by
  unfold cAtanValuePX pAtanValuePX toPQI; rw [toPInt_cAtanLoPt, toPInt_cAtanHiPt]

private theorem toPInt_cPR (V : CPQI) : toPInt (cPR V) = pR (toPQI V) := by
  unfold cPR pR; simp only [toPInt_max]; rfl

private theorem toPInt_cPSqMinLo (V : CPQI) : toPInt (cPSqMinLo V) = pSqMinLo (toPQI V) := by
  unfold cPSqMinLo pSqMinLo
  have h1 : (V.lo.le cPZero && cPZero.le V.hi) = ((toPQI V).lo.le pZero && pZero.le (toPQI V).hi) := rfl
  have h2 : cPZero.le V.lo = pZero.le (toPQI V).lo := rfl
  rw [h1, h2]; split_ifs <;> rfl

private theorem toPInt_cPWideB (R r2 : CPInt) :
    toPInt (cPWideB R r2) = pWideB (toPInt R) (toPInt r2) := by
  unfold cPWideB pWideB
  have h1 : R.le cPOne = (toPInt R).le pOne := rfl
  rw [h1]; split_ifs <;> rw [toPInt_min] <;> rfl

private theorem toPQI_cPCapTight (V : CPQI) : toPQI (cPCapTight V) = pCapTight (toPQI V) := by
  unfold cPCapTight pCapTight
  change ({ lo := toPInt (cPWideB (cPR V) (cPSqMinLo V)).neg,
            hi := toPInt (cPWideB (cPR V) (cPSqMinLo V)) } : PQI) = _
  rw [toPInt_neg, toPInt_cPWideB, toPInt_cPR, toPInt_cPSqMinLo]

private theorem pjet_mk_eq {d : Nat} {v1 v2 : PQI} {g1 g2 : Fin d → PQI}
    {e1 e2 : Fin d → Fin d → PQI}
    (hv : v1 = v2) (hg : g1 = g2) (he : e1 = e2) :
    (⟨v1, g1, e1⟩ : PJet d) = ⟨v2, g2, e2⟩ := by
  rw [hv, hg, he]

private theorem toPJet_cPMulJetK {d : Nat} (A B : CPJet d) :
    toPJet (cPMulJetK A B) = pMulJetK (toPJet A) (toPJet B) := by
  refine pjet_mk_eq (toPQI_mulS A.v B.v) (funext fun i => toPQI_mulS B.v (A.g i)) ?_
  funext i j
  change toPQI (if j ≤ i then B.v.mulS (A.e i j) else B.v.mulS (A.e j i)) =
    if j ≤ i then (toPQI B.v).mulS (toPQI (A.e i j)) else (toPQI B.v).mulS (toPQI (A.e j i))
  split_ifs <;> exact toPQI_mulS B.v _

private theorem toPJet_cPMulJetS {d : Nat} (w : Fin d → CPInt) (A B : CPJet d) :
    toPJet (cPMulJetS w A B) = pMulJetS (fun i => toPInt (w i)) (toPJet A) (toPJet B) := by
  refine pjet_mk_eq (toPQI_mulS A.v B.v) ?_ ?_
  · funext i; change toPQI ((A.v.mulS (B.g i)).add (B.v.mulS (A.g i))) = _
    rw [toPQI_add, toPQI_mulS, toPQI_mulS]; rfl
  · funext i j; dsimp only [toPJet, cPMulJetS, pMulJetS]
    split_ifs <;> simp only [toPQI_add, toPQI_mulS, toPQI_cVB, toPQI_cPB] <;> rfl

private theorem toPJet_cPInvJetS {d : Nat} (w : Fin d → CPInt) (A : CPJet d) :
    toPJet (cPInvJetS w A) = pInvJetS (fun i => toPInt (w i)) (toPJet A) := by
  refine pjet_mk_eq (toPQI_pInv A.v) ?_ ?_
  · funext i; change toPQI ((cPInvFirst A.v).mulS (A.g i)) = _
    rw [toPQI_mulS, toPQI_pInvFirst]; rfl
  · funext i j; dsimp only [toPJet, cPInvJetS, pInvJetS]
    simp only [toPQI_add, toPQI_mulS, toPQI_pInvFirst, toPQI_pInvSecond, toPQI_cVB, toPQI_cPB]; rfl

private theorem toPJet_cPSqrtJetS {d : Nat} (w : Fin d → CPInt) (V1 V2 : CQI) (A : CPJet d) :
    toPJet (cPSqrtJetS w V1 V2 A) =
      pSqrtJetS (fun i => toPInt (w i)) (toQI V1) (toQI V2) (toPJet A) := by
  refine pjet_mk_eq (toPQI_pack V1) ?_ ?_
  · funext i; change toPQI ((cPSqFactor V1).mulS (A.g i)) = _
    rw [toPQI_mulS, toPQI_pSqFactor]; rfl
  · funext i j; dsimp only [toPJet, cPSqrtJetS, pSqrtJetS]
    simp only [toPQI_add, toPQI_mulS, toPQI_pSqFactor, toPQI_pSqSecond, toPQI_cVB, toPQI_cPB]; rfl

private theorem toPJet_cPAtanNativeJetSX {d : Nat} (w : Fin d → CPInt) (A : CPJet d) :
    toPJet (cPAtanNativeJetSX w A) = pAtanNativeJetSX (fun i => toPInt (w i)) (toPJet A) := by
  refine pjet_mk_eq (toPQI_cAtanValuePX A.v) ?_ ?_
  · funext i; change toPQI ((CPQI.pack (CQI.atanFirstRaw A.v.toCQI)).mulS (A.g i)) = _
    rw [toPQI_mulS, toPQI_pack, toQI_atanFirstRaw]; rfl
  · funext i j; dsimp only [toPJet, cPAtanNativeJetSX, pAtanNativeJetSX, pAtanNativeJetTS]
    have h1 : toPQI (cVB w A) = pVB (fun i => toPInt (w i)) (toPJet A) := toPQI_cVB w A
    have h3 : toPQI (CPQI.pack (CQI.atanFirstRaw (cVB w A).toCQI)) =
        packQI (atanFirstRaw (pVB (fun i => toPInt (w i)) (toPJet A)).toQI) := by
      rw [toPQI_pack, toQI_atanFirstRaw]; change packQI (atanFirstRaw (toPQI (cVB w A)).toQI) = _; rw [h1]
    simp only [toPQI_add, toPQI_mulS, toPQI_cPCapTight, toPQI_cPB, h1, h3]; rfl

private theorem nthOptC_map {α β : Type} (f : α → β) :
    ∀ (l : List α) (k : Nat), nthOptG (l.map f) k = (nthOptC l k).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => nthOptC_map f xs k

private theorem idxGetC_map {α β : Type} (f : α → β) (l : List α) (i : Nat) :
    idxGetG (l.map f) i = (idxGetC l i).map f := by
  unfold idxGetG idxGetC; rw [List.length_map]; exact nthOptC_map f l (l.length - 1 - i)

/-! ## 2. Formal membership for all 5 tag-7 literals (including `π / 4`) -/

theorem mem_litPi2 : (litQI 0).toQI.mem (Real.pi / 2) := by
  have hp := Kepler.Text.TaylorCert.JetTrace.jpiV_mem
  simp only [QInterval.mem, QI.toQI] at hp ⊢
  have hlo : (litQI 0).lo.le (QR.mul ⟨1, 1⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.lo) = true := by decide +kernel
  have hhi : (QR.mul ⟨1, 1⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.hi).le (litQI 0).hi = true := by decide +kernel
  constructor
  · have hq := (toQ_le _ _).mp hlo
    rw [toQ_mul, show (⟨1, 1⟩ : QR).toQ = 1 / 2 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq; push_cast at hr; linarith [hp.1]
  · have hq := (toQ_le _ _).mp hhi
    rw [toQ_mul, show (⟨1, 1⟩ : QR).toQ = 1 / 2 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq; push_cast at hr; linarith [hp.2]

theorem mem_litSol0 : (litQI 1).toQI.mem sol0 := by
  have hs : FhbSeamKit6.sol0V.toQI.mem sol0 := FhbSeamKit6.sol0VMem
  simp only [QInterval.mem, QI.toQI] at hs ⊢
  have hlo : (litQI 1).lo.le FhbSeamKit6.sol0V.lo = true := by decide +kernel
  have hhi : FhbSeamKit6.sol0V.hi.le (litQI 1).hi = true := by decide +kernel
  constructor
  · have hr := (Rat.cast_le (K := ℝ)).mpr ((toQ_le _ _).mp hlo); linarith [hs.1]
  · have hr := (Rat.cast_le (K := ℝ)).mpr ((toQ_le _ _).mp hhi); linarith [hs.2]

theorem mem_litCLy : (litQI 2).toQI.mem (const1 * (25 / 13 : ℝ)) := mem_cLy

theorem mem_litOnePlusC1Pi : (litQI 3).toQI.mem ((1 + const1) * Real.pi) := by
  have heq : (1 + const1) * Real.pi = Real.pi + sol0 := by
    have hcon := T11Pilot.const1_eq_arctan
    have hsol := HOL26.sol0r_eq
    have hc : HOL26.const1r = const1 := by
      have hinv : ((Real.sqrt 8)⁻¹ : ℝ) = 1 / Real.sqrt 8 := (one_div _).symm
      unfold HOL26.const1r; rw [hsol, hinv, hcon]; field_simp [Real.pi_ne_zero]
    rw [← hc]; unfold HOL26.const1r
    have hsol_def : HOL26.sol0r = sol0 := rfl
    rw [hsol_def]; field_simp [Real.pi_ne_zero]
  rw [heq]
  have hp := Kepler.Text.TaylorCert.JetTrace.jpiV_mem
  have hs : FhbSeamKit6.sol0V.toQI.mem sol0 := FhbSeamKit6.sol0VMem
  simp only [QInterval.mem, QI.toQI] at hp hs ⊢
  have hlo : (litQI 3).lo.le (QR.add Kepler.Text.TaylorCert.JetTrace.jpiV.lo FhbSeamKit6.sol0V.lo) = true := by
    decide +kernel
  have hhi : (QR.add Kepler.Text.TaylorCert.JetTrace.jpiV.hi FhbSeamKit6.sol0V.hi).le (litQI 3).hi = true := by
    decide +kernel
  constructor
  · have hq := (toQ_le _ _).mp hlo; rw [toQ_add] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq; push_cast at hr; linarith [hp.1, hs.1]
  · have hq := (toQ_le _ _).mp hhi; rw [toQ_add] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq; push_cast at hr; linarith [hp.2, hs.2]

theorem mem_litPi4 : (litQI 4).toQI.mem (Real.pi / 4) := by
  have hp := Kepler.Text.TaylorCert.JetTrace.jpiV_mem
  simp only [QInterval.mem, QI.toQI] at hp ⊢
  have hlo : (litQI 4).lo.le (QR.mul ⟨1, 3⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.lo) = true := by decide +kernel
  have hhi : (QR.mul ⟨1, 3⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.hi).le (litQI 4).hi = true := by decide +kernel
  constructor
  · have hq := (toQ_le _ _).mp hlo
    rw [toQ_mul, show (⟨1, 3⟩ : QR).toQ = 1 / 4 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq; push_cast at hr; linarith [hp.1]
  · have hq := (toQ_le _ _).mp hhi
    rw [toQ_mul, show (⟨1, 3⟩ : QR).toQ = 1 / 4 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq; push_cast at hr; linarith [hp.2]

def litOK {d : Nat} (nd : NNode d) : Bool :=
  match nd.a with
  | 0 => jetEqN nd.lit (litJet d 0)
  | 1 => jetEqN nd.lit (litJet d 1)
  | 2 => jetEqN nd.lit (litJet d 2)
  | 3 => jetEqN nd.lit (litJet d 3)
  | 4 => jetEqN nd.lit (litJet d 4)
  | _ => false

def preT11 {d : Nat} (nd : NNode d) : Bool :=
  nodeOK nd &&
    (decide (nd.op ≤ 6) || decide (nd.op = 11) || (decide (nd.op = 7) && litOK nd))

private theorem preT11_nodeOK {d : Nat} {nd : NNode d} (h : preT11 nd = true) : nodeOK nd = true :=
  (Bool.and_eq_true_iff.mp h).1

private theorem preT11_vocab {d : Nat} {nd : NNode d} (h : preT11 nd = true) :
    s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := by
  have h2 := (Bool.and_eq_true_iff.mp h).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with (h6 | h11) | ⟨h7, _⟩
  · exact Or.inl (by simp [s1TagOK, h6])
  · exact Or.inr (Or.inr (Or.inl h11))
  · exact Or.inr (Or.inl h7)

private theorem jetEqN_refl_all {d : Nat} (J : Jet d) : jetEqN J J = true := by
  unfold jetEqN
  simp [List.all_eq_true]

private theorem preT11_of_cPreNode (d : Nat) (nd : CNode) (h : cPreNode nd = true)
    (hvar : nd.op = 1 → nd.a < d) :
    preT11 (toNNode d nd) = true := by
  unfold cPreNode at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold preT11 toNNode nodeOK
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · by_cases h1 : nd.op = 1
    · simp [h1, hvar h1]
    · have hne9 : nd.op ≠ 9 := by rcases h with (h6 | h11) | ⟨h7, _⟩ <;> omega
      simp [h1, hne9]
  · rcases h with (h6 | h11) | ⟨h7, ha⟩
    · exact Or.inl (Or.inl h6)
    · exact Or.inl (Or.inr h11)
    · right
      refine ⟨h7, ?_⟩
      simp only [litOK, if_pos h7]
      have ha' : nd.a = 0 ∨ nd.a = 1 ∨ nd.a = 2 ∨ nd.a = 3 ∨ nd.a = 4 := by omega
      rcases ha' with h' | h' | h' | h' | h' <;> simp [h', jetEqN_refl_all]

private theorem cFuseNodes_var_lt {d : Nat} (wp : Fin d → CPInt) (cq : Fin d → CQR) :
    ∀ (nodes : List CNode) (pre out : List (CPJet d)),
      cFuseNodesSymK2 wp cq nodes pre = some out →
      ∀ nd ∈ nodes, nd.op = 1 → nd.a < d
  | [], _, _, _, _, hmem, _ => nomatch hmem
  | nd :: rest, pre, out, h, m, hm, hop => by
    unfold cFuseNodesSymK2 at h
    split at h
    · cases hR : cRuleSymK2 wp cq pre nd with
      | none => simp [hR] at h
      | some R =>
        simp only [hR] at h
        have hstep : cFuseNodesSymK2 wp cq rest (R :: pre) = some out := by
          split at h
          · split at h; exact h; cases h
          · exact h
        rcases List.mem_cons.mp hm with rfl | hm'
        · unfold cRuleSymK2 at hR
          simp only [hop, Nat.reduceEqDiff, ↓reduceIte] at hR
          split at hR
          · assumption
          · cases hR
        · exact cFuseNodes_var_lt wp cq rest (R :: pre) out hstep m hm' hop
    · cases h

noncomputable def valLit : Nat → ℝ
  | 0 => Real.pi / 2
  | 1 => sol0
  | 2 => const1 * (25 / 13 : ℝ)
  | 3 => (1 + const1) * Real.pi
  | 4 => Real.pi / 4
  | _ => 0

noncomputable def sStepT11 {d : Nat} (cert : NLICert d) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode d) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if nd.op = 7 then
    match nd.a with
    | 0 => some (litSJet ctx (Real.pi / 2) (litQI 0) mem_litPi2)
    | 1 => some (litSJet ctx sol0 (litQI 1) mem_litSol0)
    | 2 => some (litSJet ctx (const1 * (25 / 13 : ℝ)) (litQI 2) mem_litCLy)
    | 3 => some (litSJet ctx ((1 + const1) * Real.pi) (litQI 3) mem_litOnePlusC1Pi)
    | 4 => some (litSJet ctx (Real.pi / 4) (litQI 4) mem_litPi4)
    | _ => none
  else stdStep cert ctx prev nd

private theorem sStepT11_sound {d : Nat} (cert : NLICert d) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode d) (X : Jet d),
      preT11 nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStepT11 cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre hev
  have hok := preT11_nodeOK hpre
  have htag := (Bool.and_eq_true_iff.mp hpre).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htag
  by_cases h7 : nd.op = 7
  · have hlit : litOK nd = true := by
      rcases htag with (h6 | h11) | ⟨_, hl⟩ <;> first | exact hl | omega
    have hX : nd.lit = X := by
      cases nd; simp only at h7; subst h7; simpa only [evalStep, Option.some.injEq] using hev
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h7 hlit hX; subst h7
    match a, hlit with
    | 0, hl => exact ⟨litSJet ctx (Real.pi / 2) (litQI 0) mem_litPi2, rfl,
        by simpa [litSJet, litJet] using (jetEqN_sound hl).symm.trans hX⟩
    | 1, hl => exact ⟨litSJet ctx sol0 (litQI 1) mem_litSol0, rfl,
        by simpa [litSJet, litJet] using (jetEqN_sound hl).symm.trans hX⟩
    | 2, hl => exact ⟨litSJet ctx (const1 * (25 / 13 : ℝ)) (litQI 2) mem_litCLy, rfl,
        by simpa [litSJet, litJet] using (jetEqN_sound hl).symm.trans hX⟩
    | 3, hl => exact ⟨litSJet ctx ((1 + const1) * Real.pi) (litQI 3) mem_litOnePlusC1Pi, rfl,
        by simpa [litSJet, litJet] using (jetEqN_sound hl).symm.trans hX⟩
    | 4, hl => exact ⟨litSJet ctx (Real.pi / 4) (litQI 4) mem_litPi4, rfl,
        by simpa [litSJet, litJet] using (jetEqN_sound hl).symm.trans hX⟩
    | _ + 5, hl => cases hl
  · have hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 ∨ nd.op = 12 := by
      rcases htag with (h6 | h11) | ⟨h7', _⟩
      · exact Or.inl h6
      · exact Or.inr (Or.inr (Or.inl h11))
      · exact absurd h7' h7
    obtain ⟨S, hS, hSX⟩ := stdStep_sound_atanW12 cert ctx prev nd X hok hop hev
    exact ⟨S, by simp only [sStepT11, if_neg h7]; exact hS, hSX⟩

/-- Pointwise real evaluation step directly on `CNode`. -/
noncomputable def evalPt {d : Nat} (x : Fin d → ℝ) (prev : List ℝ) (nd : CNode) : Option ℝ :=
  match nd.op with
  | 0 => some (cqrToR nd.p0)
  | 1 => if h : nd.a < d then some (x ⟨nd.a, h⟩) else none
  | 2 => match idxGetC prev nd.a, idxGetC prev nd.b with
         | some A, some B => some (A + B) | _, _ => none
  | 3 => match idxGetC prev nd.a, idxGetC prev nd.b with
         | some A, some B => some (A - B) | _, _ => none
  | 4 => match idxGetC prev nd.a, idxGetC prev nd.b with
         | some A, some B => some (A * B) | _, _ => none
  | 5 => match idxGetC prev nd.a with | some A => some A⁻¹ | none => none
  | 6 => match idxGetC prev nd.a with | some A => some (Real.sqrt A) | none => none
  | 7 => if nd.a < 5 then some (valLit nd.a) else none
  | 11 => match idxGetC prev nd.a with | some A => some (Real.arctan A) | none => none
  | _ => none

private theorem idxGetC_eq_idxGetG {β : Type} (l : List β) (i : Nat) :
    idxGetC l i = idxGetG l i := by
  unfold idxGetC idxGetG
  have h : ∀ (xs : List β) (k : Nat), nthOptC xs k = nthOptG xs k := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons _ _ ih => intro k; cases k with | zero => rfl | succ k' => exact ih k'
  exact h l _

private theorem sStepT11_pt_match {d : Nat} (cert : NLICert d) (ctx : NLCtx cert) (x : Fin d → ℝ)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : CNode) (S : SJet ctx.D ctx.c ctx.wQ)
    (hpre : preT11 (toNNode d nd) = true) (hS : sStepT11 cert ctx prev (toNNode d nd) = some S) :
    evalPt x (prev.map (fun s => s.f x)) nd = some (S.f x) := by
  have htag := (Bool.and_eq_true_iff.mp hpre).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htag
  rcases nd with ⟨op, a, b, p0, p1, p2, p3⟩
  simp only [toNNode] at htag hS ⊢
  by_cases h7 : op = 7
  · subst h7; simp only [sStepT11, if_true] at hS
    match a, hS with
    | 0, hS | 1, hS | 2, hS | 3, hS | 4, hS =>
      injection hS with hS; subst hS; rfl
    | _ + 5, hS => cases hS
  · simp only [sStepT11, if_neg h7] at hS
    have hop : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 11 := by
      rcases htag with (h6 | h11) | ⟨h7', _⟩ <;> omega
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [stdStep, Option.some.injEq] at hS; subst hS; simp [evalPt, cqrToR, toQR, QR.toQ]
    · simp only [stdStep] at hS; split_ifs at hS with ha; injection hS with hS; subst hS; simp [evalPt, ha]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalPt, idxGetC_eq_idxGetG, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalPt, idxGetC_eq_idxGetG, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalPt, idxGetC_eq_idxGetG, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalPt, idxGetC_eq_idxGetG, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalPt, idxGetC_eq_idxGetG, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA, Option.some.injEq] at hS; subst hS
                  simp [evalPt, idxGetC_eq_idxGetG, idxGetG_map, hA]

/-- Polymorphic option fold over `List α`. -/
def FoldC {α β : Type} (step : List β → α → Option β) : List α → List β → Option (List β)
  | [], acc => some acc
  | nd :: rest, acc => match step acc nd with
    | none => none
    | some v => FoldC step rest (v :: acc)

private theorem fold_sStepT11_pt {d : Nat} (cert : NLICert d) (ctx : NLCtx cert) (x : Fin d → ℝ) :
    ∀ (nodes : List CNode) (prev : List (SJet ctx.D ctx.c ctx.wQ))
      (out : List (SJet ctx.D ctx.c ctx.wQ)),
      (∀ nd ∈ nodes, preT11 (toNNode d nd) = true) →
      Fold (sStepT11 cert ctx) (nodes.map (toNNode d)) prev = some out →
      FoldC (evalPt x) nodes (prev.map (fun s => s.f x)) = some (out.map (fun s => s.f x))
  | [], _, _, _, h => by simp only [List.map_nil, Fold, Option.some.injEq] at h; subst h; rfl
  | nd :: rest, prev, out, hpre, h => by
    simp only [List.map_cons, Fold] at h
    cases hS : sStepT11 cert ctx prev (toNNode d nd) with
    | none => simp [hS] at h
    | some S =>
      simp only [hS] at h
      have hf := sStepT11_pt_match cert ctx x prev nd S (hpre nd (by simp)) hS
      simp only [FoldC, hf]
      exact fold_sStepT11_pt cert ctx x rest (S :: prev) out
        (fun m hm => hpre m (by simp [hm])) h

/-! ## 3. Exact equivalence `cCheckFuseSymK2 = true → pCheckFuseSymK2 = true` for arbitrary `d` -/

private theorem floor_floor_div (x : ℚ) (k : ℕ) (hk : 0 < k) :
    ⌊((⌊x * (k : ℚ)⌋ : ℤ) : ℚ) / (k : ℚ)⌋ = ⌊x⌋ := by
  have hkq : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  apply le_antisymm
  · exact Int.floor_mono ((div_le_iff₀ hkq).mpr (Int.floor_le _))
  · rw [Int.le_floor, le_div_iff₀ hkq]
    have h1 : ((⌊x⌋ * (k : ℤ) : ℤ) : ℚ) ≤ x * (k : ℚ) := by
      push_cast; exact mul_le_mul_of_nonneg_right (Int.floor_le x) hkq.le
    exact_mod_cast Int.le_floor.mpr h1

private theorem ceil_ceil_div (x : ℚ) (k : ℕ) (hk : 0 < k) :
    ⌈((⌈x * (k : ℚ)⌉ : ℤ) : ℚ) / (k : ℚ)⌉ = ⌈x⌉ := by
  have hkq : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  apply le_antisymm
  · rw [Int.ceil_le, div_le_iff₀ hkq]
    have h1 : x * (k : ℚ) ≤ ((⌈x⌉ * (k : ℤ) : ℤ) : ℚ) := by
      push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil x) hkq.le
    exact_mod_cast Int.ceil_le.mpr h1
  · exact Int.ceil_mono ((le_div_iff₀ hkq).mpr (Int.le_ceil _))

private theorem packQI_roundQI (I : QI) : packQI (Wt0Jet.roundQI I) = packQI I := by
  have hscale : (HOL2.roundB : ℚ) = (pS : ℚ) * ((2 ^ 160 : ℕ) : ℚ) := by
    norm_num [HOL2.roundB, pS]
  have hlo : (packQI (Wt0Jet.roundQI I)).lo = (packQI I).lo := by
    apply congrArg PInt.mk; apply Rat.intCast_injective
    change ((PQI.pack (Wt0Jet.roundQI I)).lo.n : ℚ) = ((PQI.pack I).lo.n : ℚ)
    rw [pack_lo_cast, pack_lo_cast]
    have hr : (Wt0Jet.roundQI I).lo.toQ =
        ((⌊I.lo.toQ * (HOL2.roundB : ℚ)⌋ : ℤ) : ℚ) / (HOL2.roundB : ℚ) := by
      simp only [Wt0Jet.roundQI, QR.toQ]; rw [Wt0Jet.roundQI_dsucc, Wt0Jet.ediv_grid_lo]
    rw [hr, hscale]
    have hsimp : ((⌊I.lo.toQ * ((pS : ℚ) * ((2 ^ 160 : ℕ) : ℚ))⌋ : ℤ) : ℚ) /
          ((pS : ℚ) * ((2 ^ 160 : ℕ) : ℚ)) * (pS : ℚ) =
        ((⌊(I.lo.toQ * (pS : ℚ)) * ((2 ^ 160 : ℕ) : ℚ)⌋ : ℤ) : ℚ) / ((2 ^ 160 : ℕ) : ℚ) := by
      have hps : (pS : ℚ) ≠ 0 := by norm_num [pS]
      rw [← mul_assoc]; field_simp [hps]
    rw [hsimp]
    exact_mod_cast floor_floor_div (I.lo.toQ * (pS : ℚ)) (2 ^ 160) (by positivity)
  have hhi : (packQI (Wt0Jet.roundQI I)).hi = (packQI I).hi := by
    apply congrArg PInt.mk; apply Rat.intCast_injective
    change ((PQI.pack (Wt0Jet.roundQI I)).hi.n : ℚ) = ((PQI.pack I).hi.n : ℚ)
    rw [pack_hi_cast, pack_hi_cast]
    have hr : (Wt0Jet.roundQI I).hi.toQ =
        ((⌈I.hi.toQ * (HOL2.roundB : ℚ)⌉ : ℤ) : ℚ) / (HOL2.roundB : ℚ) := by
      simp only [Wt0Jet.roundQI, QR.toQ]; rw [Wt0Jet.roundQI_dsucc, Wt0Jet.ediv_grid_hi]
    rw [hr, hscale]
    have hsimp : ((⌈I.hi.toQ * ((pS : ℚ) * ((2 ^ 160 : ℕ) : ℚ))⌉ : ℤ) : ℚ) /
          ((pS : ℚ) * ((2 ^ 160 : ℕ) : ℚ)) * (pS : ℚ) =
        ((⌈(I.hi.toQ * (pS : ℚ)) * ((2 ^ 160 : ℕ) : ℚ)⌉ : ℤ) : ℚ) / ((2 ^ 160 : ℕ) : ℚ) := by
      have hps : (pS : ℚ) ≠ 0 := by norm_num [pS]
      rw [← mul_assoc]; field_simp [hps]
    rw [hsimp]
    exact_mod_cast ceil_ceil_div (I.hi.toQ * (pS : ℚ)) (2 ^ 160) (by positivity)
  cases h1 : packQI (Wt0Jet.roundQI I); cases h2 : packQI I
  simp only [h1, h2] at hlo hhi; rw [hlo, hhi]

private theorem wfJetB_dCst {d : Nat} {I : QI}
    (hI : (Wt0Jet.roundQI I).lo.le (Wt0Jet.roundQI I).hi = true) :
    wfJetB (NLI6.dCst (n := d) I) = true := by
  unfold wfJetB NLI6.dCst
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨hI, fun _ _ => by decide +kernel⟩, fun _ _ _ _ => by decide +kernel⟩

private theorem packJet_lit (d k b : Nat) (p0 p1 p2 p3 : CQR) (V : CPQI) (h : lit7Val k = some V) :
    lit7P829 (toNNode d ⟨7, k, b, p0, p1, p2, p3⟩) = some (toPJet (cPConstJet V)) := by
  have hz : packQI dZeroI = toPQI cPZeroI := by decide +kernel
  match k, h with
  | 0, h =>
    injection h with h; subst h
    have hw : wfJetB (litJet d 0) = true := wfJetB_dCst (by decide +kernel)
    have hp : packQI (litQI 0) = toPQI litPi2 := by decide +kernel
    simp only [lit7P829, toNNode, if_true, hw, Option.some.injEq]
    unfold packJet litJet NLI6.dCst cPConstJet toPJet; simp only [packQI_roundQI, hp, hz]
  | 1, h =>
    injection h with h; subst h
    have hw : wfJetB (litJet d 1) = true := wfJetB_dCst (by decide +kernel)
    have hp : packQI (litQI 1) = toPQI litSol0 := by decide +kernel
    simp only [lit7P829, toNNode, if_true, hw, Option.some.injEq]
    unfold packJet litJet NLI6.dCst cPConstJet toPJet; simp only [packQI_roundQI, hp, hz]
  | 2, h =>
    injection h with h; subst h
    have hw : wfJetB (litJet d 2) = true := wfJetB_dCst (by decide +kernel)
    have hp : packQI (litQI 2) = toPQI litCLy := by decide +kernel
    simp only [lit7P829, toNNode, if_true, hw, Option.some.injEq]
    unfold packJet litJet NLI6.dCst cPConstJet toPJet; simp only [packQI_roundQI, hp, hz]
  | 3, h =>
    injection h with h; subst h
    have hw : wfJetB (litJet d 3) = true := wfJetB_dCst (by decide +kernel)
    have hp : packQI (litQI 3) = toPQI litOnePlusC1Pi := by decide +kernel
    simp only [lit7P829, toNNode, if_true, hw, Option.some.injEq]
    unfold packJet litJet NLI6.dCst cPConstJet toPJet; simp only [packQI_roundQI, hp, hz]
  | 4, h =>
    injection h with h; subst h
    have hw : wfJetB (litJet d 4) = true := wfJetB_dCst (by decide +kernel)
    have hp : packQI (litQI 4) = toPQI litPi4 := by decide +kernel
    simp only [lit7P829, toNNode, if_true, hw, Option.some.injEq]
    unfold packJet litJet NLI6.dCst cPConstJet toPJet; simp only [packQI_roundQI, hp, hz]
  | _ + 5, h => cases h

private theorem cRuleSymK2_sound_eq {d : Nat} (lo hi cq wq : Fin d → CQR) (nodes : List CNode)
    (wp : Fin d → CPInt) (pre : List (CPJet d)) (nd : CNode) (R : CPJet d)
    (hR : cRuleSymK2 wp cq pre nd = some R) :
    pRuleSymK2 lit7P829 (fun i => toPInt (wp i))
      ⟨fun i => toQR (lo i), fun i => toQR (hi i),
       fun i => toQR (cq i), fun i => toQR (wq i), nodes.map (toNNode d)⟩
      (pre.map toPJet) (toNNode d nd) = some (toPJet R) := by
  have h11 : (toNNode d nd).op = nd.op := rfl
  unfold cRuleSymK2 at hR; unfold pRuleSymK2
  by_cases hop11 : nd.op = 11
  · rw [if_pos hop11] at hR; rw [if_pos (by rwa [h11])]
    cases hA : idxGetC pre nd.a with
    | none => rw [hA] at hR; cases hR
    | some A =>
      rw [hA] at hR; dsimp only at hR
      rw [show (toNNode d nd).a = nd.a from rfl, idxGetC_map toPJet pre nd.a, hA]
      simp only [Option.map_some]
      have hok : cAtanClassOK A.v = pAtanClassOK (toPJet A).v := rfl
      rw [hok] at hR; split_ifs at hR with hC; injection hR with hR; subst hR
      rw [if_pos hC, toPJet_cPAtanNativeJetSX]
  · rw [if_neg hop11] at hR; rw [if_neg (by rw [h11]; exact hop11)]
    by_cases hop4 : nd.op = 4
    · rw [if_pos hop4] at hR; rw [if_pos (by rwa [h11])]
      cases hA : idxGetC pre nd.a with
      | none => rw [hA] at hR; cases hR
      | some A =>
        cases hB : idxGetC pre nd.b with
        | none => rw [hA, hB] at hR; cases hR
        | some B =>
          rw [hA, hB] at hR; dsimp only at hR; injection hR with hR; subst hR
          rw [show (toNNode d nd).a = nd.a from rfl, show (toNNode d nd).b = nd.b from rfl,
            idxGetC_map toPJet pre nd.a, idxGetC_map toPJet pre nd.b, hA, hB]
          simp only [Option.map_some, Option.some.injEq]
          have hcB : B.constB = pjConstB (toPJet B) := rfl
          have hcA : A.constB = pjConstB (toPJet A) := rfl
          rw [hcB, hcA]; split_ifs
          · exact (toPJet_cPMulJetK A B).symm
          · exact (toPJet_cPMulJetK B A).symm
          · exact (toPJet_cPMulJetS wp A B).symm
    · rw [if_neg hop4] at hR; rw [if_neg (by rw [h11]; exact hop4)]
      by_cases hop5 : nd.op = 5
      · rw [if_pos hop5] at hR; rw [if_pos (by rwa [h11])]
        cases hA : idxGetC pre nd.a with
        | none => rw [hA] at hR; cases hR
        | some A =>
          rw [hA] at hR; dsimp only at hR
          rw [show (toNNode d nd).a = nd.a from rfl, idxGetC_map toPJet pre nd.a, hA]
          simp only [Option.map_some]
          have hok1 : A.v.toCQI.invOK = Wt0Jet.dInvOK (toPJet A).toJet.v := rfl
          have hok2 : (cVB wp A).toCQI.invOK = Wt0Jet.dInvOK (pVB (fun i => toPInt (wp i)) (toPJet A)).toQI := by
            rw [← toPQI_cVB]; rfl
          rw [hok1, hok2] at hR; split_ifs at hR with hC; injection hR with hR; subst hR
          rw [if_pos hC, toPJet_cPInvJetS]
      · rw [if_neg hop5] at hR; rw [if_neg (by rw [h11]; exact hop5)]
        by_cases hop6 : nd.op = 6
        · rw [if_pos hop6] at hR; rw [if_pos (by rwa [h11])]
          cases hA : idxGetC pre nd.a with
          | none => rw [hA] at hR; cases hR
          | some A =>
            rw [hA] at hR; dsimp only at hR
            rw [show (toNNode d nd).a = nd.a from rfl, idxGetC_map toPJet pre nd.a, hA]
            simp only [Option.map_some]
            have hs1 : CQI.sqrtOK A.v.toCQI ⟨nd.p0, nd.p1⟩ =
                Wt0Jet.dSqrtOK (toPJet A).toJet.v ⟨(toNNode d nd).p0, (toNNode d nd).p1⟩ := rfl
            have hs2 : CQI.sqrtOK (cVB wp A).toCQI ⟨nd.p2, nd.p3⟩ =
                Wt0Jet.dSqrtOK (pVB (fun i => toPInt (wp i)) (toPJet A)).toQI
                  ⟨(toNNode d nd).p2, (toNNode d nd).p3⟩ := by rw [← toPQI_cVB]; rfl
            have ht1 : cPScaleTwoOK ⟨nd.p0, nd.p1⟩ = pScaleTwoOK ⟨(toNNode d nd).p0, (toNNode d nd).p1⟩ :=
              cPScaleTwoOK_eq ⟨nd.p0, nd.p1⟩
            have ht2 : cPScaleTwoOK ⟨nd.p2, nd.p3⟩ = pScaleTwoOK ⟨(toNNode d nd).p2, (toNNode d nd).p3⟩ :=
              cPScaleTwoOK_eq ⟨nd.p2, nd.p3⟩
            have ht3 : cPScaleTwoPOK (cVB wp A) = pScaleTwoPOK (pVB (fun i => toPInt (wp i)) (toPJet A)) := by
              rw [cPScaleTwoPOK_eq, toPQI_cVB]
            rw [hs1, hs2, ht1, ht2, ht3] at hR; split_ifs at hR with hC1 hC2
            injection hR with hR; subst hR
            rw [if_pos hC1, if_pos hC2]
            exact congrArg some (toPJet_cPSqrtJetS wp ⟨nd.p0, nd.p1⟩ ⟨nd.p2, nd.p3⟩ A).symm
        · rw [if_neg hop6] at hR; rw [if_neg (by rw [h11]; exact hop6)]
          rcases nd with ⟨op, a, b, p0, p1, p2, p3⟩
          have h12 : ¬((toNNode d ⟨op, a, b, p0, p1, p2, p3⟩).op = 12) := by
            intro h12'; change op = 12 at h12'; subst h12'; cases hR
          rw [if_neg h12]
          match op, hR with
          | 0, hR =>
            injection hR with hR; subst hR
            have hz : packQI dZeroI = toPQI cPZeroI := by decide +kernel
            simp only [pRuleXWith, pRuleWith, toNNode, Option.some.injEq]
            unfold packJet dRat cPConstJet toPJet
            refine pjet_mk_eq (packQI_roundQI (QI.const (toQR p0))) ?_ ?_
            · funext _; dsimp only; rw [packQI_roundQI, hz]
            · funext _ _; dsimp only; rw [packQI_roundQI, hz]
          | 1, hR =>
            simp only [pRuleXWith, pRuleWith, toNNode]
            split_ifs at hR with ha
            · rw [dif_pos ha]; injection hR with hR; subst hR
              have hz : packQI dZeroI = toPQI cPZeroI := by decide +kernel
              have ho : packQI (QI.const dOne) = toPQI ⟨cPOne, cPOne⟩ := by decide +kernel
              simp only [Option.some.injEq]; unfold packJet dCoordK toPJet
              refine pjet_mk_eq (packQI_roundQI (QI.const (toQR (cq ⟨a, ha⟩)))) ?_ ?_
              · funext m; dsimp only; rw [packQI_roundQI]; split_ifs <;> assumption
              · funext _ _; dsimp only; rw [packQI_roundQI, hz]
            · cases hR
          | 2, hR =>
            cases hA : idxGetC pre a with
            | none => rw [hA] at hR; cases hR
            | some A =>
              cases hB : idxGetC pre b with
              | none => rw [hA, hB] at hR; cases hR
              | some B =>
                rw [hA, hB] at hR; dsimp only at hR; injection hR with hR; subst hR
                simp only [pRuleXWith, pRuleWith, toNNode, idxGetC_map toPJet pre a,
                  idxGetC_map toPJet pre b, hA, hB, Option.map_some, Option.some.injEq]; rfl
          | 3, hR =>
            cases hA : idxGetC pre a with
            | none => rw [hA] at hR; cases hR
            | some A =>
              cases hB : idxGetC pre b with
              | none => rw [hA, hB] at hR; cases hR
              | some B =>
                rw [hA, hB] at hR; dsimp only at hR; injection hR with hR; subst hR
                simp only [pRuleXWith, pRuleWith, toNNode, idxGetC_map toPJet pre a,
                  idxGetC_map toPJet pre b, hA, hB, Option.map_some, Option.some.injEq]; rfl
          | 7, hR =>
            cases hV : lit7Val a with
            | none => rw [hV] at hR; cases hR
            | some V =>
              rw [hV] at hR; dsimp only at hR; injection hR with hR; subst hR
              simp only [pRuleXWith, pRuleWith]
              exact packJet_lit d a b p0 p1 p2 p3 V hV
          | 8, hR | 9, hR | 10, hR | _ + 12, hR => cases hR

private theorem cFuseNodesSymK2_sound_eq {d : Nat} (lo hi cq wq : Fin d → CQR) (allNodes : List CNode)
    (wp : Fin d → CPInt) :
    ∀ (nodes : List CNode) (pre out : List (CPJet d)),
      cFuseNodesSymK2 wp cq nodes pre = some out →
      pFuseNodesSymK2 lit7P829 (fun i => toPInt (wp i))
        ⟨fun i => toQR (lo i), fun i => toQR (hi i),
         fun i => toQR (cq i), fun i => toQR (wq i), allNodes.map (toNNode d)⟩
        (nodes.map (toNNode d)) (pre.map toPJet) = some (out.map toPJet)
  | [], _, _, h => by simp only [cFuseNodesSymK2, Option.some.injEq] at h; subst h; rfl
  | nd :: rest, pre, out, h => by
    simp only [cFuseNodesSymK2] at h
    split at h
    · rename_i hkids
      cases hR : cRuleSymK2 wp cq pre nd with
      | none => rw [hR] at h; cases h
      | some R =>
        rw [hR] at h; dsimp only at h
        have hkids' : pKidsOK (pre.map toPJet).length (toNNode d nd) = true := by
          rw [List.length_map]; exact hkids
        have hR' := cRuleSymK2_sound_eq lo hi cq wq allNodes wp pre nd R hR
        have hwfNeed : pWfNeed (toNNode d nd) = cWfNeed nd := rfl
        simp only [List.map_cons, pFuseNodesSymK2, hkids', ite_true, hR', hwfNeed]
        by_cases hw : cWfNeed nd = true
        · rw [if_pos hw] at h ⊢
          split at h
          · rename_i hwfR
            have hwfR' : pjWfB (toPJet R) = true := hwfR
            rw [if_pos hwfR']
            exact cFuseNodesSymK2_sound_eq lo hi cq wq allNodes wp rest (R :: pre) out h
          · cases h
        · rw [if_neg hw] at h ⊢
          exact cFuseNodesSymK2_sound_eq lo hi cq wq allNodes wp rest (R :: pre) out h
    · cases h

/-- Polymorphic `{d : Nat}` pointwise leaf positivity from `boxOkC` + `cCheckFuseSymK2`. -/
theorem coreLeaf_pos {d : Nat} (lo hi cq wq : Fin d → CQR) (nodes : List CNode)
    (hok : boxOkC lo hi cq wq = true)
    (hpack : cCheckFuseSymK2 cq wq nodes = true)
    (x : Fin d → ℝ)
    (hx : ∀ i : Fin d, cqrToR (lo i) ≤ x i ∧ x i ≤ cqrToR (hi i))
    {v : ℝ} {vs : List ℝ}
    (hpt : FoldC (evalPt x) nodes [] = some (v :: vs)) :
    0 < v := by
  dsimp only [cCheckFuseSymK2] at hpack
  rw [Bool.and_eq_true] at hpack
  obtain ⟨hpreC, hpackBody⟩ := hpack
  let cert : NLICert d := ⟨fun i => toQR (lo i), fun i => toQR (hi i),
    fun i => toQR (cq i), fun i => toQR (wq i), nodes.map (toNNode d)⟩
  have hok829 : boxOkBN cert.lo cert.hi cert.cq cert.wq = true := hok
  have hpack829 : pCheckFuseSymK2 lit7P829 (wp829 cert) cert = true := by
    generalize hfold : cFuseNodesSymK2 (fun i => cPackQRup (wq i)) cq nodes [] = res at hpackBody
    cases res with
    | none => cases hpackBody
    | some l =>
      cases l with
      | nil => cases hpackBody
      | cons root rest =>
        dsimp only at hpackBody
        have hfold' := cFuseNodesSymK2_sound_eq lo hi cq wq nodes (fun i => cPackQRup (wq i))
          nodes [] (root :: rest) hfold
        have hwp : (fun i => toPInt (cPackQRup (wq i))) = wp829 cert := rfl
        rw [hwp] at hfold'; simp only [List.map_nil] at hfold'
        dsimp only [pCheckFuseSymK2]; rw [hfold']; simp only [List.map_cons]
        unfold pSlackOk; rw [← hwp, ← toPInt_cInfl]; exact hpackBody
  have hvarAll : ∀ c ∈ nodes, c.op = 1 → c.a < d := by
    cases hf : cFuseNodesSymK2 (fun i => cPackQRup (wq i)) cq nodes [] with
    | none => simp [hf] at hpackBody
    | some out => exact cFuseNodes_var_lt _ _ nodes [] out hf
  have hpre : ∀ nd ∈ cert.nodes, preT11 nd = true := by
    intro nd hnd
    rcases List.mem_map.mp hnd with ⟨c, hc, rfl⟩
    exact preT11_of_cPreNode d c (List.all_eq_true.mp hpreC c hc) (hvarAll c hc)
  have hchk : checkNLI preT11 cert = true :=
    checkNLI_of_packedCheckK2 lit7P829 lit7E829 preT11 cert (wp829 cert)
      (fun i => Kepler.Text.TaylorCert.PackedT11.packQRup_le _)
      (fun i => (boxOkBN_all hok829 i).2.2.2.2)
      lit7E829_cov (fun nd _ => lit7E829_wf nd) lit7E829_alt
      lit7P829_hLit lit7P829_hwf
      (fun nd hm => preT11_vocab (hpre nd hm))
      (fun nd hm => preT11_nodeOK (hpre nd hm))
      hpre (dBoxOK_of_boxOkBN cert hok829) hpack829
  let ctx := mkCtxOfN cert hok829
  have hpos := checkNLI_sound preT11 cert ctx (sStepT11 cert ctx) (sStepT11_sound cert ctx) hchk
  have hchk' := hchk; unfold checkNLI at hchk'
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hchk'
  generalize hfoldD : Fold (evalStep cert) cert.nodes [] = resD at hchk'
  cases resD with
  | none => simp at hchk'
  | some accD =>
    cases accD with
    | nil => simp at hchk'
    | cons rootD restD =>
      obtain ⟨prevS, hprevS, hmapS⟩ :=
        fold_sound (evalStep cert) (sStepT11 cert ctx) preT11 (sStepT11_sound cert ctx)
          cert.nodes [] [] hpre rfl (rootD :: restD) hfoldD
      cases prevS with
      | nil => simp at hmapS
      | cons r rs =>
        have hpre' : ∀ nd ∈ nodes, preT11 (toNNode d nd) = true :=
          fun nd hnd => hpre (toNNode d nd) (List.mem_map_of_mem hnd)
        have hff := fold_sStepT11_pt cert ctx x nodes [] (r :: rs) hpre' hprevS
        simp only [List.map_nil, List.map_cons] at hff
        rw [hpt, Option.some.injEq, List.cons.injEq] at hff
        have hrx := hpos x hx
        simp only [sRoot, hprevS, ← hff.1] at hrx
        exact hrx

/-! ## 4. Universal `checkTree_sound` for top-down guillotine cover trees -/

def symHolds {d : Nat} (sm : SymMode) (x : Fin d → ℝ) : Prop :=
  match sm with
  | .none => True
  | .ord12 => ∀ (h0 : 0 < d) (h1 : 1 < d), x ⟨0, h0⟩ ≤ x ⟨1, h1⟩
  | .ord23 => ∀ (h1 : 1 < d) (h2 : 2 < d), x ⟨1, h1⟩ ≤ x ⟨2, h2⟩
  | .ord123 =>
      (∀ (h0 : 0 < d) (h1 : 1 < d), x ⟨0, h0⟩ ≤ x ⟨1, h1⟩) ∧
      (∀ (h1 : 1 < d) (h2 : 2 < d), x ⟨1, h1⟩ ≤ x ⟨2, h2⟩)

theorem checkTree_sound {d : Nat} (mkDag : Nat → SqHint → List CNode) (sm : SymMode)
    (lo hi : Fin d → CQR) (t : CTree d)
    (hchk : checkTree mkDag sm lo hi t = true)
    (x : Fin d → ℝ)
    (hx : ∀ i : Fin d, cqrToR (lo i) ≤ x i ∧ x i ≤ cqrToR (hi i))
    (hsym : symHolds sm x) :
    ∃ tag sq, ∀ v vs, FoldC (evalPt x) (mkDag tag sq) [] = some (v :: vs) → 0 < v := by
  induction t generalizing lo hi with
  | sym i j =>
    dsimp only [checkTree] at hchk
    rw [Bool.and_eq_true] at hchk
    have hlt : cqrToR (hi j) < cqrToR (lo i) :=
      (Rat.cast_lt (K := ℝ)).mpr ((toQ_lt (toQR (hi j)) (toQR (lo i))).mp hchk.2)
    have hi_le := (hx i).1
    have hj_le := (hx j).2
    have hij : x i ≤ x j := by
      cases sm with
      | none => simp [symAllowed] at hchk
      | ord12 =>
        simp only [symAllowed, Bool.and_eq_true, beq_iff_eq] at hchk
        have h0d : 0 < d := by omega
        have h1d : 1 < d := by omega
        have h0 : i = ⟨0, h0d⟩ := Fin.ext hchk.1.1
        have h1 : j = ⟨1, h1d⟩ := Fin.ext hchk.1.2
        rw [h0, h1]; exact hsym h0d h1d
      | ord23 =>
        simp only [symAllowed, Bool.and_eq_true, beq_iff_eq] at hchk
        have h1d : 1 < d := by omega
        have h2d : 2 < d := by omega
        have h1 : i = ⟨1, h1d⟩ := Fin.ext hchk.1.1
        have h2 : j = ⟨2, h2d⟩ := Fin.ext hchk.1.2
        rw [h1, h2]; exact hsym h1d h2d
      | ord123 =>
        simp only [symAllowed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk.1 with ⟨hi0, hj1⟩ | ⟨hi1, hj2⟩
        · have h0d : 0 < d := by omega
          have h1d : 1 < d := by omega
          have h0 : i = ⟨0, h0d⟩ := Fin.ext hi0
          have h1 : j = ⟨1, h1d⟩ := Fin.ext hj1
          rw [h0, h1]; exact hsym.1 h0d h1d
        · have h1d : 1 < d := by omega
          have h2d : 2 < d := by omega
          have h1 : i = ⟨1, h1d⟩ := Fin.ext hi1
          have h2 : j = ⟨2, h2d⟩ := Fin.ext hj2
          rw [h1, h2]; exact hsym.2 h1d h2d
    linarith
  | leaf tag cqL wqL sq =>
    dsimp only [checkTree] at hchk
    rw [Bool.and_eq_true] at hchk
    exact ⟨tag, sq, fun v vs hpt => coreLeaf_pos lo hi (listToVec cqL) (listToVec wqL)
      (mkDag tag sq) hchk.1 hchk.2 x hx hpt⟩
  | split axis mid l r ihl ihr =>
    dsimp only [checkTree] at hchk
    rw [Bool.and_eq_true] at hchk
    rcases le_total (x axis) (cqrToR mid) with hle | hge
    · refine ihl lo (updFin hi axis mid) hchk.1 (fun i => ?_)
      unfold updFin; by_cases h : i = axis
      · subst h; rw [if_pos rfl]; exact ⟨(hx i).1, hle⟩
      · rw [if_neg h]; exact hx i
    · refine ihr (updFin lo axis mid) hi hchk.2 (fun i => ?_)
      unfold updFin; by_cases h : i = axis
      · subst h; rw [if_pos rfl]; exact ⟨hge, (hx i).2⟩
      · rw [if_neg h]; exact hx i

/-! ## 5. Composable relative-offset `FoldC` alignment lemmas -/

theorem FoldC_append {α β : Type} (step : List β → α → Option β)
    (l₁ l₂ : List α) (acc mid : List β)
    (h1 : FoldC step l₁ acc = some mid) :
    FoldC step (l₁ ++ l₂) acc = FoldC step l₂ mid := by
  induction l₁ generalizing acc with
  | nil => simp only [FoldC, Option.some.injEq] at h1; subst h1; rfl
  | cons a as ih =>
    simp only [List.cons_append, FoldC] at h1 ⊢
    cases hs : step acc a with
    | none => simp [hs] at h1
    | some v => simp only [hs] at h1; exact ih (v :: acc) h1

theorem FoldC_append_of {α β : Type} (step : List β → α → Option β)
    {l₁ l₁' l₂ : List α} {acc mid : List β} (heq : l₁ = l₁')
    (h1 : FoldC step l₁' acc = some mid) :
    FoldC step (l₁ ++ l₂) acc = FoldC step l₂ mid := by
  subst heq; exact FoldC_append step l₁ l₂ acc mid h1

theorem idxGetC_cons_self {β : Type} (v : β) (l : List β) :
    idxGetC (v :: l) l.length = some v := by
  unfold idxGetC
  simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, nthOptC]

theorem idxGetC_cons_self' {β : Type} (v : β) (l : List β) {k : Nat}
    (hk : k ≤ l.length ∧ l.length ≤ k) :
    idxGetC (v :: l) k = some v := by
  have heq : k = l.length := by omega
  subst heq; exact idxGetC_cons_self v l

theorem idxGetC_cons_lt {β : Type} (v : β) (l : List β) {k : Nat} (hk : k < l.length) :
    idxGetC (v :: l) k = idxGetC l k := by
  unfold idxGetC
  have h1 : (v :: l).length - 1 - k = (l.length - 1 - k) + 1 := by simp; omega
  rw [h1]; rfl

/-- Real evaluation of an `Aff3` linear form. -/
noncomputable def evalAff3 (a : Aff3) (y1 y2 y3 : ℝ) : ℝ :=
  cqrToR a.c0 + cqrToR a.c1 * y1 + cqrToR a.c2 * y2 + cqrToR a.c3 * y3

theorem FoldC_pushAff3 {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (v0 v1 v2 : Nat) (y1 y2 y3 : ℝ) (c0 c1 c2 c3 : CQR)
    (hv0 : v0 < prev.length) (hv1 : v1 < prev.length) (hv2 : v2 < prev.length)
    (h0 : idxGetC prev v0 = some y1) (h1 : idxGetC prev v1 = some y2) (h2 : idxGetC prev v2 = some y3) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushAff3 prev.length v0 v1 v2 c0 c1 c2 c3) prev = some out ∧
      out.length = prev.length + 10 ∧
      idxGetC out (prev.length + 9) = some (cqrToR c0 + cqrToR c1 * y1 + cqrToR c2 * y2 + cqrToR c3 * y3) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  unfold pushAff3
  simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
    [FoldC, evalPt, nCst, nMul, nAdd, idxGetC_cons_lt, idxGetC_cons_self', h0, h1, h2]
  refine ⟨_, rfl, by simp, ?_, ?_⟩
  · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]
  · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]

theorem FoldC_pushDelta {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (i1 i2 i3 i4 i5 i6 : Nat) (x1 x2 x3 x4 x5 x6 : ℝ)
    (hi1 : i1 < prev.length) (hi2 : i2 < prev.length) (hi3 : i3 < prev.length)
    (hi4 : i4 < prev.length) (hi5 : i5 < prev.length) (hi6 : i6 < prev.length)
    (h1 : idxGetC prev i1 = some x1) (h2 : idxGetC prev i2 = some x2) (h3 : idxGetC prev i3 = some x3)
    (h4 : idxGetC prev i4 = some x4) (h5 : idxGetC prev i5 = some x5) (h6 : idxGetC prev i6 = some x6) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushDelta prev.length i1 i2 i3 i4 i5 i6) prev = some out ∧
      out.length = prev.length + 35 ∧
      idxGetC out (prev.length + 34) = some (deltaX x1 x2 x3 x4 x5 x6) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  unfold pushDelta
  simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
    [FoldC, evalPt, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self', h1, h2, h3, h4, h5, h6]
  refine ⟨_, rfl, by simp, ?_, ?_⟩
  · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]; congr 1; unfold deltaX; ring
  · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]

theorem FoldC_pushD4 {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (i1 i2 i3 i4 i5 i6 : Nat) (a1 a2 a3 a4 a5 a6 : ℝ)
    (hi1 : i1 < prev.length) (hi2 : i2 < prev.length) (hi3 : i3 < prev.length)
    (hi4 : i4 < prev.length) (hi5 : i5 < prev.length) (hi6 : i6 < prev.length)
    (h1 : idxGetC prev i1 = some a1) (h2 : idxGetC prev i2 = some a2) (h3 : idxGetC prev i3 = some a3)
    (h4 : idxGetC prev i4 = some a4) (h5 : idxGetC prev i5 = some a5) (h6 : idxGetC prev i6 = some a6) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushD4 prev.length i1 i2 i3 i4 i5 i6) prev = some out ∧
      out.length = prev.length + 16 ∧
      idxGetC out (prev.length + 15) = some (deltaX4 a1 a2 a3 a4 a5 a6) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  unfold pushD4
  have h2R : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo, toQR, QR.toQ]
  simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
    [FoldC, evalPt, nCst, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self',
     h1, h2, h3, h4, h5, h6, h2R]
  refine ⟨_, rfl, by simp, ?_, ?_⟩
  · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]; congr 1; unfold deltaX4; ring
  · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]

theorem FoldC_pushRho {d : Nat} (x : Fin d → ℝ) (prev : List ℝ) (iy : Nat) (y : ℝ)
    (hiy : iy < prev.length) (hy : idxGetC prev iy = some y) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushRho prev.length iy) prev = some out ∧
      out.length = prev.length + 6 ∧
      idxGetC out (prev.length + 5) = some (rhoICD_t11 y) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  unfold pushRho
  have h1R : cqrToR cOne = (1 : ℝ) := by norm_num [cqrToR, cOne, toQR, QR.toQ]
  have h2R : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo, toQR, QR.toQ]
  simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
    [FoldC, evalPt, nCst, nSub, nLit, nMul, nAdd, idxGetC_cons_lt, idxGetC_cons_self',
     hy, h1R, h2R, show (2 : Nat) < 5 by omega, ↓reduceIte, valLit]
  refine ⟨_, rfl, by simp, ?_, ?_⟩
  · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]; congr 1; rw [rhoICD_eq_cLy]
  · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]

/-- Side condition for Möbius `π/4` shift soundness (`True` for `.plain`). -/
def dihModeOK (m : DihMode) (d4 denom : ℝ) : Prop :=
  match m with
  | .plain => True
  | .mobiusPos => 0 < -d4 + denom
  | .mobiusNeg => 0 < denom + d4

theorem FoldC_pushDih {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (id4 iy isD : Nat) (d4 y sD : ℝ) (mode : DihMode)
    (hid4 : id4 < prev.length) (hiy : iy < prev.length) (hisD : isD < prev.length)
    (hd4 : idxGetC prev id4 = some d4) (hy : idxGetC prev iy = some y)
    (hsD : idxGetC prev isD = some sD)
    (hden : 0 < 2 * y * sD) (hm : dihModeOK mode d4 (2 * y * sD)) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushDih prev.length id4 iy isD mode) prev = some out ∧
      out.length = prev.length + pushDihLen mode ∧
      idxGetC out (prev.length + pushDihLen mode - 1) =
        some (Real.pi / 2 + Real.arctan (-d4 / (2 * y * sD))) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, cZero, toQR, QR.toQ]
  have h2R : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo, toQR, QR.toQ]
  cases mode with
  | plain =>
    unfold pushDih pushDihLen
    simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
      [FoldC, evalPt, nCst, nMul, nSub, nInv, nAtan, nLit, nAdd,
       idxGetC_cons_lt, idxGetC_cons_self', hd4, hy, hsD, h0R, h2R,
       show (0 : Nat) < 5 by omega, ↓reduceIte, valLit]
    refine ⟨_, rfl, by simp, ?_, ?_⟩
    · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]
      congr 1; simp only [zero_sub, div_eq_mul_inv, mul_assoc]
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]
  | mobiusPos =>
    unfold pushDih pushDihLen
    simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
      [FoldC, evalPt, nCst, nMul, nSub, nInv, nAtan, nLit, nAdd,
       idxGetC_cons_lt, idxGetC_cons_self', hd4, hy, hsD, h0R, h2R,
       show (0 : Nat) < 5 by omega, show (4 : Nat) < 5 by omega, ↓reduceIte, valLit]
    refine ⟨_, rfl, by simp, ?_, ?_⟩
    · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]
      congr 1
      have hmb := arctan_mobiusPos (a := -d4) (b := 2 * y * sD) hden hm
      rw [hmb]
      have harg : (0 - d4 - 2 * (y * sD)) * (0 - d4 + 2 * (y * sD))⁻¹ =
          (-d4 - 2 * y * sD) / (-d4 + 2 * y * sD) := by
        rw [div_eq_mul_inv]; ring
      rw [harg]; ring
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]
  | mobiusNeg =>
    unfold pushDih pushDihLen
    simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
      [FoldC, evalPt, nCst, nMul, nSub, nInv, nAtan, nLit, nAdd,
       idxGetC_cons_lt, idxGetC_cons_self', hd4, hy, hsD, h0R, h2R,
       show (0 : Nat) < 5 by omega, show (4 : Nat) < 5 by omega, ↓reduceIte, valLit]
    refine ⟨_, rfl, by simp, ?_, ?_⟩
    · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]
      congr 1
      have hm' : 0 < 2 * y * sD - (-d4) := by linarith [show 0 < 2 * y * sD + d4 from hm]
      have hmb := arctan_mobiusNeg (a := -d4) (b := 2 * y * sD) hden hm'
      rw [hmb]
      have harg : (0 - d4 + 2 * (y * sD)) * (2 * (y * sD) + d4)⁻¹ =
          (-d4 + 2 * y * sD) / (2 * y * sD - -d4) := by
        rw [div_eq_mul_inv]; ring
      rw [harg]; ring
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]

/-- Composed `FoldC` alignment for `pushTaumFromSD` (works for BOTH 3D and 4D!). -/
theorem FoldC_pushTaumFromSD {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (iy1 iy2 iy3 ix1 ix2 ix3 ix4 ix5 ix6 isD : Nat)
    (y1 y2 y3 y4 y5 y6 : ℝ) (m1 m2 m3 : DihMode)
    (hiy1 : iy1 < prev.length) (hiy2 : iy2 < prev.length) (hiy3 : iy3 < prev.length)
    (hix1 : ix1 < prev.length) (hix2 : ix2 < prev.length) (hix3 : ix3 < prev.length)
    (hix4 : ix4 < prev.length) (hix5 : ix5 < prev.length) (hix6 : ix6 < prev.length)
    (hisD : isD < prev.length)
    (hy1g : idxGetC prev iy1 = some y1) (hy2g : idxGetC prev iy2 = some y2)
    (hy3g : idxGetC prev iy3 = some y3)
    (hx1g : idxGetC prev ix1 = some (y1 * y1)) (hx2g : idxGetC prev ix2 = some (y2 * y2))
    (hx3g : idxGetC prev ix3 = some (y3 * y3)) (hx4g : idxGetC prev ix4 = some (y4 * y4))
    (hx5g : idxGetC prev ix5 = some (y5 * y5)) (hx6g : idxGetC prev ix6 = some (y6 * y6))
    (hsDg : idxGetC prev isD = some (Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))))
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
    (hm1 : dihModeOK m1 (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))))
    (hm2 : dihModeOK m2 (deltaX4 (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))))
    (hm3 : dihModeOK m3 (deltaX4 (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5))
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)))) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushTaumFromSD prev.length iy1 iy2 iy3 ix1 ix2 ix3 ix4 ix5 ix6 isD m1 m2 m3) prev =
        some out ∧
      out.length = prev.length + pushTaumLen m1 m2 m3 ∧
      idxGetC out (prev.length + pushTaumLen m1 m2 m3 - 1) = some (taum y1 y2 y3 y4 y5 y6) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  set D := deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
  set sD := Real.sqrt D
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD
  obtain ⟨a1, hf1, hl1, gd1, fr1⟩ := FoldC_pushD4 x prev ix1 ix2 ix3 ix4 ix5 ix6 _ _ _ _ _ _
    hix1 hix2 hix3 hix4 hix5 hix6 hx1g hx2g hx3g hx4g hx5g hx6g
  obtain ⟨a2, hf2, hl2, gd2, fr2⟩ := FoldC_pushD4 x a1 ix2 ix3 ix1 ix5 ix6 ix4 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [fr1 _ hix2]; exact hx2g) (by rw [fr1 _ hix3]; exact hx3g)
    (by rw [fr1 _ hix1]; exact hx1g) (by rw [fr1 _ hix5]; exact hx5g)
    (by rw [fr1 _ hix6]; exact hx6g) (by rw [fr1 _ hix4]; exact hx4g)
  obtain ⟨a3, hf3, hl3, gd3, fr3⟩ := FoldC_pushD4 x a2 ix3 ix1 ix2 ix6 ix4 ix5 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [fr2 _ (by omega), fr1 _ hix3]; exact hx3g)
    (by rw [fr2 _ (by omega), fr1 _ hix1]; exact hx1g)
    (by rw [fr2 _ (by omega), fr1 _ hix2]; exact hx2g)
    (by rw [fr2 _ (by omega), fr1 _ hix6]; exact hx6g)
    (by rw [fr2 _ (by omega), fr1 _ hix4]; exact hx4g)
    (by rw [fr2 _ (by omega), fr1 _ hix5]; exact hx5g)
  obtain ⟨a4, hf4, hl4, gr1, fr4⟩ := FoldC_pushRho x a3 iy1 y1 (by omega)
    (by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy1]; exact hy1g)
  obtain ⟨a5, hf5, hl5, gr2, fr5⟩ := FoldC_pushRho x a4 iy2 y2 (by omega)
    (by rw [fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy2]; exact hy2g)
  obtain ⟨a6, hf6, hl6, gr3, fr6⟩ := FoldC_pushRho x a5 iy3 y3 (by omega)
    (by rw [fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy3]; exact hy3g)
  obtain ⟨a7, hf7, hl7, gh1, fr7⟩ := FoldC_pushDih x a6 (prev.length + 15) iy1 isD _ y1 sD m1
    (by omega) (by omega) (by omega)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact gd1)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy1]; exact hy1g)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hisD]; exact hsDg)
    (by positivity) hm1
  obtain ⟨a8, hf8, hl8, gh2, fr8⟩ := FoldC_pushDih x a7 (prev.length + 31) iy2 isD _ y2 sD m2
    (by omega) (by omega) (by omega)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega)]; simpa [hl1] using gd2)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy2]; exact hy2g)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hisD]; exact hsDg)
    (by positivity) hm2
  obtain ⟨a9, hf9, hl9, gh3, fr9⟩ := FoldC_pushDih x a8 (prev.length + 47) iy3 isD _ y3 sD m3
    (by omega) (by omega) (by omega)
    (by rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; simpa [hl2, hl1] using gd3)
    (by rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy3]; exact hy3g)
    (by rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hisD]; exact hsDg)
    (by positivity) hm3
  -- Normalize length arithmetic for tail
  have hL9 : a9.length = prev.length + 66 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 := by omega
  have gR1 : idxGetC a9 (prev.length + 53) = some (rhoICD_t11 y1) := by
    rw [fr9 _ (by omega), fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega)]
    simpa [hl3, hl2, hl1] using gr1
  have gR2 : idxGetC a9 (prev.length + 59) = some (rhoICD_t11 y2) := by
    rw [fr9 _ (by omega), fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega)]
    simpa [hl4, hl3, hl2, hl1] using gr2
  have gR3 : idxGetC a9 (prev.length + 65) = some (rhoICD_t11 y3) := by
    rw [fr9 _ (by omega), fr8 _ (by omega), fr7 _ (by omega)]
    simpa [hl5, hl4, hl3, hl2, hl1] using gr3
  have gH1 : idxGetC a9 (prev.length + 66 + pushDihLen m1 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) / (2 * y1 * sD))) := by
    rw [fr9 _ (by omega), fr8 _ (by omega)]
    have hidx : prev.length + 66 + pushDihLen m1 - 1 = a6.length + pushDihLen m1 - 1 := by omega
    rw [hidx]; exact gh1
  have gH2 : idxGetC a9 (prev.length + 66 + pushDihLen m1 + pushDihLen m2 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4) / (2 * y2 * sD))) := by
    rw [fr9 _ (by omega)]
    have hidx : prev.length + 66 + pushDihLen m1 + pushDihLen m2 - 1 = a7.length + pushDihLen m2 - 1 := by omega
    rw [hidx]; exact gh2
  have gH3 : idxGetC a9 (prev.length + 66 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5) / (2 * y3 * sD))) := by
    have hidx : prev.length + 66 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 - 1 = a8.length + pushDihLen m3 - 1 := by omega
    rw [hidx]; exact gh3
  -- Assemble all 10 chunks cleanly (without rewriting offsets inside later chunks!)
  unfold pushTaumFromSD pushTaumLen
  simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf1]
  rw [FoldC_append_of _ (congrArg (fun o => pushD4 o ix2 ix3 ix1 ix5 ix6 ix4) (by omega)) hf2]
  rw [FoldC_append_of _ (congrArg (fun o => pushD4 o ix3 ix1 ix2 ix6 ix4 ix5) (by omega)) hf3]
  rw [FoldC_append_of _ (congrArg (fun o => pushRho o iy1) (by omega)) hf4]
  rw [FoldC_append_of _ (congrArg (fun o => pushRho o iy2) (by omega)) hf5]
  rw [FoldC_append_of _ (congrArg (fun o => pushRho o iy3) (by omega)) hf6]
  rw [FoldC_append_of _ (congrArg (fun o => pushDih o (prev.length + 15) iy1 isD m1) (by omega)) hf7]
  have hf8' : FoldC (evalPt x) (pushDih (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1) (prev.length + 16 + 15) iy2 isD m2) a7 = some a8 := by
    have h1 : prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 = a7.length := by omega
    have h2 : prev.length + 16 + 15 = prev.length + 31 := by omega
    rw [h1, h2]; exact hf8
  have hf9' : FoldC (evalPt x) (pushDih (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2) (prev.length + 16 + 16 + 15) iy3 isD m3) a8 = some a9 := by
    have h1 : prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 = a8.length := by omega
    have h2 : prev.length + 16 + 16 + 15 = prev.length + 47 := by omega
    rw [h1, h2]; exact hf9
  rw [FoldC_append _ _ _ _ _ hf8']
  rw [FoldC_append _ _ _ _ _ hf9']
  -- Evaluate the 7-node tail
  have hPos1 : 0 < pushDihLen m1 := by cases m1 <;> decide
  have hPos2 : 0 < pushDihLen m2 := by cases m2 <;> decide
  have hPos3 : 0 < pushDihLen m3 := by cases m3 <;> decide
  have eR1 : idxGetC a9 (prev.length + 16 + 16 + 16 + 5) = some (rhoICD_t11 y1) := by
    simpa [show prev.length + 16 + 16 + 16 + 5 = prev.length + 53 by omega] using gR1
  have eR2 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 5) = some (rhoICD_t11 y2) := by
    simpa [show prev.length + 16 + 16 + 16 + 6 + 5 = prev.length + 59 by omega] using gR2
  have eR3 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 6 + 5) = some (rhoICD_t11 y3) := by
    simpa [show prev.length + 16 + 16 + 16 + 6 + 6 + 5 = prev.length + 65 by omega] using gR3
  have eH1 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) / (2 * y1 * sD))) := by
    simpa [show prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 - 1 = prev.length + 66 + pushDihLen m1 - 1 by omega] using gH1
  have eH2 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4) / (2 * y2 * sD))) := by
    simpa [show prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 - 1 = prev.length + 66 + pushDihLen m1 + pushDihLen m2 - 1 by omega] using gH2
  have eH3 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5) / (2 * y3 * sD))) := by
    simpa [show prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 - 1 = prev.length + 66 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 - 1 by omega] using gH3
  simp (discharger := first | omega | (simp only [List.length_cons, hL9]; omega)) only
    [FoldC, evalPt, nMul, nAdd, nLit, nSub, idxGetC_cons_lt, idxGetC_cons_self',
     show (3 : Nat) < 5 by omega, ↓reduceIte, valLit, eR1, eH1, eR2, eH2, eR3, eH3]
  refine ⟨_, rfl, by simp only [List.length_cons, hL9]; omega, ?_, ?_⟩
  · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons, hL9]; omega)]
    congr 1
    rw [← taumX4Atn_eq_taum hy1 hy2 hy3 hD]
    unfold taumX4Atn; dsimp only
    have hsp1 : Real.sqrt (4 * (y1 * y1) * D) = 2 * y1 * sD := by
      have e : (4 : ℝ) * (y1 * y1) = (2 * y1) * (2 * y1) := by ring
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by linarith)]
    have hsp2 : Real.sqrt (4 * (y2 * y2) * D) = 2 * y2 * sD := by
      have e : (4 : ℝ) * (y2 * y2) = (2 * y2) * (2 * y2) := by ring
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by linarith)]
    have hsp3 : Real.sqrt (4 * (y3 * y3) * D) = 2 * y3 * sD := by
      have e : (4 : ℝ) * (y3 * y3) = (2 * y3) * (2 * y3) := by ring
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by linarith)]
    rw [hsp1, hsp2, hsp3, rhoICD_eq_cLy, rhoICD_eq_cLy, rhoICD_eq_cLy]
  · intro k hk
    simp (discharger := first | omega | (simp only [List.length_cons, hL9]; omega)) only [idxGetC_cons_lt]
    rw [fr9 _ (by omega), fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega),
        fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hk]

/-! ## 6. Top-level DAG alignment theorems for all 3 families -/

/-- Family 1: `mkTaum3DDag` evaluates to `taum y1 y2 y3 y4 y5 y6 + evalAff3 p.lin y1 y2 y3`. -/
theorem eval_mkTaum3DDag (p : Taum3DParams) (sq : SqHint) (y1 y2 y3 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3)
      (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
      (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3)
      (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))
    (hm1 : dihModeOK p.m1
      (deltaX4 (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))))
    (hm2 : dihModeOK p.m2
      (deltaX4 (y2*y2) (y3*y3) (y1*y1) (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3)
        (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))))
    (hm3 : dihModeOK p.m3
      (deltaX4 (y3*y3) (y1*y1) (y2*y2) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3)
        (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3) (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3))
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3)))) :
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3] : Fin 3 → ℝ)) (mkTaum3DDag p sq) [] =
        some ((taum y1 y2 y3 (evalAff3 p.y4 y1 y2 y3) (evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3) +
               evalAff3 p.lin y1 y2 y3) :: rs) := by
  let x : Fin 3 → ℝ := ![y1, y2, y3]
  set y4 := evalAff3 p.y4 y1 y2 y3
  set y5 := evalAff3 p.y5 y1 y2 y3
  set y6 := evalAff3 p.y6 y1 y2 y3
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2] [] = some [y3, y2, y1] := by
    simp [FoldC, evalPt, nVar, x]
  obtain ⟨a1, hf1, hl1, gy4, fr1⟩ := FoldC_pushAff3 x [y3, y2, y1] 0 1 2 y1 y2 y3 p.y4.c0 p.y4.c1 p.y4.c2 p.y4.c3
    (by simp) (by simp) (by simp) rfl rfl rfl
  obtain ⟨a2, hf2, hl2, gy5, fr2⟩ := FoldC_pushAff3 x a1 0 1 2 y1 y2 y3 p.y5.c0 p.y5.c1 p.y5.c2 p.y5.c3
    (by omega) (by omega) (by omega)
    (by rw [fr1 _ (by simp)]; rfl) (by rw [fr1 _ (by simp)]; rfl) (by rw [fr1 _ (by simp)]; rfl)
  obtain ⟨a3, hf3, hl3, gy6, fr3⟩ := FoldC_pushAff3 x a2 0 1 2 y1 y2 y3 p.y6.c0 p.y6.c1 p.y6.c2 p.y6.c3
    (by omega) (by omega) (by omega)
    (by rw [fr2 _ (by omega), fr1 _ (by simp)]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp)]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp)]; rfl)
  have hL3 : a3.length = 33 := by simp at hl1; omega
  have g0 : idxGetC a3 0 = some y1 := by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by simp)]; rfl
  have g1 : idxGetC a3 1 = some y2 := by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by simp)]; rfl
  have g2 : idxGetC a3 2 = some y3 := by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by simp)]; rfl
  have g12 : idxGetC a3 12 = some y4 := by
    rw [fr3 _ (by omega), fr2 _ (by omega)]; exact gy4
  have g22 : idxGetC a3 22 = some y5 := by
    rw [fr3 _ (by omega)]; simpa [hl1, y5, evalAff3] using gy5
  have g32 : idxGetC a3 32 = some y6 := by simpa [hl2, hl1, y6, evalAff3] using gy6
  -- Push squares x1..x6 (6 nodes -> length 39)
  have hsq_step : ∃ a4 : List ℝ,
      FoldC (evalPt x) [nMul 0 0, nMul 1 1, nMul 2 2, nMul 12 12, nMul 22 22, nMul 32 32] a3 = some a4 ∧
      a4.length = 39 ∧
      idxGetC a4 33 = some (y1*y1) ∧ idxGetC a4 34 = some (y2*y2) ∧ idxGetC a4 35 = some (y3*y3) ∧
      idxGetC a4 36 = some (y4*y4) ∧ idxGetC a4 37 = some (y5*y5) ∧ idxGetC a4 38 = some (y6*y6) ∧
      (∀ k < 33, idxGetC a4 k = idxGetC a3 k) := by
    simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only
      [FoldC, evalPt, nMul, idxGetC_cons_lt, idxGetC_cons_self', g0, g1, g2, g12, g22, g32]
    refine ⟨_, rfl, by simp [hL3], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt]
  obtain ⟨a4, hf4, hL4, gx1, gx2, gx3, gx4, gx5, gx6, fr4⟩ := hsq_step
  obtain ⟨a5, hf5, hl5, gD, fr5⟩ := FoldC_pushDelta x a4 33 34 35 36 37 38 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gx5 gx6
  have hL5 : a5.length = 74 := by omega
  have gD73 : idxGetC a5 73 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) := by
    simpa [hL4] using gD
  let a6 := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) :: a5
  have hf6 : FoldC (evalPt x) [nSqrt 73 sq.s0 sq.s1 sq.s2 sq.s3] a5 = some a6 := by
    simp [FoldC, evalPt, nSqrt, gD73, a6]
  have hL6 : a6.length = 75 := by simp [a6, hL5]
  have fr6 : ∀ k < 74, idxGetC a6 k = idxGetC a5 k := fun k hk => idxGetC_cons_lt _ _ (by omega)
  obtain ⟨a7, hf7, hl7, gTm, fr7⟩ := FoldC_pushTaumFromSD x a6 0 1 2 33 34 35 36 37 38 74
    y1 y2 y3 y4 y5 y6 p.m1 p.m2 p.m3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g0)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g1)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g2)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx1)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx2)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx3)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx4)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx5)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx6)
    (idxGetC_cons_self' _ _ (by omega))
    hy1 hy2 hy3 hD hm1 hm2 hm3
  obtain ⟨a8, hf8, hl8, gLin, fr8⟩ := FoldC_pushAff3 x a7 0 1 2 y1 y2 y3 p.lin.c0 p.lin.c1 p.lin.c2 p.lin.c3
    (by omega) (by omega) (by omega)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g0)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g1)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g2)
  have hPosTm : 0 < pushTaumLen p.m1 p.m2 p.m3 := by
    unfold pushTaumLen; omega
  unfold mkTaum3DDag; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0]
  rw [FoldC_append_of _ (by rw [show (3 : Nat) = [y3, y2, y1].length by rfl]) hf1]
  rw [FoldC_append_of _ (by rw [show (13 : Nat) = a1.length by simp at hl1; omega]) hf2]
  rw [FoldC_append_of _ (by rw [show (23 : Nat) = a2.length by simp at hl1; omega]) hf3]
  rw [FoldC_append _ _ _ _ _ hf4]
  rw [FoldC_append_of _ (by rw [show (39 : Nat) = a4.length by omega]) hf5]
  rw [FoldC_append _ _ _ _ _ hf6]
  rw [FoldC_append_of _ (by rw [show (75 : Nat) = a6.length by omega]) hf7]
  rw [FoldC_append_of _ (by rw [show (75 + pushTaumLen p.m1 p.m2 p.m3 : Nat) = a7.length by omega]) hf8]
  have gTm8 : idxGetC a8 (75 + pushTaumLen p.m1 p.m2 p.m3 - 1) = some (taum y1 y2 y3 y4 y5 y6) := by
    rw [fr8 _ (by omega), show 75 + pushTaumLen p.m1 p.m2 p.m3 - 1 = a6.length + pushTaumLen p.m1 p.m2 p.m3 - 1 by omega]
    exact gTm
  have gLin8 : idxGetC a8 (75 + pushTaumLen p.m1 p.m2 p.m3 + 9) = some (evalAff3 p.lin y1 y2 y3) := by
    rw [show 75 + pushTaumLen p.m1 p.m2 p.m3 + 9 = a7.length + 9 by omega]; exact gLin
  simp only [FoldC, evalPt, nAdd, gTm8, gLin8]
  exact ⟨a8, rfl⟩

/-- Family 2a: `mk5405Dag4D` evaluates to `taum y1 y2 y3 y4 (cqrToR y5c) (cqrToR y6c) + cqrToR c4 * y4 - cqrToR th`. -/
theorem eval_mk5405Dag4D (y5c y6c c4 th : CQR) (m1 m2 m3 : DihMode) (sq : SqHint)
    (y1 y2 y3 y4 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))
    (hm1 : dihModeOK m1
      (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))))
    (hm2 : dihModeOK m2
      (deltaX4 (y2*y2) (y3*y3) (y1*y1) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c) (y4*y4))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))))
    (hm3 : dihModeOK m3
      (deltaX4 (y3*y3) (y1*y1) (y2*y2) (cqrToR y6c * cqrToR y6c) (y4*y4) (cqrToR y5c * cqrToR y5c))
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c)))) :
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3, y4] : Fin 4 → ℝ)) (mk5405Dag4D y5c y6c c4 th m1 m2 m3 sq) [] =
        some ((taum y1 y2 y3 y4 (cqrToR y5c) (cqrToR y6c) + cqrToR c4 * y4 - cqrToR th) :: rs) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, y4]
  set y5 := cqrToR y5c; set y6 := cqrToR y6c
  let a0 : List ℝ := [y6*y6, y5*y5, y4*y4, y3*y3, y2*y2, y1*y1, y6, y5, y4, y3, y2, y1]
  have hf0 : FoldC (evalPt x)
      [nVar 0, nVar 1, nVar 2, nVar 3, nCst y5c, nCst y6c,
       nMul 0 0, nMul 1 1, nMul 2 2, nMul 3 3, nMul 4 4, nMul 5 5] [] = some a0 := by
    simp [FoldC, evalPt, nVar, nCst, nMul, idxGetC, nthOptC, x, a0, y5, y6]
  obtain ⟨a1, hf1, hl1, gD, fr1⟩ := FoldC_pushDelta x a0 6 7 8 9 10 11 _ _ _ _ _ _
    (by simp [a0]) (by simp [a0]) (by simp [a0]) (by simp [a0]) (by simp [a0]) (by simp [a0])
    rfl rfl rfl rfl rfl rfl
  have hL1 : a1.length = 47 := by simp [a0] at hl1; exact hl1
  have gD46 : idxGetC a1 46 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) := by
    simpa [a0] using gD
  let a2 := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) :: a1
  have hf2 : FoldC (evalPt x) [nSqrt 46 sq.s0 sq.s1 sq.s2 sq.s3] a1 = some a2 := by
    simp [FoldC, evalPt, nSqrt, gD46, a2]
  have hL2 : a2.length = 48 := by simp [a2, hL1]
  have fr2 : ∀ k < 47, idxGetC a2 k = idxGetC a1 k := fun k hk => idxGetC_cons_lt _ _ (by omega)
  obtain ⟨a3, hf3, hl3, gTm, fr3⟩ := FoldC_pushTaumFromSD x a2 0 1 2 6 7 8 9 10 11 47
    y1 y2 y3 y4 y5 y6 m1 m2 m3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (idxGetC_cons_self' _ _ (by omega))
    hy1 hy2 hy3 hD hm1 hm2 hm3
  have hPosTm : 0 < pushTaumLen m1 m2 m3 := by unfold pushTaumLen; omega
  have hL3 : a3.length = 48 + pushTaumLen m1 m2 m3 := by omega
  have gy4_3 : idxGetC a3 3 = some y4 := by
    rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl
  have gTm_3 : idxGetC a3 (48 + pushTaumLen m1 m2 m3 - 1) = some (taum y1 y2 y3 y4 y5 y6) := by
    simpa [hL2] using gTm
  unfold mk5405Dag4D; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0]
  rw [FoldC_append_of _ (by rw [show (12 : Nat) = a0.length by rfl]) hf1]
  rw [FoldC_append _ _ _ _ _ hf2]
  rw [FoldC_append_of _ (by rw [show (48 : Nat) = a2.length by omega]) hf3]
  simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only
    [FoldC, evalPt, nCst, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self', gy4_3, gTm_3]
  exact ⟨_, rfl⟩

/-- Shared prefix evaluation for `push2314Prefix4D`. -/
noncomputable def u4_2314 (y1 y2 y3 : ℝ) : ℝ :=
  (3.34 : ℝ) - 0.62 * (y1 - 2) + 0.54 * (y2 + y3 - 4)

theorem eval_push2314Prefix4D (y1 y2 y3 t : ℝ) :
    let y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
    ∃ out : List ℝ,
      FoldC (evalPt (![y1, y2, y3, t] : Fin 4 → ℝ)) push2314Prefix4D [] = some out ∧
      out.length = 57 ∧
      idxGetC out 0 = some y1 ∧ idxGetC out 1 = some y2 ∧ idxGetC out 2 = some y3 ∧
      idxGetC out 17 = some (y1*y1) ∧ idxGetC out 18 = some (y2*y2) ∧
      idxGetC out 19 = some (y3*y3) ∧ idxGetC out 20 = some (y4*y4) ∧
      idxGetC out 21 = some (4 : ℝ) ∧
      idxGetC out 56 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, t]
  set y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2, nVar 3] [] = some [t, y3, y2, y1] := by
    simp [FoldC, evalPt, nVar, x]
  obtain ⟨a1, hf1, hl1, gU, fr1⟩ := FoldC_pushAff3 x [t, y3, y2, y1] 0 1 2 y1 y2 y3
    ⟨-59, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩
    (by simp) (by simp) (by simp) rfl rfl rfl
  have hL1 : a1.length = 14 := by simp at hl1; exact hl1
  have hUeq : cqrToR ⟨-59, 99⟩ + cqrToR ⟨-62, 99⟩ * y1 + cqrToR ⟨54, 99⟩ * y2 + cqrToR ⟨54, 99⟩ * y3 =
      u4_2314 y1 y2 y3 - 3.01 := by
    unfold u4_2314 cqrToR toQR QR.toQ; norm_num; ring
  have g0 : idxGetC a1 0 = some y1 := by rw [fr1 _ (by simp)]; rfl
  have g1 : idxGetC a1 1 = some y2 := by rw [fr1 _ (by simp)]; rfl
  have g2 : idxGetC a1 2 = some y3 := by rw [fr1 _ (by simp)]; rfl
  have g3 : idxGetC a1 3 = some t := by rw [fr1 _ (by simp)]; rfl
  have g13 : idxGetC a1 13 = some (u4_2314 y1 y2 y3 - 3.01) := by rw [← hUeq]; exact gU
  have h301 : cqrToR ⟨301, 99⟩ = (3.01 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
  have h4R : cqrToR ⟨4, 0⟩ = (4 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
  have hmid : ∃ a2 : List ℝ,
      FoldC (evalPt x) [nMul 3 13, nCst ⟨301, 99⟩, nAdd 15 14,
        nMul 0 0, nMul 1 1, nMul 2 2, nMul 16 16, nCst ⟨4, 0⟩] a1 = some a2 ∧
      a2.length = 22 ∧
      idxGetC a2 17 = some (y1*y1) ∧ idxGetC a2 18 = some (y2*y2) ∧
      idxGetC a2 19 = some (y3*y3) ∧ idxGetC a2 20 = some (y4*y4) ∧
      idxGetC a2 21 = some (4 : ℝ) ∧ (∀ k < 14, idxGetC a2 k = idxGetC a1 k) := by
    simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only
      [FoldC, evalPt, nMul, nCst, nAdd, idxGetC_cons_lt, idxGetC_cons_self',
       g0, g1, g2, g3, g13, h301, h4R]
    refine ⟨_, rfl, by simp [hL1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']; rfl
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt]
  obtain ⟨a2, hf2, hL2, gx1, gx2, gx3, gx4, gc4, fr2⟩ := hmid
  obtain ⟨a3, hf3, hl3, gD, fr3⟩ := FoldC_pushDelta x a2 17 18 19 20 21 21 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
  unfold push2314Prefix4D; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0]
  rw [FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 ⟨-59, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩) (show (4 : Nat) = [t, y3, y2, y1].length by rfl)) hf1]
  rw [FoldC_append _ _ _ _ _ hf2]
  have hf3' : FoldC (evalPt x) (pushDelta 22 17 18 19 20 21 21) a2 = some a3 := by
    have h22 : (22 : Nat) = a2.length := by omega
    rw [h22]; exact hf3
  rw [hf3']
  refine ⟨a3, rfl, by omega,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g0,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g1,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g2,
    by rw [fr3 _ (by omega)]; exact gx1,
    by rw [fr3 _ (by omega)]; exact gx2,
    by rw [fr3 _ (by omega)]; exact gx3,
    by rw [fr3 _ (by omega)]; exact gx4,
    by rw [fr3 _ (by omega)]; exact gc4,
    by simpa [hL2] using gD⟩

/-- Family 2b: `mk2314Dag4D` (`tag=0`: `80 - delta`, `tag=1`: `taum - taud`). -/
theorem eval_mk2314Dag4D_tag0 (sq : SqHint) (y1 y2 y3 t : ℝ) :
    let y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3, t] : Fin 4 → ℝ)) (mk2314Dag4D 0 sq) [] =
        some ((80 - deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) :: rs) := by
  obtain ⟨a0, hf0, hL0, _, _, _, _, _, _, _, _, gD⟩ := eval_push2314Prefix4D y1 y2 y3 t
  have h80 : cqrToR ⟨80, 0⟩ = (80 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
  simp only [mk2314Dag4D]
  rw [FoldC_append _ _ _ _ _ hf0]
  simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
    [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h80]
  exact ⟨_, rfl⟩

theorem eval_mk2314Dag4D_tag1 (tag : Nat) (htag : tag ≠ 0) (sq : SqHint) (y1 y2 y3 t : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3)
      (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)
    (hm1 : dihModeOK .mobiusPos
      (deltaX4 (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)))
    (hm2 : dihModeOK .mobiusNeg
      (deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)))
    (hm3 : dihModeOK .mobiusNeg
      (deltaX4 (y3*y3) (y1*y1) (y2*y2) 4 (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4)
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4))) :
    let y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3, t] : Fin 4 → ℝ)) (mk2314Dag4D tag sq) [] =
        some ((taum y1 y2 y3 y4 2 2 -
          (sol0 * (25 / 13 : ℝ) * (y1 - 2.52) +
           Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) * muY_t11 y1 y2 y3)) :: rs) := by
  cases tag with
  | zero => exact absurd rfl htag
  | succ k =>
    let x : Fin 4 → ℝ := ![y1, y2, y3, t]
    set y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
    obtain ⟨a0, hf0, hL0, g0, g1, g2, gx1, gx2, gx3, gx4, gc4, gD⟩ := eval_push2314Prefix4D y1 y2 y3 t
    have hc4_eq : (4 : ℝ) = 2 * 2 := by norm_num
    let sDv := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (2*2) (2*2))
    let a1 := sDv :: a0
    have gD' : idxGetC a0 56 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (2*2) (2*2)) := by
      rwa [← hc4_eq]
    have hf1 : FoldC (evalPt x) [nSqrt 56 sq.s0 sq.s1 sq.s2 sq.s3] a0 = some a1 := by
      simp [FoldC, evalPt, nSqrt, gD', a1, sDv]
    have hL1 : a1.length = 58 := by simp [a1, hL0]
    have fr1 : ∀ i < 57, idxGetC a1 i = idxGetC a0 i := fun i hi => idxGetC_cons_lt _ _ (by omega)
    have hD' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (2*2) (2*2) := by rwa [← hc4_eq]
    have hm1' : dihModeOK .mobiusPos (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (2*2) (2*2)) (2 * y1 * sDv) := by
      simpa [sDv, hc4_eq] using hm1
    have hm2' : dihModeOK .mobiusNeg (deltaX4 (y2*y2) (y3*y3) (y1*y1) (2*2) (2*2) (y4*y4)) (2 * y2 * sDv) := by
      simpa [sDv, hc4_eq] using hm2
    have hm3' : dihModeOK .mobiusNeg (deltaX4 (y3*y3) (y1*y1) (y2*y2) (2*2) (y4*y4) (2*2)) (2 * y3 * sDv) := by
      simpa [sDv, hc4_eq] using hm3
    obtain ⟨a2, hf2, hl2, gTm, fr2⟩ := FoldC_pushTaumFromSD x a1 0 1 2 17 18 19 20 21 21 57
      y1 y2 y3 y4 2 2 .mobiusPos .mobiusNeg .mobiusNeg
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [fr1 _ (by omega)]; exact g0) (by rw [fr1 _ (by omega)]; exact g1) (by rw [fr1 _ (by omega)]; exact g2)
      (by rw [fr1 _ (by omega)]; exact gx1) (by rw [fr1 _ (by omega)]; exact gx2)
      (by rw [fr1 _ (by omega)]; exact gx3) (by rw [fr1 _ (by omega)]; exact gx4)
      (by rw [fr1 _ (by omega)]; rw [← hc4_eq]; exact gc4) (by rw [fr1 _ (by omega)]; rw [← hc4_eq]; exact gc4)
      (idxGetC_cons_self' _ _ (by omega))
      hy1 hy2 hy3 hD' hm1' hm2' hm3'
    have hL2 : a2.length = 173 := by
      have hlen : pushTaumLen .mobiusPos .mobiusNeg .mobiusNeg = 115 := by decide
      omega
    have g0_2 : idxGetC a2 0 = some y1 := by rw [fr2 _ (by omega), fr1 _ (by omega)]; exact g0
    have g1_2 : idxGetC a2 1 = some y2 := by rw [fr2 _ (by omega), fr1 _ (by omega)]; exact g1
    have g2_2 : idxGetC a2 2 = some y3 := by rw [fr2 _ (by omega), fr1 _ (by omega)]; exact g2
    have g57_2 : idxGetC a2 57 = some sDv := by rw [fr2 _ (by omega)]; exact idxGetC_cons_self' _ _ (by omega)
    have g172_2 : idxGetC a2 172 = some (taum y1 y2 y3 y4 2 2) := by
      have hlen : pushTaumLen .mobiusPos .mobiusNeg .mobiusNeg = 115 := by decide
      simpa [hL1, hlen] using gTm
    have h2513 : cqrToR ⟨25, 12⟩ = (25 / 13 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have h252 : cqrToR ⟨252, 99⟩ = (2.52 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    -- Push ft (6 nodes -> length 179)
    have hft_step : ∃ a3 : List ℝ,
        FoldC (evalPt x) [nLit 1, nCst ⟨25, 12⟩, nMul 173 174, nCst ⟨252, 99⟩, nSub 0 176, nMul 175 177] a2 = some a3 ∧
        a3.length = 179 ∧ idxGetC a3 178 = some (sol0 * (25 / 13 : ℝ) * (y1 - 2.52)) ∧
        (∀ i < 173, idxGetC a3 i = idxGetC a2 i) := by
      simp (discharger := first | omega | (simp only [List.length_cons, hL2]; omega)) only
        [FoldC, evalPt, nLit, nCst, nMul, nSub, idxGetC_cons_lt, idxGetC_cons_self',
         g0_2, h2513, h252, show (1 : Nat) < 5 by omega, ↓reduceIte, valLit]
      refine ⟨_, rfl, by simp [hL2], ?_, ?_⟩
      · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons, hL2]; omega)]
      · intro i hi; simp (discharger := first | omega | (simp only [List.length_cons, hL2]; omega)) only [idxGetC_cons_lt]
    obtain ⟨a3, hf3, hL3, gFt, fr3⟩ := hft_step
    obtain ⟨a4, hf4, hl4, gMu, fr4⟩ := FoldC_pushAff3 x a3 0 1 2 y1 y2 y3
      ⟨2388, 9999⟩ ⟨-7, 99⟩ ⟨-1, 99⟩ ⟨-1, 99⟩
      (by omega) (by omega) (by omega)
      (by rw [fr3 _ (by omega)]; exact g0_2)
      (by rw [fr3 _ (by omega)]; exact g1_2)
      (by rw [fr3 _ (by omega)]; exact g2_2)
    have hL4 : a4.length = 189 := by omega
    have hMuEq : cqrToR ⟨2388, 9999⟩ + cqrToR ⟨-7, 99⟩ * y1 + cqrToR ⟨-1, 99⟩ * y2 + cqrToR ⟨-1, 99⟩ * y3 =
        muY_t11 y1 y2 y3 := by
      unfold muY_t11 cqrToR toQR QR.toQ; norm_num; ring
    have gMu4 : idxGetC a4 188 = some (muY_t11 y1 y2 y3) := by rw [← hMuEq]; simpa [hL3] using gMu
    have g57_4 : idxGetC a4 57 = some sDv := by rw [fr4 _ (by omega), fr3 _ (by omega)]; exact g57_2
    have g178_4 : idxGetC a4 178 = some (sol0 * (25 / 13 : ℝ) * (y1 - 2.52)) := by
      rw [fr4 _ (by omega)]; exact gFt
    have g172_4 : idxGetC a4 172 = some (taum y1 y2 y3 y4 2 2) := by
      rw [fr4 _ (by omega), fr3 _ (by omega)]; exact g172_2
    simp only [mk2314Dag4D]
    have hlenT : pushTaumLen .mobiusPos .mobiusNeg .mobiusNeg = 115 := by decide
    simp only [hlenT, Nat.reduceAdd, Nat.reduceSub, List.append_assoc]
    rw [FoldC_append _ _ _ _ _ hf0, FoldC_append _ _ _ _ _ hf1]
    rw [FoldC_append_of _ (congrArg (fun o => pushTaumFromSD o 0 1 2 17 18 19 20 21 21 57 .mobiusPos .mobiusNeg .mobiusNeg) (show (58 : Nat) = a1.length by omega)) hf2]
    rw [FoldC_append _ _ _ _ _ hf3]
    rw [FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 ⟨2388, 9999⟩ ⟨-7, 99⟩ ⟨-1, 99⟩ ⟨-1, 99⟩) (show (179 : Nat) = a3.length by omega)) hf4]
    simp (discharger := first | omega | (simp only [List.length_cons, hL4]; omega)) only
      [FoldC, evalPt, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self',
       g57_4, gMu4, g178_4, g172_4]
    refine ⟨_, congrArg some (congrArg (· :: _) ?_)⟩
    simp [sDv, hc4_eq]

/-- Family 3a: `mkPade1Dag3D` (`tag=0`: `pade1X - rhs`, `tag=1`: `-delta`, `tag=2`: `delta - 80`). -/
theorem eval_mkPade1Dag3D (y4a rhs : Aff3) (tag : Nat) (sq : SqHint) (y1 y2 y3 : ℝ) :
    let y4 := evalAff3 y4a y1 y2 y3
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3] : Fin 3 → ℝ)) (mkPade1Dag3D y4a rhs tag sq) [] =
        some ((match tag with
          | 0 => pade1X y1 y2 y3 (y4 * y4) - evalAff3 rhs y1 y2 y3
          | 1 => -deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4
          | _ => deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4 - 80) :: rs) := by
  let x : Fin 3 → ℝ := ![y1, y2, y3]
  set y4 := evalAff3 y4a y1 y2 y3
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2] [] = some [y3, y2, y1] := by
    simp [FoldC, evalPt, nVar, x]
  obtain ⟨a1, hf1, hl1, gy4, fr1⟩ := FoldC_pushAff3 x [y3, y2, y1] 0 1 2 y1 y2 y3
    y4a.c0 y4a.c1 y4a.c2 y4a.c3 (by simp) (by simp) (by simp) rfl rfl rfl
  have hL1 : a1.length = 13 := by simp at hl1; exact hl1
  have g0 : idxGetC a1 0 = some y1 := by rw [fr1 _ (by simp)]; rfl
  have g1 : idxGetC a1 1 = some y2 := by rw [fr1 _ (by simp)]; rfl
  have g2 : idxGetC a1 2 = some y3 := by rw [fr1 _ (by simp)]; rfl
  have g12 : idxGetC a1 12 = some y4 := gy4
  have h4R : cqrToR ⟨4, 0⟩ = (4 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
  have hsq : ∃ a2 : List ℝ,
      FoldC (evalPt x) [nMul 0 0, nMul 1 1, nMul 2 2, nMul 12 12, nCst ⟨4, 0⟩] a1 = some a2 ∧
      a2.length = 18 ∧
      idxGetC a2 13 = some (y1*y1) ∧ idxGetC a2 14 = some (y2*y2) ∧
      idxGetC a2 15 = some (y3*y3) ∧ idxGetC a2 16 = some (y4*y4) ∧
      idxGetC a2 17 = some (4 : ℝ) ∧ (∀ k < 13, idxGetC a2 k = idxGetC a1 k) := by
    simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only
      [FoldC, evalPt, nMul, nCst, idxGetC_cons_lt, idxGetC_cons_self', g0, g1, g2, g12, h4R]
    refine ⟨_, rfl, by simp [hL1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt]
  obtain ⟨a2, hf2, hL2, gx1, gx2, gx3, gx4, gc4, fr2⟩ := hsq
  obtain ⟨a3, hf3, hl3, gD, fr3⟩ := FoldC_pushDelta x a2 13 14 15 16 17 17 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
  have hL3 : a3.length = 53 := by omega
  have hpre_fold : FoldC (evalPt x)
      ([nVar 0, nVar 1, nVar 2] ++ pushAff3 3 0 1 2 y4a.c0 y4a.c1 y4a.c2 y4a.c3 ++
       [nMul 0 0, nMul 1 1, nMul 2 2, nMul 12 12, nCst ⟨4, 0⟩] ++ pushDelta 18 13 14 15 16 17 17) [] = some a3 := by
    simp only [List.append_assoc]
    rw [FoldC_append _ _ _ _ _ hf0]
    rw [FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 y4a.c0 y4a.c1 y4a.c2 y4a.c3) (show (3 : Nat) = [y3, y2, y1].length by rfl)) hf1]
    rw [FoldC_append _ _ _ _ _ hf2]
    have hf3' : FoldC (evalPt x) (pushDelta 18 13 14 15 16 17 17) a2 = some a3 := by
      have h18 : (18 : Nat) = a2.length := by omega
      rw [h18]; exact hf3
    exact hf3'
  have gD52 : idxGetC a3 52 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by simpa [hL2] using gD
  match tag with
  | 1 =>
    simp only [mkPade1Dag3D]; rw [FoldC_append _ _ _ _ _ hpre_fold]
    have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, cZero, toQR, QR.toQ]
    simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD52, h0R, zero_sub]
    exact ⟨_, rfl⟩
  | tag' + 2 =>
    simp only [mkPade1Dag3D]; rw [FoldC_append _ _ _ _ _ hpre_fold]
    have h80 : cqrToR ⟨80, 0⟩ = (80 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD52, h80]
    exact ⟨_, rfl⟩
  | 0 =>
    simp only [mkPade1Dag3D]; rw [FoldC_append _ _ _ _ _ hpre_fold]
    obtain ⟨b1, hfb1, hlb1, gd1, frb1⟩ := FoldC_pushD4 x a3 13 14 15 16 17 17 _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [fr3 _ (by omega)]; exact gx1) (by rw [fr3 _ (by omega)]; exact gx2)
      (by rw [fr3 _ (by omega)]; exact gx3) (by rw [fr3 _ (by omega)]; exact gx4)
      (by rw [fr3 _ (by omega)]; exact gc4) (by rw [fr3 _ (by omega)]; exact gc4)
    obtain ⟨b2, hfb2, hlb2, gd2, frb2⟩ := FoldC_pushD4 x b1 14 15 13 17 17 16 _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [frb1 _ (by omega), fr3 _ (by omega)]; exact gx2)
      (by rw [frb1 _ (by omega), fr3 _ (by omega)]; exact gx3)
      (by rw [frb1 _ (by omega), fr3 _ (by omega)]; exact gx1)
      (by rw [frb1 _ (by omega), fr3 _ (by omega)]; exact gc4)
      (by rw [frb1 _ (by omega), fr3 _ (by omega)]; exact gc4)
      (by rw [frb1 _ (by omega), fr3 _ (by omega)]; exact gx4)
    obtain ⟨b3, hfb3, hlb3, gd3, frb3⟩ := FoldC_pushD4 x b2 15 13 14 17 16 17 _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx3)
      (by rw [frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx1)
      (by rw [frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx2)
      (by rw [frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gc4)
      (by rw [frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx4)
      (by rw [frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gc4)
    obtain ⟨b4, hfb4, hlb4, gr1, frb4⟩ := FoldC_pushRho x b3 0 y1 (by omega)
      (by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g0)
    obtain ⟨b5, hfb5, hlb5, gr2, frb5⟩ := FoldC_pushRho x b4 1 y2 (by omega)
      (by rw [frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g1)
    obtain ⟨b6, hfb6, hlb6, gr3, frb6⟩ := FoldC_pushRho x b5 2 y3 (by omega)
      (by rw [frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g2)
    have hLb6 : b6.length = 119 := by omega
    have m0 : idxGetC b6 0 = some y1 := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g0
    have m1 : idxGetC b6 1 = some y2 := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g1
    have m2 : idxGetC b6 2 = some y3 := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g2
    have m13 : idxGetC b6 13 = some (y1*y1) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx1
    have m14 : idxGetC b6 14 = some (y2*y2) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx2
    have m15 : idxGetC b6 15 = some (y3*y3) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx3
    have m17 : idxGetC b6 17 = some (4 : ℝ) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gc4
    have m52 : idxGetC b6 52 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gD52
    have m68 : idxGetC b6 68 = some (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega)]; simpa [hL3] using gd1
    have m84 : idxGetC b6 84 = some (deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 (y4*y4)) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega)]; simpa [hlb1, hL3] using gd2
    have m100 : idxGetC b6 100 = some (deltaX4 (y3*y3) (y1*y1) (y2*y2) 4 (y4*y4) 4) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega)]; simpa [hlb2, hlb1, hL3] using gd3
    have m106 : idxGetC b6 106 = some (rhoICD_t11 y1) := by rw [frb6 _ (by omega), frb5 _ (by omega)]; simpa [hlb3, hlb2, hlb1, hL3] using gr1
    have m112 : idxGetC b6 112 = some (rhoICD_t11 y2) := by rw [frb6 _ (by omega)]; simpa [hlb4, hlb3, hlb2, hlb1, hL3] using gr2
    have m118 : idxGetC b6 118 = some (rhoICD_t11 y3) := by simpa [hlb5, hlb4, hlb3, hlb2, hlb1, hL3] using gr3
    have hc2 : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo, toQR, QR.toQ]
    have hc3 : cqrToR ⟨3, 0⟩ = (3 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have hc6 : cqrToR ⟨6, 0⟩ = (6 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have hc15 : cqrToR ⟨15, 0⟩ = (15 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have hc16 : cqrToR ⟨16, 0⟩ = (16 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have hc36 : cqrToR ⟨36, 0⟩ = (36 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    unfold pushPade1MinusRhs; simp only [List.append_assoc]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 13 14 15 16 17 17) (by omega)) hfb1]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 14 15 13 17 17 16) (by omega)) hfb2]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 15 13 14 17 16 17) (by omega)) hfb3]
    rw [FoldC_append_of _ (congrArg (fun o => pushRho o 0) (by omega)) hfb4]
    rw [FoldC_append_of _ (congrArg (fun o => pushRho o 1) (by omega)) hfb5]
    rw [FoldC_append_of _ (congrArg (fun o => pushRho o 2) (by omega)) hfb6]
    -- Evaluate 41-node Pade1 body -> b7 (length 160)
    have hbody : ∃ b7 : List ℝ,
        FoldC (evalPt x)
          [ nCst cTwo, nMul 119 0, nMul 106 120, nMul 68 68, nCst ⟨15, 0⟩, nMul 123 122,
            nMul 13 52, nCst ⟨16, 0⟩, nMul 126 125, nAdd 124 127, nCst ⟨36, 0⟩, nMul 129 125,
            nAdd 124 130, nMul 68 131, nInv 132, nMul 128 133, nMul 121 134,
            nCst ⟨6, 0⟩, nMul 1 84, nMul 136 137, nMul 112 138, nCst ⟨3, 0⟩, nMul 84 84,
            nMul 140 141, nMul 14 52, nMul 17 143, nAdd 142 144, nInv 145, nMul 139 146,
            nMul 2 100, nMul 136 148, nMul 118 149, nMul 100 100, nMul 140 151, nMul 15 52,
            nMul 17 153, nAdd 152 154, nInv 155, nMul 150 156, nAdd 135 147, nAdd 158 157 ] b6 = some b7 ∧
        b7.length = 160 ∧ idxGetC b7 159 = some (pade1X y1 y2 y3 (y4 * y4)) ∧
        (∀ k < 119, idxGetC b7 k = idxGetC b6 k) := by
      simp (discharger := first | omega | (simp only [List.length_cons, hLb6]; omega)) only
        [FoldC, evalPt, nCst, nMul, nAdd, nInv, idxGetC_cons_lt, idxGetC_cons_self',
         m0, m1, m2, m13, m14, m15, m17, m52, m68, m84, m100, m106, m112, m118,
         hc2, hc3, hc6, hc15, hc16, hc36]
      refine ⟨_, rfl, by simp [hLb6], ?_, ?_⟩
      · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons, hLb6]; omega)]
        congr 1
      · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons, hLb6]; omega)) only [idxGetC_cons_lt]
    obtain ⟨b7, hfb7, hLb7, gP1, frb7⟩ := hbody
    obtain ⟨b8, hfb8, hlb8, gRhs, frb8⟩ := FoldC_pushAff3 x b7 0 1 2 y1 y2 y3 rhs.c0 rhs.c1 rhs.c2 rhs.c3
      (by omega) (by omega) (by omega)
      (by rw [frb7 _ (by omega)]; exact m0)
      (by rw [frb7 _ (by omega)]; exact m1)
      (by rw [frb7 _ (by omega)]; exact m2)
    rw [FoldC_append _ _ _ _ _ hfb7]
    rw [FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 rhs.c0 rhs.c1 rhs.c2 rhs.c3) (by omega)) hfb8]
    have gP1_8 : idxGetC b8 159 = some (pade1X y1 y2 y3 (y4 * y4)) := by
      rw [frb8 _ (by omega)]; exact gP1
    have gRhs_8 : idxGetC b8 169 = some (evalAff3 rhs y1 y2 y3) := by simpa [hLb7, evalAff3] using gRhs
    simp only [FoldC, evalPt, nSub, gP1_8, gRhs_8]
    exact ⟨b8, rfl⟩

/-- Shared prefix for `7796879304` 4D sheared pure-poly certificates (`y4 = L4(y1,y2,y3) + s`). -/
noncomputable def l4_7796 (y1 y2 y3 : ℝ) : ℝ :=
  (3.16 : ℝ) - 0.62 * (y1 - 2) + 0.54 * (y2 + y3 - 4)

theorem eval_push7796ShearPrefix4D (y1 y2 y3 s : ℝ) :
    let y4 := l4_7796 y1 y2 y3 + s
    ∃ out : List ℝ,
      FoldC (evalPt (![y1, y2, y3, s] : Fin 4 → ℝ)) push7796ShearPrefix4D [] = some out ∧
      out.length = 55 ∧
      idxGetC out 0 = some y1 ∧ idxGetC out 1 = some y2 ∧ idxGetC out 2 = some y3 ∧
      idxGetC out 14 = some y4 ∧
      idxGetC out 15 = some (y1*y1) ∧ idxGetC out 16 = some (y2*y2) ∧
      idxGetC out 17 = some (y3*y3) ∧ idxGetC out 18 = some (y4*y4) ∧
      idxGetC out 19 = some (4 : ℝ) ∧
      idxGetC out 54 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, s]
  set y4 := l4_7796 y1 y2 y3 + s
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2, nVar 3] [] = some [s, y3, y2, y1] := by
    simp [FoldC, evalPt, nVar, x]
  obtain ⟨a1, hf1, hl1, gL4, fr1⟩ := FoldC_pushAff3 x [s, y3, y2, y1] 0 1 2 y1 y2 y3
    ⟨224, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩ (by simp) (by simp) (by simp) rfl rfl rfl
  have hL1 : a1.length = 14 := by simp at hl1; exact hl1
  have hL4eq : cqrToR ⟨224, 99⟩ + cqrToR ⟨-62, 99⟩ * y1 + cqrToR ⟨54, 99⟩ * y2 + cqrToR ⟨54, 99⟩ * y3 =
      l4_7796 y1 y2 y3 := by unfold l4_7796 cqrToR toQR QR.toQ; norm_num; ring
  have g0 : idxGetC a1 0 = some y1 := by rw [fr1 _ (by simp)]; rfl
  have g1 : idxGetC a1 1 = some y2 := by rw [fr1 _ (by simp)]; rfl
  have g2 : idxGetC a1 2 = some y3 := by rw [fr1 _ (by simp)]; rfl
  have g3 : idxGetC a1 3 = some s := by rw [fr1 _ (by simp)]; rfl
  have g13 : idxGetC a1 13 = some (l4_7796 y1 y2 y3) := by rw [← hL4eq]; exact gL4
  have h4R : cqrToR ⟨4, 0⟩ = (4 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
  have hmid : ∃ a2 : List ℝ,
      FoldC (evalPt x) [nAdd 13 3, nMul 0 0, nMul 1 1, nMul 2 2, nMul 14 14, nCst ⟨4, 0⟩] a1 = some a2 ∧
      a2.length = 20 ∧ idxGetC a2 14 = some y4 ∧
      idxGetC a2 15 = some (y1*y1) ∧ idxGetC a2 16 = some (y2*y2) ∧
      idxGetC a2 17 = some (y3*y3) ∧ idxGetC a2 18 = some (y4*y4) ∧
      idxGetC a2 19 = some (4 : ℝ) ∧ (∀ k < 14, idxGetC a2 k = idxGetC a1 k) := by
    simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only
      [FoldC, evalPt, nAdd, nMul, nCst, idxGetC_cons_lt, idxGetC_cons_self', g0, g1, g2, g3, g13, h4R]
    refine ⟨_, rfl, by simp [hL1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']; rfl
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']; rfl
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt]
  obtain ⟨a2, hf2, hL2, gy4, gx1, gx2, gx3, gx4, gc4, fr2⟩ := hmid
  obtain ⟨a3, hf3, hl3, gD, fr3⟩ := FoldC_pushDelta x a2 15 16 17 18 19 19 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
  unfold push7796ShearPrefix4D; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0]
  rw [FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 ⟨224, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩) (show (4 : Nat) = [s, y3, y2, y1].length by rfl)) hf1]
  rw [FoldC_append _ _ _ _ _ hf2]
  have hf3' : FoldC (evalPt x) (pushDelta 20 15 16 17 18 19 19) a2 = some a3 := by
    have h20 : (20 : Nat) = a2.length := by omega
    rw [h20]; exact hf3
  rw [hf3']
  refine ⟨a3, rfl, by omega,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g0,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g1,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g2,
    by rw [fr3 _ (by omega)]; exact gy4,
    by rw [fr3 _ (by omega)]; exact gx1, by rw [fr3 _ (by omega)]; exact gx2,
    by rw [fr3 _ (by omega)]; exact gx3, by rw [fr3 _ (by omega)]; exact gx4,
    by rw [fr3 _ (by omega)]; exact gc4, by simpa [hL2] using gD⟩

/-- Family 3b: `mk7796Poly1Dag4D` (pure-poly `dt1 - 0.002*(y1-2) > 0.002` + pruners). -/
theorem eval_mk7796Poly1Dag4D (tag : Nat) (sq : SqHint) (y1 y2 y3 s : ℝ) :
    let y4 := l4_7796 y1 y2 y3 + s
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x4 := y4 * y4
    let d := deltaX x1 x2 x3 x4 4 4
    let d4_1 := deltaX4 x1 x2 x3 x4 4 4
    let Q1 := 15 * (d4_1 * d4_1) + 36 * (x1 * d)
    let num1 := 75 * (d4_1 * d4_1) ^ 2 + 180 * (x1 * d) * (d4_1 * d4_1) + 576 * (x1 * d) ^ 2
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3, s] : Fin 4 → ℝ)) (mk7796Poly1Dag4D tag sq) [] =
        some ((match tag with
          | 1 => (3.01 : ℝ) - y4
          | 2 => -d
          | 3 => d - 80
          | _ => rhoICD_t11 y1 * (4 * (y1 * x1)) * num1 -
                 ((0.002 : ℝ) + 0.002 * (y1 - 2)) * ((d4_1 * d4_1) * (Q1 * Q1))) :: rs) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, s]
  set y4 := l4_7796 y1 y2 y3 + s
  obtain ⟨a0, hf0, hL0, g0, g1, g2, gy4, gx1, gx2, gx3, gx4, gc4, gD⟩ := eval_push7796ShearPrefix4D y1 y2 y3 s
  match tag with
  | 1 =>
    simp only [mk7796Poly1Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h301 : cqrToR ⟨301, 99⟩ = (3.01 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gy4, h301]
    exact ⟨_, rfl⟩
  | 2 =>
    simp only [mk7796Poly1Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, cZero, toQR, QR.toQ]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h0R, zero_sub]
    exact ⟨_, rfl⟩
  | 3 =>
    simp only [mk7796Poly1Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h80 : cqrToR ⟨80, 0⟩ = (80 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h80]
    exact ⟨_, rfl⟩
  | 0 | _ + 4 =>
    unfold mk7796Poly1Dag4D; simp only [List.append_assoc]
    rw [FoldC_append _ _ _ _ _ hf0]
    obtain ⟨b1, hfb1, hlb1, gd1, frb1⟩ := FoldC_pushD4 x a0 15 16 17 18 19 19 _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
    obtain ⟨b2, hfb2, hlb2, gr1, frb2⟩ := FoldC_pushRho x b1 0 y1 (by omega)
      (by rw [frb1 _ (by omega)]; exact g0)
    have hLb2 : b2.length = 77 := by omega
    have m0 : idxGetC b2 0 = some y1 := by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact g0
    have m15 : idxGetC b2 15 = some (y1*y1) := by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact gx1
    have m19 : idxGetC b2 19 = some (4 : ℝ) := by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact gc4
    have m54 : idxGetC b2 54 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact gD
    have m70 : idxGetC b2 70 = some (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb2 _ (by omega)]; simpa [hL0] using gd1
    have m76 : idxGetC b2 76 = some (rhoICD_t11 y1) := by simpa [hlb1, hL0] using gr1
    have hc2 : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo, toQR, QR.toQ]
    have hc15 : cqrToR ⟨15, 0⟩ = (15 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have hc36 : cqrToR ⟨36, 0⟩ = (36 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have hc75 : cqrToR ⟨75, 0⟩ = (75 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have hc180 : cqrToR ⟨180, 0⟩ = (180 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have hc576 : cqrToR ⟨576, 0⟩ = (576 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have hc002 : cqrToR ⟨2, 999⟩ = (0.002 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 15 16 17 18 19 19) (by omega)) hfb1]
    rw [FoldC_append_of _ (congrArg (fun o => pushRho o 0) (by omega)) hfb2]
    simp (discharger := first | omega | (simp only [List.length_cons, hLb2]; omega)) only
      [FoldC, evalPt, nCst, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self',
       m0, m15, m19, m54, m70, m76, hc2, hc15, hc36, hc75, hc180, hc576, hc002]
    refine ⟨_, congrArg some (congrArg (· :: _) ?_)⟩
    ring

/-- Family 3c: `mk7796Poly2Dag4D` (pure-poly `dt2 + 0.001*(y1-2) + 0.0005*(y2-y3) + 0.001 > 0` + pruners). -/
theorem eval_mk7796Poly2Dag4D (tag : Nat) (sq : SqHint) (y1 y2 y3 s : ℝ) :
    let y4 := l4_7796 y1 y2 y3 + s
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x4 := y4 * y4
    let d := deltaX x1 x2 x3 x4 4 4
    let d4_1 := deltaX4 x1 x2 x3 x4 4 4
    let d4_2 := deltaX4 x2 x3 x1 4 4 x4
    let D2 := 3 * (d4_2 * d4_2) + 4 * (x2 * d)
    let c2 := x1 + x2 - 4
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3, s] : Fin 4 → ℝ)) (mk7796Poly2Dag4D tag sq) [] =
        some ((match tag with
          | 1 => (3.01 : ℝ) - y4
          | 2 => -d
          | 3 => d - 80
          | _ => rhoICD_t11 y2 * (6 * y2) *
                   (c2 * (4 * (x2 * d) - 3 * (d4_2 * d4_2)) - 4 * (x2 * (d4_2 * d4_1))) +
                 ((0.001 : ℝ) + 0.001 * (y1 - 2) + 0.0005 * (y2 - y3)) * (D2 * D2)) :: rs) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, s]
  set y4 := l4_7796 y1 y2 y3 + s
  obtain ⟨a0, hf0, hL0, g0, g1, g2, gy4, gx1, gx2, gx3, gx4, gc4, gD⟩ := eval_push7796ShearPrefix4D y1 y2 y3 s
  match tag with
  | 1 =>
    simp only [mk7796Poly2Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h301 : cqrToR ⟨301, 99⟩ = (3.01 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gy4, h301]
    exact ⟨_, rfl⟩
  | 2 =>
    simp only [mk7796Poly2Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, cZero, toQR, QR.toQ]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h0R, zero_sub]
    exact ⟨_, rfl⟩
  | 3 =>
    simp only [mk7796Poly2Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h80 : cqrToR ⟨80, 0⟩ = (80 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h80]
    exact ⟨_, rfl⟩
  | 0 | _ + 4 =>
    unfold mk7796Poly2Dag4D; simp only [List.append_assoc]
    rw [FoldC_append _ _ _ _ _ hf0]
    obtain ⟨b1, hfb1, hlb1, gd1, frb1⟩ := FoldC_pushD4 x a0 15 16 17 18 19 19 _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
    obtain ⟨b2, hfb2, hlb2, gd2, frb2⟩ := FoldC_pushD4 x b1 16 17 15 19 19 18 _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [frb1 _ (by omega)]; exact gx2) (by rw [frb1 _ (by omega)]; exact gx3)
      (by rw [frb1 _ (by omega)]; exact gx1) (by rw [frb1 _ (by omega)]; exact gc4)
      (by rw [frb1 _ (by omega)]; exact gc4) (by rw [frb1 _ (by omega)]; exact gx4)
    obtain ⟨b3, hfb3, hlb3, gr2, frb3⟩ := FoldC_pushRho x b2 1 y2 (by omega)
      (by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact g1)
    have hLb3 : b3.length = 93 := by omega
    have m0 : idxGetC b3 0 = some y1 := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact g0
    have m1 : idxGetC b3 1 = some y2 := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact g1
    have m2 : idxGetC b3 2 = some y3 := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact g2
    have m15 : idxGetC b3 15 = some (y1*y1) := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gx1
    have m16 : idxGetC b3 16 = some (y2*y2) := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gx2
    have m19 : idxGetC b3 19 = some (4 : ℝ) := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gc4
    have m54 : idxGetC b3 54 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gD
    have m70 : idxGetC b3 70 = some (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb3 _ (by omega), frb2 _ (by omega)]; simpa [hL0] using gd1
    have m86 : idxGetC b3 86 = some (deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 (y4*y4)) := by rw [frb3 _ (by omega)]; simpa [hlb1, hL0] using gd2
    have m92 : idxGetC b3 92 = some (rhoICD_t11 y2) := by simpa [hlb2, hlb1, hL0] using gr2
    have hc2 : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo, toQR, QR.toQ]
    have hc3 : cqrToR ⟨3, 0⟩ = (3 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have hc6 : cqrToR ⟨6, 0⟩ = (6 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have hc001 : cqrToR ⟨1, 999⟩ = (0.001 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    have hc0005 : cqrToR ⟨5, 9999⟩ = (0.0005 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 15 16 17 18 19 19) (by omega)) hfb1]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 16 17 15 19 19 18) (by omega)) hfb2]
    rw [FoldC_append_of _ (congrArg (fun o => pushRho o 1) (by omega)) hfb3]
    simp (discharger := first | omega | (simp only [List.length_cons, hLb3]; omega)) only
      [FoldC, evalPt, nCst, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self',
       m0, m1, m2, m15, m16, m19, m54, m70, m86, m92, hc2, hc3, hc6, hc001, hc0005]
    refine ⟨_, congrArg some (congrArg (· :: _) ?_)⟩
    ring

end Kepler.Nli.T11Direct.K2Align
