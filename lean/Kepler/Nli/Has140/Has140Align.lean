/-
Kepler.Nli.Has140.Has140Align — lane `t11-has140-w0-w1` (2026-12-10).

Universal soundness & alignment bridge connecting the strictly zero-Mathlib
`Has140Core` checker to `PackedFuseSymK2` + `Has140MonoKit` for ALL 19
`T11-nonhas1` debts:

1. Structural homomorphisms `Has140Core.{CQR,CQI,CPInt,CPQI,CPJet3,CNode3}` →
   `Wt0Jet/Packed.{QR,QI,PInt,PQI,PJet 3,NNode 3}` proving
   `cCheckFuseSymK2 = true → pCheckFuseSymK2 = true` (zero re-proving of Taylor/atan/sqrt).
2. Formal `QInterval.mem` proofs for the 4 tag-7 transcendental literals
   (`pi/2`, `sol0`, `const1*(25/13)`, `(1+const1)*pi`).
3. Polymorphic `check140_pos` terminal + chunked symbolic `Fold` alignment
   for `mkEulerDag3D p` (44 nodes) and `mkMainDag3D p sq0..sq3` (184 nodes)
   valid for ARBITRARY symbolic `p : StripParams`.
4. ONE universal `stripCover_sound` theorem shared across ALL 19 debts.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
import Kepler.Nli.Has140.Has140Core
import Kepler.Nli.Has140.Has140MonoKit
import Kepler.Text.TaylorCert.PackedToNLI6TermK2

set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace Kepler.Nli.Has140

open Kepler.Text
open Kepler.Nli.Has140.Core
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI dZero dOne dTwo dZeroI dCst QR.toQ toQ_le toQ_lt toQ_mul toQ_add toQ_sub toQ_neg toQ_dZero)
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorSecond.NLI6.Has1Family
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace (coversJet coversJet_refl s1TagOK)
open Kepler.Text.TaylorCert.NliKit (litSJet mkCtx nliBox)

/-! ## 1. Structural embedding `Has140Core` → `Wt0Jet` / `Packed` -/

def toQR (x : CQR) : QR := ⟨x.n, x.d⟩
def toQI (I : CQI) : QI := ⟨toQR I.lo, toQR I.hi⟩
def toPInt (x : CPInt) : PInt := ⟨x.n⟩
def toPQI (I : CPQI) : PQI := ⟨toPInt I.lo, toPInt I.hi⟩

def toPJet (X : CPJet3) : PJet 3 :=
  ⟨toPQI X.v, fun i => toPQI (X.g i), fun i j => toPQI (X.e i j)⟩

noncomputable def cqrToR (x : CQR) : ℝ := ((toQR x).toQ : ℝ)

def litQI140 : Nat → QI
  | 0 => (toPQI litPi2).toQI
  | 1 => (toPQI litSol0).toQI
  | 2 => (toPQI litCLy).toQI
  | 3 => (toPQI litOnePlusC1Pi).toQI
  | _ => dZeroI

def litJet140 (k : Nat) : Jet 3 := NLI6.dCst (litQI140 k)

def toNNode (nd : CNode3) : NNode 3 :=
  ⟨nd.op, nd.a, nd.b, toQR nd.p0, toQR nd.p1, toQR nd.p2, toQR nd.p3, 0, 0,
    if nd.op = 7 then litJet140 nd.a else dZeroJet 3⟩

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
  unfold CQR.inv QR.inv toQR
  split_ifs <;> rfl

private theorem toQR_max (a b : CQR) : toQR (a.max b) = QR.max (toQR a) (toQR b) := by
  unfold CQR.max QR.max
  rw [toQR_le]
  split_ifs <;> rfl

private theorem toQR_min (a b : CQR) : toQR (a.min b) = QR.min (toQR a) (toQR b) := by
  unfold CQR.min QR.min
  rw [toQR_le]
  split_ifs <;> rfl

private theorem toQI_mul (I J : CQI) : toQI (I.mul J) = (toQI I).mul (toQI J) := by
  unfold CQI.mul QI.mul toQI
  simp only [toQR_min, toQR_max]
  rfl

private theorem toQI_inv (I : CQI) : toQI I.inv = (toQI I).inv := by
  unfold CQI.inv QI.inv toQI
  simp only [toQR_min, toQR_max, toQR_inv]

private theorem toQI_scale (q : CQR) (I : CQI) : toQI (CQI.scale q I) = QI.scale (toQR q) (toQI I) := by
  unfold CQI.scale QI.scale CQI.const QI.const
  exact toQI_mul ⟨q, q⟩ I

private theorem toQI_atanR (V : CQI) : toQR (CQI.atanR V) = atanR (toQI V) := by
  unfold CQI.atanR atanR
  simp only [toQR_max]
  rfl

private theorem toQI_atanSqMax (V : CQI) : toQR (CQI.atanSqMax V) = atanSqMax (toQI V) := by
  unfold CQI.atanSqMax atanSqMax
  rw [← toQI_atanR]; rfl

private theorem toQI_atanSqMin (V : CQI) : toQR (CQI.atanSqMin V) = atanSqMin (toQI V) := by
  unfold CQI.atanSqMin atanSqMin
  have hcond : (V.lo.le cZero && cZero.le V.hi) = ((toQI V).lo.le dZero && dZero.le (toQI V).hi) := rfl
  rw [hcond]
  split_ifs
  · rfl
  · rw [toQR_min]; rfl

private theorem toQI_atanFirstRaw (V : CQI) : toQI (CQI.atanFirstRaw V) = atanFirstRaw (toQI V) := by
  unfold CQI.atanFirstRaw atanFirstRaw
  change ({ lo := toQR (CQR.add cOne (CQI.atanSqMax V)).inv,
            hi := toQR (CQR.add cOne (CQI.atanSqMin V)).inv } : QI) =
         ({ lo := (QR.add dOne (atanSqMax (toQI V))).inv,
            hi := (QR.add dOne (atanSqMin (toQI V))).inv } : QI)
  rw [toQR_inv, toQR_inv, toQR_add, toQR_add, toQI_atanSqMax, toQI_atanSqMin]
  rfl

private theorem toPInt_max (a b : CPInt) : toPInt (a.max b) = PInt.max (toPInt a) (toPInt b) := by
  unfold CPInt.max PInt.max
  rw [toPInt_le]
  split_ifs <;> rfl

private theorem toPInt_min (a b : CPInt) : toPInt (a.min b) = PInt.min (toPInt a) (toPInt b) := by
  unfold CPInt.min PInt.min
  rw [toPInt_le]
  split_ifs <;> rfl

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
  unfold cPInv pInv
  rw [toPQI_pack, toQI_inv]; rfl

private theorem toPQI_pInvFirst (I : CPQI) : toPQI (cPInvFirst I) = pInvFirst (toPQI I) := by
  unfold cPInvFirst pInvFirst
  rw [← toPQI_pInv]; rfl

private theorem toPQI_pInvSecond (I : CPQI) : toPQI (cPInvSecond I) = pInvSecond (toPQI I) := by
  unfold cPInvSecond pInvSecond
  rw [← toPQI_pInv]; rfl

private theorem toPQI_pSqFactor (V : CQI) : toPQI (cPSqFactor V) = pSqFactor (toQI V) := by
  unfold cPSqFactor pSqFactor
  rw [toPQI_pInv, toPQI_pack, toQI_scale]; rfl

private theorem toPQI_pSqFactorP (W : CPQI) : toPQI (cPSqFactorP W) = pSqFactorP (toPQI W) := by
  unfold cPSqFactorP pSqFactorP
  rw [toPQI_pInv, toPQI_pack, toQI_scale]; rfl

private theorem toPQI_pSqSecond (V : CQI) (W : CPQI) :
    toPQI (cPSqSecond V W) = pSqSecond (toQI V) (toPQI W) := by
  unfold cPSqSecond pSqSecond
  rw [← toPQI_pSqFactor, ← toPQI_pSqFactorP]; rfl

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

private theorem toPJet_eL (X : CPJet3) (i j : Fin 3) :
    toPQI (X.eL i j) = (toPJet X).eL i j := by
  unfold CPJet3.eL PJet.eL toPJet; split_ifs <;> rfl

private theorem foldl_toPInt {α : Type} (l : List α) (f : α → CPInt) (g : α → PInt)
    (hfg : ∀ a, toPInt (f a) = g a) (init : CPInt) :
    toPInt (l.foldl (fun acc a => acc.add (f a)) init) =
      l.foldl (fun acc a => acc.add (g a)) (toPInt init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    have h1 : toPInt (init.add (f a)) = (toPInt init).add (g a) := by
      rw [← hfg a]; rfl
    rw [ih (init.add (f a)), h1]

private theorem toPInt_cSum2 (w : Fin 3 → CPInt) (X : CPJet3) :
    toPInt (cSum2 w X) = pSum2 (fun i => toPInt (w i)) (toPJet X) := by
  unfold cSum2 pSum2
  refine foldl_toPInt (List.finRange 3) _ _ (fun i => ?_) ⟨0⟩
  change toPInt ((w i).mulUp (CPQI.iabsUp (X.g i))) = (toPInt (w i)).mulUp (PInt.iabsUp (toPQI (X.g i)))
  rw [toPInt_mulUp, toPInt_iabsUp]

private theorem toPInt_cErr (w : Fin 3 → CPInt) (X : CPJet3) :
    toPInt (cErr w X) = pErr (fun i => toPInt (w i)) (toPJet X) := by
  unfold cErr pErr
  refine foldl_toPInt (List.finRange 3) _ _ (fun i => ?_) ⟨0⟩
  have hinner : toPInt ((List.finRange 3).foldl
      (fun racc j => racc.add ((w j).mulUp (CPQI.iabsUp (X.eL i j)))) ⟨0⟩) =
      (List.finRange 3).foldl
      (fun racc j => racc.add ((toPInt (w j)).mulUp (PInt.iabsUp ((toPJet X).eL i j)))) ⟨0⟩ :=
    foldl_toPInt (List.finRange 3) _ _ (fun j => by rw [toPInt_mulUp, toPInt_iabsUp, toPJet_eL]) ⟨0⟩
  rw [← hinner]; rfl

private theorem toPInt_cInfl (w : Fin 3 → CPInt) (X : CPJet3) :
    toPInt (cInfl w X) = pInfl (fun i => toPInt (w i)) (toPJet X) := by
  unfold cInfl pInfl
  rw [← toPInt_cSum2, ← toPInt_cErr]; rfl

private theorem toPQI_cVB (w : Fin 3 → CPInt) (X : CPJet3) :
    toPQI (cVB w X) = pVB (fun i => toPInt (w i)) (toPJet X) := by
  unfold cVB pVB
  rw [← toPInt_cInfl]; rfl

private theorem toPQI_cPB (w : Fin 3 → CPInt) (X : CPJet3) (i : Fin 3) :
    toPQI (cPB w X i) = pPB (fun i => toPInt (w i)) (toPJet X) i := by
  unfold cPB pPB
  have hinner : toPInt ((List.finRange 3).foldl
      (fun acc k => acc.add ((w k).mulUp (CPQI.iabsUp (X.eL i k)))) ⟨0⟩) =
      (List.finRange 3).foldl
      (fun acc k => acc.add ((toPInt (w k)).mulUp (PInt.iabsUp ((toPJet X).eL i k)))) ⟨0⟩ :=
    foldl_toPInt (List.finRange 3) _ _ (fun k => by rw [toPInt_mulUp, toPInt_iabsUp, toPJet_eL]) ⟨0⟩
  dsimp only
  rw [← hinner]; rfl

private theorem toPQI_cAtanPolyP (k m : Nat) (U : CPQI) :
    toPQI (cAtanPolyP k m U) = atanPolyP k m (toPQI U) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [cAtanPolyP, atanPolyP]
    rw [← ih (k + 1)]; rfl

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
  rw [hc1, hc2, hc3]
  split_ifs
  · rw [toPInt_sub, toPInt_cAtanHiPoly]; rfl
  · exact toPInt_cAtanLoPoly q
  · rw [toPInt_neg, toPInt_cAtanHiPoly]; rfl
  · rw [toPInt_sub, toPInt_cAtanLoPoly]; rfl

private theorem toPInt_cAtanHiPt (q : CPInt) : toPInt (cAtanHiPt q) = pAtanHiPt (toPInt q) := by
  unfold cAtanHiPt pAtanHiPt cAtanHiB4 pAtanHiB4
  have hc1 : cOne.le q.toCQR = dOne.le (toPInt q).toQR := rfl
  have hc2 : cZero.le q.toCQR = dZero.le (toPInt q).toQR := rfl
  have hc3 : cOne.neg.le q.toCQR = (QR.neg dOne).le (toPInt q).toQR := rfl
  rw [hc1, hc2, hc3]
  split_ifs
  · rw [toPInt_sub, toPInt_cAtanLoPoly]; rfl
  · exact toPInt_cAtanHiPoly q
  · rw [toPInt_neg, toPInt_cAtanLoPoly]; rfl
  · rw [toPInt_sub, toPInt_cAtanHiPoly]; rfl

private theorem toPQI_cAtanValuePX (V : CPQI) :
    toPQI (cAtanValuePX V) = pAtanValuePX (toPQI V) := by
  unfold cAtanValuePX pAtanValuePX toPQI
  rw [toPInt_cAtanLoPt, toPInt_cAtanHiPt]

private theorem toPInt_cPR (V : CPQI) : toPInt (cPR V) = pR (toPQI V) := by
  unfold cPR pR
  simp only [toPInt_max]; rfl

private theorem toPInt_cPSqMinLo (V : CPQI) : toPInt (cPSqMinLo V) = pSqMinLo (toPQI V) := by
  unfold cPSqMinLo pSqMinLo
  have h1 : (V.lo.le cPZero && cPZero.le V.hi) = ((toPQI V).lo.le pZero && pZero.le (toPQI V).hi) := rfl
  have h2 : cPZero.le V.lo = pZero.le (toPQI V).lo := rfl
  rw [h1, h2]
  split_ifs <;> rfl

private theorem toPInt_cPWideB (R r2 : CPInt) :
    toPInt (cPWideB R r2) = pWideB (toPInt R) (toPInt r2) := by
  unfold cPWideB pWideB
  have h1 : R.le cPOne = (toPInt R).le pOne := rfl
  rw [h1]
  split_ifs <;> rw [toPInt_min] <;> rfl

private theorem toPQI_cPCapTight (V : CPQI) : toPQI (cPCapTight V) = pCapTight (toPQI V) := by
  unfold cPCapTight pCapTight
  change ({ lo := toPInt (cPWideB (cPR V) (cPSqMinLo V)).neg,
            hi := toPInt (cPWideB (cPR V) (cPSqMinLo V)) } : PQI) = _
  rw [toPInt_neg, toPInt_cPWideB, toPInt_cPR, toPInt_cPSqMinLo]

private theorem pjet_mk_eq {v1 v2 : PQI} {g1 g2 : Fin 3 → PQI} {e1 e2 : Fin 3 → Fin 3 → PQI}
    (hv : v1 = v2) (hg : g1 = g2) (he : e1 = e2) :
    (⟨v1, g1, e1⟩ : PJet 3) = ⟨v2, g2, e2⟩ := by
  rw [hv, hg, he]

private theorem toPJet_cPMulJetK (A B : CPJet3) :
    toPJet (cPMulJetK A B) = pMulJetK (toPJet A) (toPJet B) := by
  show (⟨toPQI (cPMulJetK A B).v, fun i => toPQI ((cPMulJetK A B).g i),
          fun i j => toPQI ((cPMulJetK A B).e i j)⟩ : PJet 3) =
        ⟨(pMulJetK (toPJet A) (toPJet B)).v, (pMulJetK (toPJet A) (toPJet B)).g,
          (pMulJetK (toPJet A) (toPJet B)).e⟩
  refine pjet_mk_eq ?_ ?_ ?_
  · exact toPQI_mulS A.v B.v
  · funext i; exact toPQI_mulS B.v (A.g i)
  · funext i j
    change toPQI (if j ≤ i then B.v.mulS (A.e i j) else B.v.mulS (A.e j i)) =
      if j ≤ i then (toPQI B.v).mulS (toPQI (A.e i j)) else (toPQI B.v).mulS (toPQI (A.e j i))
    split_ifs <;> exact toPQI_mulS B.v _

private theorem toPJet_cPMulJetS (w : Fin 3 → CPInt) (A B : CPJet3) :
    toPJet (cPMulJetS w A B) = pMulJetS (fun i => toPInt (w i)) (toPJet A) (toPJet B) := by
  show (⟨toPQI (cPMulJetS w A B).v, fun i => toPQI ((cPMulJetS w A B).g i),
          fun i j => toPQI ((cPMulJetS w A B).e i j)⟩ : PJet 3) =
        ⟨(pMulJetS (fun i => toPInt (w i)) (toPJet A) (toPJet B)).v,
         (pMulJetS (fun i => toPInt (w i)) (toPJet A) (toPJet B)).g,
         (pMulJetS (fun i => toPInt (w i)) (toPJet A) (toPJet B)).e⟩
  refine pjet_mk_eq ?_ ?_ ?_
  · exact toPQI_mulS A.v B.v
  · funext i
    change toPQI ((A.v.mulS (B.g i)).add (B.v.mulS (A.g i))) = _
    rw [toPQI_add, toPQI_mulS, toPQI_mulS]; rfl
  · funext i j
    dsimp only [cPMulJetS, pMulJetS]
    split_ifs <;> simp only [toPQI_add, toPQI_mulS, toPQI_cVB, toPQI_cPB] <;> rfl

private theorem toPJet_cPInvJetS (w : Fin 3 → CPInt) (A : CPJet3) :
    toPJet (cPInvJetS w A) = pInvJetS (fun i => toPInt (w i)) (toPJet A) := by
  show (⟨toPQI (cPInvJetS w A).v, fun i => toPQI ((cPInvJetS w A).g i),
          fun i j => toPQI ((cPInvJetS w A).e i j)⟩ : PJet 3) =
        ⟨(pInvJetS (fun i => toPInt (w i)) (toPJet A)).v,
         (pInvJetS (fun i => toPInt (w i)) (toPJet A)).g,
         (pInvJetS (fun i => toPInt (w i)) (toPJet A)).e⟩
  refine pjet_mk_eq ?_ ?_ ?_
  · exact toPQI_pInv A.v
  · funext i
    change toPQI ((cPInvFirst A.v).mulS (A.g i)) = _
    rw [toPQI_mulS, toPQI_pInvFirst]; rfl
  · funext i j
    change toPQI ((((cPInvSecond (cVB w A)).mulS (cPB w A j)).mulS (cPB w A i)).add
      ((cPInvFirst (cVB w A)).mulS (A.e i j))) = _
    dsimp only [pInvJetS]
    simp only [toPQI_add, toPQI_mulS, toPQI_pInvFirst, toPQI_pInvSecond, toPQI_cVB, toPQI_cPB]
    rfl

private theorem toPJet_cPSqrtJetS (w : Fin 3 → CPInt) (V1 V2 : CQI) (A : CPJet3) :
    toPJet (cPSqrtJetS w V1 V2 A) =
      pSqrtJetS (fun i => toPInt (w i)) (toQI V1) (toQI V2) (toPJet A) := by
  show (⟨toPQI (cPSqrtJetS w V1 V2 A).v, fun i => toPQI ((cPSqrtJetS w V1 V2 A).g i),
          fun i j => toPQI ((cPSqrtJetS w V1 V2 A).e i j)⟩ : PJet 3) =
        ⟨(pSqrtJetS (fun i => toPInt (w i)) (toQI V1) (toQI V2) (toPJet A)).v,
         (pSqrtJetS (fun i => toPInt (w i)) (toQI V1) (toQI V2) (toPJet A)).g,
         (pSqrtJetS (fun i => toPInt (w i)) (toQI V1) (toQI V2) (toPJet A)).e⟩
  refine pjet_mk_eq ?_ ?_ ?_
  · exact toPQI_pack V1
  · funext i
    change toPQI ((cPSqFactor V1).mulS (A.g i)) = _
    rw [toPQI_mulS, toPQI_pSqFactor]; rfl
  · funext i j
    change toPQI ((((cPSqSecond V2 (cVB w A)).mulS (cPB w A j)).mulS (cPB w A i)).add
      ((cPSqFactor V2).mulS (A.e i j))) = _
    dsimp only [pSqrtJetS]
    simp only [toPQI_add, toPQI_mulS, toPQI_pSqFactor, toPQI_pSqSecond, toPQI_cVB, toPQI_cPB]
    rfl

private theorem toPJet_cPAtanNativeJetSX (w : Fin 3 → CPInt) (A : CPJet3) :
    toPJet (cPAtanNativeJetSX w A) = pAtanNativeJetSX (fun i => toPInt (w i)) (toPJet A) := by
  show (⟨toPQI (cPAtanNativeJetSX w A).v, fun i => toPQI ((cPAtanNativeJetSX w A).g i),
          fun i j => toPQI ((cPAtanNativeJetSX w A).e i j)⟩ : PJet 3) =
        ⟨(pAtanNativeJetSX (fun i => toPInt (w i)) (toPJet A)).v,
         (pAtanNativeJetSX (fun i => toPInt (w i)) (toPJet A)).g,
         (pAtanNativeJetSX (fun i => toPInt (w i)) (toPJet A)).e⟩
  refine pjet_mk_eq ?_ ?_ ?_
  · exact toPQI_cAtanValuePX A.v
  · funext i
    change toPQI ((CPQI.pack (CQI.atanFirstRaw A.v.toCQI)).mulS (A.g i)) = _
    rw [toPQI_mulS, toPQI_pack, toQI_atanFirstRaw]; rfl
  · funext i j
    change toPQI ((((cPCapTight (cVB w A)).mulS (cPB w A j)).mulS (cPB w A i)).add
      ((CPQI.pack (CQI.atanFirstRaw (cVB w A).toCQI)).mulS (A.e i j))) = _
    dsimp only [pAtanNativeJetSX, pAtanNativeJetTS]
    have h1 : toPQI (cVB w A) = pVB (fun i => toPInt (w i)) (toPJet A) := toPQI_cVB w A
    have h3 : toPQI (CPQI.pack (CQI.atanFirstRaw (cVB w A).toCQI)) =
        packQI (atanFirstRaw (pVB (fun i => toPInt (w i)) (toPJet A)).toQI) := by
      rw [toPQI_pack, toQI_atanFirstRaw]; change packQI (atanFirstRaw (toPQI (cVB w A)).toQI) = _; rw [h1]
    simp only [toPQI_add, toPQI_mulS, toPQI_cPCapTight, toPQI_cPB, h1, h3]
    rfl

private theorem nthOptC_map {α β : Type} (f : α → β) :
    ∀ (l : List α) (k : Nat), nthOptG (l.map f) k = (nthOptC l k).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => nthOptC_map f xs k

private theorem idxGetC_map {α β : Type} (f : α → β) (l : List α) (i : Nat) :
    idxGetG (l.map f) i = (idxGetC l i).map f := by
  unfold idxGetG idxGetC
  rw [List.length_map]
  exact nthOptC_map f l (l.length - 1 - i)

/-! ## 2. Formal membership for the 4 tag-7 literals and `check140_pos` terminal -/

theorem mem_litPi2 : (litQI140 0).toQI.mem (Real.pi / 2) := by
  have hp := Kepler.Text.TaylorCert.JetTrace.jpiV_mem
  simp only [QInterval.mem, QI.toQI] at hp ⊢
  have hlo : (litQI140 0).lo.le (QR.mul ⟨1, 1⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.lo) = true := by
    decide +kernel
  have hhi : (QR.mul ⟨1, 1⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.hi).le (litQI140 0).hi = true := by
    decide +kernel
  constructor
  · have hq := (toQ_le _ _).mp hlo
    rw [toQ_mul, show (⟨1, 1⟩ : QR).toQ = 1 / 2 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr; linarith [hp.1]
  · have hq := (toQ_le _ _).mp hhi
    rw [toQ_mul, show (⟨1, 1⟩ : QR).toQ = 1 / 2 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr; linarith [hp.2]

theorem mem_litSol0 : (litQI140 1).toQI.mem sol0 := by
  have hs : FhbSeamKit6.sol0V.toQI.mem sol0 := FhbSeamKit6.sol0VMem
  simp only [QInterval.mem, QI.toQI] at hs ⊢
  have hlo : (litQI140 1).lo.le FhbSeamKit6.sol0V.lo = true := by decide +kernel
  have hhi : FhbSeamKit6.sol0V.hi.le (litQI140 1).hi = true := by decide +kernel
  constructor
  · have hr := (Rat.cast_le (K := ℝ)).mpr ((toQ_le _ _).mp hlo)
    linarith [hs.1]
  · have hr := (Rat.cast_le (K := ℝ)).mpr ((toQ_le _ _).mp hhi)
    linarith [hs.2]

theorem mem_litCLy : (litQI140 2).toQI.mem (const1 * (25 / 13 : ℝ)) :=
  mem_cLy

theorem mem_litOnePlusC1Pi : (litQI140 3).toQI.mem ((1 + const1) * Real.pi) := by
  have heq : (1 + const1) * Real.pi = Real.pi + sol0 := by
    have hcon := T11Pilot.const1_eq_arctan
    have hsol := HOL26.sol0r_eq
    have hc : HOL26.const1r = const1 := by
      have hinv : ((Real.sqrt 8)⁻¹ : ℝ) = 1 / Real.sqrt 8 := (one_div _).symm
      unfold HOL26.const1r
      rw [hsol, hinv, hcon]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [← hc]
    unfold HOL26.const1r
    have hsol_def : HOL26.sol0r = sol0 := rfl
    rw [hsol_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [heq]
  have hp := Kepler.Text.TaylorCert.JetTrace.jpiV_mem
  have hs : FhbSeamKit6.sol0V.toQI.mem sol0 := FhbSeamKit6.sol0VMem
  simp only [QInterval.mem, QI.toQI] at hp hs ⊢
  have hlo : (litQI140 3).lo.le
      (QR.add Kepler.Text.TaylorCert.JetTrace.jpiV.lo FhbSeamKit6.sol0V.lo) = true := by
    decide +kernel
  have hhi : (QR.add Kepler.Text.TaylorCert.JetTrace.jpiV.hi FhbSeamKit6.sol0V.hi).le
      (litQI140 3).hi = true := by
    decide +kernel
  constructor
  · have hq := (toQ_le _ _).mp hlo
    rw [toQ_add] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr; linarith [hp.1, hs.1]
  · have hq := (toQ_le _ _).mp hhi
    rw [toQ_add] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr; linarith [hp.2, hs.2]

def litOK140 (nd : NNode 3) : Bool :=
  match nd.a with
  | 0 => jetEqN nd.lit (litJet140 0)
  | 1 => jetEqN nd.lit (litJet140 1)
  | 2 => jetEqN nd.lit (litJet140 2)
  | 3 => jetEqN nd.lit (litJet140 3)
  | _ => false

def pre140 (nd : NNode 3) : Bool :=
  nodeOK nd &&
    (decide (nd.op ≤ 6) || decide (nd.op = 11) || (decide (nd.op = 7) && litOK140 nd))

private theorem pre140_nodeOK {nd : NNode 3} (h : pre140 nd = true) : nodeOK nd = true :=
  (Bool.and_eq_true_iff.mp h).1

private theorem pre140_vocab {nd : NNode 3} (h : pre140 nd = true) :
    s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := by
  have h2 := (Bool.and_eq_true_iff.mp h).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with (h6 | h11) | ⟨h7, _⟩
  · exact Or.inl (by simp [s1TagOK, h6])
  · exact Or.inr (Or.inr (Or.inl h11))
  · exact Or.inr (Or.inl h7)

noncomputable def val140 : Nat → ℝ
  | 0 => Real.pi / 2
  | 1 => sol0
  | 2 => const1 * (25 / 13 : ℝ)
  | 3 => (1 + const1) * Real.pi
  | _ => 0

noncomputable def sStep140 (cert : NLICert 3) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 3) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if nd.op = 7 then
    match nd.a with
    | 0 => some (litSJet ctx (Real.pi / 2) (litQI140 0) mem_litPi2)
    | 1 => some (litSJet ctx sol0 (litQI140 1) mem_litSol0)
    | 2 => some (litSJet ctx (const1 * (25 / 13 : ℝ)) (litQI140 2) mem_litCLy)
    | 3 => some (litSJet ctx ((1 + const1) * Real.pi) (litQI140 3) mem_litOnePlusC1Pi)
    | _ => none
  else stdStep cert ctx prev nd

private theorem sStep140_sound (cert : NLICert 3) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 3) (X : Jet 3),
      pre140 nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep140 cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre hev
  have hok := pre140_nodeOK hpre
  have htag := (Bool.and_eq_true_iff.mp hpre).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htag
  by_cases h7 : nd.op = 7
  · have hlit : litOK140 nd = true := by
      rcases htag with (h6 | h11) | ⟨_, hl⟩ <;> first | exact hl | omega
    have hX : nd.lit = X := by
      cases nd; simp only at h7; subst h7; simpa only [evalStep, Option.some.injEq] using hev
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h7 hlit hX; subst h7
    match a, hlit with
    | 0, hl => exact ⟨litSJet ctx (Real.pi / 2) (litQI140 0) mem_litPi2, rfl,
        by simpa [litSJet, litJet140] using (jetEqN_sound hl).symm.trans hX⟩
    | 1, hl => exact ⟨litSJet ctx sol0 (litQI140 1) mem_litSol0, rfl,
        by simpa [litSJet, litJet140] using (jetEqN_sound hl).symm.trans hX⟩
    | 2, hl => exact ⟨litSJet ctx (const1 * (25 / 13 : ℝ)) (litQI140 2) mem_litCLy, rfl,
        by simpa [litSJet, litJet140] using (jetEqN_sound hl).symm.trans hX⟩
    | 3, hl => exact ⟨litSJet ctx ((1 + const1) * Real.pi) (litQI140 3) mem_litOnePlusC1Pi, rfl,
        by simpa [litSJet, litJet140] using (jetEqN_sound hl).symm.trans hX⟩
    | _ + 4, hl => cases hl
  · have hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 ∨ nd.op = 12 := by
      rcases htag with (h6 | h11) | ⟨h7', _⟩
      · exact Or.inl h6
      · exact Or.inr (Or.inr (Or.inl h11))
      · exact absurd h7' h7
    obtain ⟨S, hS, hSX⟩ := stdStep_sound_atanW12 cert ctx prev nd X hok hop hev
    exact ⟨S, by simp only [sStep140, if_neg h7]; exact hS, hSX⟩

/-- Pointwise real evaluation step matching `sStep140` directly on `CNode3`. -/
noncomputable def evalPt140 (x : Fin 3 → ℝ) (prev : List ℝ) (nd : CNode3) : Option ℝ :=
  match nd.op with
  | 0 => some (cqrToR nd.p0)
  | 1 => if h : nd.a < 3 then some (x ⟨nd.a, h⟩) else none
  | 2 => match idxGetC prev nd.a, idxGetC prev nd.b with
         | some A, some B => some (A + B) | _, _ => none
  | 3 => match idxGetC prev nd.a, idxGetC prev nd.b with
         | some A, some B => some (A - B) | _, _ => none
  | 4 => match idxGetC prev nd.a, idxGetC prev nd.b with
         | some A, some B => some (A * B) | _, _ => none
  | 5 => match idxGetC prev nd.a with | some A => some A⁻¹ | none => none
  | 6 => match idxGetC prev nd.a with | some A => some (Real.sqrt A) | none => none
  | 7 => if nd.a < 4 then some (val140 nd.a) else none
  | 11 => match idxGetC prev nd.a with | some A => some (Real.arctan A) | none => none
  | _ => none

private theorem idxGetC_eq_idxGetG {β : Type} (l : List β) (i : Nat) :
    idxGetC l i = idxGetG l i := by
  unfold idxGetC idxGetG
  have h : ∀ (xs : List β) (k : Nat), nthOptC xs k = nthOptG xs k := by
    intro xs
    induction xs with
    | nil => intro k; rfl
    | cons _ _ ih => intro k; cases k with | zero => rfl | succ k' => exact ih k'
  exact h l _

private theorem sStep140_pt_match (cert : NLICert 3) (ctx : NLCtx cert) (x : Fin 3 → ℝ)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : CNode3) (S : SJet ctx.D ctx.c ctx.wQ)
    (hpre : pre140 (toNNode nd) = true) (hS : sStep140 cert ctx prev (toNNode nd) = some S) :
    evalPt140 x (prev.map (fun s => s.f x)) nd = some (S.f x) := by
  have htag := (Bool.and_eq_true_iff.mp hpre).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htag
  rcases nd with ⟨op, a, b, p0, p1, p2, p3⟩
  simp only [toNNode] at htag hS ⊢
  by_cases h7 : op = 7
  · subst h7; simp only [sStep140, if_true] at hS
    match a, hS with
    | 0, hS | 1, hS | 2, hS | 3, hS =>
      injection hS with hS; subst hS; rfl
    | _ + 4, hS => cases hS
  · simp only [sStep140, if_neg h7] at hS
    have hop : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 11 := by
      rcases htag with (h6 | h11) | ⟨h7', _⟩ <;> omega
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [stdStep, Option.some.injEq] at hS; subst hS
      simp [evalPt140, cqrToR, toQR, QR.toQ]
    · simp only [stdStep] at hS; split_ifs at hS with ha
      injection hS with hS; subst hS; simp [evalPt140, ha]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalPt140, idxGetC_eq_idxGetG, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalPt140, idxGetC_eq_idxGetG, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalPt140, idxGetC_eq_idxGetG, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalPt140, idxGetC_eq_idxGetG, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalPt140, idxGetC_eq_idxGetG, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA, Option.some.injEq] at hS; subst hS
                  simp [evalPt140, idxGetC_eq_idxGetG, idxGetG_map, hA]

/-- Polymorphic option fold over `List α` (used for `CNode3`). -/
def FoldC {α β : Type} (step : List β → α → Option β) : List α → List β → Option (List β)
  | [], acc => some acc
  | nd :: rest, acc => match step acc nd with
    | none => none
    | some v => FoldC step rest (v :: acc)

private theorem fold_sStep140_pt (cert : NLICert 3) (ctx : NLCtx cert) (x : Fin 3 → ℝ) :
    ∀ (nodes : List CNode3) (prev : List (SJet ctx.D ctx.c ctx.wQ))
      (out : List (SJet ctx.D ctx.c ctx.wQ)),
      (∀ nd ∈ nodes, pre140 (toNNode nd) = true) →
      Fold (sStep140 cert ctx) (nodes.map toNNode) prev = some out →
      FoldC (evalPt140 x) nodes (prev.map (fun s => s.f x)) = some (out.map (fun s => s.f x))
  | [], _, _, _, h => by simp only [List.map_nil, Fold, Option.some.injEq] at h; subst h; rfl
  | nd :: rest, prev, out, hpre, h => by
    simp only [List.map_cons, Fold] at h
    cases hS : sStep140 cert ctx prev (toNNode nd) with
    | none => simp [hS] at h
    | some S =>
      simp only [hS] at h
      have hf := sStep140_pt_match cert ctx x prev nd S (hpre nd (by simp)) hS
      simp only [FoldC, hf]
      exact fold_sStep140_pt cert ctx x rest (S :: prev) out
        (fun m hm => hpre m (by simp [hm])) h

/-! ## 3. Exact equivalence `cCheckFuseSymK2 = true → pCheckFuseSymK2 = true` -/

private theorem floor_floor_div (x : ℚ) (k : ℕ) (hk : 0 < k) :
    ⌊((⌊x * (k : ℚ)⌋ : ℤ) : ℚ) / (k : ℚ)⌋ = ⌊x⌋ := by
  have hkq : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  apply le_antisymm
  · exact Int.floor_mono ((div_le_iff₀ hkq).mpr (Int.floor_le _))
  · rw [Int.le_floor, le_div_iff₀ hkq]
    have h1 : ((⌊x⌋ * (k : ℤ) : ℤ) : ℚ) ≤ x * (k : ℚ) := by
      push_cast; exact mul_le_mul_of_nonneg_right (Int.floor_le x) hkq.le
    have h2 : ⌊x⌋ * (k : ℤ) ≤ ⌊x * (k : ℚ)⌋ := Int.le_floor.mpr h1
    exact_mod_cast h2

private theorem ceil_ceil_div (x : ℚ) (k : ℕ) (hk : 0 < k) :
    ⌈((⌈x * (k : ℚ)⌉ : ℤ) : ℚ) / (k : ℚ)⌉ = ⌈x⌉ := by
  have hkq : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  apply le_antisymm
  · rw [Int.ceil_le, div_le_iff₀ hkq]
    have h1 : x * (k : ℚ) ≤ ((⌈x⌉ * (k : ℤ) : ℤ) : ℚ) := by
      push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil x) hkq.le
    have h2 : ⌈x * (k : ℚ)⌉ ≤ ⌈x⌉ * (k : ℤ) := Int.ceil_le.mpr h1
    exact_mod_cast h2
  · exact Int.ceil_mono ((le_div_iff₀ hkq).mpr (Int.le_ceil _))

private theorem packQI_roundQI (I : QI) : packQI (Wt0Jet.roundQI I) = packQI I := by
  have hscale : (HOL2.roundB : ℚ) = (pS : ℚ) * ((2 ^ 160 : ℕ) : ℚ) := by
    norm_num [HOL2.roundB, pS]
  have hlo : (packQI (Wt0Jet.roundQI I)).lo = (packQI I).lo := by
    apply congrArg PInt.mk
    apply Rat.intCast_injective
    change ((PQI.pack (Wt0Jet.roundQI I)).lo.n : ℚ) = ((PQI.pack I).lo.n : ℚ)
    rw [pack_lo_cast, pack_lo_cast]
    have hr : (Wt0Jet.roundQI I).lo.toQ =
        ((⌊I.lo.toQ * (HOL2.roundB : ℚ)⌋ : ℤ) : ℚ) / (HOL2.roundB : ℚ) := by
      simp only [Wt0Jet.roundQI, QR.toQ]
      rw [Wt0Jet.roundQI_dsucc, Wt0Jet.ediv_grid_lo]
    rw [hr, hscale]
    have hsimp : ((⌊I.lo.toQ * ((pS : ℚ) * ((2 ^ 160 : ℕ) : ℚ))⌋ : ℤ) : ℚ) /
          ((pS : ℚ) * ((2 ^ 160 : ℕ) : ℚ)) * (pS : ℚ) =
        ((⌊(I.lo.toQ * (pS : ℚ)) * ((2 ^ 160 : ℕ) : ℚ)⌋ : ℤ) : ℚ) / ((2 ^ 160 : ℕ) : ℚ) := by
      have hps : (pS : ℚ) ≠ 0 := by norm_num [pS]
      rw [← mul_assoc]; field_simp [hps]
    rw [hsimp]
    exact_mod_cast floor_floor_div (I.lo.toQ * (pS : ℚ)) (2 ^ 160) (by positivity)
  have hhi : (packQI (Wt0Jet.roundQI I)).hi = (packQI I).hi := by
    apply congrArg PInt.mk
    apply Rat.intCast_injective
    change ((PQI.pack (Wt0Jet.roundQI I)).hi.n : ℚ) = ((PQI.pack I).hi.n : ℚ)
    rw [pack_hi_cast, pack_hi_cast]
    have hr : (Wt0Jet.roundQI I).hi.toQ =
        ((⌈I.hi.toQ * (HOL2.roundB : ℚ)⌉ : ℤ) : ℚ) / (HOL2.roundB : ℚ) := by
      simp only [Wt0Jet.roundQI, QR.toQ]
      rw [Wt0Jet.roundQI_dsucc, Wt0Jet.ediv_grid_hi]
    rw [hr, hscale]
    have hsimp : ((⌈I.hi.toQ * ((pS : ℚ) * ((2 ^ 160 : ℕ) : ℚ))⌉ : ℤ) : ℚ) /
          ((pS : ℚ) * ((2 ^ 160 : ℕ) : ℚ)) * (pS : ℚ) =
        ((⌈(I.hi.toQ * (pS : ℚ)) * ((2 ^ 160 : ℕ) : ℚ)⌉ : ℤ) : ℚ) / ((2 ^ 160 : ℕ) : ℚ) := by
      have hps : (pS : ℚ) ≠ 0 := by norm_num [pS]
      rw [← mul_assoc]; field_simp [hps]
    rw [hsimp]
    exact_mod_cast ceil_ceil_div (I.hi.toQ * (pS : ℚ)) (2 ^ 160) (by positivity)
  cases h1 : packQI (Wt0Jet.roundQI I)
  cases h2 : packQI I
  simp only [h1, h2] at hlo hhi
  rw [hlo, hhi]

private theorem packJet_lit140 (k b : Nat) (p0 p1 p2 p3 : CQR) (V : CPQI) (h : lit7Val k = some V) :
    lit7P829 (toNNode ⟨7, k, b, p0, p1, p2, p3⟩) = some (toPJet (cPConstJet V)) := by
  match k, h with
  | 0, h =>
    injection h with h; subst h
    have hw : wfJetB (litJet140 0) = true := by decide +kernel
    have hp : packQI (litQI140 0) = toPQI litPi2 := by decide +kernel
    have hz : packQI dZeroI = toPQI cPZeroI := by decide +kernel
    simp only [lit7P829, toNNode, if_true, hw, Option.some.injEq]
    unfold packJet litJet140 NLI6.dCst cPConstJet toPJet
    simp only [packQI_roundQI, hp, hz]
  | 1, h =>
    injection h with h; subst h
    have hw : wfJetB (litJet140 1) = true := by decide +kernel
    have hp : packQI (litQI140 1) = toPQI litSol0 := by decide +kernel
    have hz : packQI dZeroI = toPQI cPZeroI := by decide +kernel
    simp only [lit7P829, toNNode, if_true, hw, Option.some.injEq]
    unfold packJet litJet140 NLI6.dCst cPConstJet toPJet
    simp only [packQI_roundQI, hp, hz]
  | 2, h =>
    injection h with h; subst h
    have hw : wfJetB (litJet140 2) = true := by decide +kernel
    have hp : packQI (litQI140 2) = toPQI litCLy := by decide +kernel
    have hz : packQI dZeroI = toPQI cPZeroI := by decide +kernel
    simp only [lit7P829, toNNode, if_true, hw, Option.some.injEq]
    unfold packJet litJet140 NLI6.dCst cPConstJet toPJet
    simp only [packQI_roundQI, hp, hz]
  | 3, h =>
    injection h with h; subst h
    have hw : wfJetB (litJet140 3) = true := by decide +kernel
    have hp : packQI (litQI140 3) = toPQI litOnePlusC1Pi := by decide +kernel
    have hz : packQI dZeroI = toPQI cPZeroI := by decide +kernel
    simp only [lit7P829, toNNode, if_true, hw, Option.some.injEq]
    unfold packJet litJet140 NLI6.dCst cPConstJet toPJet
    simp only [packQI_roundQI, hp, hz]
  | _ + 4, h => cases h

private theorem cRuleSymK2_sound_eq (lo hi cq wq : Fin 3 → CQR) (nodes : List CNode3)
    (wp : Fin 3 → CPInt) (pre : List CPJet3) (nd : CNode3) (R : CPJet3)
    (hR : cRuleSymK2 wp cq pre nd = some R) :
    pRuleSymK2 lit7P829 (fun i => toPInt (wp i))
      ⟨fun i => toQR (lo i), fun i => toQR (hi i),
       fun i => toQR (cq i), fun i => toQR (wq i), nodes.map toNNode⟩
      (pre.map toPJet) (toNNode nd) = some (toPJet R) := by
  let cert : NLICert 3 := ⟨fun i => toQR (lo i), fun i => toQR (hi i),
    fun i => toQR (cq i), fun i => toQR (wq i), nodes.map toNNode⟩
  have h11 : (toNNode nd).op = nd.op := rfl
  unfold cRuleSymK2 at hR
  unfold pRuleSymK2
  by_cases hop11 : nd.op = 11
  · rw [if_pos hop11] at hR
    rw [if_pos (by rwa [h11])]
    cases hA : idxGetC pre nd.a with
    | none => rw [hA] at hR; cases hR
    | some A =>
      rw [hA] at hR; dsimp only at hR
      rw [show (toNNode nd).a = nd.a from rfl, idxGetC_map toPJet pre nd.a, hA]
      simp only [Option.map_some]
      have hok : cAtanClassOK A.v = pAtanClassOK (toPJet A).v := rfl
      rw [hok] at hR
      split_ifs at hR with hC
      injection hR with hR; subst hR
      rw [if_pos hC, toPJet_cPAtanNativeJetSX]
  · rw [if_neg hop11] at hR
    rw [if_neg (by rw [h11]; exact hop11)]
    by_cases hop4 : nd.op = 4
    · rw [if_pos hop4] at hR
      rw [if_pos (by rwa [h11])]
      cases hA : idxGetC pre nd.a with
      | none => rw [hA] at hR; cases hR
      | some A =>
        cases hB : idxGetC pre nd.b with
        | none => rw [hA, hB] at hR; cases hR
        | some B =>
          rw [hA, hB] at hR; dsimp only at hR
          injection hR with hR; subst hR
          rw [show (toNNode nd).a = nd.a from rfl, show (toNNode nd).b = nd.b from rfl,
            idxGetC_map toPJet pre nd.a, idxGetC_map toPJet pre nd.b, hA, hB]
          simp only [Option.map_some, Option.some.injEq]
          have hcB : B.constB = pjConstB (toPJet B) := rfl
          have hcA : A.constB = pjConstB (toPJet A) := rfl
          rw [hcB, hcA]
          split_ifs
          · exact (toPJet_cPMulJetK A B).symm
          · exact (toPJet_cPMulJetK B A).symm
          · exact (toPJet_cPMulJetS wp A B).symm
    · rw [if_neg hop4] at hR
      rw [if_neg (by rw [h11]; exact hop4)]
      by_cases hop5 : nd.op = 5
      · rw [if_pos hop5] at hR
        rw [if_pos (by rwa [h11])]
        cases hA : idxGetC pre nd.a with
        | none => rw [hA] at hR; cases hR
        | some A =>
          rw [hA] at hR; dsimp only at hR
          rw [show (toNNode nd).a = nd.a from rfl, idxGetC_map toPJet pre nd.a, hA]
          simp only [Option.map_some]
          have hok1 : A.v.toCQI.invOK = Wt0Jet.dInvOK (toPJet A).toJet.v := rfl
          have hok2 : (cVB wp A).toCQI.invOK = Wt0Jet.dInvOK (pVB (fun i => toPInt (wp i)) (toPJet A)).toQI := by
            rw [← toPQI_cVB]; rfl
          rw [hok1, hok2] at hR
          split_ifs at hR with hC
          injection hR with hR; subst hR
          rw [if_pos hC, toPJet_cPInvJetS]
      · rw [if_neg hop5] at hR
        rw [if_neg (by rw [h11]; exact hop5)]
        by_cases hop6 : nd.op = 6
        · rw [if_pos hop6] at hR
          rw [if_pos (by rwa [h11])]
          cases hA : idxGetC pre nd.a with
          | none => rw [hA] at hR; cases hR
          | some A =>
            rw [hA] at hR; dsimp only at hR
            rw [show (toNNode nd).a = nd.a from rfl, idxGetC_map toPJet pre nd.a, hA]
            simp only [Option.map_some]
            have hs1 : CQI.sqrtOK A.v.toCQI ⟨nd.p0, nd.p1⟩ =
                Wt0Jet.dSqrtOK (toPJet A).toJet.v ⟨(toNNode nd).p0, (toNNode nd).p1⟩ := rfl
            have hs2 : CQI.sqrtOK (cVB wp A).toCQI ⟨nd.p2, nd.p3⟩ =
                Wt0Jet.dSqrtOK (pVB (fun i => toPInt (wp i)) (toPJet A)).toQI
                  ⟨(toNNode nd).p2, (toNNode nd).p3⟩ := by
              rw [← toPQI_cVB]; rfl
            have ht1 : cPScaleTwoOK ⟨nd.p0, nd.p1⟩ = pScaleTwoOK ⟨(toNNode nd).p0, (toNNode nd).p1⟩ :=
              cPScaleTwoOK_eq ⟨nd.p0, nd.p1⟩
            have ht2 : cPScaleTwoOK ⟨nd.p2, nd.p3⟩ = pScaleTwoOK ⟨(toNNode nd).p2, (toNNode nd).p3⟩ :=
              cPScaleTwoOK_eq ⟨nd.p2, nd.p3⟩
            have ht3 : cPScaleTwoPOK (cVB wp A) = pScaleTwoPOK (pVB (fun i => toPInt (wp i)) (toPJet A)) := by
              rw [cPScaleTwoPOK_eq, toPQI_cVB]
            rw [hs1, hs2, ht1, ht2, ht3] at hR
            split_ifs at hR with hC1 hC2
            injection hR with hR; subst hR
            rw [if_pos hC1, if_pos hC2]
            exact congrArg some (toPJet_cPSqrtJetS wp ⟨nd.p0, nd.p1⟩ ⟨nd.p2, nd.p3⟩ A).symm
        · rw [if_neg hop6] at hR
          rw [if_neg (by rw [h11]; exact hop6)]
          rcases nd with ⟨op, a, b, p0, p1, p2, p3⟩
          have h12 : ¬((toNNode ⟨op, a, b, p0, p1, p2, p3⟩).op = 12) := by
            intro h12'; change op = 12 at h12'; subst h12'; cases hR
          rw [if_neg h12]
          match op, hR with
          | 0, hR =>
            injection hR with hR; subst hR
            have hz : packQI dZeroI = toPQI cPZeroI := by decide +kernel
            simp only [pRuleXWith, pRuleWith, toNNode, Option.some.injEq]
            unfold packJet dRat cPConstJet toPJet
            refine pjet_mk_eq ?_ ?_ ?_
            · exact packQI_roundQI (QI.const (toQR p0))
            · funext _; rw [packQI_roundQI, hz]
            · funext _ _; rw [packQI_roundQI, hz]
          | 1, hR =>
            simp only [pRuleXWith, pRuleWith, toNNode]
            split_ifs at hR with ha
            · rw [dif_pos ha]
              injection hR with hR; subst hR
              have hz : packQI dZeroI = toPQI cPZeroI := by decide +kernel
              have ho : packQI (QI.const dOne) = toPQI ⟨cPOne, cPOne⟩ := by decide +kernel
              simp only [Option.some.injEq]
              unfold packJet dCoordK toPJet
              refine pjet_mk_eq ?_ ?_ ?_
              · exact packQI_roundQI (QI.const (toQR (cq ⟨a, ha⟩)))
              · funext m
                dsimp only
                rw [packQI_roundQI]
                split_ifs <;> assumption
              · funext _ _
                dsimp only
                rw [packQI_roundQI, hz]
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
                  idxGetC_map toPJet pre b, hA, hB, Option.map_some, Option.some.injEq]
                rfl
          | 3, hR =>
            cases hA : idxGetC pre a with
            | none => rw [hA] at hR; cases hR
            | some A =>
              cases hB : idxGetC pre b with
              | none => rw [hA, hB] at hR; cases hR
              | some B =>
                rw [hA, hB] at hR; dsimp only at hR; injection hR with hR; subst hR
                simp only [pRuleXWith, pRuleWith, toNNode, idxGetC_map toPJet pre a,
                  idxGetC_map toPJet pre b, hA, hB, Option.map_some, Option.some.injEq]
                rfl
          | 7, hR =>
            cases hV : lit7Val a with
            | none => rw [hV] at hR; cases hR
            | some V =>
              rw [hV] at hR; dsimp only at hR; injection hR with hR; subst hR
              simp only [pRuleXWith, pRuleWith]
              exact packJet_lit140 a b p0 p1 p2 p3 V hV
          | 8, hR | 9, hR | 10, hR | _ + 12, hR => cases hR

private theorem cFuseNodesSymK2_sound_eq (lo hi cq wq : Fin 3 → CQR) (allNodes : List CNode3)
    (wp : Fin 3 → CPInt) :
    ∀ (nodes : List CNode3) (pre out : List CPJet3),
      cFuseNodesSymK2 wp cq nodes pre = some out →
      pFuseNodesSymK2 lit7P829 (fun i => toPInt (wp i))
        ⟨fun i => toQR (lo i), fun i => toQR (hi i),
         fun i => toQR (cq i), fun i => toQR (wq i), allNodes.map toNNode⟩
        (nodes.map toNNode) (pre.map toPJet) = some (out.map toPJet)
  | [], pre, out, h => by
    simp only [cFuseNodesSymK2, Option.some.injEq] at h; subst h; rfl
  | nd :: rest, pre, out, h => by
    simp only [cFuseNodesSymK2] at h
    split at h
    · rename_i hkids
      cases hR : cRuleSymK2 wp cq pre nd with
      | none => rw [hR] at h; cases h
      | some R =>
        rw [hR] at h; dsimp only at h
        have hkids' : pKidsOK (pre.map toPJet).length (toNNode nd) = true := by
          rw [List.length_map]; exact hkids
        have hR' := cRuleSymK2_sound_eq lo hi cq wq allNodes wp pre nd R hR
        have hwfNeed : pWfNeed (toNNode nd) = cWfNeed nd := rfl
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

theorem cCheckFuseSymK2_sound_eq (lo hi cq wq : Fin 3 → CQR) (nodes : List CNode3)
    (h : cCheckFuseSymK2 cq wq nodes = true) :
    let cert : NLICert 3 := ⟨fun i => toQR (lo i), fun i => toQR (hi i),
      fun i => toQR (cq i), fun i => toQR (wq i), nodes.map toNNode⟩
    pCheckFuseSymK2 lit7P829 (wp829 cert) cert = true := by
  dsimp only [cCheckFuseSymK2] at h
  generalize hfold : cFuseNodesSymK2 (fun i => cPackQRup (wq i)) cq nodes [] = res at h
  cases res with
  | none => cases h
  | some l =>
    cases l with
    | nil => cases h
    | cons root rest =>
      dsimp only at h
      have hfold' := cFuseNodesSymK2_sound_eq lo hi cq wq nodes (fun i => cPackQRup (wq i))
        nodes [] (root :: rest) hfold
      have hwp : (fun i => toPInt (cPackQRup (wq i))) =
          wp829 ⟨fun i => toQR (lo i), fun i => toQR (hi i),
                 fun i => toQR (cq i), fun i => toQR (wq i), nodes.map toNNode⟩ := rfl
      rw [hwp] at hfold'
      simp only [List.map_nil] at hfold'
      dsimp only [pCheckFuseSymK2]
      rw [hfold']
      simp only [List.map_cons]
      unfold pSlackOk
      rw [← hwp, ← toPInt_cInfl]
      exact h

/-- Polymorphic pointwise leaf positivity from `boxOk3C` + `cCheckFuseSymK2`. -/
theorem coreLeaf_pos (lo hi cq wq : Fin 3 → CQR) (nodes : List CNode3)
    (hpreAll : (nodes.map toNNode).all pre140 = true)
    (hok : boxOk3C lo hi cq wq = true)
    (hpack : cCheckFuseSymK2 cq wq nodes = true)
    (x : Fin 3 → ℝ)
    (hx : ∀ i : Fin 3, cqrToR (lo i) ≤ x i ∧ x i ≤ cqrToR (hi i))
    {v : ℝ} {vs : List ℝ}
    (hpt : FoldC (evalPt140 x) nodes [] = some (v :: vs)) :
    0 < v := by
  let cert : NLICert 3 := ⟨fun i => toQR (lo i), fun i => toQR (hi i),
    fun i => toQR (cq i), fun i => toQR (wq i), nodes.map toNNode⟩
  have hok829 : boxOkBN cert.lo cert.hi cert.cq cert.wq = true := hok
  have hpack829 : pCheckFuseSymK2 lit7P829 (wp829 cert) cert = true :=
    cCheckFuseSymK2_sound_eq lo hi cq wq nodes hpack
  have hpre : ∀ nd ∈ cert.nodes, pre140 nd = true := List.all_eq_true.mp hpreAll
  have hchk : checkNLI pre140 cert = true :=
    checkNLI_of_packedCheckK2 lit7P829 lit7E829 pre140 cert (wp829 cert)
      (fun i => Kepler.Text.TaylorCert.PackedT11.packQRup_le _)
      (fun i => (boxOkBN_all hok829 i).2.2.2.2)
      lit7E829_cov (fun nd _ => lit7E829_wf nd) lit7E829_alt
      lit7P829_hLit lit7P829_hwf
      (fun nd hm => pre140_vocab (hpre nd hm))
      (fun nd hm => pre140_nodeOK (hpre nd hm))
      hpre (dBoxOK_of_boxOkBN cert hok829) hpack829
  let ctx := mkCtxOfN cert hok829
  have hpos := checkNLI_sound pre140 cert ctx (sStep140 cert ctx) (sStep140_sound cert ctx) hchk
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
        fold_sound (evalStep cert) (sStep140 cert ctx) pre140 (sStep140_sound cert ctx)
          cert.nodes [] [] hpre rfl (rootD :: restD) hfoldD
      cases prevS with
      | nil => simp at hmapS
      | cons r rs =>
        have hpre' : ∀ nd ∈ nodes, pre140 (toNNode nd) = true :=
          fun nd hnd => hpre (toNNode nd) (List.mem_map_of_mem hnd)
        have hff := fold_sStep140_pt cert ctx x nodes [] (r :: rs) hpre' hprevS
        simp only [List.map_nil, List.map_cons] at hff
        rw [hpt, Option.some.injEq, List.cons.injEq] at hff
        have hxD : x ∈ ctx.D := hx
        have hrx := hpos x hxD
        simp only [sRoot, hprevS, ← hff.1] at hrx
        exact hrx

/-! ## 4. Universal symbolic `pre140` & pointwise `Fold` alignment for `mkEulerDag3D` and `mkMainDag3D` -/

/-- Real-valued affine long edge `c0 + c1 * (ya + yb)`. -/
noncomputable def slotY (s : StripSlot) (ya yb : ℝ) : ℝ :=
  cqrToR s.c0 + cqrToR s.c1 * (ya + yb)

/-- Real-valued slot D lower bound `dSol * sol0 + muY(2, ya, yb) * (s0 + s1 * (ya + yb))`. -/
noncomputable def slotD (s : StripSlot) (ya yb : ℝ) : ℝ :=
  cqrToR s.dSol * sol0 + muY_t11 2 ya yb * (cqrToR s.s0 + cqrToR s.s1 * (ya + yb))

private theorem pre140_op0 (q : CQR) :
    pre140 (toNNode ⟨0, 0, 0, q, cZero, cZero, cZero⟩) = true := by
  simp [pre140, toNNode, nodeOK]

private theorem pre140_op6 (a : Nat) (s0 s1 s2 s3 : CQR) :
    pre140 (toNNode ⟨6, a, 0, s0, s1, s2, s3⟩) = true := by
  simp [pre140, toNNode, nodeOK]

private theorem pre140_lit (k : Nat) (hk : k < 4) :
    pre140 (toNNode ⟨7, k, 0, cZero, cZero, cZero, cZero⟩) = true := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem pre140_mkPrefix (p : StripParams) :
    ((mkPrefixDag3D p).map toNNode).all pre140 = true := by
  unfold mkPrefixDag3D
  simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
    pre140_op0]
  decide +kernel

theorem pre140_mkEuler (p : StripParams) :
    ((mkEulerDag3D p).map toNNode).all pre140 = true := by
  unfold mkEulerDag3D
  rw [List.map_append, List.all_append, pre140_mkPrefix p, Bool.true_and]
  decide +kernel

theorem pre140_mkMain (p : StripParams) (sq0 sq1 sq2 sq3 : CQR) :
    ((mkMainDag3D p sq0 sq1 sq2 sq3).map toNNode).all pre140 = true := by
  have h1 : (mkDeltaDag3D.map toNNode).all pre140 = true := by decide +kernel
  have h2 : (mkD4Dag3D.map toNNode).all pre140 = true := by decide +kernel
  have h3 : (mkD5Dag3D.map toNNode).all pre140 = true := by decide +kernel
  have h4 : (mkD6Dag3D.map toNNode).all pre140 = true := by decide +kernel
  have h5 : (mkTaumDag3D.map toNNode).all pre140 = true := by decide +kernel
  have h6 : ((mkSlotsRootDag3D p).map toNNode).all pre140 = true := by
    unfold mkSlotsRootDag3D
    simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, pre140_op0]
    decide +kernel
  unfold mkMainDag3D
  simp only [List.map_append, List.all_append, List.map_cons, List.map_nil, List.all_cons,
    List.all_nil, Bool.and_true, pre140_mkPrefix, pre140_op6, h1, h2, h3, h4, h5, h6]

private theorem fold_append {α β : Type} (step : List β → α → Option β) :
    ∀ (l1 l2 : List α) (acc mid : List β) (out : Option (List β)),
      FoldC step l1 acc = some mid →
      FoldC step l2 mid = out →
      FoldC step (l1 ++ l2) acc = out
  | [], l2, acc, mid, out, h1, h2 => by
    simp only [FoldC, Option.some.injEq] at h1; subst h1; exact h2
  | a :: as, l2, acc, mid, out, h1, h2 => by
    simp only [List.cons_append, FoldC] at h1 ⊢
    cases hs : step acc a with
    | none => simp [hs] at h1
    | some v =>
      simp only [hs] at h1 ⊢
      exact fold_append step as l2 (v :: acc) mid out h1 h2

private theorem eval_prefix (p : StripParams) (y1 y2 y3 : ℝ) :
    let s23 := y2 + y3
    let y4 := slotY p.st234 y2 y3
    let s12 := y1 + y2
    let y6 := slotY p.st126 y1 y2
    let s13 := y1 + y3
    let y5 := slotY p.st135 y1 y3
    FoldC (evalPt140 ![y1, y2, y3]) (mkPrefixDag3D p) [] =
      some [y6 * y6, y5 * y5, y4 * y4, y3 * y3, y2 * y2, y1 * y1,
            y5, cqrToR p.st135.c1 * s13, cqrToR p.st135.c1, cqrToR p.st135.c0, s13,
            y6, cqrToR p.st126.c1 * s12, cqrToR p.st126.c1, cqrToR p.st126.c0, s12,
            y4, cqrToR p.st234.c1 * s23, cqrToR p.st234.c1, cqrToR p.st234.c0, s23,
            y3, y2, y1] := by
  dsimp only [mkPrefixDag3D, slotY]
  simp only [FoldC, evalPt140, idxGetC, nthOptC, List.length_cons, List.length_nil,
    show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega, show (2 : Nat) < 3 by omega,
    ↓reduceDIte]
  rfl

private theorem idxGetC_cons_of_lt {v : ℝ} {l : List ℝ} {i : Nat} (hi : i < l.length) :
    idxGetC (v :: l) i = idxGetC l i := by
  unfold idxGetC
  have hsub : (v :: l).length - 1 - i = (l.length - 1 - i) + 1 := by simp; omega
  rw [hsub]; rfl

private theorem idxGetC_cons_self' {v : ℝ} {l : List ℝ} {i : Nat}
    (h1 : l.length ≤ i) (h2 : i ≤ l.length) :
    idxGetC (v :: l) i = some v := by
  have hi : i = l.length := Nat.le_antisymm h2 h1
  subst hi
  unfold idxGetC
  have hsub : (v :: l).length - 1 - l.length = 0 := by simp
  rw [hsub]; rfl

/-- Universal symbolic alignment of `mkEulerDag3D p`:
root value equals `-eulerAX_t11 (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2)`. -/
theorem eval_mkEuler (p : StripParams) {y1 y2 y3 : ℝ}
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) :
    ∃ rs, FoldC (evalPt140 ![y1, y2, y3]) (mkEulerDag3D p) [] =
      some (-eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
              (slotY p.st234 y2 y3 * slotY p.st234 y2 y3)
              (slotY p.st135 y1 y3 * slotY p.st135 y1 y3)
              (slotY p.st126 y1 y2 * slotY p.st126 y1 y2) :: rs) := by
  set y4 := slotY p.st234 y2 y3
  set y5 := slotY p.st135 y1 y3
  set y6 := slotY p.st126 y1 y2
  let acc24 : List ℝ :=
    [y6 * y6, y5 * y5, y4 * y4, y3 * y3, y2 * y2, y1 * y1,
     y5, cqrToR p.st135.c1 * (y1 + y3), cqrToR p.st135.c1, cqrToR p.st135.c0, y1 + y3,
     y6, cqrToR p.st126.c1 * (y1 + y2), cqrToR p.st126.c1, cqrToR p.st126.c0, y1 + y2,
     y4, cqrToR p.st234.c1 * (y2 + y3), cqrToR p.st234.c1, cqrToR p.st234.c0, y2 + y3,
     y3, y2, y1]
  have h24 : FoldC (evalPt140 ![y1, y2, y3]) (mkPrefixDag3D p) [] = some acc24 :=
    eval_prefix p y1 y2 y3
  have hlen24 : acc24.length = 24 := rfl
  have a0 : idxGetC acc24 0 = some y1 := rfl
  have a1 : idxGetC acc24 1 = some y2 := rfl
  have a2 : idxGetC acc24 2 = some y3 := rfl
  have a18 : idxGetC acc24 18 = some (y1 * y1) := rfl
  have a19 : idxGetC acc24 19 = some (y2 * y2) := rfl
  have a20 : idxGetC acc24 20 = some (y3 * y3) := rfl
  have a21 : idxGetC acc24 21 = some (y4 * y4) := rfl
  have a22 : idxGetC acc24 22 = some (y5 * y5) := rfl
  have a23 : idxGetC acc24 23 = some (y6 * y6) := rfl
  have hhalf : cqrToR ⟨1, 1⟩ = (1 / 2 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
  have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, toQR, cZero, QR.toQ]
  have htail : ∃ rs, FoldC (evalPt140 ![y1, y2, y3])
      [⟨0, 0, 0, ⟨1, 1⟩, cZero, cZero, cZero⟩,
       ⟨4, 0, 1, cZero, cZero, cZero, cZero⟩,
       ⟨4, 25, 2, cZero, cZero, cZero, cZero⟩,
       ⟨2, 19, 20, cZero, cZero, cZero, cZero⟩,
       ⟨3, 27, 21, cZero, cZero, cZero, cZero⟩,
       ⟨4, 0, 28, cZero, cZero, cZero, cZero⟩,
       ⟨4, 24, 29, cZero, cZero, cZero, cZero⟩,
       ⟨2, 18, 20, cZero, cZero, cZero, cZero⟩,
       ⟨3, 31, 22, cZero, cZero, cZero, cZero⟩,
       ⟨4, 1, 32, cZero, cZero, cZero, cZero⟩,
       ⟨4, 24, 33, cZero, cZero, cZero, cZero⟩,
       ⟨2, 18, 19, cZero, cZero, cZero, cZero⟩,
       ⟨3, 35, 23, cZero, cZero, cZero, cZero⟩,
       ⟨4, 2, 36, cZero, cZero, cZero, cZero⟩,
       ⟨4, 24, 37, cZero, cZero, cZero, cZero⟩,
       ⟨2, 26, 30, cZero, cZero, cZero, cZero⟩,
       ⟨2, 34, 38, cZero, cZero, cZero, cZero⟩,
       ⟨2, 39, 40, cZero, cZero, cZero, cZero⟩,
       ⟨0, 0, 0, cZero, cZero, cZero, cZero⟩,
       ⟨3, 42, 41, cZero, cZero, cZero, cZero⟩] acc24 =
      some (-eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :: rs) := by
    simp (discharger := simp only [List.length_cons, hlen24]; omega) only
      [FoldC, evalPt140, idxGetC_cons_of_lt, idxGetC_cons_self',
       a0, a1, a2, a18, a19, a20, a21, a22, a23, hhalf, h0R]
    apply Exists.intro
    congr 1
    refine congrArg₂ List.cons ?_ rfl
    unfold eulerAX_t11
    rw [Real.sqrt_mul_self hy1, Real.sqrt_mul_self hy2, Real.sqrt_mul_self hy3]
    ring
  rcases htail with ⟨rs, hrs⟩
  exact ⟨rs, fold_append (evalPt140 ![y1, y2, y3]) _ _ [] _ _ h24 hrs⟩

/-- Universal symbolic alignment of `mkMainDag3D p sq0..sq3` via 7 tiny chunked folds (0 term blowup):
root value equals `taum(y1..y3, y4, y5, y6) + slotD_234 + slotD_126 + slotD_135 - thresh`. -/
theorem eval_mkMain (p : StripParams) (sq0 sq1 sq2 sq3 : CQR) {y1 y2 y3 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (slotY p.st234 y2 y3 * slotY p.st234 y2 y3)
        (slotY p.st135 y1 y3 * slotY p.st135 y1 y3)
        (slotY p.st126 y1 y2 * slotY p.st126 y1 y2)) :
    ∃ rs, FoldC (evalPt140 ![y1, y2, y3]) (mkMainDag3D p sq0 sq1 sq2 sq3) [] =
      some ((taum y1 y2 y3 (slotY p.st234 y2 y3) (slotY p.st135 y1 y3) (slotY p.st126 y1 y2) +
              slotD p.st234 y2 y3 + slotD p.st126 y1 y2 + slotD p.st135 y1 y3 -
              cqrToR p.thresh) :: rs) := by
  set y4 := slotY p.st234 y2 y3
  set y5 := slotY p.st135 y1 y3
  set y6 := slotY p.st126 y1 y2
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  set D := deltaX x1 x2 x3 x4 x5 x6
  set sD := Real.sqrt D
  set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  set d5 := deltaX4 x2 x3 x1 x5 x6 x4
  set d6 := deltaX4 x3 x1 x2 x6 x4 x5
  set tv := taum y1 y2 y3 y4 y5 y6
  have h2R : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, toQR, cTwo, QR.toQ]
  have h1R : cqrToR cOne = (1 : ℝ) := by norm_num [cqrToR, toQR, cOne, QR.toQ]
  have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, toQR, cZero, QR.toQ]
  have hmu1 : cqrToR ⟨247, 2499⟩ = (247 / 2500 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
  have hmu2 : cqrToR ⟨1, 99⟩ = (1 / 100 : ℝ) := by norm_num [cqrToR, toQR, QR.toQ]
  let acc24 : List ℝ :=
    [x6, x5, x4, x3, x2, x1,
     y5, cqrToR p.st135.c1 * (y1 + y3), cqrToR p.st135.c1, cqrToR p.st135.c0, y1 + y3,
     y6, cqrToR p.st126.c1 * (y1 + y2), cqrToR p.st126.c1, cqrToR p.st126.c0, y1 + y2,
     y4, cqrToR p.st234.c1 * (y2 + y3), cqrToR p.st234.c1, cqrToR p.st234.c0, y2 + y3,
     y3, y2, y1]
  have h24 : FoldC (evalPt140 ![y1, y2, y3]) (mkPrefixDag3D p) [] = some acc24 :=
    eval_prefix p y1 y2 y3
  have hlen24 : acc24.length = 24 := rfl
  have a18 : idxGetC acc24 18 = some x1 := rfl
  have a19 : idxGetC acc24 19 = some x2 := rfl
  have a20 : idxGetC acc24 20 = some x3 := rfl
  have a21 : idxGetC acc24 21 = some x4 := rfl
  have a22 : idxGetC acc24 22 = some x5 := rfl
  have a23 : idxGetC acc24 23 = some x6 := rfl
  -- Chunk 1: mkDeltaDag3D (35 nodes -> acc59, opaque!)
  have h59 : ∃ acc59 : List ℝ,
      FoldC (evalPt140 ![y1, y2, y3]) mkDeltaDag3D acc24 = some acc59 ∧
      acc59.length = 59 ∧
      idxGetC acc59 58 = some D ∧
      idxGetC acc59 29 = some (2 : ℝ) ∧
      (∀ i < 24, idxGetC acc59 i = idxGetC acc24 i) := by
    unfold mkDeltaDag3D
    simp (discharger := simp only [List.length_cons, hlen24]; omega) only
      [FoldC, evalPt140, idxGetC_cons_of_lt, idxGetC_cons_self',
       a18, a19, a20, a21, a22, a23, h2R]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hlen24]
    · rw [idxGetC_cons_self' (by simp only [List.length_cons, hlen24]; omega)
            (by simp only [List.length_cons, hlen24]; omega)]
      congr 1; dsimp only [D, deltaX]; ring
    · simp (discharger := simp only [List.length_cons, hlen24]; omega) only
        [idxGetC_cons_of_lt, idxGetC_cons_self']
    · intro i hi
      simp (discharger := simp only [List.length_cons, hlen24]; omega) only
        [idxGetC_cons_of_lt]
  rcases h59 with ⟨acc59, hfold59, hlen59, g58_59, g29_59, g_from59_24⟩
  -- Chunk 2: sqrt node (1 node -> acc60)
  have hfold60 : FoldC (evalPt140 ![y1, y2, y3]) [⟨6, 58, 0, sq0, sq1, sq2, sq3⟩] acc59 =
      some (sD :: acc59) := by
    simp only [FoldC, evalPt140, g58_59]; rfl
  let acc60 : List ℝ := sD :: acc59
  have hlen60 : acc60.length = 60 := by simp [acc60, hlen59]
  have g_from60_24 : ∀ i < 24, idxGetC acc60 i = idxGetC acc24 i := fun i hi => by
    rw [idxGetC_cons_of_lt (by omega), g_from59_24 i hi]
  have g0 : idxGetC acc60 0 = some y1 := by rw [g_from60_24 0 (by omega)]; rfl
  have g1 : idxGetC acc60 1 = some y2 := by rw [g_from60_24 1 (by omega)]; rfl
  have g2 : idxGetC acc60 2 = some y3 := by rw [g_from60_24 2 (by omega)]; rfl
  have g3 : idxGetC acc60 3 = some (y2 + y3) := by rw [g_from60_24 3 (by omega)]; rfl
  have g8 : idxGetC acc60 8 = some (y1 + y2) := by rw [g_from60_24 8 (by omega)]; rfl
  have g13 : idxGetC acc60 13 = some (y1 + y3) := by rw [g_from60_24 13 (by omega)]; rfl
  have g18 : idxGetC acc60 18 = some x1 := by rw [g_from60_24 18 (by omega)]; rfl
  have g19 : idxGetC acc60 19 = some x2 := by rw [g_from60_24 19 (by omega)]; rfl
  have g20 : idxGetC acc60 20 = some x3 := by rw [g_from60_24 20 (by omega)]; rfl
  have g21 : idxGetC acc60 21 = some x4 := by rw [g_from60_24 21 (by omega)]; rfl
  have g22 : idxGetC acc60 22 = some x5 := by rw [g_from60_24 22 (by omega)]; rfl
  have g23 : idxGetC acc60 23 = some x6 := by rw [g_from60_24 23 (by omega)]; rfl
  have g29 : idxGetC acc60 29 = some (2 : ℝ) := by rw [idxGetC_cons_of_lt (by omega)]; exact g29_59
  have g59 : idxGetC acc60 59 = some sD := idxGetC_cons_self' (by omega) (by omega)
  -- Chunk 3: d4 (15 nodes -> acc75)
  have hfold75 : ∃ acc75 : List ℝ,
      FoldC (evalPt140 ![y1, y2, y3]) mkD4Dag3D acc60 = some acc75 ∧
      acc75.length = 75 ∧ idxGetC acc75 74 = some d4 ∧
      (∀ i < 60, idxGetC acc75 i = idxGetC acc60 i) := by
    unfold mkD4Dag3D
    simp (discharger := simp only [List.length_cons, hlen60]; omega) only
      [FoldC, evalPt140, idxGetC_cons_of_lt, idxGetC_cons_self',
       g18, g19, g20, g21, g22, g23, g29]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hlen60]
    · rw [idxGetC_cons_self' (by simp only [List.length_cons, hlen60]; omega)
            (by simp only [List.length_cons, hlen60]; omega)]
      congr 1; dsimp only [d4, deltaX4]; ring
    · intro i hi
      simp (discharger := simp only [List.length_cons, hlen60]; omega) only [idxGetC_cons_of_lt]
  rcases hfold75 with ⟨acc75, hf75, hlen75, g74, g_from75⟩
  -- Chunk 4: d5 (15 nodes -> acc90)
  have hfold90 : ∃ acc90 : List ℝ,
      FoldC (evalPt140 ![y1, y2, y3]) mkD5Dag3D acc75 = some acc90 ∧
      acc90.length = 90 ∧ idxGetC acc90 89 = some d5 ∧
      (∀ i < 75, idxGetC acc90 i = idxGetC acc75 i) := by
    unfold mkD5Dag3D
    simp (discharger := first | omega | (simp only [List.length_cons, hlen75]; omega)) only
      [FoldC, evalPt140, idxGetC_cons_of_lt, idxGetC_cons_self',
       g_from75, g18, g19, g20, g21, g22, g23, g29]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hlen75]
    · rw [idxGetC_cons_self' (by simp only [List.length_cons, hlen75]; omega)
            (by simp only [List.length_cons, hlen75]; omega)]
      congr 1; dsimp only [d5, deltaX4]; ring
    · intro i hi
      simp (discharger := simp only [List.length_cons, hlen75]; omega) only [idxGetC_cons_of_lt]
  rcases hfold90 with ⟨acc90, hf90, hlen90, g89, g_from90_75⟩
  -- Chunk 5: d6 (15 nodes -> acc105)
  have hfold105 : ∃ acc105 : List ℝ,
      FoldC (evalPt140 ![y1, y2, y3]) mkD6Dag3D acc90 = some acc105 ∧
      acc105.length = 105 ∧ idxGetC acc105 104 = some d6 ∧
      (∀ i < 90, idxGetC acc105 i = idxGetC acc90 i) := by
    unfold mkD6Dag3D
    simp (discharger := first | omega | (simp only [List.length_cons, hlen90]; omega)) only
      [FoldC, evalPt140, idxGetC_cons_of_lt, idxGetC_cons_self',
       g_from90_75, g_from75, g18, g19, g20, g21, g22, g23, g29]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hlen90]
    · rw [idxGetC_cons_self' (by simp only [List.length_cons, hlen90]; omega)
            (by simp only [List.length_cons, hlen90]; omega)]
      congr 1; dsimp only [d6, deltaX4]; ring
    · intro i hi
      simp (discharger := simp only [List.length_cons, hlen90]; omega) only [idxGetC_cons_of_lt]
  rcases hfold105 with ⟨acc105, hf105, hlen105, g104, g_from105_90⟩
  -- Chunk 6: taum (41 nodes -> acc146)
  have hfold146 : ∃ acc146 : List ℝ,
      FoldC (evalPt140 ![y1, y2, y3]) mkTaumDag3D acc105 = some acc146 ∧
      acc146.length = 146 ∧ idxGetC acc146 145 = some tv ∧
      (∀ i < 105, idxGetC acc146 i = idxGetC acc105 i) := by
    unfold mkTaumDag3D
    simp (discharger := first | omega | (simp only [List.length_cons, hlen105]; omega)) only
      [FoldC, evalPt140, idxGetC_cons_of_lt, idxGetC_cons_self',
       g_from105_90, g_from90_75, g_from75,
       g0, g1, g2, g29, g59, g74, g89, g104,
       show (0 : Nat) < 4 by omega, show (2 : Nat) < 4 by omega, show (3 : Nat) < 4 by omega,
       ↓reduceIte, h0R, h1R, val140]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hlen105]
    · rw [idxGetC_cons_self' (by simp only [List.length_cons, hlen105]; omega)
            (by simp only [List.length_cons, hlen105]; omega)]
      congr 1
      dsimp only [tv]
      rw [← taumX4Atn_eq_taum hy1 hy2 hy3 hD]
      unfold taumX4Atn
      dsimp only
      have hsp1 : Real.sqrt (4 * x1 * D) = 2 * y1 * sD := by
        have e : (4 : ℝ) * x1 = (2 * y1) * (2 * y1) := by dsimp only [x1]; ring
        rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * y1) * (2 * y1)),
          Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 2 * y1)]
      have hsp2 : Real.sqrt (4 * x2 * D) = 2 * y2 * sD := by
        have e : (4 : ℝ) * x2 = (2 * y2) * (2 * y2) := by dsimp only [x2]; ring
        rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * y2) * (2 * y2)),
          Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 2 * y2)]
      have hsp3 : Real.sqrt (4 * x3 * D) = 2 * y3 * sD := by
        have e : (4 : ℝ) * x3 = (2 * y3) * (2 * y3) := by dsimp only [x3]; ring
        rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * y3) * (2 * y3)),
          Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 2 * y3)]
      change _ = (1 + const1 * (25 / 13) * (y1 - 2)) * (Real.pi / 2 + Real.arctan (-d4 / Real.sqrt (4 * x1 * D))) +
                 (1 + const1 * (25 / 13) * (y2 - 2)) * (Real.pi / 2 + Real.arctan (-d5 / Real.sqrt (4 * x2 * D))) +
                 (1 + const1 * (25 / 13) * (y3 - 2)) * (Real.pi / 2 + Real.arctan (-d6 / Real.sqrt (4 * x3 * D))) -
                 (1 + const1) * Real.pi
      rw [hsp1, hsp2, hsp3]
      simp only [div_eq_mul_inv, zero_sub]
    · intro i hi
      simp (discharger := simp only [List.length_cons, hlen105]; omega) only [idxGetC_cons_of_lt]
  rcases hfold146 with ⟨acc146, hf146, hlen146, g145, g_from146_105⟩
  have g_from146_60 : ∀ i < 60, idxGetC acc146 i = idxGetC acc60 i := fun i hi => by
    rw [g_from146_105 i (by omega), g_from105_90 i (by omega), g_from90_75 i (by omega), g_from75 i hi]
  -- Chunk 7: slots + root (38 nodes)
  have hfold184 : ∃ rs : List ℝ,
      FoldC (evalPt140 ![y1, y2, y3]) (mkSlotsRootDag3D p) acc146 =
        some ((tv + slotD p.st234 y2 y3 + slotD p.st126 y1 y2 + slotD p.st135 y1 y3 -
                cqrToR p.thresh) :: rs) := by
    unfold mkSlotsRootDag3D
    simp (discharger := first | omega | (simp only [List.length_cons, hlen146]; omega)) only
      [FoldC, evalPt140, idxGetC_cons_of_lt, idxGetC_cons_self',
       g_from146_60, g3, g8, g13, g145,
       show (1 : Nat) < 4 by omega, ↓reduceIte, hmu1, hmu2, val140]
    apply Exists.intro
    congr 1
    refine congrArg₂ List.cons ?_ rfl
    unfold slotD
    rw [muY_t11_eq y2 y3, muY_t11_eq y1 y2, muY_t11_eq y1 y3]
    ring
  rcases hfold184 with ⟨rs, hf184⟩
  unfold mkMainDag3D
  refine ⟨rs, ?_⟩
  have c1 := fold_append (evalPt140 ![y1, y2, y3]) _ _ [] _ _ h24 hfold59
  have c2 := fold_append (evalPt140 ![y1, y2, y3]) _ _ [] _ _ c1 hfold60
  have c3 := fold_append (evalPt140 ![y1, y2, y3]) _ _ [] _ _ c2 hf75
  have c4 := fold_append (evalPt140 ![y1, y2, y3]) _ _ [] _ _ c3 hf90
  have c5 := fold_append (evalPt140 ![y1, y2, y3]) _ _ [] _ _ c4 hf105
  have c6 := fold_append (evalPt140 ![y1, y2, y3]) _ _ [] _ _ c5 hf146
  exact fold_append (evalPt140 ![y1, y2, y3]) _ _ [] _ _ c6 hf184

/-! ## 5. Universal `stripCover_sound` theorem (shared across ALL 19 debts!) -/

def boxMemR (b : CBox3) (y1 y2 y3 : ℝ) : Prop :=
  ∀ i : Fin 3, cqrToR (b.loFn i) ≤ (![y1, y2, y3] : Fin 3 → ℝ) i ∧
               (![y1, y2, y3] : Fin 3 → ℝ) i ≤ cqrToR (b.hiFn i)

def symModeHolds (sm : SymMode) (y1 y2 y3 : ℝ) : Prop :=
  match sm with
  | .none   => True
  | .ord123 => y1 ≤ y2 ∧ y2 ≤ y3
  | .ord13  => y1 ≤ y3
  | .ord23  => y2 ≤ y3
  | .ord12  => y1 ≤ y2

private theorem symGuard_contradict {sm : SymMode} {g : SymGuard} {b : CBox3}
    {y1 y2 y3 : ℝ}
    (hall : symGuardAllowed sm g = true)
    (hdisj : symGuardBoxOK b g = true)
    (hsym : symModeHolds sm y1 y2 y3)
    (hmem : boxMemR b y1 y2 y3) : False := by
  have h0 := hmem 0
  have h1 := hmem 1
  have h2 := hmem 2
  simp only [CBox3.loFn, CBox3.hiFn, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  cases g with
  | y2_lt_y1 =>
    have hlt : cqrToR b.hi1 < cqrToR b.lo0 := by
      have hq := (toQ_lt (toQR b.hi1) (toQR b.lo0)).mp hdisj
      exact (Rat.cast_lt (K := ℝ)).mpr hq
    cases sm <;> simp [symGuardAllowed, symModeHolds] at hall hsym
    · linarith [hsym.1, h0.1, h1.2, hlt]
    · linarith [hsym, h0.1, h1.2, hlt]
  | y3_lt_y2 =>
    have hlt : cqrToR b.hi2 < cqrToR b.lo1 := by
      have hq := (toQ_lt (toQR b.hi2) (toQR b.lo1)).mp hdisj
      exact (Rat.cast_lt (K := ℝ)).mpr hq
    cases sm <;> simp [symGuardAllowed, symModeHolds] at hall hsym
    · linarith [hsym.2, h1.1, h2.2, hlt]
    · linarith [hsym, h1.1, h2.2, hlt]
  | y3_lt_y1 =>
    have hlt : cqrToR b.hi2 < cqrToR b.lo0 := by
      have hq := (toQ_lt (toQR b.hi2) (toQR b.lo0)).mp hdisj
      exact (Rat.cast_lt (K := ℝ)).mpr hq
    cases sm <;> simp [symGuardAllowed, symModeHolds] at hall hsym
    linarith [hsym, h0.1, h2.2, hlt]

private theorem checkTreeRec_sound (p : StripParams) (sm : SymMode) (t : CoverTree3D)
    (hcert : checkTreeRec p sm t = true)
    {y1 y2 y3 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hsym : symModeHolds sm y1 y2 y3)
    (hmem : boxMemR t.box y1 y2 y3)
    (heul : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
        (slotY p.st234 y2 y3 * slotY p.st234 y2 y3)
        (slotY p.st135 y1 y3 * slotY p.st135 y1 y3)
        (slotY p.st126 y1 y2 * slotY p.st126 y1 y2))
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (slotY p.st234 y2 y3 * slotY p.st234 y2 y3)
        (slotY p.st135 y1 y3 * slotY p.st135 y1 y3)
        (slotY p.st126 y1 y2 * slotY p.st126 y1 y2)) :
    taum y1 y2 y3 (slotY p.st234 y2 y3) (slotY p.st135 y1 y3) (slotY p.st126 y1 y2) +
      slotD p.st234 y2 y3 + slotD p.st126 y1 y2 + slotD p.st135 y1 y3 > cqrToR p.thresh := by
  induction t with
  | leaf b cert =>
    dsimp only [checkTreeRec, checkLeaf3D] at hcert
    cases cert with
    | sym g =>
      rw [Bool.and_eq_true] at hcert
      exact False.elim (symGuard_contradict hcert.1 hcert.2 hsym hmem)
    | euler cq0 cq1 cq2 wq0 wq1 wq2 =>
      rw [Bool.and_eq_true] at hcert
      obtain ⟨rs, hrs⟩ := eval_mkEuler p hy1.le hy2.le hy3.le
      have hneg := coreLeaf_pos b.loFn b.hiFn (mkVec3 cq0 cq1 cq2) (mkVec3 wq0 wq1 wq2)
        (mkEulerDag3D p) (pre140_mkEuler p) hcert.1 hcert.2 ![y1, y2, y3] hmem hrs
      linarith
    | main cq0 cq1 cq2 wq0 wq1 wq2 sq0 sq1 sq2 sq3 =>
      rw [Bool.and_eq_true] at hcert
      obtain ⟨rs, hrs⟩ := eval_mkMain p sq0 sq1 sq2 sq3 hy1 hy2 hy3 hD
      have hpos := coreLeaf_pos b.loFn b.hiFn (mkVec3 cq0 cq1 cq2) (mkVec3 wq0 wq1 wq2)
        (mkMainDag3D p sq0 sq1 sq2 sq3) (pre140_mkMain p sq0 sq1 sq2 sq3)
        hcert.1 hcert.2 ![y1, y2, y3] hmem hrs
      linarith
  | node b d c l r ihl ihr =>
    dsimp only [checkTreeRec] at hcert
    simp only [Bool.and_eq_true] at hcert
    obtain ⟨⟨hsp, hl⟩, hr⟩ := hcert
    simp only [splitOK3C, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsp
    obtain ⟨hother, haxis⟩ := hsp
    rcases le_total ((![y1, y2, y3] : Fin 3 → ℝ) d) (cqrToR c) with hle | hge
    · refine ihl hl (fun i => ?_)
      by_cases hid : i = d
      · subst hid; rw [haxis.1, haxis.2.1]; exact ⟨(hmem i).1, hle⟩
      · have hi := hother i (List.mem_finRange i) hid
        rw [hi.1, hi.2.1]; exact hmem i
    · refine ihr hr (fun i => ?_)
      by_cases hid : i = d
      · subst hid; rw [haxis.2.2.1, haxis.2.2.2]; exact ⟨hge, (hmem i).2⟩
      · have hi := hother i (List.mem_finRange i) hid
        rw [hi.2.2.1, hi.2.2.2]; exact hmem i

/-- **Universal 3D strip cover soundness theorem (shared across ALL 19 `T11-nonhas1` debts)**. -/
theorem stripCover_sound (p : StripParams) (sm : SymMode) (t : CoverTree3D)
    (hcert : checkStripTree p sm t = true)
    {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52)
    (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (hsym : symModeHolds sm y1 y2 y3)
    (heul : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
        (slotY p.st234 y2 y3 * slotY p.st234 y2 y3)
        (slotY p.st135 y1 y3 * slotY p.st135 y1 y3)
        (slotY p.st126 y1 y2 * slotY p.st126 y1 y2))
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (slotY p.st234 y2 y3 * slotY p.st234 y2 y3)
        (slotY p.st135 y1 y3 * slotY p.st135 y1 y3)
        (slotY p.st126 y1 y2 * slotY p.st126 y1 y2)) :
    taum y1 y2 y3 (slotY p.st234 y2 y3) (slotY p.st135 y1 y3) (slotY p.st126 y1 y2) +
      slotD p.st234 y2 y3 + slotD p.st126 y1 y2 + slotD p.st135 y1 y3 > cqrToR p.thresh := by
  simp only [checkStripTree, Bool.and_eq_true, decide_eq_true_eq] at hcert
  have hmem : boxMemR t.box y1 y2 y3 := by
    rw [hcert.1]
    intro i
    fin_cases i
    · constructor <;> { norm_num [rootBox3C, CBox3.loFn, CBox3.hiFn, cqrToR, toQR, QR.toQ]; linarith }
    · constructor <;> { norm_num [rootBox3C, CBox3.loFn, CBox3.hiFn, cqrToR, toQR, QR.toQ]; linarith }
    · constructor <;> { norm_num [rootBox3C, CBox3.loFn, CBox3.hiFn, cqrToR, toQR, QR.toQ]; linarith }
  exact checkTreeRec_sound p sm t hcert.2 (by linarith) (by linarith) (by linarith) hsym hmem heul hD

end Kepler.Nli.Has140
