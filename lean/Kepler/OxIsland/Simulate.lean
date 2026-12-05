/-
Bridge part 2 — the packed arithmetic layer (`PackedArith`/`Ops`/`Ext`/`Jet`/
`JetX`/`Rule`/`AtanNative`/`TightNative`) of the island↔landed simulation.

Same conventions as `Bridge.lean`: `c_*` says island definition = landed
definition after `t*`; proofs are `rfl` or `simp` with the component lemmas.
-/
import Kepler.OxIsland.Bridge

namespace Kepler.OxIslandBridge

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## `PackedArith`: `PInt`/`PQI` and `pS`/`pD` -/
@[local simp] theorem ipS_eq : OxI.pS = 2 ^ 96 := rfl
@[local simp] theorem pS_eq : pS = 2 ^ 96 := rfl
@[local simp] theorem ipD_eq : OxI.pD = 2 ^ 96 - 1 := rfl
@[local simp] theorem pD_eq : pD = 2 ^ 96 - 1 := rfl
@[simp] theorem c_PInt_add (a b : IPInt) : tPInt (OxI.PInt.add a b) = PInt.add (tPInt a) (tPInt b) :=
  rfl
@[simp] theorem c_PInt_neg (a : IPInt) : tPInt (OxI.PInt.neg a) = PInt.neg (tPInt a) := rfl
@[simp] theorem c_PInt_sub (a b : IPInt) : tPInt (OxI.PInt.sub a b) = PInt.sub (tPInt a) (tPInt b) :=
  rfl
@[simp] theorem c_PInt_le (a b : IPInt) : OxI.PInt.le a b = PInt.le (tPInt a) (tPInt b) := rfl
@[simp] theorem c_PInt_lt (a b : IPInt) : OxI.PInt.lt a b = PInt.lt (tPInt a) (tPInt b) := rfl
@[simp] theorem c_PInt_pos (a : IPInt) : OxI.PInt.pos a = PInt.pos (tPInt a) := rfl
@[simp] theorem c_PInt_negb (a : IPInt) : OxI.PInt.negb a = PInt.negb (tPInt a) := rfl
@[simp] theorem c_PInt_max (a b : IPInt) : tPInt (OxI.PInt.max a b) = PInt.max (tPInt a) (tPInt b) := by
  simp [OxI.PInt.max, PInt.max]
@[simp] theorem c_PInt_min (a b : IPInt) : tPInt (OxI.PInt.min a b) = PInt.min (tPInt a) (tPInt b) := by
  simp [OxI.PInt.min, PInt.min]
@[simp] theorem c_PInt_toQR (a : IPInt) : tQR (OxI.PInt.toQR a) = PInt.toQR (tPInt a) := by
  simp [OxI.PInt.toQR, PInt.toQR, OxI.pD, pD]
@[simp] theorem c_pFloor (n : Int) : OxI.pFloor n = pFloor n := by simp [OxI.pFloor, pFloor]
@[simp] theorem c_pCeil (n : Int) : OxI.pCeil n = pCeil n := by simp [OxI.pCeil, pCeil]
@[simp] theorem c_pS2 : OxI.pS2 = pS2 := by simp [OxI.pS2, pS2]
@[simp] theorem c_cdiv2 (n : Int) : OxI.cdiv2 n = cdiv2 n := rfl
@[simp] theorem c_mulUp (a b : IPInt) : tPInt (OxI.PInt.mulUp a b) = PInt.mulUp (tPInt a) (tPInt b) := by
  simp [OxI.PInt.mulUp, PInt.mulUp]
@[simp] theorem c_halfUp (a : IPInt) : tPInt (OxI.PInt.halfUp a) = PInt.halfUp (tPInt a) := by
  simp [OxI.PInt.halfUp, PInt.halfUp]
@[simp] theorem c_iabsUp (I : IPQI) : tPInt (OxI.PInt.iabsUp I) = PInt.iabsUp (tPQI I) := by
  simp [OxI.PInt.iabsUp, PInt.iabsUp]
@[simp] theorem c_PQI_toQI (I : IPQI) : tQI (OxI.PQI.toQI I) = PQI.toQI (tPQI I) := by
  simp [OxI.PQI.toQI, PQI.toQI]
@[simp] theorem c_PQI_pack (I : IQI) : tPQI (OxI.PQI.pack I) = PQI.pack (tQI I) := by
  simp [OxI.PQI.pack, PQI.pack]
@[simp] theorem c_PQI_add (I J : IPQI) : tPQI (OxI.PQI.add I J) = PQI.add (tPQI I) (tPQI J) := rfl
@[simp] theorem c_PQI_neg (I : IPQI) : tPQI (OxI.PQI.neg I) = PQI.neg (tPQI I) := rfl
@[simp] theorem c_PQI_sub (I J : IPQI) : tPQI (OxI.PQI.sub I J) = PQI.sub (tPQI I) (tPQI J) := rfl
@[simp] theorem c_PQI_mul (I J : IPQI) : tPQI (OxI.PQI.mul I J) = PQI.mul (tPQI I) (tPQI J) := by
  simp [OxI.PQI.mul, PQI.mul]
@[simp] theorem c_PQI_pCovers (out X : IPQI) :
    OxI.PQI.pCovers out X = PQI.pCovers (tPQI out) (tPQI X) := by
  simp [OxI.PQI.pCovers, PQI.pCovers]

/-! ## `PackedExt`/`PackedJet` -/
@[simp] theorem c_packQI (I : IQI) : tPQI (OxI.packQI I) = packQI (tQI I) := by
  simp [OxI.packQI, packQI]
@[simp] theorem c_packJet {n : Nat} (X : IJet n) : tPJet (OxI.packJet X) = packJet (tJet X) := by
  simp [OxI.packJet, packJet]
@[simp] theorem c_PJet_toJet {n : Nat} (X : IPJet n) :
    tJet (OxI.PJet.toJet X) = PJet.toJet (tPJet X) := by
  simp [OxI.PJet.toJet, PJet.toJet]
@[simp] theorem c_PJet_eL {n : Nat} (X : IPJet n) (i j : Fin n) :
    tPQI (OxI.PJet.eL X i j) = PJet.eL (tPJet X) i j := by
  simp [OxI.PJet.eL, PJet.eL]
@[simp] theorem c_pInv (I : IPQI) : tPQI (OxI.pInv I) = pInv (tPQI I) := by
  simp [OxI.pInv, pInv]
@[simp] theorem c_pTwo : tPQI OxI.pTwo = pTwo := by simp [OxI.pTwo, pTwo]
@[simp] theorem c_pInvFirst (I : IPQI) : tPQI (OxI.pInvFirst I) = pInvFirst (tPQI I) := by
  simp [OxI.pInvFirst, pInvFirst]
@[simp] theorem c_pInvSecond (I : IPQI) : tPQI (OxI.pInvSecond I) = pInvSecond (tPQI I) := by
  simp [OxI.pInvSecond, pInvSecond]
@[simp] theorem c_pScaleTwoOK (V : IQI) : OxI.pScaleTwoOK V = pScaleTwoOK (tQI V) := by
  simp [OxI.pScaleTwoOK, pScaleTwoOK]
@[simp] theorem c_pSqFactor (V : IQI) : tPQI (OxI.pSqFactor V) = pSqFactor (tQI V) := by
  simp [OxI.pSqFactor, pSqFactor]
@[simp] theorem c_pSqFactorP (W : IPQI) : tPQI (OxI.pSqFactorP W) = pSqFactorP (tPQI W) := by
  simp [OxI.pSqFactorP, pSqFactorP]
@[simp] theorem c_pScaleTwoPOK (W : IPQI) : OxI.pScaleTwoPOK W = pScaleTwoPOK (tPQI W) := by
  simp [OxI.pScaleTwoPOK, pScaleTwoPOK]
@[simp] theorem c_pSqSecond (V : IQI) (W : IPQI) :
    tPQI (OxI.pSqSecond V W) = pSqSecond (tQI V) (tPQI W) := by
  simp [OxI.pSqSecond, pSqSecond]
@[simp] theorem c_pPM1 : tPQI OxI.pPM1 = pPM1 := by simp [OxI.pPM1, pPM1]
@[simp] theorem c_pUnit : tPQI OxI.pUnit = pUnit := by simp [OxI.pUnit, pUnit]

/-! ## `PackedJet` sums -/
theorem tPInt_foldl {α : Type} (l : List α) (f : IPInt → α → IPInt) (g : PInt → α → PInt)
    (a : IPInt) (h : ∀ acc x, tPInt (f acc x) = g (tPInt acc) x) :
    tPInt (l.foldl f a) = l.foldl g (tPInt a) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [h]

@[simp] theorem c_pSum2 {n : Nat} (w : Fin n → IPInt) (X : IPJet n) :
    tPInt (OxI.pSum2 w X) = pSum2 (tWP w) (tPJet X) := by
  simp only [OxI.pSum2, pSum2, tWP]
  rw [tPInt_foldl (l := List.finRange n)
    (f := fun acc i => OxI.PInt.add acc (OxI.PInt.mulUp (w i) (OxI.PInt.iabsUp (X.g i))))
    (g := fun acc i => PInt.add acc (PInt.mulUp (tPInt (w i)) (PInt.iabsUp (tPQI (X.g i)))))
    (a := OxI.PInt.mk 0) (by intro acc i; simp)]
  simp

theorem tPInt_foldl_err {n : Nat} (w : Fin n → IPInt) (X : IPJet n) (i : Fin n) (a : IPInt) :
    tPInt ((List.finRange n).foldl
        (fun acc j => OxI.PInt.add acc
          (OxI.PInt.mulUp (w j) (OxI.PInt.iabsUp (OxI.PJet.eL X i j)))) a)
      = (List.finRange n).foldl
        (fun acc j => PInt.add acc
          (PInt.mulUp (tPInt (w j)) (PInt.iabsUp (PJet.eL (tPJet X) i j)))) (tPInt a) := by
  rw [tPInt_foldl (l := List.finRange n)
    (f := fun acc j => OxI.PInt.add acc
      (OxI.PInt.mulUp (w j) (OxI.PInt.iabsUp (OxI.PJet.eL X i j))))
    (g := fun acc j => PInt.add acc
      (PInt.mulUp (tPInt (w j)) (PInt.iabsUp (PJet.eL (tPJet X) i j))))
    (a := a) (by intro acc j; simp)]

@[simp] theorem c_pErr {n : Nat} (w : Fin n → IPInt) (X : IPJet n) :
    tPInt (OxI.pErr w X) = pErr (tWP w) (tPJet X) := by
  simp only [OxI.pErr, pErr, tWP]
  rw [tPInt_foldl (l := List.finRange n)
    (f := fun acc i => OxI.PInt.add acc (OxI.PInt.mulUp (w i)
      ((List.finRange n).foldl
        (fun racc j => OxI.PInt.add racc
          (OxI.PInt.mulUp (w j) (OxI.PInt.iabsUp (OxI.PJet.eL X i j)))) (OxI.PInt.mk 0))))
    (g := fun acc i => PInt.add acc (PInt.mulUp (tPInt (w i))
      ((List.finRange n).foldl
        (fun racc j => PInt.add racc
          (PInt.mulUp (tPInt (w j)) (PInt.iabsUp (PJet.eL (tPJet X) i j)))) (PInt.mk 0))))
    (a := OxI.PInt.mk 0) (by intro acc i; simp [tPInt_foldl_err])]
  simp [tPInt_foldl_err]

@[simp] theorem c_PQI_mul_lo (I J : IPQI) :
    tPInt ((OxI.PQI.mul I J).lo) = (PQI.mul (tPQI I) (tPQI J)).lo := by
  rw [← tPQI_lo, c_PQI_mul]
@[simp] theorem c_PQI_mul_hi (I J : IPQI) :
    tPInt ((OxI.PQI.mul I J).hi) = (PQI.mul (tPQI I) (tPQI J)).hi := by
  rw [← tPQI_hi, c_PQI_mul]
@[simp] theorem c_PQI_pack_lo (I : IQI) :
    tPInt ((OxI.PQI.pack I).lo) = (PQI.pack (tQI I)).lo := by
  rw [← tPQI_lo, c_PQI_pack]
@[simp] theorem c_PQI_pack_hi (I : IQI) :
    tPInt ((OxI.PQI.pack I).hi) = (PQI.pack (tQI I)).hi := by
  rw [← tPQI_hi, c_PQI_pack]
@[simp] theorem c_packQI_hi (I : IQI) :
    tPInt ((OxI.packQI I).hi) = (packQI (tQI I)).hi := by
  rw [← tPQI_hi, c_packQI]
@[simp] theorem c_packQI_lo (I : IQI) :
    tPInt ((OxI.packQI I).lo) = (packQI (tQI I)).lo := by
  rw [← tPQI_lo, c_packQI]

@[simp] theorem c_pInfl {n : Nat} (w : Fin n → IPInt) (X : IPJet n) :
    tPInt (OxI.pInfl w X) = pInfl (tWP w) (tPJet X) := by
  simp [OxI.pInfl, pInfl]

/-! ## `PackedAtanNative` + `PackedAtanTightNative` -/
@[simp] theorem c_atanCoefQI (k : Nat) : tQI (OxI.atanCoefQI k) = atanCoefQI k := by
  simp [OxI.atanCoefQI, atanCoefQI]
@[simp] theorem c_atanCoefP (k : Nat) : tPQI (OxI.atanCoefP k) = atanCoefP k := by
  simp [OxI.atanCoefP, atanCoefP]
theorem c_atanPolyQI (k m : Nat) (U : IQI) :
    tQI (OxI.atanPolyQI k m U) = atanPolyQI k m (tQI U) := by
  induction m generalizing k U with
  | zero => simp [OxI.atanPolyQI, atanPolyQI]
  | succ m ih =>
    simp only [OxI.atanPolyQI, atanPolyQI]
    simp [ih]
theorem c_atanPolyP (k m : Nat) (U : IPQI) :
    tPQI (OxI.atanPolyP k m U) = atanPolyP k m (tPQI U) := by
  induction m generalizing k U with
  | zero => simp [OxI.atanPolyP, atanPolyP]
  | succ m ih =>
    simp only [OxI.atanPolyP, atanPolyP]
    simp [ih]
@[simp] theorem c_pOne : tPInt OxI.pOne = pOne := by simp [OxI.pOne, pOne]
@[simp] theorem c_pNegOne : tPInt OxI.pNegOne = pNegOne := by simp [OxI.pNegOne, pNegOne]
@[simp] theorem c_pZero : tPInt OxI.pZero = pZero := rfl
@[simp] theorem c_pAtanLoPoly (s : IPInt) : tPInt (OxI.pAtanLoPoly s) = pAtanLoPoly (tPInt s) := by
  simp [OxI.pAtanLoPoly, pAtanLoPoly, c_atanPolyP]
@[simp] theorem c_pAtanHiPoly (s : IPInt) : tPInt (OxI.pAtanHiPoly s) = pAtanHiPoly (tPInt s) := by
  simp [OxI.pAtanHiPoly, pAtanHiPoly, c_atanPolyP]
@[simp] theorem c_pAtanValOK (V : IPQI) : OxI.pAtanValOK V = pAtanValOK (tPQI V) := by
  simp [OxI.pAtanValOK, pAtanValOK]
@[simp] theorem c_pAtanValueP (V : IPQI) : tPQI (OxI.pAtanValueP V) = pAtanValueP (tPQI V) := by
  simp [OxI.pAtanValueP, pAtanValueP]
@[simp] theorem c_pCap2 : tPInt OxI.pCap2 = pCap2 := by simp [OxI.pCap2, pCap2]
@[simp] theorem c_pCapSym : tPQI OxI.pCapSym = pCapSym := by simp [OxI.pCapSym, pCapSym]
@[simp] theorem c_pMulLo (a b : IPInt) : tPInt (OxI.pMulLo a b) = pMulLo (tPInt a) (tPInt b) := by
  simp [OxI.pMulLo, pMulLo]
@[simp] theorem c_pQuotUp (a b : IPInt) : tPInt (OxI.pQuotUp a b) = pQuotUp (tPInt a) (tPInt b) := by
  simp [OxI.pQuotUp, pQuotUp]
@[simp] theorem c_pR (V : IPQI) : tPInt (OxI.pR V) = pR (tPQI V) := by simp [OxI.pR, pR]
@[simp] theorem c_pSqMinLo (V : IPQI) : tPInt (OxI.pSqMinLo V) = pSqMinLo (tPQI V) := by
  simp [OxI.pSqMinLo, pSqMinLo]
@[simp] theorem c_pWideB (R r2 : IPInt) : tPInt (OxI.pWideB R r2) = pWideB (tPInt R) (tPInt r2) := by
  simp [OxI.pWideB, pWideB]
@[simp] theorem c_pCapTight (V : IPQI) : tPQI (OxI.pCapTight V) = pCapTight (tPQI V) := by
  simp [OxI.pCapTight, pCapTight]

/-! ## `PackedJet`/`PackedJetX` derived jets -/
@[simp] theorem c_pVB {n : Nat} (w : Fin n → IPInt) (X : IPJet n) :
    tPQI (OxI.pVB w X) = pVB (tWP w) (tPJet X) := by
  simp [OxI.pVB, pVB]
theorem tPInt_foldl_eL {n : Nat} (w : Fin n → IPInt) (X : IPJet n) (i : Fin n) (a : IPInt) :
    tPInt ((List.finRange n).foldl
        (fun acc k => OxI.PInt.add acc (OxI.PInt.mulUp (w k) (OxI.PInt.iabsUp (OxI.PJet.eL X i k)))) a)
      = (List.finRange n).foldl
        (fun acc k => PInt.add acc (PInt.mulUp (tPInt (w k)) (PInt.iabsUp (PJet.eL (tPJet X) i k))))
        (tPInt a) := by
  rw [tPInt_foldl (l := List.finRange n)
    (f := fun acc k => OxI.PInt.add acc
      (OxI.PInt.mulUp (w k) (OxI.PInt.iabsUp (OxI.PJet.eL X i k))))
    (g := fun acc k => PInt.add acc
      (PInt.mulUp (tPInt (w k)) (PInt.iabsUp (PJet.eL (tPJet X) i k))))
    (a := a) (by intro acc k; simp)]
@[simp] theorem c_pPB {n : Nat} (w : Fin n → IPInt) (X : IPJet n) (i : Fin n) :
    tPQI (OxI.pPB w X i) = pPB (tWP w) (tPJet X) i := by
  simp [OxI.pPB, pPB, tPInt_foldl_eL, tWP]
@[simp] theorem c_pVB_lo {n : Nat} (w : Fin n → IPInt) (X : IPJet n) :
    tPInt ((OxI.pVB w X).lo) = (pVB (tWP w) (tPJet X)).lo := by
  rw [← tPQI_lo, c_pVB]
@[simp] theorem c_pVB_hi {n : Nat} (w : Fin n → IPInt) (X : IPJet n) :
    tPInt ((OxI.pVB w X).hi) = (pVB (tWP w) (tPJet X)).hi := by
  rw [← tPQI_hi, c_pVB]
@[simp] theorem c_pPB_lo {n : Nat} (w : Fin n → IPInt) (X : IPJet n) (i : Fin n) :
    tPInt ((OxI.pPB w X i).lo) = (pPB (tWP w) (tPJet X) i).lo := by
  rw [← tPQI_lo, c_pPB]
@[simp] theorem c_pPB_hi {n : Nat} (w : Fin n → IPInt) (X : IPJet n) (i : Fin n) :
    tPInt ((OxI.pPB w X i).hi) = (pPB (tWP w) (tPJet X) i).hi := by
  rw [← tPQI_hi, c_pPB]

@[simp] theorem c_pInvJet {n : Nat} (w : Fin n → IPInt) (A : IPJet n) :
    tPJet (OxI.pInvJet w A) = pInvJet (tWP w) (tPJet A) := by
  simp [OxI.pInvJet, pInvJet]
@[simp] theorem c_pSqrtJet {n : Nat} (w : Fin n → IPInt) (V1 V2 : IQI) (A : IPJet n) :
    tPJet (OxI.pSqrtJet w V1 V2 A) = pSqrtJet (tWP w) (tQI V1) (tQI V2) (tPJet A) := by
  simp [OxI.pSqrtJet, pSqrtJet]
@[simp] theorem c_pAtanJet {n : Nat} (w : Fin n → IPInt) (A : IPJet n) :
    tPJet (OxI.pAtanJet w A) = pAtanJet (tWP w) (tPJet A) := by
  simp [OxI.pAtanJet, pAtanJet]
@[simp] theorem c_pAddJet {n : Nat} (A B : IPJet n) :
    tPJet (OxI.pAddJet A B) = pAddJet (tPJet A) (tPJet B) := by
  simp [OxI.pAddJet, pAddJet]
@[simp] theorem c_pSubJet {n : Nat} (A B : IPJet n) :
    tPJet (OxI.pSubJet A B) = pSubJet (tPJet A) (tPJet B) := by
  simp [OxI.pSubJet, pSubJet]
@[simp] theorem c_pMulJet {n : Nat} (w : Fin n → IPInt) (A B : IPJet n) :
    tPJet (OxI.pMulJet w A B) = pMulJet (tWP w) (tPJet A) (tPJet B) := by
  simp [OxI.pMulJet, pMulJet]
@[simp] theorem c_pjWfB {n : Nat} (X : IPJet n) : OxI.pjWfB X = pjWfB (tPJet X) := by
  simp [OxI.pjWfB, pjWfB]
@[simp] theorem c_pAtanNativeJet {n : Nat} (w : Fin n → IPInt) (A : IPJet n) :
    tPJet (OxI.pAtanNativeJet w A) = pAtanNativeJet (tWP w) (tPJet A) := by
  simp [OxI.pAtanNativeJet, pAtanNativeJet]
@[simp] theorem c_pAtanNativeJetT {n : Nat} (w : Fin n → IPInt) (A : IPJet n) :
    tPJet (OxI.pAtanNativeJetT w A) = pAtanNativeJetT (tWP w) (tPJet A) := by
  simp [OxI.pAtanNativeJetT, pAtanNativeJetT]
@[simp] theorem c_pSlackOk {n : Nat} (w : Fin n → IPInt) (X : IPJet n) :
    OxI.pSlackOk w X = pSlackOk (tWP w) (tPJet X) := by
  simp [OxI.pSlackOk, pSlackOk]

/-! ## op dispatch: `pKidsOK`/`pWfNeed`/`pWfNeedT` -/
@[simp] theorem c_pKidsOK {n : Nat} (bound : Nat) (nd : INNode n) :
    OxI.pKidsOK bound nd = pKidsOK bound (tNNode nd) := by
  rfl
@[simp] theorem c_pWfNeed {n : Nat} (nd : INNode n) :
    OxI.pWfNeed nd = pWfNeed (tNNode nd) := by
  rfl
@[simp] theorem c_pWfNeedT {n : Nat} (nd : INNode n) :
    OxI.pWfNeedT nd = pWfNeedT (tNNode nd) := by
  by_cases h : nd.op = 11 <;> simp [OxI.pWfNeedT, pWfNeedT, h]

end Kepler.OxIslandBridge
