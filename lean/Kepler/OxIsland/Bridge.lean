/-
Bridge — general simulation of the Mathlib-free island checker (`OxI`) against
the landed `Packed` checker, part 1: type translation and the arithmetic layer
(`Wt0Jet` / `NLI6.Jet` / `NLI6.AtanN`).

The translation functions `tQR`/`tQI`/`tJet`/`tNNode`/`tNLICert` and the packed
`tPInt`/`tPQI`/`tPJet` are field copies between the island types and the landed
types.  Every `c_*` lemma says that the island definition and its landed
counterpart agree after translation.  Proofs are `rfl` (identical bodies) or a
`simp` normalisation that pushes the translation through structure literals and
`if`s using the previously proved component lemmas.

No axiom / sorry / native_decide; no landed declaration is touched.
-/
import Kepler.Text.TaylorCert.PackedFuseTight
import Kepler.Text.TaylorCert.QitnpeaTermKit
import Kepler.OxIsland.PackedFastDefs

namespace Kepler.OxIslandBridge

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev IQR := OxI.QR
abbrev IQI := OxI.QI
abbrev IJet (n : Nat) := OxI.Jet n
abbrev INNode (n : Nat) := OxI.NNode n
abbrev INLICert (n : Nat) := OxI.NLICert n
abbrev IPInt := OxI.PInt
abbrev IPQI := OxI.PQI
abbrev IPJet (n : Nat) := OxI.PJet n

/-- `QR` translation (field copy). -/
def tQR (a : IQR) : QR := ⟨a.n, a.d⟩
/-- `QI` translation. -/
def tQI (K : IQI) : QI := ⟨tQR K.lo, tQR K.hi⟩
/-- `Jet` translation. -/
def tJet {n : Nat} (X : IJet n) : Jet n :=
  ⟨tQI X.v, fun i => tQI (X.g i), fun i j => tQI (X.e i j)⟩
/-- `NNode` translation. -/
def tNNode {n : Nat} (nd : INNode n) : NNode n :=
  ⟨nd.op, nd.a, nd.b, tQR nd.p0, tQR nd.p1, tQR nd.p2, tQR nd.p3, nd.n0, nd.n1,
    tJet nd.lit⟩
/-- `NLICert` translation. -/
def tNLICert {n : Nat} (c : INLICert n) : NLICert n :=
  ⟨fun i => tQR (c.lo i), fun i => tQR (c.hi i), fun i => tQR (c.cq i),
    fun i => tQR (c.wq i), c.nodes.map tNNode⟩
/-- `PInt` translation. -/
def tPInt (a : IPInt) : PInt := ⟨a.n⟩
/-- `PQI` translation. -/
def tPQI (K : IPQI) : PQI := ⟨tPInt K.lo, tPInt K.hi⟩
/-- `PJet` translation. -/
def tPJet {n : Nat} (X : IPJet n) : PJet n :=
  ⟨tPQI X.v, fun i => tPQI (X.g i), fun i j => tPQI (X.e i j)⟩
/-- Weight-vector translation. -/
def tWP {n : Nat} (w : Fin n → IPInt) : Fin n → PInt := fun i => tPInt (w i)

@[simp] theorem tQR_n (a : IQR) : (tQR a).n = a.n := rfl
@[simp] theorem tQR_d (a : IQR) : (tQR a).d = a.d := rfl
@[simp] theorem tQI_lo (K : IQI) : (tQI K).lo = tQR K.lo := rfl
@[simp] theorem tQI_hi (K : IQI) : (tQI K).hi = tQR K.hi := rfl
@[simp] theorem tJet_v {n : Nat} (X : IJet n) : (tJet X).v = tQI X.v := rfl
@[simp] theorem tJet_g {n : Nat} (X : IJet n) (i : Fin n) :
    (tJet X).g i = tQI (X.g i) := rfl
@[simp] theorem tJet_e {n : Nat} (X : IJet n) (i j : Fin n) :
    (tJet X).e i j = tQI (X.e i j) := rfl
@[simp] theorem tPInt_n (a : IPInt) : (tPInt a).n = a.n := rfl
@[simp] theorem tPQI_lo (K : IPQI) : (tPQI K).lo = tPInt K.lo := rfl
@[simp] theorem tPQI_hi (K : IPQI) : (tPQI K).hi = tPInt K.hi := rfl
@[simp] theorem tPJet_v {n : Nat} (X : IPJet n) : (tPJet X).v = tPQI X.v := rfl
@[simp] theorem tPJet_g {n : Nat} (X : IPJet n) (i : Fin n) :
    (tPJet X).g i = tPQI (X.g i) := rfl
@[simp] theorem tPJet_e {n : Nat} (X : IPJet n) (i j : Fin n) :
    (tPJet X).e i j = tPQI (X.e i j) := rfl
@[simp] theorem tNNode_op {n : Nat} (nd : INNode n) : (tNNode nd).op = nd.op := rfl
@[simp] theorem tNNode_a {n : Nat} (nd : INNode n) : (tNNode nd).a = nd.a := rfl
@[simp] theorem tNNode_b {n : Nat} (nd : INNode n) : (tNNode nd).b = nd.b := rfl
@[simp] theorem tNNode_p0 {n : Nat} (nd : INNode n) : (tNNode nd).p0 = tQR nd.p0 := rfl
@[simp] theorem tNNode_p1 {n : Nat} (nd : INNode n) : (tNNode nd).p1 = tQR nd.p1 := rfl
@[simp] theorem tNNode_p2 {n : Nat} (nd : INNode n) : (tNNode nd).p2 = tQR nd.p2 := rfl
@[simp] theorem tNNode_p3 {n : Nat} (nd : INNode n) : (tNNode nd).p3 = tQR nd.p3 := rfl
@[simp] theorem tNNode_lit {n : Nat} (nd : INNode n) : (tNNode nd).lit = tJet nd.lit := rfl
@[simp] theorem tNNode_n0 {n : Nat} (nd : INNode n) : (tNNode nd).n0 = nd.n0 := rfl
@[simp] theorem tNNode_n1 {n : Nat} (nd : INNode n) : (tNNode nd).n1 = nd.n1 := rfl
@[simp] theorem tNLICert_lo {n : Nat} (c : INLICert n) :
    (tNLICert c).lo = fun i => tQR (c.lo i) := rfl
@[simp] theorem tNLICert_hi {n : Nat} (c : INLICert n) :
    (tNLICert c).hi = fun i => tQR (c.hi i) := rfl
@[simp] theorem tNLICert_cq {n : Nat} (c : INLICert n) :
    (tNLICert c).cq = fun i => tQR (c.cq i) := rfl
@[simp] theorem tNLICert_wq {n : Nat} (c : INLICert n) :
    (tNLICert c).wq = fun i => tQR (c.wq i) := rfl
@[simp] theorem tNLICert_nodes {n : Nat} (c : INLICert n) :
    (tNLICert c).nodes = c.nodes.map tNNode := rfl

@[simp] theorem tQR_mk (n : Int) (d : Nat) : tQR (⟨n, d⟩ : IQR) = ⟨n, d⟩ := rfl
@[simp] theorem tQI_mk (a b : IQR) : tQI (⟨a, b⟩ : IQI) = ⟨tQR a, tQR b⟩ := rfl
@[simp] theorem tJet_mk {n : Nat} (v : IQI) (g : Fin n → IQI) (e : Fin n → Fin n → IQI) :
    tJet (⟨v, g, e⟩ : IJet n) = ⟨tQI v, fun i => tQI (g i), fun i j => tQI (e i j)⟩ := rfl
@[simp] theorem tNNode_mk {n : Nat} (op a b : Nat) (p0 p1 p2 p3 : IQR) (n0 n1 : Nat)
    (lit : IJet n) :
    tNNode (⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : INNode n) =
      ⟨op, a, b, tQR p0, tQR p1, tQR p2, tQR p3, n0, n1, tJet lit⟩ := rfl
@[simp] theorem tNLICert_mk {n : Nat} (lo hi cq wq : Fin n → IQR) (nodes : List (INNode n)) :
    tNLICert (⟨lo, hi, cq, wq, nodes⟩ : INLICert n) =
      ⟨fun i => tQR (lo i), fun i => tQR (hi i), fun i => tQR (cq i), fun i => tQR (wq i),
        nodes.map tNNode⟩ := rfl
@[simp] theorem tPInt_mk (n : Int) : tPInt (⟨n⟩ : IPInt) = ⟨n⟩ := rfl
@[simp] theorem tPQI_mk (lo hi : IPInt) : tPQI (⟨lo, hi⟩ : IPQI) = ⟨tPInt lo, tPInt hi⟩ := rfl
@[simp] theorem tPJet_mk {n : Nat} (v : IPQI) (g : Fin n → IPQI) (e : Fin n → Fin n → IPQI) :
    tPJet (⟨v, g, e⟩ : IPJet n) = ⟨tPQI v, fun i => tPQI (g i), fun i j => tPQI (e i j)⟩ := rfl

@[simp] theorem tQR_ite (p : Prop) [Decidable p] (x y : IQR) :
    tQR (if p then x else y) = if p then tQR x else tQR y := by by_cases h : p <;> simp [h]
@[simp] theorem tQI_ite (p : Prop) [Decidable p] (x y : IQI) :
    tQI (if p then x else y) = if p then tQI x else tQI y := by by_cases h : p <;> simp [h]
@[simp] theorem tJet_ite {n : Nat} (p : Prop) [Decidable p] (x y : IJet n) :
    tJet (if p then x else y) = if p then tJet x else tJet y := by by_cases h : p <;> simp [h]
@[simp] theorem tPInt_ite (p : Prop) [Decidable p] (x y : IPInt) :
    tPInt (if p then x else y) = if p then tPInt x else tPInt y := by by_cases h : p <;> simp [h]
@[simp] theorem tPQI_ite (p : Prop) [Decidable p] (x y : IPQI) :
    tPQI (if p then x else y) = if p then tPQI x else tPQI y := by by_cases h : p <;> simp [h]
@[simp] theorem tPJet_ite {n : Nat} (p : Prop) [Decidable p] (x y : IPJet n) :
    tPJet (if p then x else y) = if p then tPJet x else tPJet y := by by_cases h : p <;> simp [h]

/-! ## `Wt0Jet.QR` -/
@[simp] theorem c_QR_add (a b : IQR) : tQR (OxI.QR.add a b) = QR.add (tQR a) (tQR b) := rfl
@[simp] theorem c_QR_sub (a b : IQR) : tQR (OxI.QR.sub a b) = QR.sub (tQR a) (tQR b) := rfl
@[simp] theorem c_QR_neg (a : IQR) : tQR (OxI.QR.neg a) = QR.neg (tQR a) := rfl
@[simp] theorem c_QR_mul (a b : IQR) : tQR (OxI.QR.mul a b) = QR.mul (tQR a) (tQR b) := rfl
@[simp] theorem c_QR_le (a b : IQR) : OxI.QR.le a b = QR.le (tQR a) (tQR b) := rfl
@[simp] theorem c_QR_lt (a b : IQR) : OxI.QR.lt a b = QR.lt (tQR a) (tQR b) := rfl
@[simp] theorem c_QR_floor (a : IQR) : OxI.QR.floor a = QR.floor (tQR a) := rfl
@[simp] theorem c_QR_ceil (a : IQR) : OxI.QR.ceil a = QR.ceil (tQR a) := rfl
@[simp] theorem c_QR_inv (a : IQR) : tQR (OxI.QR.inv a) = QR.inv (tQR a) := by
  simp [OxI.QR.inv, QR.inv]
@[simp] theorem c_QR_min (a b : IQR) : tQR (OxI.QR.min a b) = QR.min (tQR a) (tQR b) := by
  simp [OxI.QR.min, QR.min]
@[simp] theorem c_QR_max (a b : IQR) : tQR (OxI.QR.max a b) = QR.max (tQR a) (tQR b) := by
  simp [OxI.QR.max, QR.max]

/-! ## `Wt0Jet.QI` -/
@[simp] theorem c_QI_const (q : IQR) : tQI (OxI.QI.const q) = QI.const (tQR q) := rfl
@[simp] theorem c_QI_add (I J : IQI) : tQI (OxI.QI.add I J) = QI.add (tQI I) (tQI J) := rfl
@[simp] theorem c_QI_neg (I : IQI) : tQI (OxI.QI.neg I) = QI.neg (tQI I) := rfl
@[simp] theorem c_QI_sub (I J : IQI) : tQI (OxI.QI.sub I J) = QI.sub (tQI I) (tQI J) := rfl
@[simp] theorem c_QI_iabs (I : IQI) : tQR (OxI.QI.iabs I) = QI.iabs (tQI I) := by
  simp [OxI.QI.iabs, QI.iabs]
@[simp] theorem c_QI_inv (I : IQI) : tQI (OxI.QI.inv I) = QI.inv (tQI I) := by
  simp [OxI.QI.inv, QI.inv, OxI.QR.inv, QR.inv]
@[simp] theorem c_QI_mul (I J : IQI) : tQI (OxI.QI.mul I J) = QI.mul (tQI I) (tQI J) := by
  simp [OxI.QI.mul, QI.mul]
@[simp] theorem c_QI_scale (q : IQR) (I : IQI) :
    tQI (OxI.QI.scale q I) = QI.scale (tQR q) (tQI I) := by simp [OxI.QI.scale, QI.scale]
@[simp] theorem c_roundQI (I : IQI) : tQI (OxI.roundQI I) = roundQI (tQI I) := by
  simp [OxI.roundQI, roundQI, OxI.roundB, Kepler.Text.TaylorSecond.HOL2.roundB]

/-! ## `Wt0Jet` constants and derived intervals -/
@[simp] theorem c_dTwo : tQR OxI.dTwo = dTwo := rfl
@[simp] theorem c_dHalf : tQR OxI.dHalf = dHalf := rfl
@[simp] theorem c_dZero : tQR OxI.dZero = dZero := rfl
@[simp] theorem c_dOne : tQR OxI.dOne = dOne := rfl
@[simp] theorem c_dZeroI : tQI OxI.dZeroI = dZeroI := rfl
@[simp] theorem c_dThird : tQR OxI.dThird = dThird := rfl
@[simp] theorem c_dFifth : tQR OxI.dFifth = dFifth := rfl
@[simp] theorem c_dSeventh : tQR OxI.dSeventh = dSeventh := rfl
@[simp] theorem c_dNinth : tQR OxI.dNinth = dNinth := rfl
@[simp] theorem c_dEleventh : tQR OxI.dEleventh = dEleventh := rfl
@[simp] theorem c_dThree : tQR OxI.dThree = dThree := rfl
@[simp] theorem c_invFirst (I : IQI) : tQI (OxI.invFirst I) = invFirst (tQI I) := by
  simp [OxI.invFirst, invFirst]
@[simp] theorem c_invSecond (I : IQI) : tQI (OxI.invSecond I) = invSecond (tQI I) := by
  simp [OxI.invSecond, invSecond]
@[simp] theorem c_sqFirst (V : IQI) : tQI (OxI.sqFirst V) = sqFirst (tQI V) := by
  simp [OxI.sqFirst, sqFirst]
@[simp] theorem c_sqSecond (V W : IQI) :
    tQI (OxI.sqSecond V W) = sqSecond (tQI V) (tQI W) := by
  simp [OxI.sqSecond, sqSecond]
@[simp] theorem c_dPos (x : IQR) : OxI.dPos x = dPos (tQR x) := rfl
@[simp] theorem c_dNeg (x : IQR) : OxI.dNeg x = dNeg (tQR x) := rfl
@[simp] theorem c_dInvOK (I : IQI) : OxI.dInvOK I = dInvOK (tQI I) := by
  simp [OxI.dInvOK, dInvOK]
@[simp] theorem c_dSqrtOK (I V : IQI) : OxI.dSqrtOK I V = dSqrtOK (tQI I) (tQI V) := by
  simp [OxI.dSqrtOK, dSqrtOK]
@[simp] theorem c_dGM (Plo Phi : IQI) : tQI (OxI.dGM Plo Phi) = dGM (tQI Plo) (tQI Phi) := rfl
@[simp] theorem c_dGMDD (Dl Dh : IQI) : tQI (OxI.dGMDD Dl Dh) = dGMDD (tQI Dl) (tQI Dh) := rfl
@[simp] theorem c_dGMD (TI VI : IQI) : tQI (OxI.dGMD TI VI) = dGMD (tQI TI) (tQI VI) := by
  simp [OxI.dGMD, dGMD]
@[simp] theorem c_dGE (T : IQR) (P : IQI) : tQI (OxI.dGE T P) = dGE (tQR T) (tQI P) := by
  simp [OxI.dGE, dGE]
@[simp] theorem c_dP9 (t : IQR) : tQI (OxI.dP9 t) = dP9 (tQR t) := by
  simp [OxI.dP9, dP9]
@[simp] theorem c_dDP (T : IQR) (P : IQI) : tQI (OxI.dDP T P) = dDP (tQR T) (tQI P) := by
  simp [OxI.dDP, dDP]

/-! ## `T11Pilot` constants -/
@[simp] theorem c_piV : tQI OxI.piV = (piV : QI) := rfl
@[simp] theorem c_sol0V : tQI OxI.sol0V = (sol0V : QI) := rfl

/-! ## `NLI6.Jet` -/
@[simp] theorem c_eL {n : Nat} (X : IJet n) (i j : Fin n) :
    tQI (OxI.Jet.eL X i j) = NLI6.Jet.eL (tJet X) i j := by
  simp [OxI.Jet.eL, NLI6.Jet.eL]
@[simp] theorem c_dZeroJet (n : Nat) : tJet (OxI.dZeroJet n) = NLI6.dZeroJet n := by
  simp [OxI.dZeroJet, NLI6.dZeroJet]
@[simp] theorem c_dRat {n : Nat} (q : IQR) :
    tJet (OxI.dRat (n := n) q) = NLI6.dRat (n := n) (tQR q) := by
  simp [OxI.dRat, NLI6.dRat]
@[simp] theorem c_dCst {n : Nat} (V : IQI) :
    tJet (OxI.dCst (n := n) V) = NLI6.dCst (n := n) (tQI V) := by
  simp [OxI.dCst, NLI6.dCst]
@[simp] theorem c_dCoordK {n : Nat} (cq : IQR) (gi : Fin n → IQI) :
    tJet (OxI.dCoordK cq gi) = NLI6.dCoordK (tQR cq) (fun k => tQI (gi k)) := by
  simp [OxI.dCoordK, NLI6.dCoordK]
@[simp] theorem c_dAdd {n : Nat} (A B : IJet n) :
    tJet (OxI.dAdd A B) = NLI6.dAdd (tJet A) (tJet B) := by
  simp [OxI.dAdd, NLI6.dAdd]
@[simp] theorem c_dSub {n : Nat} (A B : IJet n) :
    tJet (OxI.dSub A B) = NLI6.dSub (tJet A) (tJet B) := by
  simp [OxI.dSub, NLI6.dSub]

/-! ## `List.finRange` folds and the derived `dSum2`/`dErr`/`dPB` -/
theorem tQR_foldl {α : Type} (l : List α) (f : IQR → α → IQR) (g : QR → α → QR) (a : IQR)
    (h : ∀ acc x, tQR (f acc x) = g (tQR acc) x) :
    tQR (l.foldl f a) = l.foldl g (tQR a) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [h]

@[simp] theorem c_dSum2 {n : Nat} (w : Fin n → IQR) (X : IJet n) :
    tQR (OxI.dSum2 w X) = NLI6.dSum2 (fun i => tQR (w i)) (tJet X) := by
  simp only [OxI.dSum2, NLI6.dSum2]
  rw [tQR_foldl (l := List.finRange n)
    (f := fun acc i => OxI.QR.add acc (OxI.QR.mul (w i) (OxI.QI.iabs (X.g i))))
    (g := fun acc i => QR.add acc (QR.mul (tQR (w i)) (QI.iabs (tQI (X.g i)))))
    (a := OxI.dZero) (by intro acc i; simp)]
  simp [c_dZero]

theorem tQR_foldl_err {n : Nat} (w : Fin n → IQR) (X : IJet n) (i : Fin n) (a : IQR) :
    tQR ((List.finRange n).foldl
        (fun acc j => OxI.QR.add acc (OxI.QR.mul (w j) (OxI.QI.iabs (OxI.Jet.eL X i j)))) a)
      = (List.finRange n).foldl
        (fun acc j => QR.add acc (QR.mul (tQR (w j))
          (QI.iabs (NLI6.Jet.eL (tJet X) i j)))) (tQR a) := by
  rw [tQR_foldl (l := List.finRange n)
    (f := fun acc j => OxI.QR.add acc (OxI.QR.mul (w j) (OxI.QI.iabs (OxI.Jet.eL X i j))))
    (g := fun acc j => QR.add acc (QR.mul (tQR (w j))
      (QI.iabs (NLI6.Jet.eL (tJet X) i j))))
    (a := a) (by intro acc j; simp)]

@[simp] theorem c_dErr {n : Nat} (w : Fin n → IQR) (X : IJet n) :
    tQR (OxI.dErr w X) = NLI6.dErr (fun i => tQR (w i)) (tJet X) := by
  simp only [OxI.dErr, NLI6.dErr]
  rw [tQR_foldl (l := List.finRange n)
    (f := fun acc i => OxI.QR.add acc (OxI.QR.mul (w i)
      ((List.finRange n).foldl
        (fun racc j => OxI.QR.add racc (OxI.QR.mul (w j) ((OxI.Jet.eL X i j).iabs)))
        OxI.dZero)))
    (g := fun acc i => QR.add acc (QR.mul (tQR (w i))
      ((List.finRange n).foldl
        (fun racc j => QR.add racc (QR.mul (tQR (w j))
          (QI.iabs (NLI6.Jet.eL (tJet X) i j)))) dZero)))
    (a := OxI.dZero) (by intro acc i; simp [tQR_foldl_err, c_dZero])]
  simp [tQR_foldl_err, c_dZero]

@[simp] theorem c_dPB {n : Nat} (w : Fin n → IQR) (X : IJet n) (i : Fin n) :
    tQI (OxI.dPB w X i) = NLI6.dPB (fun i => tQR (w i)) (tJet X) i := by
  simp only [OxI.dPB, NLI6.dPB]
  simp [tQR_foldl_err, c_dZero]

@[simp] theorem c_dInfl {n : Nat} (w : Fin n → IQR) (X : IJet n) :
    tQR (OxI.dInfl w X) = NLI6.dInfl (fun i => tQR (w i)) (tJet X) := by
  simp [OxI.dInfl, NLI6.dInfl]
@[simp] theorem c_dVB {n : Nat} (w : Fin n → IQR) (X : IJet n) :
    tQI (OxI.dVB w X) = NLI6.dVB (fun i => tQR (w i)) (tJet X) := by
  simp [OxI.dVB, NLI6.dVB]

@[simp] theorem c_dVB_lo {n : Nat} (w : Fin n → IQR) (X : IJet n) :
    tQR ((OxI.dVB w X).lo) = (NLI6.dVB (fun i => tQR (w i)) (tJet X)).lo := by
  rw [← tQI_lo, c_dVB]
@[simp] theorem c_dVB_hi {n : Nat} (w : Fin n → IQR) (X : IJet n) :
    tQR ((OxI.dVB w X).hi) = (NLI6.dVB (fun i => tQR (w i)) (tJet X)).hi := by
  rw [← tQI_hi, c_dVB]

@[simp] theorem c_dMul {n : Nat} (w : Fin n → IQR) (A B : IJet n) :
    tJet (OxI.dMul w A B) = NLI6.dMul (fun i => tQR (w i)) (tJet A) (tJet B) := by
  simp [OxI.dMul, NLI6.dMul]
@[simp] theorem c_dInv {n : Nat} (w : Fin n → IQR) (A : IJet n) :
    tJet (OxI.dInv w A) = NLI6.dInv (fun i => tQR (w i)) (tJet A) := by
  simp [OxI.dInv, NLI6.dInv]
@[simp] theorem c_dSqrt {n : Nat} (w : Fin n → IQR) (V1 V2 : IQI) (A : IJet n) :
    tJet (OxI.dSqrt w V1 V2 A) =
      NLI6.dSqrt (fun i => tQR (w i)) (tQI V1) (tQI V2) (tJet A) := by
  simp [OxI.dSqrt, NLI6.dSqrt]
@[simp] theorem c_dMatan {n : Nat} (w : Fin n → IQR) (A : IJet n) :
    tJet (OxI.dMatan w A) = NLI6.dMatan (fun i => tQR (w i)) (tJet A) := by
  simp [OxI.dMatan, NLI6.dMatan]
@[simp] theorem c_dMatanOK {n : Nat} (w : Fin n → IQR) (A : IJet n) :
    OxI.dMatanOK w A = NLI6.dMatanOK (fun i => tQR (w i)) (tJet A) := by
  simp [OxI.dMatanOK, NLI6.dMatanOK]

/-! ## `NLI6.AtanN` -/
@[simp] theorem c_qrThird : tQR OxI.qrThird = qrThird := rfl
@[simp] theorem c_qrFifth : tQR OxI.qrFifth = qrFifth := rfl
@[simp] theorem c_qrSeventh : tQR OxI.qrSeventh = qrSeventh := rfl
@[simp] theorem c_qrNinth : tQR OxI.qrNinth = qrNinth := rfl
@[simp] theorem c_qrEleventh : tQR OxI.qrEleventh = qrEleventh := rfl
@[simp] theorem c_qrThirteenth : tQR OxI.qrThirteenth = qrThirteenth := rfl
@[simp] theorem c_qrFifteenth : tQR OxI.qrFifteenth = qrFifteenth := rfl
@[simp] theorem c_qrSeventeenth : tQR OxI.qrSeventeenth = qrSeventeenth := rfl
@[simp] theorem c_qrNineteenth : tQR OxI.qrNineteenth = qrNineteenth := rfl
@[simp] theorem c_atanNLoQR (q : IQR) : tQR (OxI.atanNLoQR q) = atanNLoQR (tQR q) := by
  simp [OxI.atanNLoQR, atanNLoQR]
@[simp] theorem c_atanNHiQR (q : IQR) : tQR (OxI.atanNHiQR q) = atanNHiQR (tQR q) := by
  simp [OxI.atanNHiQR, atanNHiQR]
@[simp] theorem c_atanValue (I : IQI) : tQI (OxI.atanValue I) = atanValue (tQI I) := by
  simp [OxI.atanValue, atanValue]
@[simp] theorem c_atanR (V : IQI) : tQR (OxI.atanR V) = atanR (tQI V) := by
  simp [OxI.atanR, atanR]
@[simp] theorem c_atanSqMax (V : IQI) : tQR (OxI.atanSqMax V) = atanSqMax (tQI V) := by
  simp [OxI.atanSqMax, atanSqMax]
@[simp] theorem c_atanSqMin (V : IQI) : tQR (OxI.atanSqMin V) = atanSqMin (tQI V) := by
  simp [OxI.atanSqMin, atanSqMin]
@[simp] theorem c_atanFirstRaw (V : IQI) :
    tQI (OxI.atanFirstRaw V) = atanFirstRaw (tQI V) := by
  simp [OxI.atanFirstRaw, atanFirstRaw]
@[simp] theorem c_atanSecondRaw (V : IQI) :
    tQI (OxI.atanSecondRaw V) = atanSecondRaw (tQI V) := by
  simp [OxI.atanSecondRaw, atanSecondRaw]
@[simp] theorem c_atanFirst (V : IQI) : tQI (OxI.atanFirst V) = atanFirst (tQI V) := by
  simp [OxI.atanFirst, atanFirst]
@[simp] theorem c_atanSecond (V : IQI) : tQI (OxI.atanSecond V) = atanSecond (tQI V) := by
  simp [OxI.atanSecond, atanSecond]
@[simp] theorem c_dAtanFOK (V : IQI) : OxI.dAtanFOK V = dAtanFOK (tQI V) := by
  simp [OxI.dAtanFOK, dAtanFOK]
@[simp] theorem c_dAtanVOK {n : Nat} (X : IJet n) : OxI.dAtanVOK X = dAtanVOK (tJet X) := by
  simp [OxI.dAtanVOK, dAtanVOK]
@[simp] theorem c_dAtanOK {n : Nat} (w : Fin n → IQR) (A : IJet n) :
    OxI.dAtanOK w A = dAtanOK (fun i => tQR (w i)) (tJet A) := by
  simp [OxI.dAtanOK, dAtanOK]
@[simp] theorem c_dCap : tQR OxI.dCap = dCap := rfl
@[simp] theorem c_qHalfPiLoR : tQR OxI.qHalfPiLoR = qHalfPiLoR := rfl
@[simp] theorem c_qHalfPiHiR : tQR OxI.qHalfPiHiR = qHalfPiHiR := rfl
@[simp] theorem c_atanPtLoQR (q : IQR) : tQR (OxI.atanPtLoQR q) = atanPtLoQR (tQR q) := by
  simp [OxI.atanPtLoQR, atanPtLoQR]
@[simp] theorem c_atanPtHiQR (q : IQR) : tQR (OxI.atanPtHiQR q) = atanPtHiQR (tQR q) := by
  simp [OxI.atanPtHiQR, atanPtHiQR]
@[simp] theorem c_atanValueWide (I : IQI) :
    tQI (OxI.atanValueWide I) = atanValueWide (tQI I) := by
  simp [OxI.atanValueWide, atanValueWide]
@[simp] theorem c_atanWideBQR (V : IQI) : tQR (OxI.atanWideBQR V) = atanWideBQR (tQI V) := by
  simp [OxI.atanWideBQR, atanWideBQR]
@[simp] theorem c_atanSecondWideRaw (V : IQI) :
    tQI (OxI.atanSecondWideRaw V) = atanSecondWideRaw (tQI V) := by
  simp [OxI.atanSecondWideRaw, atanSecondWideRaw]
@[simp] theorem c_atanSecondWide (V : IQI) :
    tQI (OxI.atanSecondWide V) = atanSecondWide (tQI V) := by
  simp [OxI.atanSecondWide, atanSecondWide]
@[simp] theorem c_dAtan {n : Nat} (w : Fin n → IQR) (A : IJet n) :
    tJet (OxI.dAtan w A) = NLI6.dAtan (fun i => tQR (w i)) (tJet A) := by
  simp [OxI.dAtan, NLI6.dAtan]
@[simp] theorem c_dAtanWide {n : Nat} (w : Fin n → IQR) (A : IJet n) :
    tJet (OxI.dAtanWide w A) = NLI6.dAtanWide (fun i => tQR (w i)) (tJet A) := by
  simp [OxI.dAtanWide, NLI6.dAtanWide]

end Kepler.OxIslandBridge
