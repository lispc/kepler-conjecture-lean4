/-
Kepler.Nli.T11Direct.K2Core — lane `t11-direct-20-close-w1` (2026-12-10).

Strictly ZERO-Mathlib (`Init` only) pure-kernel `d`-dimensional packed-K2
interval/Taylor certificate checker and modular DAG builders for all 18
remaining `T11-direct` debts (Batch A2a Padé + Batch A2b TAUMCOMBO).

Design:
- Parameterized by dimension `d : Nat` (supports both 3D and 4D with zero duplication).
- Mirrors `Kepler.Text.TaylorCert.PackedFuseSymK2.pCheckFuseSymK2` bit-for-bit
  using pure `Int`/`Nat`/`Bool`/`Fin d`/`List` primitives (ZERO Mathlib).
- Adds tag-7 literal #4 = `litPi4` (`π/4`, exact half of `litPi2`) for Möbius `π/4`
  argument reduction (cuts `2445657182` and `9563139965_f` by ~3×).
- Provides a shardable guillotine cover tree `CTree d` passing `(lo, hi)` top-down,
  supporting disjunctive DAG tags, symmetry pruning, and reduced `(cq, wq)` hints.
- Provides composable relative-offset DAG builders (`pushAff3`, `pushDelta`, `pushD4`,
  `pushDih`, `pushTaum`, `pushPade1`, `pushDPade1Poly1`, `pushDPade1Poly2`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; pure `Init` only.
-/

set_option autoImplicit false

namespace Kepler.Nli.T11Direct.K2Core

/-! ## 1. Exact offset-denominator rationals `CQR` and intervals `CQI` -/

/-- Exact rational `n / (d + 1)`. Mirrors `Wt0Jet.QR`. -/
structure CQR where
  n : Int
  d : Nat
  deriving DecidableEq, Repr

def cZero : CQR := ⟨0, 0⟩
def cOne : CQR := ⟨1, 0⟩
def cTwo : CQR := ⟨2, 0⟩
def cCap : CQR := ⟨13, 19⟩

namespace CQR

def add (a b : CQR) : CQR :=
  ⟨a.n * ((b.d : Int) + 1) + b.n * ((a.d : Int) + 1), (a.d + 1) * (b.d + 1) - 1⟩

def sub (a b : CQR) : CQR :=
  ⟨a.n * ((b.d : Int) + 1) - b.n * ((a.d : Int) + 1), (a.d + 1) * (b.d + 1) - 1⟩

def neg (a : CQR) : CQR := ⟨-a.n, a.d⟩

def mul (a b : CQR) : CQR := ⟨a.n * b.n, (a.d + 1) * (b.d + 1) - 1⟩

def inv (a : CQR) : CQR :=
  if a.n = 0 then ⟨0, 0⟩
  else if a.n < 0 then ⟨-((a.d : Int) + 1), a.n.natAbs - 1⟩
  else ⟨(a.d : Int) + 1, a.n.natAbs - 1⟩

def le (a b : CQR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) ≤ b.n * ((a.d : Int) + 1))

def lt (a b : CQR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) < b.n * ((a.d : Int) + 1))

def max (a b : CQR) : CQR := if a.le b then b else a
def min (a b : CQR) : CQR := if a.le b then a else b

def pos (x : CQR) : Bool := decide (0 < x.n)
def negb (x : CQR) : Bool := decide (x.n < 0)

end CQR

/-- Exact rational interval `[lo, hi]`. Mirrors `Wt0Jet.QI`. -/
structure CQI where
  lo : CQR
  hi : CQR
  deriving DecidableEq, Repr

namespace CQI

def const (q : CQR) : CQI := ⟨q, q⟩

def mul (I J : CQI) : CQI :=
  ⟨CQR.min (CQR.min (I.lo.mul J.lo) (I.lo.mul J.hi))
     (CQR.min (I.hi.mul J.lo) (I.hi.mul J.hi)),
   CQR.max (CQR.max (I.lo.mul J.lo) (I.lo.mul J.hi))
     (CQR.max (I.hi.mul J.lo) (I.hi.mul J.hi))⟩

def inv (I : CQI) : CQI := ⟨CQR.min I.lo.inv I.hi.inv, CQR.max I.lo.inv I.hi.inv⟩

def scale (q : CQR) (I : CQI) : CQI := (CQI.const q).mul I

def invOK (I : CQI) : Bool := I.lo.pos || I.hi.negb

def sqrtOK (I V : CQI) : Bool :=
  I.lo.pos && I.lo.le I.hi && V.lo.pos && V.lo.le V.hi
    && cZero.le V.hi && (V.lo.mul V.lo).le I.lo && I.hi.le (V.hi.mul V.hi)

def atanR (V : CQI) : CQR :=
  CQR.max (CQR.max V.lo V.lo.neg) (CQR.max V.hi V.hi.neg)

def atanSqMax (V : CQI) : CQR := CQR.mul (atanR V) (atanR V)

def atanSqMin (V : CQI) : CQR :=
  if (V.lo.le cZero && cZero.le V.hi) = true then cZero
  else CQR.min (CQR.mul V.lo V.lo) (CQR.mul V.hi V.hi)

def atanFirstRaw (V : CQI) : CQI :=
  ⟨(CQR.add cOne (atanSqMax V)).inv, (CQR.add cOne (atanSqMin V)).inv⟩

end CQI

/-! ## 2. Packed `2^-96` fixed-point arithmetic -/

def cPS : Nat := 2 ^ 96
def cPD : Nat := cPS - 1

def cPFloor (n : Int) : Int := Int.ediv n (cPS : Int)
def cPCeil (n : Int) : Int := -Int.ediv (-n) (cPS : Int)
def cDiv2 (n : Int) : Int := -Int.ediv (-n) 2

/-- Packed dyadic number `n / 2^96`. Mirrors `Packed.PInt`. -/
structure CPInt where
  n : Int
  deriving DecidableEq, Repr

namespace CPInt

def toCQR (x : CPInt) : CQR := ⟨x.n, cPD⟩
def add (a b : CPInt) : CPInt := ⟨a.n + b.n⟩
def neg (a : CPInt) : CPInt := ⟨-a.n⟩
def sub (a b : CPInt) : CPInt := ⟨a.n - b.n⟩
def le (a b : CPInt) : Bool := decide (a.n ≤ b.n)
def lt (a b : CPInt) : Bool := decide (a.n < b.n)
def max (a b : CPInt) : CPInt := if a.le b then b else a
def min (a b : CPInt) : CPInt := if a.le b then a else b
def mulUp (a b : CPInt) : CPInt := ⟨cPCeil (a.n * b.n)⟩
def halfUp (a : CPInt) : CPInt := ⟨cDiv2 a.n⟩

end CPInt

def cPZero : CPInt := ⟨0⟩
def cPOne : CPInt := ⟨(cPS : Int)⟩
def cPNegOne : CPInt := ⟨-(cPS : Int)⟩

/-- Packed dyadic interval `[lo, hi]`. Mirrors `Packed.PQI`. -/
structure CPQI where
  lo : CPInt
  hi : CPInt
  deriving DecidableEq, Repr

namespace CPQI

def toCQI (I : CPQI) : CQI := ⟨I.lo.toCQR, I.hi.toCQR⟩

def pack (I : CQI) : CPQI :=
  ⟨⟨Int.ediv (I.lo.n * (cPS : Int)) ((I.lo.d : Int) + 1)⟩,
   ⟨-Int.ediv (-(I.hi.n * (cPS : Int))) ((I.hi.d : Int) + 1)⟩⟩

def add (I J : CPQI) : CPQI := ⟨I.lo.add J.lo, I.hi.add J.hi⟩
def neg (I : CPQI) : CPQI := ⟨I.hi.neg, I.lo.neg⟩
def sub (I J : CPQI) : CPQI := I.add J.neg

def iabsUp (I : CPQI) : CPInt := if I.hi.n ≤ -I.lo.n then ⟨-I.lo.n⟩ else ⟨I.hi.n⟩

def mul (I J : CPQI) : CPQI :=
  let m := min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
    (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
  let M := max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
    (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
  ⟨⟨cPFloor m⟩, ⟨cPCeil M⟩⟩

def mulS (I J : CPQI) : CPQI :=
  if 0 ≤ J.lo.n then
    if 0 ≤ I.lo.n then ⟨⟨cPFloor (I.lo.n * J.lo.n)⟩, ⟨cPCeil (I.hi.n * J.hi.n)⟩⟩
    else if I.hi.n ≤ 0 then ⟨⟨cPFloor (I.lo.n * J.hi.n)⟩, ⟨cPCeil (I.hi.n * J.lo.n)⟩⟩
    else ⟨⟨cPFloor (I.lo.n * J.hi.n)⟩, ⟨cPCeil (I.hi.n * J.hi.n)⟩⟩
  else if J.hi.n ≤ 0 then
    if 0 ≤ I.lo.n then ⟨⟨cPFloor (I.hi.n * J.lo.n)⟩, ⟨cPCeil (I.lo.n * J.hi.n)⟩⟩
    else if I.hi.n ≤ 0 then ⟨⟨cPFloor (I.hi.n * J.hi.n)⟩, ⟨cPCeil (I.lo.n * J.lo.n)⟩⟩
    else ⟨⟨cPFloor (I.hi.n * J.lo.n)⟩, ⟨cPCeil (I.lo.n * J.lo.n)⟩⟩
  else
    if 0 ≤ I.lo.n then ⟨⟨cPFloor (I.hi.n * J.lo.n)⟩, ⟨cPCeil (I.hi.n * J.hi.n)⟩⟩
    else if I.hi.n ≤ 0 then ⟨⟨cPFloor (I.lo.n * J.hi.n)⟩, ⟨cPCeil (I.lo.n * J.lo.n)⟩⟩
    else ⟨⟨cPFloor (min (I.lo.n * J.hi.n) (I.hi.n * J.lo.n))⟩,
          ⟨cPCeil (max (I.lo.n * J.lo.n) (I.hi.n * J.hi.n))⟩⟩

def zeroB (I : CPQI) : Bool := (I.lo.n == 0) && (I.hi.n == 0)

end CPQI

def cPTwo : CPQI := CPQI.pack (CQI.const cTwo)
def cPackQRup (q : CQR) : CPInt := (CPQI.pack (CQI.const q)).hi

/-! ## 3. Packed `d`-dimensional Taylor jets & K2 rules -/

/-- Packed `d`-dimensional jet. Mirrors `Packed.PJet d`. -/
structure CPJet (d : Nat) where
  v : CPQI
  g : Fin d → CPQI
  e : Fin d → Fin d → CPQI

namespace CPJet

def eL {d : Nat} (X : CPJet d) (i j : Fin d) : CPQI :=
  if j ≤ i then X.e i j else X.e j i

def wfB {d : Nat} (X : CPJet d) : Bool :=
  X.v.lo.le X.v.hi &&
  (List.finRange d).all (fun i => (X.g i).lo.le (X.g i).hi) &&
  (List.finRange d).all (fun i => (List.finRange d).all (fun j => (X.e i j).lo.le (X.e i j).hi))

def constB {d : Nat} (X : CPJet d) : Bool :=
  ((List.finRange d).all (fun i => CPQI.zeroB (X.g i))) &&
  ((List.finRange d).all (fun i => (List.finRange d).all (fun j => CPQI.zeroB (X.e i j))))

end CPJet

def cSum2 {d : Nat} (w : Fin d → CPInt) (X : CPJet d) : CPInt :=
  (List.finRange d).foldl (fun acc i => acc.add ((w i).mulUp (CPQI.iabsUp (X.g i)))) ⟨0⟩

def cErr {d : Nat} (w : Fin d → CPInt) (X : CPJet d) : CPInt :=
  (List.finRange d).foldl (fun acc i =>
    acc.add ((w i).mulUp ((List.finRange d).foldl
      (fun racc j => racc.add ((w j).mulUp (CPQI.iabsUp (X.eL i j)))) ⟨0⟩))) ⟨0⟩

def cInfl {d : Nat} (w : Fin d → CPInt) (X : CPJet d) : CPInt :=
  (cSum2 w X).add ((cErr w X).halfUp)

def cVB {d : Nat} (w : Fin d → CPInt) (X : CPJet d) : CPQI :=
  ⟨X.v.lo.sub (cInfl w X), X.v.hi.add (cInfl w X)⟩

def cPB {d : Nat} (w : Fin d → CPInt) (X : CPJet d) (i : Fin d) : CPQI :=
  let s : CPInt := (List.finRange d).foldl
    (fun acc k => acc.add ((w k).mulUp (CPQI.iabsUp (X.eL i k)))) ⟨0⟩
  ⟨(X.g i).lo.sub s, (X.g i).hi.add s⟩

def cSlackOk {d : Nat} (w : Fin d → CPInt) (X : CPJet d) : Bool :=
  (cInfl w X).lt X.v.lo

def cPZeroI : CPQI := ⟨⟨0⟩, ⟨0⟩⟩

def cPConstJet {d : Nat} (V : CPQI) : CPJet d :=
  ⟨V, fun _ => cPZeroI, fun _ _ => cPZeroI⟩

def cPAddJet {d : Nat} (A B : CPJet d) : CPJet d :=
  ⟨A.v.add B.v, fun i => (A.g i).add (B.g i), fun i j => (A.e i j).add (B.e i j)⟩

def cPSubJet {d : Nat} (A B : CPJet d) : CPJet d :=
  ⟨A.v.sub B.v, fun i => (A.g i).sub (B.g i), fun i j => (A.e i j).sub (B.e i j)⟩

def cPMulJetK {d : Nat} (A B : CPJet d) : CPJet d :=
  { v := A.v.mulS B.v
    g := fun i => B.v.mulS (A.g i)
    e := fun i j => if j ≤ i then B.v.mulS (A.e i j) else B.v.mulS (A.e j i) }

def cPMulJetS {d : Nat} (w : Fin d → CPInt) (A B : CPJet d) : CPJet d :=
  let VA := cVB w A
  let VB := cVB w B
  let PA : Fin d → CPQI := fun i => cPB w A i
  let PB : Fin d → CPQI := fun i => cPB w B i
  { v := A.v.mulS B.v
    g := fun i => (A.v.mulS (B.g i)).add (B.v.mulS (A.g i))
    e := fun i j =>
      if j ≤ i then
        (((VA.mulS (B.e i j)).add ((PB i).mulS (PA j))).add
          (((VB.mulS (A.e i j)).add ((PA i).mulS (PB j)))))
      else
        (((VA.mulS (B.e j i)).add ((PB j).mulS (PA i))).add
          (((VB.mulS (A.e j i)).add ((PA j).mulS (PB i))))) }

def cPInv (I : CPQI) : CPQI := CPQI.pack I.toCQI.inv
def cPInvFirst (I : CPQI) : CPQI := ((cPInv I).mul (cPInv I)).neg
def cPInvSecond (I : CPQI) : CPQI := cPTwo.mul (((cPInv I).mul (cPInv I)).mul (cPInv I))

def cPInvJetS {d : Nat} (w : Fin d → CPInt) (A : CPJet d) : CPJet d :=
  let VB := cVB w A
  let PA : Fin d → CPQI := fun i => cPB w A i
  { v := cPInv A.v
    g := fun i => (cPInvFirst A.v).mulS (A.g i)
    e := fun i j => (((cPInvSecond VB).mulS (PA j)).mulS (PA i)).add
      ((cPInvFirst VB).mulS (A.e i j)) }

def cPScaleTwoOK (V : CQI) : Bool := (CPQI.pack (CQI.scale cTwo V)).toCQI.invOK
def cPScaleTwoPOK (W : CPQI) : Bool := (CPQI.pack (CQI.scale cTwo W.toCQI)).toCQI.invOK
def cPSqFactor (V : CQI) : CPQI := cPInv (CPQI.pack (CQI.scale cTwo V))
def cPSqFactorP (W : CPQI) : CPQI := cPInv (CPQI.pack (CQI.scale cTwo W.toCQI))
def cPSqSecond (V : CQI) (W : CPQI) : CPQI := ((cPSqFactor V).mul (cPSqFactorP W)).neg

def cPSqrtJetS {d : Nat} (w : Fin d → CPInt) (V1 V2 : CQI) (A : CPJet d) : CPJet d :=
  let VB := cVB w A
  let PA : Fin d → CPQI := fun i => cPB w A i
  { v := CPQI.pack V1
    g := fun i => (cPSqFactor V1).mulS (A.g i)
    e := fun i j => (((cPSqSecond V2 VB).mulS (PA j)).mulS (PA i)).add
      ((cPSqFactor V2).mulS (A.e i j)) }

/-! ### Wide `atan` (tag 11) -/

def cAtanCoefP (k : Nat) : CPQI := CPQI.pack (CQI.const ⟨(1 : Int), 2 * k⟩)

def cAtanPolyP (k : Nat) : Nat → CPQI → CPQI
  | 0, _ => ⟨⟨0⟩, ⟨0⟩⟩
  | m + 1, U => (cAtanCoefP k).add ((U.neg).mul (cAtanPolyP (k + 1) m U))

def cAtanLoPoly (s : CPInt) : CPInt :=
  let S : CPQI := ⟨s, s⟩
  (S.mul (cAtanPolyP 0 10 (S.mul S))).lo

def cAtanHiPoly (s : CPInt) : CPInt :=
  let S : CPQI := ⟨s, s⟩
  (S.mul (cAtanPolyP 0 9 (S.mul S))).hi

def cHalfPiLoP : CPInt := ⟨124451306656115542615156257110⟩
def cHalfPiHiP : CPInt := ⟨124451306656115542615552397924⟩

def cRecipPosLo (q : CPInt) : CPInt := ⟨(cPS * cPS / q.n.natAbs : Nat)⟩
def cRecipPosHi (q : CPInt) : CPInt := ⟨((cPS * cPS + q.n.natAbs - 1) / q.n.natAbs : Nat)⟩
def cRecipNegLo (q : CPInt) : CPInt := ⟨(cPS * cPS / (-q.n).natAbs : Nat)⟩
def cRecipNegHi (q : CPInt) : CPInt := ⟨((cPS * cPS + (-q.n).natAbs - 1) / (-q.n).natAbs : Nat)⟩

def cAtanLoB4 (q : CPInt) : CPInt := CPInt.sub (cAtanLoPoly (cRecipNegLo q)) cHalfPiHiP
def cAtanHiB4 (q : CPInt) : CPInt := CPInt.sub (cAtanHiPoly (cRecipNegHi q)) cHalfPiLoP

def cAtanLoPt (q : CPInt) : CPInt :=
  if cOne.le q.toCQR = true then CPInt.sub cHalfPiLoP (cAtanHiPoly (cRecipPosHi q))
  else if cZero.le q.toCQR = true then cAtanLoPoly q
  else if cOne.neg.le q.toCQR = true then (cAtanHiPoly q.neg).neg
  else cAtanLoB4 q

def cAtanHiPt (q : CPInt) : CPInt :=
  if cOne.le q.toCQR = true then CPInt.sub cHalfPiHiP (cAtanLoPoly (cRecipPosLo q))
  else if cZero.le q.toCQR = true then cAtanHiPoly q
  else if cOne.neg.le q.toCQR = true then (cAtanLoPoly q.neg).neg
  else cAtanHiB4 q

def cAtanValuePX (V : CPQI) : CPQI := ⟨cAtanLoPt V.lo, cAtanHiPt V.hi⟩

def cAtanValOK (V : CPQI) : Bool := CPInt.lt cPNegOne V.lo && CPInt.lt V.hi cPOne
def cAtanClassOK (V : CPQI) : Bool := cAtanValOK V || CPInt.lt V.hi cPNegOne || CPInt.lt cPOne V.lo

def cPMulLo (a b : CPInt) : CPInt := ⟨cPFloor (a.n * b.n)⟩
def cPQuotUp (a b : CPInt) : CPInt := ⟨-Int.ediv (-(a.n * (cPS : Int))) b.n⟩
def cPR (V : CPQI) : CPInt := (V.lo.max V.lo.neg).max (V.hi.max V.hi.neg)

def cPSqMinLo (V : CPQI) : CPInt :=
  if V.lo.le cPZero && cPZero.le V.hi then cPZero
  else if cPZero.le V.lo then cPMulLo V.lo V.lo
  else cPMulLo V.hi V.hi

def cPCap2 : CPInt := (CPQI.pack (CQI.const cCap)).hi

def cPWideB (R r2 : CPInt) : CPInt :=
  if R.le cPOne then
    CPInt.min (cPQuotUp (R.add R) (cPMulLo (cPOne.add (cPMulLo R R)) (cPOne.add r2))) cPCap2
  else
    CPInt.min (cPQuotUp cPOne (cPOne.add r2)) cPCap2

def cPCapTight (V : CPQI) : CPQI :=
  let B := cPWideB (cPR V) (cPSqMinLo V)
  ⟨B.neg, B⟩

def cPAtanNativeJetSX {d : Nat} (w : Fin d → CPInt) (A : CPJet d) : CPJet d :=
  let VB := cVB w A
  let PA : Fin d → CPQI := fun i => cPB w A i
  let UFv : CPQI := CPQI.pack (CQI.atanFirstRaw A.v.toCQI)
  let UFb : CPQI := CPQI.pack (CQI.atanFirstRaw VB.toCQI)
  let CT : CPQI := cPCapTight VB
  { v := cAtanValuePX A.v
    g := fun i => UFv.mulS (A.g i)
    e := fun i j => (((CT.mulS (PA j)).mulS (PA i)).add (UFb.mulS (A.e i j))) }

/-! ## 4. The 5 formally-enclosed `2^-96` tag-7 transcendental literals -/

/-- `π / 2`. -/
def litPi2 : CPQI := ⟨⟨124451306656115542615156257110⟩, ⟨124451306656115542615552397924⟩⟩
/-- `sol0`. -/
def litSol0 : CPQI := ⟨⟨43677344954778520580263482021⟩, ⟨43677344987731328789693642903⟩⟩
/-- `const1 * (25/13)`. -/
def litCLy : CPQI := ⟨⟨26736405194934066541048525517⟩, ⟨26736405215105613907633625110⟩⟩
/-- `(1 + const1) * π = π + sol0`. -/
def litOnePlusC1Pi : CPQI := ⟨⟨292579958267009605810575996243⟩, ⟨292579958299962414020798438751⟩⟩
/-- `π / 4` (exact half of `litPi2`, used for Möbius `π/4` shift). -/
def litPi4 : CPQI := ⟨⟨62225653328057771307578128555⟩, ⟨62225653328057771307776198962⟩⟩

def lit7Val : Nat → Option CPQI
  | 0 => some litPi2
  | 1 => some litSol0
  | 2 => some litCLy
  | 3 => some litOnePlusC1Pi
  | 4 => some litPi4
  | _ => none

/-! ## 5. Dimension-independent DAG nodes and fused K2 walker -/

/-- Compact DAG node (tags `0,1,2,3,4,5,6,7,11`). -/
structure CNode where
  op : Nat
  a : Nat
  b : Nat
  p0 : CQR := cZero
  p1 : CQR := cZero
  p2 : CQR := cZero
  p3 : CQR := cZero
  deriving DecidableEq, Repr

/-- Convenience smart constructors for DAG nodes. -/
def nCst (q : CQR) : CNode := ⟨0, 0, 0, q, cZero, cZero, cZero⟩
def nVar (k : Nat) : CNode := ⟨1, k, 0, cZero, cZero, cZero, cZero⟩
def nAdd (a b : Nat) : CNode := ⟨2, a, b, cZero, cZero, cZero, cZero⟩
def nSub (a b : Nat) : CNode := ⟨3, a, b, cZero, cZero, cZero, cZero⟩
def nMul (a b : Nat) : CNode := ⟨4, a, b, cZero, cZero, cZero, cZero⟩
def nInv (a : Nat) : CNode := ⟨5, a, 0, cZero, cZero, cZero, cZero⟩
def nSqrt (a : Nat) (s0 s1 s2 s3 : CQR) : CNode := ⟨6, a, 0, s0, s1, s2, s3⟩
def nLit (k : Nat) : CNode := ⟨7, k, 0, cZero, cZero, cZero, cZero⟩
def nAtan (a : Nat) : CNode := ⟨11, a, 0, cZero, cZero, cZero, cZero⟩

/-- Static admissibility predicate for a single `CNode` (matches `preT11`). -/
def cPreNode (nd : CNode) : Bool :=
  (decide (nd.op ≤ 6) || decide (nd.op = 11) || (decide (nd.op = 7) && decide (nd.a < 5)))

def nthOptC {β : Type} : List β → Nat → Option β
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => nthOptC xs k

def idxGetC {β : Type} (prev : List β) (i : Nat) : Option β :=
  nthOptC prev (prev.length - 1 - i)

def cKidsOK (bound : Nat) (nd : CNode) : Bool :=
  match nd.op with
  | 0 => true
  | 1 => true
  | 7 => true
  | 5 => decide (nd.a < bound)
  | 6 => decide (nd.a < bound)
  | 8 => decide (nd.a < bound)
  | 10 => decide (nd.a < bound)
  | _ => decide (nd.a < bound) && decide (nd.b < bound)

def cWfNeed (nd : CNode) : Bool :=
  match nd.op with
  | 0 => false
  | 1 => false
  | 2 => false
  | 3 => false
  | 4 => false
  | 5 => false
  | 6 => false
  | 7 => false
  | 10 => false
  | _ => true

def cRuleSymK2 {d : Nat} (wp : Fin d → CPInt) (cq : Fin d → CQR) (pre : List (CPJet d)) (nd : CNode) :
    Option (CPJet d) :=
  if nd.op = 11 then
    match idxGetC pre nd.a with
    | some A => if cAtanClassOK A.v then some (cPAtanNativeJetSX wp A) else none
    | none => none
  else if nd.op = 4 then
    match idxGetC pre nd.a, idxGetC pre nd.b with
    | some A, some B =>
      some (if B.constB then cPMulJetK A B
            else if A.constB then cPMulJetK B A
            else cPMulJetS wp A B)
    | _, _ => none
  else if nd.op = 5 then
    match idxGetC pre nd.a with
    | some A =>
      if A.v.toCQI.invOK && (cVB wp A).toCQI.invOK
      then some (cPInvJetS wp A) else none
    | none => none
  else if nd.op = 6 then
    match idxGetC pre nd.a with
    | some A =>
      if CQI.sqrtOK A.v.toCQI ⟨nd.p0, nd.p1⟩ && CQI.sqrtOK (cVB wp A).toCQI ⟨nd.p2, nd.p3⟩
      then
        (if cPScaleTwoOK ⟨nd.p0, nd.p1⟩ && cPScaleTwoOK ⟨nd.p2, nd.p3⟩ && cPScaleTwoPOK (cVB wp A)
         then some (cPSqrtJetS wp ⟨nd.p0, nd.p1⟩ ⟨nd.p2, nd.p3⟩ A) else none)
      else none
    | none => none
  else
    match nd.op with
    | 0 => some (cPConstJet (CPQI.pack (CQI.const nd.p0)))
    | 1 =>
      if h : nd.a < d then
        some { v := CPQI.pack (CQI.const (cq ⟨nd.a, h⟩))
               g := fun m => if m.val = nd.a then ⟨cPOne, cPOne⟩ else cPZeroI
               e := fun _ _ => cPZeroI }
      else none
    | 2 => match idxGetC pre nd.a, idxGetC pre nd.b with
           | some A, some B => some (cPAddJet A B)
           | _, _ => none
    | 3 => match idxGetC pre nd.a, idxGetC pre nd.b with
           | some A, some B => some (cPSubJet A B)
           | _, _ => none
    | 7 => match lit7Val nd.a with
           | some V => some (cPConstJet V)
           | none => none
    | _ => none

def cFuseNodesSymK2 {d : Nat} (wp : Fin d → CPInt) (cq : Fin d → CQR) :
    List CNode → List (CPJet d) → Option (List (CPJet d))
  | [], pre => some pre
  | nd :: rest, pre =>
      if cKidsOK pre.length nd then
        match cRuleSymK2 wp cq pre nd with
        | some R =>
          if cWfNeed nd then
            (if R.wfB then cFuseNodesSymK2 wp cq rest (R :: pre) else none)
          else cFuseNodesSymK2 wp cq rest (R :: pre)
        | none => none
      else none

def cCheckFuseSymK2 {d : Nat} (cq wq : Fin d → CQR) (nodes : List CNode) : Bool :=
  let wp : Fin d → CPInt := fun i => cPackQRup (wq i)
  nodes.all cPreNode &&
  match cFuseNodesSymK2 wp cq nodes [] with
  | some (root :: _) => cSlackOk wp root
  | _ => false

/-! ## 6. Generic `d`-dimensional top-down guillotine cover tree -/

def boxOkC {d : Nat} (lo hi cq wq : Fin d → CQR) : Bool :=
  (List.finRange d).all (fun i =>
    (lo i).le (cq i) && (cq i).le (hi i) &&
    ((cq i).sub (lo i)).le (wq i) && ((hi i).sub (cq i)).le (wq i) &&
    cZero.le (wq i))

/-- Optional sqrt interval enclosure hint `(v1lo, v1hi, v2lo, v2hi)`. -/
structure SqHint where
  s0 : CQR := cZero
  s1 : CQR := cZero
  s2 : CQR := cZero
  s3 : CQR := cZero
  deriving DecidableEq, Repr

/-- Symmetry mode permitted for a cover tree (checked on coordinates 0,1,2). -/
inductive SymMode where
  | none
  | ord12     -- x 0 ≤ x 1
  | ord23     -- x 1 ≤ x 2
  | ord123    -- x 0 ≤ x 1 ∧ x 1 ≤ x 2
  deriving DecidableEq, Repr

def symAllowed (sm : SymMode) (i j : Nat) : Bool :=
  match sm with
  | .none => false
  | .ord12 => (i == 0) && (j == 1)
  | .ord23 => (i == 1) && (j == 2)
  | .ord123 => ((i == 0) && (j == 1)) || ((i == 1) && (j == 2))

/-- Top-down guillotine cover tree in `d` dimensions (stores NO redundant boxes). -/
inductive CTree (d : Nat) where
  | leaf (tag : Nat) (cq wq : List CQR) (sq : SqHint)
  | sym (i j : Fin d)
  | split (axis : Fin d) (mid : CQR) (l r : CTree d)
  deriving DecidableEq, Repr

def listToVec {d : Nat} (l : List CQR) : Fin d → CQR :=
  fun i => match nthOptC l i.val with | some q => q | none => cZero

def updFin {d : Nat} (f : Fin d → CQR) (axis : Fin d) (v : CQR) : Fin d → CQR :=
  fun i => if i = axis then v else f i

def checkTree {d : Nat} (mkDag : Nat → SqHint → List CNode) (sm : SymMode)
    (lo hi : Fin d → CQR) : CTree d → Bool
  | .sym i j => symAllowed sm i.val j.val && (hi j).lt (lo i)
  | .leaf tag cqL wqL sq =>
      let cq := listToVec cqL
      let wq := listToVec wqL
      boxOkC lo hi cq wq && cCheckFuseSymK2 cq wq (mkDag tag sq)
  | .split axis mid l r =>
      checkTree mkDag sm lo (updFin hi axis mid) l &&
      checkTree mkDag sm (updFin lo axis mid) hi r

/-! ## 7. Modular relative-offset DAG builders (shared across all 18 debts) -/

/-- Dihedral `atan` reduction mode. -/
inductive DihMode where
  | plain
  | mobiusPos   -- `π/2 + π/4 + atan((-d4 - denom) / (-d4 + denom))`
  | mobiusNeg   -- `π/2 - π/4 + atan((-d4 + denom) / (denom + d4))`
  deriving DecidableEq, Repr

/-- Push `c0 + c1*x0 + c2*x1 + c3*x2` given variable indices `v0, v1, v2` (11 nodes; head at `off + 10`). -/
def pushAff3 (off v0 v1 v2 : Nat) (c0 c1 c2 c3 : CQR) : List CNode :=
  [ nCst c0,                     -- off + 0
    nCst c1,                     -- off + 1
    nMul (off + 1) v0,           -- off + 2: c1*x0
    nAdd (off + 0) (off + 2),    -- off + 3: c0 + c1*x0
    nCst c2,                     -- off + 4
    nMul (off + 4) v1,           -- off + 5: c2*x1
    nAdd (off + 3) (off + 5),    -- off + 6
    nCst c3,                     -- off + 7
    nMul (off + 7) v2,           -- off + 8: c3*x2
    nAdd (off + 6) (off + 8) ]   -- off + 9 (10 nodes total; head at off + 9)

/-- Push `delta_x(x1,x2,x3,x4,x5,x6)` (35 nodes; head at `off + 34`). -/
def pushDelta (off x1 x2 x3 x4 x5 x6 : Nat) : List CNode :=
  [ nMul x1 x4,                  -- off + 0: x1*x4
    nAdd x2 x3,                  -- off + 1: x2+x3
    nSub (off + 1) x1,           -- off + 2: x2+x3-x1
    nAdd (off + 2) x5,           -- off + 3
    nAdd (off + 3) x6,           -- off + 4
    nSub (off + 4) x4,           -- off + 5: x2+x3-x1+x5+x6-x4
    nMul (off + 0) (off + 5),    -- off + 6: T1
    nMul x2 x5,                  -- off + 7: x2*x5
    nAdd x1 x3,                  -- off + 8
    nSub (off + 8) x2,           -- off + 9
    nAdd (off + 9) x4,           -- off + 10
    nAdd (off + 10) x6,          -- off + 11
    nSub (off + 11) x5,          -- off + 12
    nMul (off + 7) (off + 12),   -- off + 13: T2
    nAdd (off + 6) (off + 13),   -- off + 14: T1+T2
    nMul x3 x6,                  -- off + 15: x3*x6
    nAdd x1 x2,                  -- off + 16
    nSub (off + 16) x3,          -- off + 17
    nAdd (off + 17) x4,          -- off + 18
    nAdd (off + 18) x5,          -- off + 19
    nSub (off + 19) x6,          -- off + 20
    nMul (off + 15) (off + 20),  -- off + 21: T3
    nAdd (off + 14) (off + 21),  -- off + 22: T1+T2+T3
    nMul x2 x3,                  -- off + 23
    nMul (off + 23) x4,          -- off + 24: x2*x3*x4
    nSub (off + 22) (off + 24),  -- off + 25
    nMul x1 x3,                  -- off + 26
    nMul (off + 26) x5,          -- off + 27: x1*x3*x5
    nSub (off + 25) (off + 27),  -- off + 28
    nMul x1 x2,                  -- off + 29
    nMul (off + 29) x6,          -- off + 30: x1*x2*x6
    nSub (off + 28) (off + 30),  -- off + 31
    nMul x4 x5,                  -- off + 32
    nMul (off + 32) x6,          -- off + 33: x4*x5*x6
    nSub (off + 31) (off + 33) ] -- off + 34: delta (35 nodes)

/-- Push `delta_x4(a1,a2,a3,a4,a5,a6)` (17 nodes; head at `off + 16`). -/
def pushD4 (off a1 a2 a3 a4 a5 a6 : Nat) : List CNode :=
  [ nAdd a2 a3,                  -- off + 0
    nSub (off + 0) a1,           -- off + 1
    nAdd (off + 1) a5,           -- off + 2
    nAdd (off + 2) a6,           -- off + 3
    nCst cTwo,                   -- off + 4
    nMul (off + 4) a4,           -- off + 5: 2*a4
    nSub (off + 3) (off + 5),    -- off + 6
    nMul a1 (off + 6),           -- off + 7
    nMul a2 a5,                  -- off + 8
    nAdd (off + 7) (off + 8),    -- off + 9
    nMul a3 a6,                  -- off + 10
    nAdd (off + 9) (off + 10),   -- off + 11
    nMul a2 a3,                  -- off + 12
    nSub (off + 11) (off + 12),  -- off + 13
    nMul a5 a6,                  -- off + 14
    nSub (off + 13) (off + 14) ] -- off + 15: d4 (16 nodes)

/-- Push `rho(y) = 1 + litCLy * (y - 2)` (6 nodes; head at `off + 5`). -/
def pushRho (off y : Nat) : List CNode :=
  [ nCst cTwo,                   -- off + 0: 2
    nSub y (off + 0),            -- off + 1: y - 2
    nLit 2,                      -- off + 2: litCLy
    nMul (off + 2) (off + 1),    -- off + 3: litCLy*(y-2)
    nCst cOne,                   -- off + 4: 1
    nAdd (off + 4) (off + 3) ]   -- off + 5: rho(y) (6 nodes)

/-- Push `dih(d4, y, sD)` using plain or Möbius `π/4` shift (12 nodes in all modes; head at `off + 11`). -/
def pushDih (off d4 y sD : Nat) (mode : DihMode) : List CNode :=
  match mode with
  | .plain =>
    [ nCst cTwo,                 -- off + 0: 2
      nMul y sD,                 -- off + 1: y*sD
      nMul (off + 0) (off + 1),  -- off + 2: denom = 2*y*sD
      nCst cZero,                -- off + 3: 0
      nSub (off + 3) d4,         -- off + 4: -d4
      nInv (off + 2),            -- off + 5: 1/denom
      nMul (off + 4) (off + 5),  -- off + 6: -d4/denom
      nAtan (off + 6),           -- off + 7: atan(-d4/denom)
      nLit 0,                    -- off + 8: pi/2
      nAdd (off + 8) (off + 7) ] -- off + 9: dih (10 nodes)
  | .mobiusPos =>
    [ nCst cTwo,                 -- off + 0: 2
      nMul y sD,                 -- off + 1: y*sD
      nMul (off + 0) (off + 1),  -- off + 2: denom
      nCst cZero,                -- off + 3: 0
      nSub (off + 3) d4,         -- off + 4: neg_d4 = -d4
      nSub (off + 4) (off + 2),  -- off + 5: -d4 - denom
      nAdd (off + 4) (off + 2),  -- off + 6: -d4 + denom
      nInv (off + 6),            -- off + 7: 1/(-d4 + denom)
      nMul (off + 5) (off + 7),  -- off + 8: (-d4 - denom)/(-d4 + denom)
      nAtan (off + 8),           -- off + 9: atan(...)
      nLit 0,                    -- off + 10: pi/2
      nLit 4,                    -- off + 11: pi/4
      nAdd (off + 10) (off + 11),-- off + 12: 3pi/4
      nAdd (off + 12) (off + 9) ]-- off + 13: dih (14 nodes)
  | .mobiusNeg =>
    [ nCst cTwo,                 -- off + 0: 2
      nMul y sD,                 -- off + 1: y*sD
      nMul (off + 0) (off + 1),  -- off + 2: denom
      nCst cZero,                -- off + 3: 0
      nSub (off + 3) d4,         -- off + 4: neg_d4 = -d4
      nAdd (off + 4) (off + 2),  -- off + 5: -d4 + denom
      nAdd (off + 2) d4,         -- off + 6: denom + d4
      nInv (off + 6),            -- off + 7: 1/(denom + d4)
      nMul (off + 5) (off + 7),  -- off + 8: (-d4 + denom)/(denom + d4)
      nAtan (off + 8),           -- off + 9: atan(...)
      nLit 0,                    -- off + 10: pi/2
      nLit 4,                    -- off + 11: pi/4
      nSub (off + 10) (off + 11),-- off + 12: pi/4
      nAdd (off + 12) (off + 9) ]-- off + 13: dih (14 nodes)

def pushDihLen : DihMode → Nat
  | .plain => 10
  | .mobiusPos => 14
  | .mobiusNeg => 14

/-- Push `taum(y1..y6)` given already-pushed indices `y1..y3`, `x1..x6`, and `sD = sqrt(delta)`. -/
def pushTaumFromSD (off y1 y2 y3 x1 x2 x3 x4 x5 x6 sD : Nat)
    (m1 m2 m3 : DihMode) : List CNode :=
  let d4_1_nodes := pushD4 off x1 x2 x3 x4 x5 x6
  let iD4_1 := off + 15
  let o1 := off + 16
  let d4_2_nodes := pushD4 o1 x2 x3 x1 x5 x6 x4
  let iD4_2 := o1 + 15
  let o2 := o1 + 16
  let d4_3_nodes := pushD4 o2 x3 x1 x2 x6 x4 x5
  let iD4_3 := o2 + 15
  let o3 := o2 + 16
  let r1_nodes := pushRho o3 y1
  let iR1 := o3 + 5
  let o4 := o3 + 6
  let r2_nodes := pushRho o4 y2
  let iR2 := o4 + 5
  let o5 := o4 + 6
  let r3_nodes := pushRho o5 y3
  let iR3 := o5 + 5
  let o6 := o5 + 6
  let h1_nodes := pushDih o6 iD4_1 y1 sD m1
  let iH1 := o6 + pushDihLen m1 - 1
  let o7 := o6 + pushDihLen m1
  let h2_nodes := pushDih o7 iD4_2 y2 sD m2
  let iH2 := o7 + pushDihLen m2 - 1
  let o8 := o7 + pushDihLen m2
  let h3_nodes := pushDih o8 iD4_3 y3 sD m3
  let iH3 := o8 + pushDihLen m3 - 1
  let o9 := o8 + pushDihLen m3
  let tail :=
    [ nMul iR1 iH1,          -- o9 + 0
      nMul iR2 iH2,          -- o9 + 1
      nAdd (o9 + 0) (o9 + 1),-- o9 + 2
      nMul iR3 iH3,          -- o9 + 3
      nAdd (o9 + 2) (o9 + 3),-- o9 + 4
      nLit 3,                -- o9 + 5: (1 + const1)*pi
      nSub (o9 + 4) (o9 + 5) ]-- o9 + 6: taum
  d4_1_nodes ++ d4_2_nodes ++ d4_3_nodes ++ r1_nodes ++ r2_nodes ++ r3_nodes ++
    h1_nodes ++ h2_nodes ++ h3_nodes ++ tail

def pushTaumLen (m1 m2 m3 : DihMode) : Nat :=
  16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 + 7

/-! ### Family 1: Parameterized 3D `Taum` + affine linear form (covers 14 of 18 debts) -/

structure Aff3 where
  c0 : CQR
  c1 : CQR
  c2 : CQR
  c3 : CQR
  deriving DecidableEq, Repr

def Aff3.const (q : CQR) : Aff3 := ⟨q, cZero, cZero, cZero⟩

structure Taum3DParams where
  y4 : Aff3
  y5 : Aff3
  y6 : Aff3
  lin : Aff3       -- proves `taum + lin(y1,y2,y3) > 0`
  m1 : DihMode := .plain
  m2 : DihMode := .plain
  m3 : DihMode := .plain
  deriving DecidableEq, Repr

def mkTaum3DDag (p : Taum3DParams) (sq : SqHint) : List CNode :=
  let pre :=
    [ nVar 0, nVar 1, nVar 2 ] ++                              -- 0,1,2: y1,y2,y3
    pushAff3 3  0 1 2 p.y4.c0 p.y4.c1 p.y4.c2 p.y4.c3 ++       -- 12: y4
    pushAff3 13 0 1 2 p.y5.c0 p.y5.c1 p.y5.c2 p.y5.c3 ++       -- 22: y5
    pushAff3 23 0 1 2 p.y6.c0 p.y6.c1 p.y6.c2 p.y6.c3 ++       -- 32: y6
    [ nMul 0 0, nMul 1 1, nMul 2 2,                            -- 33,34,35: x1,x2,x3
      nMul 12 12, nMul 22 22, nMul 32 32 ] ++                  -- 36,37,38: x4,x5,x6
    pushDelta 39 33 34 35 36 37 38 ++                          -- 73: delta
    [ nSqrt 73 sq.s0 sq.s1 sq.s2 sq.s3 ]                       -- 74: sD
  let tm := pushTaumFromSD 75 0 1 2 33 34 35 36 37 38 74 p.m1 p.m2 p.m3
  let iTm := 75 + pushTaumLen p.m1 p.m2 p.m3 - 1
  let oL := 75 + pushTaumLen p.m1 p.m2 p.m3
  let lin := pushAff3 oL 0 1 2 p.lin.c0 p.lin.c1 p.lin.c2 p.lin.c3
  let iLin := oL + 9
  pre ++ tm ++ lin ++ [ nAdd iTm iLin ]

/-! ### Family 2a: 4D `5405130650` (`y4` free, `y5=2.52, y6=2`, `taum + c4*y4 - th > 0`) -/

def mk5405Dag4D (y5c y6c c4 th : CQR) (m1 m2 m3 : DihMode) (sq : SqHint) : List CNode :=
  let pre :=
    [ nVar 0, nVar 1, nVar 2, nVar 3,                          -- 0..3: y1..y4
      nCst y5c, nCst y6c,                                      -- 4,5: y5,y6
      nMul 0 0, nMul 1 1, nMul 2 2,                            -- 6,7,8: x1,x2,x3
      nMul 3 3, nMul 4 4, nMul 5 5 ] ++                        -- 9,10,11: x4,x5,x6
    pushDelta 12 6 7 8 9 10 11 ++                              -- 46: delta
    [ nSqrt 46 sq.s0 sq.s1 sq.s2 sq.s3 ]                       -- 47: sD
  let tm := pushTaumFromSD 48 0 1 2 6 7 8 9 10 11 47 m1 m2 m3
  let iTm := 48 + pushTaumLen m1 m2 m3 - 1
  let oE := 48 + pushTaumLen m1 m2 m3
  pre ++ tm ++ [ nCst c4, nMul oE 3, nAdd iTm (oE + 1), nCst th, nSub (oE + 2) (oE + 3) ]

/-! ### Family 2b: 4D Sheared `2314572187` (`y4 = 3.01 + t * (U4 - 3.01)`, disjuncts: `80 - delta > 0` | `taum - taud > 0`) -/

def push2314Prefix4D : List CNode :=
  -- 0..3: y1, y2, y3, t
  -- U4 = 3.34 - 0.62*(y1-2) + 0.54*(y2+y3-4) = 2.42 - 0.62*y1 + 0.54*y2 + 0.54*y3
  -- U4 - 3.01 = -0.59 - 0.62*y1 + 0.54*y2 + 0.54*y3
  [ nVar 0, nVar 1, nVar 2, nVar 3 ] ++                                -- 0..3
  pushAff3 4 0 1 2 ⟨-59, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩ ++            -- 13: U4 - 3.01
  [ nMul 3 13,                                                         -- 14: t*(U4-3.01)
    nCst ⟨301, 99⟩,                                                    -- 15: 3.01
    nAdd 15 14,                                                        -- 16: y4
    nMul 0 0, nMul 1 1, nMul 2 2, nMul 16 16,                          -- 17..20: x1..x4
    nCst ⟨4, 0⟩ ] ++                                                   -- 21: x5=x6=4
  pushDelta 22 17 18 19 20 21 21                                       -- 56: delta (57 nodes total)

def mk2314Dag4D (tag : Nat) (sq : SqHint) : List CNode :=
  match tag with
  | 0 => push2314Prefix4D ++ [ nCst ⟨80, 0⟩, nSub 57 56 ]             -- 80 - delta > 0
  | _ =>
    let pre := push2314Prefix4D ++ [ nSqrt 56 sq.s0 sq.s1 sq.s2 sq.s3 ] -- 57: sD
    let tm := pushTaumFromSD 58 0 1 2 17 18 19 20 21 21 57 .mobiusPos .mobiusNeg .mobiusNeg
    let iTm := 58 + pushTaumLen .mobiusPos .mobiusNeg .mobiusNeg - 1   -- 58 + 115 - 1 = 172
    let o := 58 + pushTaumLen .mobiusPos .mobiusNeg .mobiusNeg         -- 173
    -- ft = sol0 * (25/13) * (y1 - 2.52)
    -- mu = 0.012 + 0.07*(2.52 - y1) + 0.01*(5.04 - y2 - y3)
    --    = 0.2388 - 0.07*y1 - 0.01*y2 - 0.01*y3
    let tail :=
      [ nLit 1,                        -- o + 0: sol0
        nCst ⟨25, 12⟩,                 -- o + 1: 25/13
        nMul (o + 0) (o + 1),          -- o + 2: sol0*(25/13)
        nCst ⟨252, 99⟩,                -- o + 3: 2.52
        nSub 0 (o + 3),                -- o + 4: y1 - 2.52
        nMul (o + 2) (o + 4) ] ++      -- o + 5: ft
      pushAff3 (o + 6) 0 1 2 ⟨2388, 9999⟩ ⟨-7, 99⟩ ⟨-1, 99⟩ ⟨-1, 99⟩ ++ -- o + 15: mu
      [ nMul 57 (o + 15),              -- o + 16: sD * mu
        nAdd (o + 5) (o + 16),         -- o + 17: taud = ft + sD*mu
        nSub iTm (o + 17) ]            -- o + 18: taum - taud
    pre ++ tm ++ tail

/-! ### Family 3: Batch A2a `Pade1` (0-`atan`, 0-`sqrt`) + Pure-Poly `d(Pade1)/dx4 > 0` -/

/-- Push `Pade1(y1,y2,y3,y4) - rhs(y1,y2,y3)` given `y1..y3`, `x1..x4`, `c4=4`, `delta` (0-atan, 0-sqrt!). -/
def pushPade1MinusRhs (off y1 y2 y3 x1 x2 x3 x4 c4 iDelta : Nat) (rhs : Aff3) : List CNode :=
  let d4_1_n := pushD4 off x1 x2 x3 x4 c4 c4
  let iD4_1 := off + 15
  let o1 := off + 16
  let d4_2_n := pushD4 o1 x2 x3 x1 c4 c4 x4
  let iD4_2 := o1 + 15
  let o2 := o1 + 16
  let d4_3_n := pushD4 o2 x3 x1 x2 c4 x4 c4
  let iD4_3 := o2 + 15
  let o3 := o2 + 16
  let r1_n := pushRho o3 y1
  let iR1 := o3 + 5
  let o4 := o3 + 6
  let r2_n := pushRho o4 y2
  let iR2 := o4 + 5
  let o5 := o4 + 6
  let r3_n := pushRho o5 y3
  let iR3 := o5 + 5
  let o := o5 + 6
  -- t1 = rho1 * (2*y1) * (15*d4_1^2 + 16*x1*delta) / (d4_1 * (15*d4_1^2 + 36*x1*delta))
  -- t2 = rho2 * (6*y2*d4_2) / (3*d4_2^2 + 4*x2*delta)
  -- t3 = rho3 * (6*y3*d4_3) / (3*d4_3^2 + 4*x3*delta)
  let body :=
    [ nCst cTwo,                       -- o + 0: 2
      nMul (o + 0) y1,                 -- o + 1: 2*y1
      nMul iR1 (o + 1),                -- o + 2: rho1*2*y1
      nMul iD4_1 iD4_1,                -- o + 3: d4_1^2
      nCst ⟨15, 0⟩,                    -- o + 4: 15
      nMul (o + 4) (o + 3),            -- o + 5: 15*d4_1^2
      nMul x1 iDelta,                  -- o + 6: x1*delta
      nCst ⟨16, 0⟩,                    -- o + 7: 16
      nMul (o + 7) (o + 6),            -- o + 8: 16*x1*delta
      nAdd (o + 5) (o + 8),            -- o + 9: 15*d4_1^2 + 16*x1*delta
      nCst ⟨36, 0⟩,                    -- o + 10: 36
      nMul (o + 10) (o + 6),           -- o + 11: 36*x1*delta
      nAdd (o + 5) (o + 11),           -- o + 12: Q1 = 15*d4_1^2 + 36*x1*delta
      nMul iD4_1 (o + 12),             -- o + 13: d4_1*Q1
      nInv (o + 13),                   -- o + 14: 1/(d4_1*Q1)
      nMul (o + 9) (o + 14),           -- o + 15
      nMul (o + 2) (o + 15),           -- o + 16: t1
      nCst ⟨6, 0⟩,                     -- o + 17: 6
      nMul y2 iD4_2,                   -- o + 18: y2*d4_2
      nMul (o + 17) (o + 18),          -- o + 19: 6*y2*d4_2
      nMul iR2 (o + 19),               -- o + 20: rho2*6*y2*d4_2
      nCst ⟨3, 0⟩,                     -- o + 21: 3
      nMul iD4_2 iD4_2,                -- o + 22: d4_2^2
      nMul (o + 21) (o + 22),          -- o + 23: 3*d4_2^2
      nMul x2 iDelta,                  -- o + 24: x2*delta
      nMul c4 (o + 24),                -- o + 25: 4*x2*delta
      nAdd (o + 23) (o + 25),          -- o + 26: D2
      nInv (o + 26),                   -- o + 27: 1/D2
      nMul (o + 20) (o + 27),          -- o + 28: t2
      nMul y3 iD4_3,                   -- o + 29: y3*d4_3
      nMul (o + 17) (o + 29),          -- o + 30: 6*y3*d4_3
      nMul iR3 (o + 30),               -- o + 31: rho3*6*y3*d4_3
      nMul iD4_3 iD4_3,                -- o + 32: d4_3^2
      nMul (o + 21) (o + 32),          -- o + 33: 3*d4_3^2
      nMul x3 iDelta,                  -- o + 34: x3*delta
      nMul c4 (o + 34),                -- o + 35: 4*x3*delta
      nAdd (o + 33) (o + 35),          -- o + 36: D3
      nInv (o + 36),                   -- o + 37: 1/D3
      nMul (o + 31) (o + 37),          -- o + 38: t3
      nAdd (o + 16) (o + 28),          -- o + 39: t1 + t2
      nAdd (o + 39) (o + 38) ] ++      -- o + 40: t1 + t2 + t3
    pushAff3 (o + 41) y1 y2 y3 rhs.c0 rhs.c1 rhs.c2 rhs.c3 ++ -- o + 50: rhs
    [ nSub (o + 40) (o + 50) ]         -- o + 51: Pade1 - rhs
  d4_1_n ++ d4_2_n ++ d4_3_n ++ r1_n ++ r2_n ++ r3_n ++ body

/-- 3D Pade1 DAG with optional disjunctive delta pruner (`tag=0`: main, `tag=1`: `-delta>0`, `tag=2`: `delta-80>0`). -/
def mkPade1Dag3D (y4a rhs : Aff3) (tag : Nat) (_sq : SqHint) : List CNode :=
  let pre :=
    [ nVar 0, nVar 1, nVar 2 ] ++                                       -- 0,1,2: y1,y2,y3
    pushAff3 3 0 1 2 y4a.c0 y4a.c1 y4a.c2 y4a.c3 ++                     -- 12: y4
    [ nMul 0 0, nMul 1 1, nMul 2 2, nMul 12 12, nCst ⟨4, 0⟩ ] ++        -- 13..17: x1..x4, c4
    pushDelta 18 13 14 15 16 17 17                                      -- 52: delta (53 nodes)
  match tag with
  | 0 => pre ++ pushPade1MinusRhs 53 0 1 2 13 14 15 16 17 52 rhs
  | 1 => pre ++ [ nCst cZero, nSub 53 52 ]                              -- -delta > 0
  | _ => pre ++ [ nCst ⟨80, 0⟩, nSub 52 53 ]                            -- delta - 80 > 0

/-- 4D Sheared prefix for `7796879304` `d(Pade1)/dx4 > 0` (`y4 = L4(y1,y2,y3) + s`). -/
def push7796ShearPrefix4D : List CNode :=
  -- L4 = 3.16 - 0.62*(y1-2) + 0.54*(y2+y3-4) = 2.24 - 0.62*y1 + 0.54*y2 + 0.54*y3
  [ nVar 0, nVar 1, nVar 2, nVar 3 ] ++                                 -- 0..3: y1,y2,y3,s
  pushAff3 4 0 1 2 ⟨224, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩ ++             -- 13: L4
  [ nAdd 13 3,                                                          -- 14: y4 = L4 + s
    nMul 0 0, nMul 1 1, nMul 2 2, nMul 14 14, nCst ⟨4, 0⟩ ] ++          -- 15..19: x1..x4, c4
  pushDelta 20 15 16 17 18 19 19                                        -- 54: delta (55 nodes)

/-- 4D Pure-Poly `dt1 - 0.002*(y1-2) > 0.002` (tag 0=main, 1=`3.01-y4>0`, 2=`-delta>0`, 3=`delta-80>0`). -/
def mk7796Poly1Dag4D (tag : Nat) (_sq : SqHint) : List CNode :=
  let pre := push7796ShearPrefix4D
  match tag with
  | 1 => pre ++ [ nCst ⟨301, 99⟩, nSub 55 14 ]                          -- 3.01 - y4 > 0
  | 2 => pre ++ [ nCst cZero, nSub 55 54 ]                              -- -delta > 0
  | 3 => pre ++ [ nCst ⟨80, 0⟩, nSub 54 55 ]                            -- delta - 80 > 0
  | _ =>
    let d4_1_n := pushD4 55 15 16 17 18 19 19                           -- 70: d4_1
    let r1_n := pushRho 71 0                                            -- 76: rho1
    -- 77+:
    let body :=
      [ nMul 70 70,                   -- 77: d4_1^2
        nMul 15 54,                   -- 78: x1*delta
        nCst ⟨15, 0⟩,                 -- 79: 15
        nMul 79 77,                   -- 80: 15*d4_1^2
        nCst ⟨36, 0⟩,                 -- 81: 36
        nMul 81 78,                   -- 82: 36*x1*delta
        nAdd 80 82,                   -- 83: Q1
        nMul 77 77,                   -- 84: d4_1^4
        nCst ⟨75, 0⟩,                 -- 85: 75
        nMul 85 84,                   -- 86: 75*d4_1^4
        nMul 78 77,                   -- 87: x1*delta*d4_1^2
        nCst ⟨180, 0⟩,                -- 88: 180
        nMul 88 87,                   -- 89: 180*x1*delta*d4_1^2
        nAdd 86 89,                   -- 90
        nMul 78 78,                   -- 91: (x1*delta)^2
        nCst ⟨576, 0⟩,                -- 92: 576
        nMul 92 91,                   -- 93: 576*(x1*delta)^2
        nAdd 90 93,                   -- 94: num1
        nMul 0 15,                    -- 95: y1*x1
        nMul 19 95,                   -- 96: 4*y1*x1
        nMul 76 96,                   -- 97: rho1*4*y1*x1
        nMul 97 94,                   -- 98: LHS = rho1*4*y1*x1*num1
        nMul 83 83,                   -- 99: Q1^2
        nMul 77 99,                   -- 100: d4_1^2*Q1^2
        nCst cTwo,                    -- 101: 2
        nSub 0 101,                   -- 102: y1 - 2
        nCst ⟨2, 999⟩,                -- 103: 0.002
        nMul 103 102,                 -- 104: 0.002*(y1-2)
        nAdd 103 104,                 -- 105: 0.002 + 0.002*(y1-2)
        nMul 105 100,                 -- 106: RHS
        nSub 98 106 ]                 -- 107: LHS - RHS
    pre ++ d4_1_n ++ r1_n ++ body

/-- 4D Pure-Poly `dt2 + 0.001*(y1-2) + 0.0005*(y2-y3) + 0.001 > 0` (tag 0=main, 1..3=pruners). -/
def mk7796Poly2Dag4D (tag : Nat) (_sq : SqHint) : List CNode :=
  let pre := push7796ShearPrefix4D
  match tag with
  | 1 => pre ++ [ nCst ⟨301, 99⟩, nSub 55 14 ]
  | 2 => pre ++ [ nCst cZero, nSub 55 54 ]
  | 3 => pre ++ [ nCst ⟨80, 0⟩, nSub 54 55 ]
  | _ =>
    let d4_1_n := pushD4 55 15 16 17 18 19 19                           -- 70: d4_1
    let d4_2_n := pushD4 71 16 17 15 19 19 18                           -- 86: d4_2
    let r2_n := pushRho 87 1                                            -- 92: rho2
    -- 93+:
    let body :=
      [ nAdd 15 16,                   -- 93: x1+x2
        nSub 93 19,                   -- 94: c2v = x1+x2-4
        nMul 86 86,                   -- 95: d4_2^2
        nCst ⟨3, 0⟩,                  -- 96: 3
        nMul 96 95,                   -- 97: 3*d4_2^2
        nMul 16 54,                   -- 98: x2*delta
        nMul 19 98,                   -- 99: 4*x2*delta
        nAdd 97 99,                   -- 100: D2 = 3*d4_2^2 + 4*x2*delta
        nSub 99 97,                   -- 101: 4*x2*delta - 3*d4_2^2
        nMul 94 101,                  -- 102: c2v*(4*x2*delta - 3*d4_2^2)
        nMul 86 70,                   -- 103: d4_2*d4_1
        nMul 16 103,                  -- 104: x2*d4_2*d4_1
        nMul 19 104,                  -- 105: 4*x2*d4_2*d4_1
        nSub 102 105,                 -- 106: inner
        nCst ⟨6, 0⟩,                  -- 107: 6
        nMul 107 1,                   -- 108: 6*y2
        nMul 92 108,                  -- 109: rho2*6*y2
        nMul 109 106,                 -- 110: num_dt2
        nMul 100 100,                 -- 111: D2^2
        nCst cTwo,                    -- 112: 2
        nSub 0 112,                   -- 113: y1 - 2
        nCst ⟨1, 999⟩,                -- 114: 0.001
        nMul 114 113,                 -- 115: 0.001*(y1-2)
        nAdd 114 115,                 -- 116: 0.001 + 0.001*(y1-2)
        nSub 1 2,                     -- 117: y2 - y3
        nCst ⟨5, 9999⟩,               -- 118: 0.0005
        nMul 118 117,                 -- 119: 0.0005*(y2-y3)
        nAdd 116 119,                 -- 120: shift
        nMul 120 111,                 -- 121: shift*D2^2
        nAdd 110 121 ]                -- 122: num_dt2 + shift*D2^2
    pre ++ d4_1_n ++ d4_2_n ++ r2_n ++ body

end Kepler.Nli.T11Direct.K2Core
