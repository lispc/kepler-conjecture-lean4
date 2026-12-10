/-
Kepler.Nli.Has140.Has140Core — lane `t11-has140-w0-w1` (2026-12-10).

Strictly ZERO-Mathlib (`Init` only) pure-kernel 3D packed-K2 interval/Taylor
certificate checker and parameterized DAG builder for ALL 19 `T11-nonhas1` debts.

Design:
- Mirrors `Kepler.Text.TaylorCert.PackedFuseSymK2.pCheckFuseSymK2` formula-for-formula
  using pure `Int`/`Nat`/`Bool`/`Fin 3`/`List` primitives (ZERO `Mathlib`, ZERO `ℚ`,
  ZERO `ℝ`, ZERO `LocalAuto*`/`SphereKit`).
- Batched leaf certificate files (`Cert444.lean` and W1–W3 `Cert*.lean`) import ONLY
  this module, achieving ~0.15 s startup and < 200 MB Peak RSS.
- `Has140Align.lean` proves exact structural equivalence with `PackedFuseSymK2` +
  universal `Fold` alignment for symbolic `StripParams`, yielding ONE `stripCover_sound`
  theorem shared across all 19 debts.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; pure `Init` only.
-/

set_option autoImplicit false

namespace Kepler.Nli.Has140.Core

/-! ## 1. Exact offset-denominator rationals `CQR` and intervals `CQI` (mirrors `Wt0Jet.QR/QI`) -/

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

/-! ## 2. Packed `2^-96` fixed-point arithmetic (mirrors `PackedArith`/`PackedOps`/`PackedMulS`) -/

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

/-! ## 3. Packed 3D Taylor jets & K2 rules (tags `0,1,2,3,4,5,6,7,11`) -/

/-- Packed 3D jet. Mirrors `Packed.PJet 3`. -/
structure CPJet3 where
  v : CPQI
  g : Fin 3 → CPQI
  e : Fin 3 → Fin 3 → CPQI

namespace CPJet3

def eL (X : CPJet3) (i j : Fin 3) : CPQI :=
  if j ≤ i then X.e i j else X.e j i

def wfB (X : CPJet3) : Bool :=
  X.v.lo.le X.v.hi &&
  (List.finRange 3).all (fun i => (X.g i).lo.le (X.g i).hi) &&
  (List.finRange 3).all (fun i => (List.finRange 3).all (fun j => (X.e i j).lo.le (X.e i j).hi))

def constB (X : CPJet3) : Bool :=
  ((List.finRange 3).all (fun i => CPQI.zeroB (X.g i))) &&
  ((List.finRange 3).all (fun i => (List.finRange 3).all (fun j => CPQI.zeroB (X.e i j))))

end CPJet3

def cSum2 (w : Fin 3 → CPInt) (X : CPJet3) : CPInt :=
  (List.finRange 3).foldl (fun acc i => acc.add ((w i).mulUp (CPQI.iabsUp (X.g i)))) ⟨0⟩

def cErr (w : Fin 3 → CPInt) (X : CPJet3) : CPInt :=
  (List.finRange 3).foldl (fun acc i =>
    acc.add ((w i).mulUp ((List.finRange 3).foldl
      (fun racc j => racc.add ((w j).mulUp (CPQI.iabsUp (X.eL i j)))) ⟨0⟩))) ⟨0⟩

def cInfl (w : Fin 3 → CPInt) (X : CPJet3) : CPInt :=
  (cSum2 w X).add ((cErr w X).halfUp)

def cVB (w : Fin 3 → CPInt) (X : CPJet3) : CPQI :=
  ⟨X.v.lo.sub (cInfl w X), X.v.hi.add (cInfl w X)⟩

def cPB (w : Fin 3 → CPInt) (X : CPJet3) (i : Fin 3) : CPQI :=
  let s : CPInt := (List.finRange 3).foldl
    (fun acc k => acc.add ((w k).mulUp (CPQI.iabsUp (X.eL i k)))) ⟨0⟩
  ⟨(X.g i).lo.sub s, (X.g i).hi.add s⟩

def cSlackOk (w : Fin 3 → CPInt) (X : CPJet3) : Bool :=
  (cInfl w X).lt X.v.lo

def cPZeroI : CPQI := ⟨⟨0⟩, ⟨0⟩⟩

def cPConstJet (V : CPQI) : CPJet3 :=
  ⟨V, fun _ => cPZeroI, fun _ _ => cPZeroI⟩

def cPAddJet (A B : CPJet3) : CPJet3 :=
  ⟨A.v.add B.v, fun i => (A.g i).add (B.g i), fun i j => (A.e i j).add (B.e i j)⟩

def cPSubJet (A B : CPJet3) : CPJet3 :=
  ⟨A.v.sub B.v, fun i => (A.g i).sub (B.g i), fun i j => (A.e i j).sub (B.e i j)⟩

def cPMulJetK (A B : CPJet3) : CPJet3 :=
  { v := A.v.mulS B.v
    g := fun i => B.v.mulS (A.g i)
    e := fun i j => if j ≤ i then B.v.mulS (A.e i j) else B.v.mulS (A.e j i) }

def cPMulJetS (w : Fin 3 → CPInt) (A B : CPJet3) : CPJet3 :=
  let VA := cVB w A
  let VB := cVB w B
  let PA : Fin 3 → CPQI := fun i => cPB w A i
  let PB : Fin 3 → CPQI := fun i => cPB w B i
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

def cPInvJetS (w : Fin 3 → CPInt) (A : CPJet3) : CPJet3 :=
  let VB := cVB w A
  let PA : Fin 3 → CPQI := fun i => cPB w A i
  { v := cPInv A.v
    g := fun i => (cPInvFirst A.v).mulS (A.g i)
    e := fun i j => (((cPInvSecond VB).mulS (PA j)).mulS (PA i)).add
      ((cPInvFirst VB).mulS (A.e i j)) }

def cPScaleTwoOK (V : CQI) : Bool := (CPQI.pack (CQI.scale cTwo V)).toCQI.invOK
def cPScaleTwoPOK (W : CPQI) : Bool := (CPQI.pack (CQI.scale cTwo W.toCQI)).toCQI.invOK
def cPSqFactor (V : CQI) : CPQI := cPInv (CPQI.pack (CQI.scale cTwo V))
def cPSqFactorP (W : CPQI) : CPQI := cPInv (CPQI.pack (CQI.scale cTwo W.toCQI))
def cPSqSecond (V : CQI) (W : CPQI) : CPQI := ((cPSqFactor V).mul (cPSqFactorP W)).neg

def cPSqrtJetS (w : Fin 3 → CPInt) (V1 V2 : CQI) (A : CPJet3) : CPJet3 :=
  let VB := cVB w A
  let PA : Fin 3 → CPQI := fun i => cPB w A i
  { v := CPQI.pack V1
    g := fun i => (cPSqFactor V1).mulS (A.g i)
    e := fun i j => (((cPSqSecond V2 VB).mulS (PA j)).mulS (PA i)).add
      ((cPSqFactor V2).mulS (A.e i j)) }

/-! ### Wide `atan` (tag 11; mirrors `PackedAtanNative`/`PackedAtanValueX`/`PackedAtanTightNative`) -/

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

def cPAtanNativeJetSX (w : Fin 3 → CPInt) (A : CPJet3) : CPJet3 :=
  let VB := cVB w A
  let PA : Fin 3 → CPQI := fun i => cPB w A i
  let UFv : CPQI := CPQI.pack (CQI.atanFirstRaw A.v.toCQI)
  let UFb : CPQI := CPQI.pack (CQI.atanFirstRaw VB.toCQI)
  let CT : CPQI := cPCapTight VB
  { v := cAtanValuePX A.v
    g := fun i => UFv.mulS (A.g i)
    e := fun i j => (((CT.mulS (PA j)).mulS (PA i)).add (UFb.mulS (A.e i j))) }

/-! ## 4. The 4 formally-enclosed `2^-96` tag-7 transcendental literals -/

/-- `π / 2` (from `JetTrace.jpiV / 2`, width `5e-21`). -/
def litPi2 : CPQI := ⟨⟨124451306656115542615156257110⟩, ⟨124451306656115542615552397924⟩⟩
/-- `sol0` (from `FhbSeamKit6.sol0V`, width `4.16e-10`). -/
def litSol0 : CPQI := ⟨⟨43677344954778520580263482021⟩, ⟨43677344987731328789693642903⟩⟩
/-- `const1 * (25/13)` (exact `Kit829.pCLy`, width `2.55e-10`). -/
def litCLy : CPQI := ⟨⟨26736405194934066541048525517⟩, ⟨26736405215105613907633625110⟩⟩
/-- `(1 + const1) * π = π + sol0` (from `jpiV + sol0V`, width `4.16e-10`). -/
def litOnePlusC1Pi : CPQI := ⟨⟨292579958267009605810575996243⟩, ⟨292579958299962414020798438751⟩⟩

def lit7Val : Nat → Option CPQI
  | 0 => some litPi2
  | 1 => some litSol0
  | 2 => some litCLy
  | 3 => some litOnePlusC1Pi
  | _ => none

/-! ## 5. Pure 3D DAG nodes and fused K2 walker -/

/-- Compact 3D DAG node (tags `0,1,2,3,4,5,6,7,11`). -/
structure CNode3 where
  op : Nat
  a : Nat
  b : Nat
  p0 : CQR := cZero
  p1 : CQR := cZero
  p2 : CQR := cZero
  p3 : CQR := cZero
  deriving DecidableEq, Repr

def nthOptC {β : Type} : List β → Nat → Option β
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => nthOptC xs k

def idxGetC {β : Type} (prev : List β) (i : Nat) : Option β :=
  nthOptC prev (prev.length - 1 - i)

def cKidsOK (bound : Nat) (nd : CNode3) : Bool :=
  match nd.op with
  | 0 => true
  | 1 => true
  | 7 => true
  | 5 => decide (nd.a < bound)
  | 6 => decide (nd.a < bound)
  | 8 => decide (nd.a < bound)
  | 10 => decide (nd.a < bound)
  | _ => decide (nd.a < bound) && decide (nd.b < bound)

def cWfNeed (nd : CNode3) : Bool :=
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

def cRuleSymK2 (wp : Fin 3 → CPInt) (cq : Fin 3 → CQR) (pre : List CPJet3) (nd : CNode3) :
    Option CPJet3 :=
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
      if h : nd.a < 3 then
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

def cFuseNodesSymK2 (wp : Fin 3 → CPInt) (cq : Fin 3 → CQR) :
    List CNode3 → List CPJet3 → Option (List CPJet3)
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

def cCheckFuseSymK2 (cq wq : Fin 3 → CQR) (nodes : List CNode3) : Bool :=
  let wp : Fin 3 → CPInt := fun i => cPackQRup (wq i)
  match cFuseNodesSymK2 wp cq nodes [] with
  | some (root :: _) => cSlackOk wp root
  | _ => false

/-! ## 6. Parameterized 3D strip specification and fixed-topology DAG builders -/

/-- One affine-flattened slot:
- `y_long(ya, yb) = c0 + c1 * (ya + yb)`
- `D_lb(ya, yb) = dSol * sol0 + muY(2, ya, yb) * (s0 + s1 * (ya + yb))`
  where `muY(2, ya, yb) = 988/10000 - (1/100)*(ya + yb)`. -/
structure StripSlot where
  c0 : CQR
  c1 : CQR
  dSol : CQR
  s0 : CQR
  s1 : CQR
  deriving DecidableEq, Repr

/-- Complete parameter specification of a 3D flattened strip (shared across ALL 19 debts). -/
structure StripParams where
  st234 : StripSlot
  st126 : StripSlot
  st135 : StripSlot
  thresh : CQR := ⟨712, 999⟩
  deriving DecidableEq, Repr

/-- Shared 24-node prefix computing `y1, y2, y3, y4, y6, y5` and `x1..x6`.
Key indices: `0=y1, 1=y2, 2=y3, 3=y2+y3, 7=y4, 8=y1+y2, 12=y6, 13=y1+y3, 17=y5`,
`18=x1, 19=x2, 20=x3, 21=x4, 22=x5, 23=x6`. -/
def mkPrefixDag3D (p : StripParams) : List CNode3 := [
  ⟨1, 0, 0, cZero, cZero, cZero, cZero⟩,   -- 0: y1
  ⟨1, 1, 0, cZero, cZero, cZero, cZero⟩,   -- 1: y2
  ⟨1, 2, 0, cZero, cZero, cZero, cZero⟩,   -- 2: y3
  ⟨2, 1, 2, cZero, cZero, cZero, cZero⟩,   -- 3: y2 + y3
  ⟨0, 0, 0, p.st234.c0, cZero, cZero, cZero⟩, -- 4: c0_234
  ⟨0, 0, 0, p.st234.c1, cZero, cZero, cZero⟩, -- 5: c1_234
  ⟨4, 5, 3, cZero, cZero, cZero, cZero⟩,   -- 6: c1_234 * (y2 + y3)
  ⟨2, 4, 6, cZero, cZero, cZero, cZero⟩,   -- 7: y4
  ⟨2, 0, 1, cZero, cZero, cZero, cZero⟩,   -- 8: y1 + y2
  ⟨0, 0, 0, p.st126.c0, cZero, cZero, cZero⟩, -- 9: c0_126
  ⟨0, 0, 0, p.st126.c1, cZero, cZero, cZero⟩, -- 10: c1_126
  ⟨4, 10, 8, cZero, cZero, cZero, cZero⟩,  -- 11: c1_126 * (y1 + y2)
  ⟨2, 9, 11, cZero, cZero, cZero, cZero⟩,  -- 12: y6
  ⟨2, 0, 2, cZero, cZero, cZero, cZero⟩,   -- 13: y1 + y3
  ⟨0, 0, 0, p.st135.c0, cZero, cZero, cZero⟩, -- 14: c0_135
  ⟨0, 0, 0, p.st135.c1, cZero, cZero, cZero⟩, -- 15: c1_135
  ⟨4, 15, 13, cZero, cZero, cZero, cZero⟩, -- 16: c1_135 * (y1 + y3)
  ⟨2, 14, 16, cZero, cZero, cZero, cZero⟩, -- 17: y5
  ⟨4, 0, 0, cZero, cZero, cZero, cZero⟩,   -- 18: x1
  ⟨4, 1, 1, cZero, cZero, cZero, cZero⟩,   -- 19: x2
  ⟨4, 2, 2, cZero, cZero, cZero, cZero⟩,   -- 20: x3
  ⟨4, 7, 7, cZero, cZero, cZero, cZero⟩,   -- 21: x4
  ⟨4, 17, 17, cZero, cZero, cZero, cZero⟩, -- 22: x5
  ⟨4, 12, 12, cZero, cZero, cZero, cZero⟩  -- 23: x6
]

/-- Fixed 44-node 3D DAG for `-eulerAX_t11(x1..x6)` at the affine-flattened point. -/
def mkEulerDag3D (p : StripParams) : List CNode3 :=
  mkPrefixDag3D p ++ [
    ⟨0, 0, 0, ⟨1, 1⟩, cZero, cZero, cZero⟩, -- 24: 1/2
    ⟨4, 0, 1, cZero, cZero, cZero, cZero⟩,  -- 25: y1*y2
    ⟨4, 25, 2, cZero, cZero, cZero, cZero⟩, -- 26: y1*y2*y3
    ⟨2, 19, 20, cZero, cZero, cZero, cZero⟩, -- 27: x2+x3
    ⟨3, 27, 21, cZero, cZero, cZero, cZero⟩, -- 28: x2+x3-x4
    ⟨4, 0, 28, cZero, cZero, cZero, cZero⟩,  -- 29: y1*(x2+x3-x4)
    ⟨4, 24, 29, cZero, cZero, cZero, cZero⟩, -- 30: t1
    ⟨2, 18, 20, cZero, cZero, cZero, cZero⟩, -- 31: x1+x3
    ⟨3, 31, 22, cZero, cZero, cZero, cZero⟩, -- 32: x1+x3-x5
    ⟨4, 1, 32, cZero, cZero, cZero, cZero⟩,  -- 33: y2*(x1+x3-x5)
    ⟨4, 24, 33, cZero, cZero, cZero, cZero⟩, -- 34: t2
    ⟨2, 18, 19, cZero, cZero, cZero, cZero⟩, -- 35: x1+x2
    ⟨3, 35, 23, cZero, cZero, cZero, cZero⟩, -- 36: x1+x2-x6
    ⟨4, 2, 36, cZero, cZero, cZero, cZero⟩,  -- 37: y3*(x1+x2-x6)
    ⟨4, 24, 37, cZero, cZero, cZero, cZero⟩, -- 38: t3
    ⟨2, 26, 30, cZero, cZero, cZero, cZero⟩, -- 39: t0+t1
    ⟨2, 34, 38, cZero, cZero, cZero, cZero⟩, -- 40: t2+t3
    ⟨2, 39, 40, cZero, cZero, cZero, cZero⟩, -- 41: ea
    ⟨0, 0, 0, cZero, cZero, cZero, cZero⟩,   -- 42: 0
    ⟨3, 42, 41, cZero, cZero, cZero, cZero⟩  -- 43: -ea
  ]

/-- 35-node chunk `[24..58]` computing `D = deltaX(x1,x2,x3,x4,x5,x6)`. -/
def mkDeltaDag3D : List CNode3 := [
    -- deltaX(x1,x2,x3,x4,x5,x6) [24..58]
    ⟨2, 18, 19, cZero, cZero, cZero, cZero⟩, -- 24
    ⟨2, 24, 20, cZero, cZero, cZero, cZero⟩, -- 25: s123
    ⟨2, 21, 22, cZero, cZero, cZero, cZero⟩, -- 26
    ⟨2, 26, 23, cZero, cZero, cZero, cZero⟩, -- 27: s456
    ⟨2, 25, 27, cZero, cZero, cZero, cZero⟩, -- 28: sall
    ⟨0, 0, 0, cTwo, cZero, cZero, cZero⟩,    -- 29: 2
    ⟨4, 18, 21, cZero, cZero, cZero, cZero⟩, -- 30: x1*x4
    ⟨2, 18, 21, cZero, cZero, cZero, cZero⟩, -- 31: x1+x4
    ⟨4, 29, 31, cZero, cZero, cZero, cZero⟩, -- 32: 2*(x1+x4)
    ⟨3, 28, 32, cZero, cZero, cZero, cZero⟩, -- 33
    ⟨4, 30, 33, cZero, cZero, cZero, cZero⟩, -- 34: t1
    ⟨4, 19, 22, cZero, cZero, cZero, cZero⟩, -- 35: x2*x5
    ⟨2, 19, 22, cZero, cZero, cZero, cZero⟩, -- 36: x2+x5
    ⟨4, 29, 36, cZero, cZero, cZero, cZero⟩, -- 37
    ⟨3, 28, 37, cZero, cZero, cZero, cZero⟩, -- 38
    ⟨4, 35, 38, cZero, cZero, cZero, cZero⟩, -- 39: t2
    ⟨4, 20, 23, cZero, cZero, cZero, cZero⟩, -- 40: x3*x6
    ⟨2, 20, 23, cZero, cZero, cZero, cZero⟩, -- 41: x3+x6
    ⟨4, 29, 41, cZero, cZero, cZero, cZero⟩, -- 42
    ⟨3, 28, 42, cZero, cZero, cZero, cZero⟩, -- 43
    ⟨4, 40, 43, cZero, cZero, cZero, cZero⟩, -- 44: t3
    ⟨4, 19, 20, cZero, cZero, cZero, cZero⟩, -- 45: x2*x3
    ⟨4, 45, 21, cZero, cZero, cZero, cZero⟩, -- 46: m1
    ⟨4, 18, 20, cZero, cZero, cZero, cZero⟩, -- 47: x1*x3
    ⟨4, 47, 22, cZero, cZero, cZero, cZero⟩, -- 48: m2
    ⟨4, 18, 19, cZero, cZero, cZero, cZero⟩, -- 49: x1*x2
    ⟨4, 49, 23, cZero, cZero, cZero, cZero⟩, -- 50: m3
    ⟨4, 21, 22, cZero, cZero, cZero, cZero⟩, -- 51: x4*x5
    ⟨4, 51, 23, cZero, cZero, cZero, cZero⟩, -- 52: m4
    ⟨2, 34, 39, cZero, cZero, cZero, cZero⟩, -- 53
    ⟨2, 53, 44, cZero, cZero, cZero, cZero⟩, -- 54: t1+t2+t3
    ⟨2, 46, 48, cZero, cZero, cZero, cZero⟩, -- 55: m1+m2
    ⟨2, 50, 52, cZero, cZero, cZero, cZero⟩, -- 56: m3+m4
    ⟨2, 55, 56, cZero, cZero, cZero, cZero⟩, -- 57: m1+m2+m3+m4
    ⟨3, 54, 57, cZero, cZero, cZero, cZero⟩  -- 58: D = deltaX
  ]

/-- 15-node chunk `[60..74]` computing `d4 = deltaX4(x1,x2,x3,x4,x5,x6)`. -/
def mkD4Dag3D : List CNode3 := [
    ⟨2, 19, 20, cZero, cZero, cZero, cZero⟩, -- 60
    ⟨2, 60, 22, cZero, cZero, cZero, cZero⟩, -- 61
    ⟨2, 61, 23, cZero, cZero, cZero, cZero⟩, -- 62
    ⟨4, 29, 21, cZero, cZero, cZero, cZero⟩, -- 63
    ⟨2, 18, 63, cZero, cZero, cZero, cZero⟩, -- 64
    ⟨3, 62, 64, cZero, cZero, cZero, cZero⟩, -- 65
    ⟨4, 18, 65, cZero, cZero, cZero, cZero⟩, -- 66
    ⟨4, 19, 22, cZero, cZero, cZero, cZero⟩, -- 67
    ⟨2, 66, 67, cZero, cZero, cZero, cZero⟩, -- 68
    ⟨4, 20, 23, cZero, cZero, cZero, cZero⟩, -- 69
    ⟨2, 68, 69, cZero, cZero, cZero, cZero⟩, -- 70
    ⟨4, 19, 20, cZero, cZero, cZero, cZero⟩, -- 71
    ⟨4, 22, 23, cZero, cZero, cZero, cZero⟩, -- 72
    ⟨2, 71, 72, cZero, cZero, cZero, cZero⟩, -- 73
    ⟨3, 70, 73, cZero, cZero, cZero, cZero⟩  -- 74: d4
  ]

/-- 15-node chunk `[75..89]` computing `d5 = deltaX4(x2,x3,x1,x5,x6,x4)`. -/
def mkD5Dag3D : List CNode3 := [
    ⟨2, 20, 18, cZero, cZero, cZero, cZero⟩, -- 75
    ⟨2, 75, 23, cZero, cZero, cZero, cZero⟩, -- 76
    ⟨2, 76, 21, cZero, cZero, cZero, cZero⟩, -- 77
    ⟨4, 29, 22, cZero, cZero, cZero, cZero⟩, -- 78
    ⟨2, 19, 78, cZero, cZero, cZero, cZero⟩, -- 79
    ⟨3, 77, 79, cZero, cZero, cZero, cZero⟩, -- 80
    ⟨4, 19, 80, cZero, cZero, cZero, cZero⟩, -- 81
    ⟨4, 20, 23, cZero, cZero, cZero, cZero⟩, -- 82
    ⟨2, 81, 82, cZero, cZero, cZero, cZero⟩, -- 83
    ⟨4, 18, 21, cZero, cZero, cZero, cZero⟩, -- 84
    ⟨2, 83, 84, cZero, cZero, cZero, cZero⟩, -- 85
    ⟨4, 20, 18, cZero, cZero, cZero, cZero⟩, -- 86
    ⟨4, 23, 21, cZero, cZero, cZero, cZero⟩, -- 87
    ⟨2, 86, 87, cZero, cZero, cZero, cZero⟩, -- 88
    ⟨3, 85, 88, cZero, cZero, cZero, cZero⟩  -- 89: d5
  ]

/-- 15-node chunk `[90..104]` computing `d6 = deltaX4(x3,x1,x2,x6,x4,x5)`. -/
def mkD6Dag3D : List CNode3 := [
    ⟨2, 18, 19, cZero, cZero, cZero, cZero⟩, -- 90
    ⟨2, 90, 21, cZero, cZero, cZero, cZero⟩, -- 91
    ⟨2, 91, 22, cZero, cZero, cZero, cZero⟩, -- 92
    ⟨4, 29, 23, cZero, cZero, cZero, cZero⟩, -- 93
    ⟨2, 20, 93, cZero, cZero, cZero, cZero⟩, -- 94
    ⟨3, 92, 94, cZero, cZero, cZero, cZero⟩, -- 95
    ⟨4, 20, 95, cZero, cZero, cZero, cZero⟩, -- 96
    ⟨4, 18, 21, cZero, cZero, cZero, cZero⟩, -- 97
    ⟨2, 96, 97, cZero, cZero, cZero, cZero⟩, -- 98
    ⟨4, 19, 22, cZero, cZero, cZero, cZero⟩, -- 99
    ⟨2, 98, 99, cZero, cZero, cZero, cZero⟩, -- 100
    ⟨4, 18, 19, cZero, cZero, cZero, cZero⟩, -- 101
    ⟨4, 21, 22, cZero, cZero, cZero, cZero⟩, -- 102
    ⟨2, 101, 102, cZero, cZero, cZero, cZero⟩, -- 103
    ⟨3, 100, 103, cZero, cZero, cZero, cZero⟩  -- 104: d6
  ]

/-- 41-node chunk `[105..145]` computing `dih1, dih2, dih3` and `taum`. -/
def mkTaumDag3D : List CNode3 := [
    -- dih1, dih2, dih3 [105..127]
    ⟨0, 0, 0, cZero, cZero, cZero, cZero⟩,   -- 105: 0
    ⟨7, 0, 0, cZero, cZero, cZero, cZero⟩,   -- 106: pi/2
    ⟨4, 29, 0, cZero, cZero, cZero, cZero⟩,  -- 107: 2*y1
    ⟨4, 107, 59, cZero, cZero, cZero, cZero⟩, -- 108: q1
    ⟨3, 105, 74, cZero, cZero, cZero, cZero⟩, -- 109: -d4
    ⟨5, 108, 0, cZero, cZero, cZero, cZero⟩, -- 110: q1⁻¹
    ⟨4, 109, 110, cZero, cZero, cZero, cZero⟩, -- 111
    ⟨11, 111, 0, cZero, cZero, cZero, cZero⟩, -- 112: atan
    ⟨2, 106, 112, cZero, cZero, cZero, cZero⟩, -- 113: dih1
    ⟨4, 29, 1, cZero, cZero, cZero, cZero⟩,  -- 114: 2*y2
    ⟨4, 114, 59, cZero, cZero, cZero, cZero⟩, -- 115: q2
    ⟨3, 105, 89, cZero, cZero, cZero, cZero⟩, -- 116: -d5
    ⟨5, 115, 0, cZero, cZero, cZero, cZero⟩, -- 117: q2⁻¹
    ⟨4, 116, 117, cZero, cZero, cZero, cZero⟩, -- 118
    ⟨11, 118, 0, cZero, cZero, cZero, cZero⟩, -- 119: atan
    ⟨2, 106, 119, cZero, cZero, cZero, cZero⟩, -- 120: dih2
    ⟨4, 29, 2, cZero, cZero, cZero, cZero⟩,  -- 121: 2*y3
    ⟨4, 121, 59, cZero, cZero, cZero, cZero⟩, -- 122: q3
    ⟨3, 105, 104, cZero, cZero, cZero, cZero⟩, -- 123: -d6
    ⟨5, 122, 0, cZero, cZero, cZero, cZero⟩, -- 124: q3⁻¹
    ⟨4, 123, 124, cZero, cZero, cZero, cZero⟩, -- 125
    ⟨11, 125, 0, cZero, cZero, cZero, cZero⟩, -- 126: atan
    ⟨2, 106, 126, cZero, cZero, cZero, cZero⟩, -- 127: dih3
    -- taum [128..145]
    ⟨0, 0, 0, cOne, cZero, cZero, cZero⟩,    -- 128: 1
    ⟨7, 2, 0, cZero, cZero, cZero, cZero⟩,   -- 129: cLy
    ⟨3, 0, 29, cZero, cZero, cZero, cZero⟩,  -- 130: y1-2
    ⟨4, 129, 130, cZero, cZero, cZero, cZero⟩, -- 131
    ⟨2, 128, 131, cZero, cZero, cZero, cZero⟩, -- 132: r1
    ⟨3, 1, 29, cZero, cZero, cZero, cZero⟩,  -- 133: y2-2
    ⟨4, 129, 133, cZero, cZero, cZero, cZero⟩, -- 134
    ⟨2, 128, 134, cZero, cZero, cZero, cZero⟩, -- 135: r2
    ⟨3, 2, 29, cZero, cZero, cZero, cZero⟩,  -- 136: y3-2
    ⟨4, 129, 136, cZero, cZero, cZero, cZero⟩, -- 137
    ⟨2, 128, 137, cZero, cZero, cZero, cZero⟩, -- 138: r3
    ⟨4, 132, 113, cZero, cZero, cZero, cZero⟩, -- 139: r1*dih1
    ⟨4, 135, 120, cZero, cZero, cZero, cZero⟩, -- 140: r2*dih2
    ⟨2, 139, 140, cZero, cZero, cZero, cZero⟩, -- 141
    ⟨4, 138, 127, cZero, cZero, cZero, cZero⟩, -- 142: r3*dih3
    ⟨2, 141, 142, cZero, cZero, cZero, cZero⟩, -- 143
    ⟨7, 3, 0, cZero, cZero, cZero, cZero⟩,   -- 144: (1+const1)*pi
    ⟨3, 143, 144, cZero, cZero, cZero, cZero⟩  -- 145: taum
  ]

/-- 38-node chunk `[146..183]` computing `D_234, D_126, D_135` and `tot - thresh`. -/
def mkSlotsRootDag3D (p : StripParams) : List CNode3 := [
    -- Slot D lower bounds [146..178]
    ⟨7, 1, 0, cZero, cZero, cZero, cZero⟩,   -- 146: sol0
    ⟨0, 0, 0, ⟨247, 2499⟩, cZero, cZero, cZero⟩, -- 147: 0.0988 = 247/2500
    ⟨0, 0, 0, ⟨1, 99⟩, cZero, cZero, cZero⟩, -- 148: 0.01 = 1/100
    -- st234 (sum node = 3) [149..158]
    ⟨0, 0, 0, p.st234.dSol, cZero, cZero, cZero⟩, -- 149
    ⟨4, 149, 146, cZero, cZero, cZero, cZero⟩, -- 150
    ⟨4, 148, 3, cZero, cZero, cZero, cZero⟩,   -- 151
    ⟨3, 147, 151, cZero, cZero, cZero, cZero⟩, -- 152: mu234
    ⟨0, 0, 0, p.st234.s0, cZero, cZero, cZero⟩, -- 153
    ⟨0, 0, 0, p.st234.s1, cZero, cZero, cZero⟩, -- 154
    ⟨4, 154, 3, cZero, cZero, cZero, cZero⟩,   -- 155
    ⟨2, 153, 155, cZero, cZero, cZero, cZero⟩, -- 156
    ⟨4, 152, 156, cZero, cZero, cZero, cZero⟩, -- 157
    ⟨2, 150, 157, cZero, cZero, cZero, cZero⟩, -- 158: D_234
    -- st126 (sum node = 8) [159..168]
    ⟨0, 0, 0, p.st126.dSol, cZero, cZero, cZero⟩, -- 159
    ⟨4, 159, 146, cZero, cZero, cZero, cZero⟩, -- 160
    ⟨4, 148, 8, cZero, cZero, cZero, cZero⟩,   -- 161
    ⟨3, 147, 161, cZero, cZero, cZero, cZero⟩, -- 162: mu126
    ⟨0, 0, 0, p.st126.s0, cZero, cZero, cZero⟩, -- 163
    ⟨0, 0, 0, p.st126.s1, cZero, cZero, cZero⟩, -- 164
    ⟨4, 164, 8, cZero, cZero, cZero, cZero⟩,   -- 165
    ⟨2, 163, 165, cZero, cZero, cZero, cZero⟩, -- 166
    ⟨4, 162, 166, cZero, cZero, cZero, cZero⟩, -- 167
    ⟨2, 160, 167, cZero, cZero, cZero, cZero⟩, -- 168: D_126
    -- st135 (sum node = 13) [169..178]
    ⟨0, 0, 0, p.st135.dSol, cZero, cZero, cZero⟩, -- 169
    ⟨4, 169, 146, cZero, cZero, cZero, cZero⟩, -- 170
    ⟨4, 148, 13, cZero, cZero, cZero, cZero⟩,  -- 171
    ⟨3, 147, 171, cZero, cZero, cZero, cZero⟩, -- 172: mu135
    ⟨0, 0, 0, p.st135.s0, cZero, cZero, cZero⟩, -- 173
    ⟨0, 0, 0, p.st135.s1, cZero, cZero, cZero⟩, -- 174
    ⟨4, 174, 13, cZero, cZero, cZero, cZero⟩,  -- 175
    ⟨2, 173, 175, cZero, cZero, cZero, cZero⟩, -- 176
    ⟨4, 172, 176, cZero, cZero, cZero, cZero⟩, -- 177
    ⟨2, 170, 177, cZero, cZero, cZero, cZero⟩, -- 178: D_135
    -- Total - thresh [179..183]
    ⟨2, 145, 158, cZero, cZero, cZero, cZero⟩, -- 179
    ⟨2, 168, 178, cZero, cZero, cZero, cZero⟩, -- 180
    ⟨2, 179, 180, cZero, cZero, cZero, cZero⟩, -- 181
    ⟨0, 0, 0, p.thresh, cZero, cZero, cZero⟩,  -- 182
    ⟨3, 181, 182, cZero, cZero, cZero, cZero⟩  -- 183: root
  ]

/-- Fixed 184-node 3D DAG for `taum + D_234 + D_126 + D_135 - thresh` (1 sqrt, 3 plain atan). -/
def mkMainDag3D (p : StripParams) (sq0 sq1 sq2 sq3 : CQR) : List CNode3 :=
  mkPrefixDag3D p ++ mkDeltaDag3D ++ [⟨6, 58, 0, sq0, sq1, sq2, sq3⟩] ++
    mkD4Dag3D ++ mkD5Dag3D ++ mkD6Dag3D ++ mkTaumDag3D ++ mkSlotsRootDag3D p

/-! ## 7. Guillotine cover tree & batched `checkStripTree` -/

structure CBox3 where
  lo0 : CQR
  lo1 : CQR
  lo2 : CQR
  hi0 : CQR
  hi1 : CQR
  hi2 : CQR
  deriving DecidableEq, Repr

def CBox3.loFn (b : CBox3) : Fin 3 → CQR
  | ⟨0, _⟩ => b.lo0
  | ⟨1, _⟩ => b.lo1
  | ⟨2, _⟩ => b.lo2

def CBox3.hiFn (b : CBox3) : Fin 3 → CQR
  | ⟨0, _⟩ => b.hi0
  | ⟨1, _⟩ => b.hi1
  | ⟨2, _⟩ => b.hi2

def rootBox3C : CBox3 :=
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨63, 24⟩, ⟨63, 24⟩, ⟨63, 24⟩⟩

def mkVec3 (a b c : CQR) : Fin 3 → CQR
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

def boxOk3C (lo hi cq wq : Fin 3 → CQR) : Bool :=
  (List.finRange 3).all (fun i =>
    (lo i).le (cq i) && (cq i).le (hi i) &&
    ((cq i).sub (lo i)).le (wq i) && ((hi i).sub (cq i)).le (wq i) &&
    cZero.le (wq i))

def splitOK3C (b bl br : CBox3) (d : Fin 3) (c : CQR) : Bool :=
  ((List.finRange 3).all fun i =>
      decide (i ≠ d → bl.loFn i = b.loFn i ∧ bl.hiFn i = b.hiFn i ∧
                        br.loFn i = b.loFn i ∧ br.hiFn i = b.hiFn i)) &&
    decide (bl.loFn d = b.loFn d ∧ bl.hiFn d = c ∧ br.loFn d = c ∧ br.hiFn d = b.hiFn d)

/-- Linear symmetry guard pruning a box outside the canonical wedge. -/
inductive SymGuard where
  | y2_lt_y1   -- hi1 < lo0 (contradicts y1 ≤ y2)
  | y3_lt_y2   -- hi2 < lo1 (contradicts y2 ≤ y3)
  | y3_lt_y1   -- hi2 < lo0 (contradicts y1 ≤ y3)
  deriving DecidableEq, Repr

/-- Symmetry mode permitted for a strip cover tree. -/
inductive SymMode where
  | none
  | ord123   -- y1 ≤ y2 ∧ y2 ≤ y3 (allows y2_lt_y1, y3_lt_y2)
  | ord13    -- y1 ≤ y3 (allows y3_lt_y1)
  | ord23    -- y2 ≤ y3 (allows y3_lt_y2)
  | ord12    -- y1 ≤ y2 (allows y2_lt_y1)
  deriving DecidableEq, Repr

def symGuardAllowed (sm : SymMode) (g : SymGuard) : Bool :=
  match sm, g with
  | .ord123, .y2_lt_y1 => true
  | .ord123, .y3_lt_y2 => true
  | .ord13,  .y3_lt_y1 => true
  | .ord23,  .y3_lt_y2 => true
  | .ord12,  .y2_lt_y1 => true
  | _, _ => false

def symGuardBoxOK (b : CBox3) (g : SymGuard) : Bool :=
  match g with
  | .y2_lt_y1 => b.hi1.lt b.lo0
  | .y3_lt_y2 => b.hi2.lt b.lo1
  | .y3_lt_y1 => b.hi2.lt b.lo0

/-- Leaf certificate payload inside `CoverTree3D`. -/
inductive LeafCert3D where
  | main (cq0 cq1 cq2 wq0 wq1 wq2 sq0 sq1 sq2 sq3 : CQR)
  | euler (cq0 cq1 cq2 wq0 wq1 wq2 : CQR)
  | sym (g : SymGuard)
  deriving DecidableEq, Repr

/-- Guillotine 3D cover tree for one flattened strip. -/
inductive CoverTree3D where
  | leaf (b : CBox3) (cert : LeafCert3D)
  | node (b : CBox3) (axis : Fin 3) (cut : CQR) (l r : CoverTree3D)
  deriving DecidableEq, Repr

def CoverTree3D.box : CoverTree3D → CBox3
  | .leaf b _ => b
  | .node b _ _ _ _ => b

def checkLeaf3D (p : StripParams) (sm : SymMode) (b : CBox3) (cert : LeafCert3D) : Bool :=
  match cert with
  | .sym g => symGuardAllowed sm g && symGuardBoxOK b g
  | .euler cq0 cq1 cq2 wq0 wq1 wq2 =>
      let cq := mkVec3 cq0 cq1 cq2
      let wq := mkVec3 wq0 wq1 wq2
      boxOk3C b.loFn b.hiFn cq wq && cCheckFuseSymK2 cq wq (mkEulerDag3D p)
  | .main cq0 cq1 cq2 wq0 wq1 wq2 sq0 sq1 sq2 sq3 =>
      let cq := mkVec3 cq0 cq1 cq2
      let wq := mkVec3 wq0 wq1 wq2
      boxOk3C b.loFn b.hiFn cq wq && cCheckFuseSymK2 cq wq (mkMainDag3D p sq0 sq1 sq2 sq3)

/-- Batched recursive checker verifying exact guillotine cover + all leaves. -/
def checkTreeRec (p : StripParams) (sm : SymMode) : CoverTree3D → Bool
  | .leaf b cert => checkLeaf3D p sm b cert
  | .node b d c l r =>
      splitOK3C b l.box r.box d c && checkTreeRec p sm l && checkTreeRec p sm r

/-- Top-level batched strip certificate verifier (root box = `[2, 2.52]^3`). -/
def checkStripTree (p : StripParams) (sm : SymMode) (t : CoverTree3D) : Bool :=
  decide (t.box = rootBox3C) && checkTreeRec p sm t

end Kepler.Nli.Has140.Core
