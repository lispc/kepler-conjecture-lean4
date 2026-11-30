/-
Kepler.Text.TaylorSecond.NLI6.Jet6 — lane `nli-6d-lift-w1` (2026-11-29).

**Step 1: the `n`-dimensional data layer** of the 6D (28-channel) NLI checker.

This is the `Fin n`-generic counterpart of `Wt0Jet.JetD` / `Wt0Jet.dAdd` / … in
`Kepler.Text.TaylorSecond.Wt0JetKit` (which stays **byte-identical** and keeps
serving the 3D wt0 path).  The representation is the one frozen by the Step-0
probe lane (`nli-6d-step0-w1`, **A′ = GO**):

* `Jet n` = value `v : QI`, gradient `g : Fin n → QI`, and a **full** Hessian
  matrix `e : Fin n → Fin n → QI` (no dependent proof argument, so the kernel
  reduces every entry directly); the canonical accessor `eL` reads the lower
  triangle and transposes;
* every sum is a `List.finRange` fold (`dSum2`, `dPB`, `dErr`): `Finset.sum` over
  `QR` is not even stateable (`QR` has no `AddCommMonoid`) — probe P6.

Only reused dimension-free pieces come from the 3D kit (`QR`, `QI`,
`roundQI`, `dZeroI`, `dInvOK`, `dSqrtOK`, `dP9`, `dGM`, `dGMD`, `dGMDD`, `dDP`,
`SqrtSide`, …); nothing in `Wt0JetKit` / `Wt0MatanData` is edited.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Wt0W.Wt0JetKit
import Kepler.Text.TaylorSecond.Wt0W.Wt0MatanData

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet

set_option autoImplicit false

/-! ## The jet record -/

/-- `n`-dimensional data jet: value, gradient, **full** Hessian matrix.
Only the lower triangle of `e` is meaningful; `eL` canonicalises. No field
carries a proof, so every entry is kernel-reducible. -/
structure Jet (n : Nat) where
  v : QI
  g : Fin n → QI
  e : Fin n → Fin n → QI

/-- Canonical (symmetric) Hessian accessor, the `Fin n` counterpart of
`HOL2.eL`: lower triangle when `j ≤ i`, transposed entry otherwise. -/
def Jet.eL {n : Nat} (X : Jet n) (i j : Fin n) : QI :=
  if _ : j ≤ i then X.e i j else X.e j i

/-- The zero jet in the checker's rounded form (`roundQI dZeroI` everywhere). -/
def dZeroJet (n : Nat) : Jet n :=
  ⟨roundQI dZeroI, fun _ => roundQI dZeroI, fun _ _ => roundQI dZeroI⟩

/-! ## Derived quantities (`dSum2` / `dErr` / `dInfl` / `dVB` / `dPB`)

All are `List.finRange` folds over exact `QR` arithmetic; no rounding happens
here (the 3D `dSum2`/`dErr`/`dInfl` do not round either, and the step lemmas
consume them through `toQ_*` only). -/

/-- `Σ_i w_i · |g_i|` — HOL `sum2_wdf`. -/
def dSum2 {n : Nat} (w : Fin n → QR) (X : Jet n) : QR :=
  (List.finRange n).foldl (fun acc i => QR.add acc (QR.mul (w i) (X.g i).iabs)) dZero

/-- `Σ_i Σ_j w_i · w_j · |e_ij|` — HOL `eval_m_taylor_error` as a **full
double sum** over the stored matrix (the diagonal once, each off-diagonal
twice, exactly the triangular 3D quantity `dErr` of `Wt0JetKit`, but summed in
matrix order so the semantic mirror is the same fold shape). -/
def dErr {n : Nat} (w : Fin n → QR) (X : Jet n) : QR :=
  (List.finRange n).foldl (fun acc i =>
    QR.add acc (QR.mul (w i)
      ((List.finRange n).foldl
        (fun racc j => QR.add racc (QR.mul (w j) ((X.eL i j).iabs))) dZero))) dZero

/-- The box-wide inflation `Σ w_i |g_i| + err/2`. -/
def dInfl {n : Nat} (w : Fin n → QR) (X : Jet n) : QR :=
  QR.add (dSum2 w X) (QR.mul dHalf (dErr w X))

/-- The box value enclosure `[v.lo − infl, v.hi + infl]`. -/
def dVB {n : Nat} (w : Fin n → QR) (X : Jet n) : QI :=
  ⟨QR.sub X.v.lo (dInfl w X), QR.add X.v.hi (dInfl w X)⟩

/-- The box partial enclosure `[g_i.lo − Σ_k w_k |e_ik|, g_i.hi + Σ_k w_k |e_ik|]`. -/
def dPB {n : Nat} (w : Fin n → QR) (X : Jet n) (i : Fin n) : QI :=
  let s : QR := (List.finRange n).foldl
    (fun acc k => QR.add acc (QR.mul (w k) ((X.eL i k).iabs))) dZero
  ⟨QR.sub (X.g i).lo s, QR.add (X.g i).hi s⟩

/-- The pass terminal: the inflation is below the value's lower end. -/
def dSlackOk {n : Nat} (w : Fin n → QR) (X : Jet n) : Bool := (dInfl w X).lt X.v.lo

/-! ## Data constructors -/

/-- Literal node data (the emitter writes a `Jet n` literal; kept for tests). -/
def dLit {n : Nat} (v : QI) (g : Fin n → QI) (e : Fin n → Fin n → QI) : Jet n :=
  ⟨v, g, e⟩

/-- Rational constant jet. -/
def dRat {n : Nat} (q : QR) : Jet n where
  v := roundQI (QI.const q)
  g := fun _ => roundQI dZeroI
  e := fun _ _ => roundQI dZeroI

/-- Constant jet with an interval enclosure `V`. -/
def dCst {n : Nat} (V : QI) : Jet n where
  v := roundQI V
  g := fun _ => roundQI dZeroI
  e := fun _ _ => roundQI dZeroI

/-- Coordinate jet: centre value `cq`, gradient channels `gi` (the unit vector
at the coordinate), zero Hessian. -/
def dCoordK {n : Nat} (cq : QR) (gi : Fin n → QI) : Jet n where
  v := roundQI (QI.const cq)
  g := fun k => roundQI (gi k)
  e := fun _ _ => roundQI dZeroI

/-- Addition, channelwise. -/
def dAdd {n : Nat} (A B : Jet n) : Jet n where
  v := roundQI (A.v.add B.v)
  g := fun i => roundQI ((A.g i).add (B.g i))
  e := fun i j => roundQI ((A.e i j).add (B.e i j))

/-- Subtraction, channelwise. -/
def dSub {n : Nat} (A B : Jet n) : Jet n where
  v := roundQI (A.v.sub B.v)
  g := fun i => roundQI ((A.g i).sub (B.g i))
  e := fun i j => roundQI ((A.e i j).sub (B.e i j))

/-- HOL `eval_m_taylor_mul`: value product, product rule on the gradient, and
`(VB_A · e_B + PB_B ⊗ PB_A) + (VB_B · e_A + PB_A ⊗ PB_B)` on the Hessian,
in `partial2_mul`'s grouping. -/
def dMul {n : Nat} (w : Fin n → QR) (A B : Jet n) : Jet n :=
  let VA := dVB w A
  let VB := dVB w B
  let PA : Fin n → QI := fun i => dPB w A i
  let PB : Fin n → QI := fun i => dPB w B i
  { v := roundQI (A.v.mul B.v)
    g := fun i => roundQI ((A.v.mul (B.g i)).add (B.v.mul (A.g i)))
    e := fun i j => roundQI
      (((VA.mul (B.e i j)).add ((PB i).mul (PA j))).add
        (((VB.mul (A.e i j)).add ((PA i).mul (PB j))))) }

/-- HOL `eval_m_taylor_inv`: `(u'' f') f' + u' f''` with `u = (-)⁻¹`. -/
def dInv {n : Nat} (w : Fin n → QR) (A : Jet n) : Jet n :=
  let VB := dVB w A
  let PA : Fin n → QI := fun i => dPB w A i
  let UBf := invFirst VB
  let UBs := invSecond VB
  { v := roundQI A.v.inv
    g := fun i => roundQI ((invFirst A.v).mul (A.g i))
    e := fun i j => roundQI
      (((UBs.mul (PA j)).mul (PA i)).add (UBf.mul (A.e i j))) }

/-- HOL `eval_m_taylor_sqrt`: `u = Real.sqrt`, value from the square bracket
`V1`, gradient/Hessian from `V2` (the bracket on the child's value box). -/
def dSqrt {n : Nat} (w : Fin n → QR) (V1 V2 : QI) (A : Jet n) : Jet n :=
  let VB := dVB w A
  let PA : Fin n → QI := fun i => dPB w A i
  let UBf := sqFirst V2
  let UBs := sqSecond V2 VB
  { v := roundQI V1
    g := fun i => roundQI ((sqFirst V1).mul (A.g i))
    e := fun i j => roundQI
      (((UBs.mul (PA j)).mul (PA i)).add (UBf.mul (A.e i j))) }

/-- HOL `eval_m_taylor_matan` (tag `8`, arm 1): every channel recomputed from
the child's data through the checker's own endpoint brackets `dP9` and the
coherent envelopes `gM`/`gMD`/`gMDD`. -/
def dMatan {n : Nat} (w : Fin n → QR) (A : Jet n) : Jet n :=
  let Plo := dP9 A.v.lo
  let Phi := dP9 A.v.hi
  let V := dGM Plo Phi
  let UF := dGMD A.v V
  let VB := dVB w A
  let PBl := dP9 VB.lo
  let PBh := dP9 VB.hi
  let UFB := dGMD VB (dGM PBl PBh)
  let USB := dGMDD (dDP VB.lo PBl) (dDP VB.hi PBh)
  let PA : Fin n → QI := fun i => dPB w A i
  { v := roundQI V
    g := fun i => roundQI (QI.mul UF (A.g i))
    e := fun i j => roundQI
      (((USB.mul (PA j)).mul (PA i)).add (UFB.mul (A.e i j))) }

/-! ## Data side predicates (generic forms of the 3D ones)

`dPos` / `dNeg` / `dInvOK` / `dSqrtOK` / `SqrtSide` are `QI`-level and already
dimension-free in `Wt0Jet`; only the `Jet n`-shaped tests are restated here. -/

/-- The `matan` side condition: the value box and the inflation box are
positive and non-degenerate (the 3D `dMatanOK` at `w : Fin n → QR`). -/
def dMatanOK {n : Nat} (w : Fin n → QR) (A : Jet n) : Bool :=
  dZero.lt A.v.lo && A.v.lo.le A.v.hi && dZero.lt (dVB w A).lo &&
    (dVB w A).lo.le (dVB w A).hi

end NLI6
end Kepler.Text.TaylorSecond
