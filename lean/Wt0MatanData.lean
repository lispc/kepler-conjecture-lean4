/-
Data-level `matan` step for the generic NLI checker, lane `wt0-dmatan-w1`.

`dMatan` is the checker's own Arithmetic for the `matan` tag (tag `8`): every
channel is computed from the *child's data* only (no literal, no oracle), and
outward-rounded to the 1/2^256 grid exactly like `dInv`/`dSqrt`.

The endpoint brackets are the order-9/11 Taylor pair of
`LeafKitPrec.lk_matan_direct9` (`P9` here), and the two unary boxes are the
`gM`/`gMD`/`gMDD` coherent envelopes of `LeafGenKit` (the shapes `matanBoxOf`
instantiates); the `matanDD` brackets go through `gE`/`gDp`.

This file is data-only (no `HOL2Jet`, no `SJet`) so that `GenericSound` can
import it for `evalStep2` without dragging in the `W1aFJet` box kit.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Wt0JetKit
import Kepler.Text.TaylorSecond.LeafGenKit

namespace Kepler.Text.TaylorSecond
namespace Wt0Jet

open Kepler.Text

set_option autoImplicit false

/-! ## Small rational scalars -/

/-- `1/4`. -/
def dQuarter : QR := ⟨1, 3⟩
/-- `1/3`. -/
def dThird : QR := ⟨1, 2⟩
/-- `1/5`. -/
def dFifth : QR := ⟨1, 4⟩
/-- `1/7`. -/
def dSeventh : QR := ⟨1, 6⟩
/-- `1/9`. -/
def dNinth : QR := ⟨1, 8⟩
/-- `1/11`. -/
def dEleventh : QR := ⟨1, 10⟩
/-- `3`. -/
def dThree : QR := ⟨3, 0⟩

theorem toQ_dQuarter : dQuarter.toQ = (1 / 4 : ℚ) := by norm_num [dQuarter, QR.toQ]
theorem toQ_dThird : dThird.toQ = (1 / 3 : ℚ) := by norm_num [dThird, QR.toQ]
theorem toQ_dFifth : dFifth.toQ = (1 / 5 : ℚ) := by norm_num [dFifth, QR.toQ]
theorem toQ_dSeventh : dSeventh.toQ = (1 / 7 : ℚ) := by norm_num [dSeventh, QR.toQ]
theorem toQ_dNinth : dNinth.toQ = (1 / 9 : ℚ) := by norm_num [dNinth, QR.toQ]
theorem toQ_dEleventh : dEleventh.toQ = (1 / 11 : ℚ) := by norm_num [dEleventh, QR.toQ]
theorem toQ_dThree : dThree.toQ = 3 := by norm_num [dThree, QR.toQ]

/-! ## The order-9/11 endpoint bracket (`P9` of `W1aFJet`) -/

/-- The order-9/11 direct-form `matan` point bracket, computed in `QR`:
`[1 − t/3 + t²/5 − t³/7 + t⁴/9 − t⁵/11, 1 − t/3 + t²/5 − t³/7 + t⁴/9]`. -/
def dP9 (t : QR) : QI :=
  let t2 := t.mul t
  let t3 := t2.mul t
  let t4 := t3.mul t
  let t5 := t4.mul t
  let s4 := QR.add (QR.sub (QR.add (QR.sub dOne (t.mul dThird)) (t2.mul dFifth))
    (t3.mul dSeventh)) (t4.mul dNinth)
  ⟨QR.sub s4 (t5.mul dEleventh), s4⟩

theorem toQ_dP9_lo (t : QR) :
    (dP9 t).lo.toQ
      = 1 - t.toQ / 3 + t.toQ ^ 2 / 5 - t.toQ ^ 3 / 7 + t.toQ ^ 4 / 9
          - t.toQ ^ 5 / 11 := by
  simp only [dP9, QI.lo, toQ_sub, toQ_add, toQ_mul, toQ_dOne, toQ_dThird,
    toQ_dFifth, toQ_dSeventh, toQ_dNinth, toQ_dEleventh]
  ring1

theorem toQ_dP9_hi (t : QR) :
    (dP9 t).hi.toQ
      = 1 - t.toQ / 3 + t.toQ ^ 2 / 5 - t.toQ ^ 3 / 7 + t.toQ ^ 4 / 9 := by
  simp only [dP9, QI.hi, toQ_sub, toQ_add, toQ_mul, toQ_dOne, toQ_dThird,
    toQ_dFifth, toQ_dSeventh, toQ_dNinth]
  ring1

theorem toQI_dP9 (t : QR) :
    (dP9 t).toQI
      = QInterval.mk (1 - t.toQ / 3 + t.toQ ^ 2 / 5 - t.toQ ^ 3 / 7 + t.toQ ^ 4 / 9
          - t.toQ ^ 5 / 11)
        (1 - t.toQ / 3 + t.toQ ^ 2 / 5 - t.toQ ^ 3 / 7 + t.toQ ^ 4 / 9) := by
  apply QInterval.ext'
  · simpa only [QI.toQI, QInterval.lo] using toQ_dP9_lo t
  · simpa only [QI.toQI, QInterval.hi] using toQ_dP9_hi t

/-! ## The `matanDD` point bracket (`gE`/`gDp` of `LeafGenKit`) -/

/-- `e(t) = 1/(1+t) − matan t` interval, in `QR`. -/
def dGE (T : QR) (P : QI) : QI :=
  QI.sub (QI.const (dOne.add T).inv) P

theorem toQ_dGE_lo (T : QR) (P : QI) : (dGE T P).lo.toQ = (gE T.toQ P.toQI).lo := by
  simp only [dGE, gE, QI.sub, QI.add, QI.neg, QI.const, QI.toQI, QInterval.sub,
    QInterval.add, QInterval.neg, QInterval.const,
    toQ_sub, toQ_add, toQ_neg, toQ_inv, toQ_dOne, inv_eq_one_div]

theorem toQ_dGE_hi (T : QR) (P : QI) : (dGE T P).hi.toQ = (gE T.toQ P.toQI).hi := by
  simp only [dGE, gE, QI.sub, QI.add, QI.neg, QI.const, QI.toQI, QInterval.sub,
    QInterval.add, QInterval.neg, QInterval.const,
    toQ_sub, toQ_add, toQ_neg, toQ_inv, toQ_dOne, inv_eq_one_div]

theorem toQI_dGE (T : QR) (P : QI) : (dGE T P).toQI = gE T.toQ P.toQI := by
  apply QInterval.ext'
  · exact toQ_dGE_lo T P
  · exact toQ_dGE_hi T P

/-- `matanDD` point bracket `−3/(4t²)·e(t) − 1/(2t(1+t)²)`, in `QR`. -/
def dDP (T : QR) (P : QI) : QI :=
  let c : QR := dThree.mul (QR.inv (QR.mul (dTwo.mul dTwo) (T.mul T)))
  let e : QI := dGE T P
  let k : QR := QR.inv (QR.mul (dTwo.mul T) (QR.mul (dOne.add T) (dOne.add T)))
  QI.sub (QI.neg (QI.mul (QI.const c) e)) (QI.const k)

theorem toQ_dDP_c (T : QR) :
    (dThree.mul (QR.inv (QR.mul (dTwo.mul dTwo) (T.mul T)))).toQ
      = 3 / (4 * T.toQ * T.toQ) := by
  simp only [toQ_mul, toQ_inv, toQ_dTwo, toQ_dThree]
  field_simp
  norm_num

theorem toQ_dDP_k (T : QR) :
    (QR.inv (QR.mul (dTwo.mul T) (QR.mul (dOne.add T) (dOne.add T)))).toQ
      = 1 / (2 * T.toQ * (1 + T.toQ) ^ 2) := by
  simp only [toQ_mul, toQ_inv, toQ_add, toQ_dTwo, toQ_dOne]
  field_simp

theorem toQI_dDP (T : QR) (P : QI) : (dDP T P).toQI = gDp T.toQ (gE T.toQ P.toQI) := by
  apply QInterval.ext'
  · simp only [dDP, gDp, toQI_sub, toQI_neg, toQI_mul, toQI_const, toQ_dDP_c,
      toQ_dDP_k, toQI_dGE, QInterval.sub, QInterval.neg, QInterval.mul,
      QInterval.const, QInterval.lo]
  · simp only [dDP, gDp, toQI_sub, toQI_neg, toQI_mul, toQI_const, toQ_dDP_c,
      toQ_dDP_k, toQI_dGE, QInterval.sub, QInterval.neg, QInterval.mul,
      QInterval.const, QInterval.hi]

/-! ## The coherent envelopes (`gM`/`gMD`/`gMDD` of `LeafGenKit`) -/

/-- Coherent `matan` value interval from the two endpoint brackets. -/
def dGM (Plo Phi : QI) : QI := ⟨Phi.lo, Plo.hi⟩

theorem toQI_dGM (Plo Phi : QI) : (dGM Plo Phi).toQI = gM Plo.toQI Phi.toQI := by
  apply QInterval.ext'
  · simp only [dGM, gM, QI.toQI, QInterval.lo]
  · simp only [dGM, gM, QI.toQI, QInterval.hi]

/-- `matanD` over a slot interval through `e(t) = 1/(1+t) − matan t`. -/
def dGMD (TI VI : QI) : QI :=
  QI.mul (QI.sub (QI.inv (QI.add (QI.const dOne) TI)) VI)
    (QI.inv (QI.scale dTwo TI))

theorem toQI_dGMD (TI VI : QI) : (dGMD TI VI).toQI = gMD TI.toQI VI.toQI := by
  apply QInterval.ext'
  · simp only [dGMD, gMD, toQI_mul, toQI_sub, toQI_inv, toQI_add, toQI_const,
      toQI_scale, toQ_dOne, toQ_dTwo, QInterval.mul, QInterval.sub,
      QInterval.add, QInterval.inv, QInterval.scale, QInterval.const, QInterval.lo]
  · simp only [dGMD, gMD, toQI_mul, toQI_sub, toQI_inv, toQI_add, toQI_const,
      toQI_scale, toQ_dOne, toQ_dTwo, QInterval.mul, QInterval.sub,
      QInterval.add, QInterval.inv, QInterval.scale, QInterval.const, QInterval.hi]

/-- Coherent `matanDD` interval from the two endpoint `matanDD` brackets. -/
def dGMDD (Dl Dh : QI) : QI := ⟨Dh.lo, Dl.hi⟩

theorem toQI_dGMDD (Dl Dh : QI) : (dGMDD Dl Dh).toQI = gMDD Dl.toQI Dh.toQI := by
  apply QInterval.ext'
  · simp only [dGMDD, gMDD, QI.toQI, QInterval.lo]
  · simp only [dGMDD, gMDD, QI.toQI, QInterval.hi]

/-! ## The `matan` data step -/

/-- The four `matan` boxes of a child jet, as computed by the checker. -/
def dMatanBoxes (w0 w1 w2 : QR) (A : JetD) : QI × QI × QI × QI × QI × QI :=
  let VB := dVB w0 w1 w2 A
  let Plo := dP9 A.v.lo
  let Phi := dP9 A.v.hi
  let V := dGM Plo Phi
  let PBl := dP9 VB.lo
  let PBh := dP9 VB.hi
  ⟨Plo, Phi, V, dGMD A.v V, dGMD VB (dGM PBl PBh), dGMDD (dDP VB.lo PBl) (dDP VB.hi PBh)⟩

/-- **The `matan` data step**: `hComp matan`'s channels computed from the child's
data, outward-rounded.  Tags `0`–`6` are untouched; this is tag `8`. -/
def dMatan (w0 w1 w2 : QR) (A : JetD) : JetD :=
  let Plo := dP9 A.v.lo
  let Phi := dP9 A.v.hi
  let V := dGM Plo Phi
  let UF := dGMD A.v V
  let VB := dVB w0 w1 w2 A
  let PBl := dP9 VB.lo
  let PBh := dP9 VB.hi
  let UFB := dGMD VB (dGM PBl PBh)
  let USB := dGMDD (dDP VB.lo PBl) (dDP VB.hi PBh)
  let PA : Fin 3 → QI := fun i => dPB w0 w1 w2 A i
  { v := roundQI V
    g0 := roundQI (QI.mul UF A.g0)
    g1 := roundQI (QI.mul UF A.g1)
    g2 := roundQI (QI.mul UF A.g2)
    e00 := roundQI (QI.add (QI.mul (QI.mul USB (PA 0)) (PA 0)) (QI.mul UFB A.e00))
    e10 := roundQI (QI.add (QI.mul (QI.mul USB (PA 0)) (PA 1)) (QI.mul UFB A.e10))
    e20 := roundQI (QI.add (QI.mul (QI.mul USB (PA 0)) (PA 2)) (QI.mul UFB A.e20))
    e11 := roundQI (QI.add (QI.mul (QI.mul USB (PA 1)) (PA 1)) (QI.mul UFB A.e11))
    e21 := roundQI (QI.add (QI.mul (QI.mul USB (PA 1)) (PA 2)) (QI.mul UFB A.e21))
    e22 := roundQI (QI.add (QI.mul (QI.mul USB (PA 2)) (PA 2)) (QI.mul UFB A.e22)) }

/-- The data side conditions of the `matan` step: the value box and the
inflation box are positive and non-degenerate (exactly what the endpoint
brackets of `lk_matan_direct9` and `matanBoxOf` need). -/
def dMatanOK (w0 w1 w2 : QR) (A : JetD) : Bool :=
  dZero.lt A.v.lo && A.v.lo.le A.v.hi && dZero.lt (dVB w0 w1 w2 A).lo &&
    (dVB w0 w1 w2 A).lo.le (dVB w0 w1 w2 A).hi

end Wt0Jet
end Kepler.Text.TaylorSecond
