/-
Data-level `matan` step for the generic NLI checker.
Lane `wt0-matan-neg-w1` (three-branch negative extension); lane
`wt0-wform-w1` adds the **w-form `t > 1` value branch**
(charter `docs/def-fix-charters/matan-wform-branch/CHARTER.md`).

**Negative/cross-zero extension + w-form `t>1` of the cheap-P3 tag-8 step.**
With `ql = qh = dZero` (the payload default of every existing certificate)
every channel computes exactly the shipped `dP3`/`dB13`/`dB2` data or the
negative-branch data, so all shipped cell0/1/3 certificates stay valid
byte-for-byte (only the checker's tag-8 *function* changes, not the
certificates).

Value channel (`dVPt t ql qh`):
* `dWOK t ql qh` (so `1 < t`, `ql² ≤ t ≤ qh²`, `1 ≤ ql ≤ qh`, `qh < 1 + ql`):
  the **w-form bracket** `(π/4 + atan((q−1)/(q+1)))/q`, `q = √t`, using the
  landed order-5/7 pair and the landed `π` bracket (`dWp`);
* `0 < t`: the shipped order-3/5 `dP3` bracket (`lk_matan_direct`, sound for
  every `t > 0`);
* `-1 < t ≤ 0`: the **sqrt-free order-9 artanh bracket** with `s = -t`
  `[1 + s/3 + s²/5 + s³/7 + s⁴/9, 1 + s/3 + s²/5 + s³/7 + s⁴/9 + s⁵/(1−s)]`
  (from the landed `lkB5_le_artanh`, `artanh_le_lkB5_add` and
  `lkB_matan_neg_eq`; width `s⁵/(1−s) ≤ 1.5e−4` on the wt0 cell).
  At `t = 0` it denotes `[1,1]` (`matan 0 = 1`).

The certificate carries the rational `√` bracket in the tag-8 node payload
`p1 = ql`, `p2 = qh` (2^−256 grid); `p0`/`p3` stay `dZero` and the widened
slot `dVB` always uses the old branches, so no structure/tag change is needed.

First channel (`dFBr`, bracketing `matanD`):
* `0 ≤ slot.lo`: the shipped constant `dB13 = [-1/3, 0]` (sound on all `t > 0`,
  `lkB_matanD_gt_zero_pos` / `matanD_neg` — in particular on `t > 1`);
* otherwise: `matanDD > 0` on the whole domain (`lkB_matanDD_pos`), so
  `matanD` is strictly increasing on `(-1, ∞)` (`lkB_matanD_strictMonoOn`)
  and the slot range is the endpoint hull `[dPointMD lo.lo, dPointMD hi.hi]`
  (`lkBMDpt`/`lkBMDslot` shapes); `dPointMD` special-cases *value* zero
  (`t.n = 0`, kernel-reducible — **not** `t = dZero`, since `⟨0,k⟩` is a
  different constructor with value `0`) to the exact `matanD 0 = -1/3`.

Second channel (`dSBr`, bracketing `matanDD`):
* `0 ≤ slot.lo`: the shipped constant `dB2 = [0, 2/5]` (sound on all `t > 0`,
  `lkB_matanDD_pos` / `lkB_matanDD_le_zero_of_pos`);
* otherwise: `matanDD` is antitone on the whole `(-1, ∞)`
  (`lkB_matanDD_antitoneOn`), so the slot range is
  `⟨dPointDD hi.lo, dPointDD lo.hi⟩` (`lkBMDDslot` shape); `dPointDD`
  special-cases value zero to the exact `matanDD 0 = 2/5`.

Gate (`dMatanOK`): `-1 < A.v.lo`, `-1 < (dVB A).lo`, order on both slots.
The old gate's `0 < A.v.lo` / `0 < (dVB A).lo` are the defect (a box containing
a negative child value can never pass); they are replaced, not weakened, by
the domain condition.  The w-form side conditions live in `dWOK` (checked by
the point bracket itself), so no extra gate field is needed.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Wt0W.Wt0JetKit
import Kepler.Text.TaylorSecond.LeafGenKit

namespace Kepler.Text.TaylorSecond
namespace Wt0Jet

open Kepler.Text

set_option autoImplicit false

/-! ## Small rational scalars -/

/-- `1/3`. -/
def dThird : QR := ⟨1, 2⟩
/-- `1/5`. -/
def dFifth : QR := ⟨1, 4⟩
/-- `1/7`. -/
def dSeventh : QR := ⟨1, 6⟩
/-- `1/9`. -/
def dNinth : QR := ⟨1, 8⟩
/-- `2/5`. -/
def dTwoFifths : QR := ⟨2, 4⟩
/-- `-1/3`. -/
def dNegThird : QR := ⟨-1, 2⟩
/-- `-1`. -/
def dNegOne : QR := ⟨-1, 0⟩
/-- `3`. -/
def dThree : QR := ⟨3, 0⟩
/-- `4`. -/
def dFour : QR := ⟨4, 0⟩

theorem toQ_dThird : dThird.toQ = (1 / 3 : ℚ) := by norm_num [dThird, QR.toQ]
theorem toQ_dFifth : dFifth.toQ = (1 / 5 : ℚ) := by norm_num [dFifth, QR.toQ]
theorem toQ_dSeventh : dSeventh.toQ = (1 / 7 : ℚ) := by norm_num [dSeventh, QR.toQ]
theorem toQ_dNinth : dNinth.toQ = (1 / 9 : ℚ) := by norm_num [dNinth, QR.toQ]
theorem toQ_dTwoFifths : dTwoFifths.toQ = (2 / 5 : ℚ) := by
  norm_num [dTwoFifths, QR.toQ]
theorem toQ_dNegThird : dNegThird.toQ = (-(1 / 3) : ℚ) := by
  norm_num [dNegThird, QR.toQ]
theorem toQ_dNegOne : dNegOne.toQ = (-1 : ℚ) := by norm_num [dNegOne, QR.toQ]
theorem toQ_dThree : dThree.toQ = (3 : ℚ) := by norm_num [dThree, QR.toQ]
theorem toQ_dFour : dFour.toQ = (4 : ℚ) := by norm_num [dFour, QR.toQ]

/-! ### The landed `π` bracket and `1/4` (w-form constants) -/

/-- `lkPIlo` (landed `LeafKit`) in `QR` form: `314159265 / 10^8`. -/
def dPIlo : QR := ⟨(314159265 : Int), 10 ^ 8 - 1⟩
/-- `lkPIhi` (landed `LeafKit`) in `QR` form: `314159266 / 10^8`. -/
def dPIhi : QR := ⟨(314159266 : Int), 10 ^ 8 - 1⟩
/-- `1/4`. -/
def dQuart : QR := ⟨(1 : Int), 3⟩

theorem toQ_dPIlo : dPIlo.toQ = lkPIlo := by norm_num [dPIlo, lkPIlo, QR.toQ]
theorem toQ_dPIhi : dPIhi.toQ = lkPIhi := by norm_num [dPIhi, lkPIhi, QR.toQ]
theorem toQ_dQuart : dQuart.toQ = (1 / 4 : ℚ) := by norm_num [dQuart, QR.toQ]

/-- A `QR` has value zero exactly when its stored numerator is zero.  This is
the kernel-reducible zero test the data step branches on. -/
theorem toQ_eq_zero_iff (t : QR) : t.toQ = 0 ↔ t.n = 0 := by
  constructor
  · intro h
    have hd : ((t.d : ℚ) + 1) ≠ 0 := by positivity
    rw [QR.toQ, div_eq_zero_iff] at h
    rcases h with h1 | h2
    · exact_mod_cast h1
    · exact absurd h2 hd
  · intro h
    rw [QR.toQ, h]
    simp

/-! ## The constant boxes of the positive branch -/

/-- The constant `matanDD` endpoint bracket `[0, 2/5]`. -/
def dB2 : QI := ⟨dZero, dTwoFifths⟩

theorem toQI_dB2 : dB2.toQI = QInterval.mk 0 (2 / 5) := by
  apply QInterval.ext'
  · norm_num [dB2, QI.toQI, QInterval.lo, QR.toQ, dZero]
  · norm_num [dB2, QI.toQI, QInterval.hi, QR.toQ, dTwoFifths]

/-- The constant `matan` value bracket `[0, 1]` (kept for API compatibility;
the data step no longer needs it: the widened-box value bracket is computed
from data). -/
def dB1 : QI := ⟨dZero, dOne⟩

theorem toQI_dB1 : dB1.toQI = QInterval.mk 0 1 := by
  apply QInterval.ext'
  · norm_num [dB1, QI.toQI, QInterval.lo, QR.toQ, dZero]
  · norm_num [dB1, QI.toQI, QInterval.hi, QR.toQ, dOne]

/-- The constant first-derivative bracket `[-1/3, 0]`. -/
def dB13 : QI := ⟨dNegThird, dZero⟩

theorem toQI_dB13 : dB13.toQI = QInterval.mk (-(1 / 3)) 0 := by
  apply QInterval.ext'
  · norm_num [dB13, QI.toQI, QInterval.lo, QR.toQ, dNegThird]
  · norm_num [dB13, QI.toQI, QInterval.hi, QR.toQ, dZero]

/-! ## The order-3/5 positive-branch endpoint bracket (`lk_matan_direct`) -/

/-- The order-3/5 direct-form `matan` point bracket, computed in `QR`:
`[1 − t/3 + t²/5 − t³/7, 1 − t/3 + t²/5]`.  Exact width `t³/7`. -/
def dP3 (t : QR) : QI :=
  let t2 := t.mul t
  let t3 := t2.mul t
  let s2 := QR.add (QR.sub dOne (t.mul dThird)) (t2.mul dFifth)
  ⟨QR.sub s2 (t3.mul dSeventh), s2⟩

theorem toQ_dP3_lo (t : QR) :
    (dP3 t).lo.toQ = 1 - t.toQ / 3 + t.toQ ^ 2 / 5 - t.toQ ^ 3 / 7 := by
  simp only [dP3, QI.lo, toQ_sub, toQ_add, toQ_mul, toQ_dOne, toQ_dThird,
    toQ_dFifth, toQ_dSeventh]
  ring1

theorem toQ_dP3_hi (t : QR) :
    (dP3 t).hi.toQ = 1 - t.toQ / 3 + t.toQ ^ 2 / 5 := by
  simp only [dP3, QI.hi, toQ_sub, toQ_add, toQ_mul, toQ_dOne, toQ_dThird,
    toQ_dFifth]
  ring1

theorem toQI_dP3 (t : QR) :
    (dP3 t).toQI
      = QInterval.mk (1 - t.toQ / 3 + t.toQ ^ 2 / 5 - t.toQ ^ 3 / 7)
        (1 - t.toQ / 3 + t.toQ ^ 2 / 5) := by
  apply QInterval.ext'
  · simpa only [QI.toQI, QInterval.lo] using toQ_dP3_lo t
  · simpa only [QI.toQI, QInterval.hi] using toQ_dP3_hi t

/-! ## The negative-branch order-9 value bracket (sqrt-free) -/

/-- Order-9 artanh value bracket for `-1 < t ≤ 0`, `s = -t`:
`[1 + s/3 + s²/5 + s³/7 + s⁴/9, 1 + s/3 + s²/5 + s³/7 + s⁴/9 + s⁵/(1−s)]`.
At `t = 0` this is `[1,1]` (`matan 0 = 1`).  The `1 − s` denominator needs
`t > -1`; the gate supplies it. -/
def dNegP (t : QR) : QI :=
  let s := t.neg
  let s2 := s.mul s
  let s3 := s2.mul s
  let s4 := s2.mul s2
  let base := QR.add (QR.add (QR.add (QR.add dOne (s.mul dThird))
    (s2.mul dFifth)) (s3.mul dSeventh)) (s4.mul dNinth)
  let tail := (s4.mul s).mul (QR.inv (QR.sub dOne s))
  ⟨base, QR.add base tail⟩

theorem toQ_dNegP_lo (t : QR) :
    (dNegP t).lo.toQ = 1 + (-t.toQ) / 3 + (-t.toQ) ^ 2 / 5
      + (-t.toQ) ^ 3 / 7 + (-t.toQ) ^ 4 / 9 := by
  simp only [dNegP, QI.lo, toQ_add, toQ_mul, toQ_neg, toQ_dOne, toQ_dThird,
    toQ_dFifth, toQ_dSeventh, toQ_dNinth]
  ring

theorem toQ_dNegP_hi (t : QR) :
    (dNegP t).hi.toQ = 1 + (-t.toQ) / 3 + (-t.toQ) ^ 2 / 5
      + (-t.toQ) ^ 3 / 7 + (-t.toQ) ^ 4 / 9
      + (-t.toQ) ^ 5 / (1 - (-t.toQ)) := by
  simp only [dNegP, QI.hi, toQ_add, toQ_mul, toQ_neg, toQ_inv, toQ_sub,
    toQ_dOne, toQ_dThird, toQ_dFifth, toQ_dSeventh, toQ_dNinth]
  field_simp

theorem toQI_dNegP (t : QR) :
    (dNegP t).toQI
      = QInterval.mk (1 + (-t.toQ) / 3 + (-t.toQ) ^ 2 / 5 + (-t.toQ) ^ 3 / 7
          + (-t.toQ) ^ 4 / 9)
        (1 + (-t.toQ) / 3 + (-t.toQ) ^ 2 / 5 + (-t.toQ) ^ 3 / 7
          + (-t.toQ) ^ 4 / 9 + (-t.toQ) ^ 5 / (1 - (-t.toQ))) := by
  apply QInterval.ext'
  · simpa only [QI.toQI, QInterval.lo] using toQ_dNegP_lo t
  · simpa only [QI.toQI, QInterval.hi] using toQ_dNegP_hi t

/-! ## The w-form point bracket for `t > 1` (`lk_matan_wplus` shape)

`atan(q) = π/4 + atan((q−1)/(q+1))` with `q = √t`; `atan(u)` is bracketed by the
landed order-5/7 pair `a7 ≤ atan ≤ a5`, `π/4` by the landed `lkPIlo/lkPIhi`. -/

/-- Order-5 truncation `u − u³/3 + u⁵/5` in `QR`. -/
def dA5 (x : QR) : QR :=
  let x2 := QR.mul x x
  let x3 := QR.mul x2 x
  let x5 := QR.mul x3 x2
  QR.add (QR.sub x (QR.mul x3 dThird)) (QR.mul x5 dFifth)

/-- Order-7 truncation `u − u³/3 + u⁵/5 − u⁷/7` in `QR`. -/
def dA7 (x : QR) : QR :=
  let x2 := QR.mul x x
  let x3 := QR.mul x2 x
  let x5 := QR.mul x3 x2
  let x7 := QR.mul x5 x2
  QR.sub (dA5 x) (QR.mul x7 dSeventh)

theorem toQ_dA5 (x : QR) :
    (dA5 x).toQ = x.toQ - x.toQ ^ 3 / 3 + x.toQ ^ 5 / 5 := by
  simp only [dA5, toQ_add, toQ_sub, toQ_mul, toQ_dThird, toQ_dFifth]
  ring

theorem toQ_dA7 (x : QR) :
    (dA7 x).toQ
      = x.toQ - x.toQ ^ 3 / 3 + x.toQ ^ 5 / 5 - x.toQ ^ 7 / 7 := by
  simp only [dA7, toQ_sub, toQ_mul, toQ_dSeventh]
  rw [toQ_dA5]
  ring

/-- **The w-form point bracket** (mirror of `lk_matan_wplus`): with
`ul = (ql−1)/(qh+1)`, `uh = (qh−1)/(ql+1)`,
`[ (πlo/4 + a7(ul)) / qh , (πhi/4 + a5(uh)) / ql ]`.  Soundness (`dWp_mem`)
requires the `dWOK` facts; without them the data step never takes this branch. -/
def dWp (ql qh : QR) : QI :=
  let ul : QR := QR.mul (QR.sub ql dOne) (QR.inv (QR.add qh dOne))
  let uh : QR := QR.mul (QR.sub qh dOne) (QR.inv (QR.add ql dOne))
  ⟨QR.mul (QR.add (QR.mul dPIlo dQuart) (dA7 ul)) (QR.inv qh),
   QR.mul (QR.add (QR.mul dPIhi dQuart) (dA5 uh)) (QR.inv ql)⟩

theorem toQ_dWp_lo (ql qh : QR) :
    (dWp ql qh).lo.toQ
      = (lkPIlo / 4 + ((ql.toQ - 1) / (qh.toQ + 1)
          - ((ql.toQ - 1) / (qh.toQ + 1)) ^ 3 / 3
          + ((ql.toQ - 1) / (qh.toQ + 1)) ^ 5 / 5
          - ((ql.toQ - 1) / (qh.toQ + 1)) ^ 7 / 7)) / qh.toQ := by
  simp only [dWp, QI.lo, toQ_mul, toQ_add, toQ_sub, toQ_inv, toQ_dOne,
    toQ_dPIlo, toQ_dQuart, toQ_dA7, toQ_dThird, toQ_dFifth, toQ_dSeventh,
    div_eq_mul_inv]
  ring

theorem toQ_dWp_hi (ql qh : QR) :
    (dWp ql qh).hi.toQ
      = (lkPIhi / 4 + ((qh.toQ - 1) / (ql.toQ + 1)
          - ((qh.toQ - 1) / (ql.toQ + 1)) ^ 3 / 3
          + ((qh.toQ - 1) / (ql.toQ + 1)) ^ 5 / 5)) / ql.toQ := by
  simp only [dWp, QI.hi, toQ_mul, toQ_add, toQ_sub, toQ_inv, toQ_dOne,
    toQ_dPIlo, toQ_dPIhi, toQ_dQuart, toQ_dA5, toQ_dThird, toQ_dFifth,
    div_eq_mul_inv]
  ring

theorem toQI_dWp (ql qh : QR) :
    (dWp ql qh).toQI
      = QInterval.mk
          ((lkPIlo / 4 + ((ql.toQ - 1) / (qh.toQ + 1)
            - ((ql.toQ - 1) / (qh.toQ + 1)) ^ 3 / 3
            + ((ql.toQ - 1) / (qh.toQ + 1)) ^ 5 / 5
            - ((ql.toQ - 1) / (qh.toQ + 1)) ^ 7 / 7)) / qh.toQ)
          ((lkPIhi / 4 + ((qh.toQ - 1) / (ql.toQ + 1)
            - ((qh.toQ - 1) / (ql.toQ + 1)) ^ 3 / 3
            + ((qh.toQ - 1) / (ql.toQ + 1)) ^ 5 / 5)) / ql.toQ) := by
  apply QInterval.ext'
  · simpa only [QI.toQI, QInterval.lo] using toQ_dWp_lo ql qh
  · simpa only [QI.toQI, QInterval.hi] using toQ_dWp_hi ql qh

/-- The w-form branch condition: all hypotheses of `lk_matan_wplus`, decided on
the data.  `dOne.lt t` first (cheapest exit for the old branches). -/
def dWOK (t ql qh : QR) : Bool :=
  dOne.lt t && dZero.lt ql && dOne.le ql && ql.le qh && dOne.le qh &&
    qh.lt (QR.add dOne ql) && (QR.mul ql ql).le t && t.le (QR.mul qh qh)

/-- Four-branch `matan` point bracket: w-form when `dWOK t ql qh` (so
`1 < t` and `ql² ≤ t ≤ qh²`), `dP3` for the other `t > 0`, `dNegP` otherwise.
With `ql = qh = dZero` this is exactly the shipped three-branch `dVPt`. -/
def dVPt (t ql qh : QR) : QI :=
  if dWOK t ql qh then dWp ql qh else if dZero.lt t then dP3 t else dNegP t

theorem dVPt_eq_dWp {t ql qh : QR} (h : dWOK t ql qh = true) :
    dVPt t ql qh = dWp ql qh := by
  unfold dVPt
  rw [if_pos h]

theorem dVPt_eq_old {t ql qh : QR} (h : ¬ dWOK t ql qh = true) :
    dVPt t ql qh = (if dZero.lt t then dP3 t else dNegP t) := by
  unfold dVPt
  rw [if_neg h]

/-! ## The first/second channel point brackets -/

/-- Point `matanD` bracket from a point `matan` bracket (`lkBMDpt` shape,
`= (1/(1+t) − V)·(1/(2t))`); value zero (`t.n = 0`) is the exact
`matanD 0 = -1/3`. -/
def dPointMD (t : QR) (V : QI) : QI :=
  if t.n = 0 then QI.const dNegThird
  else (((QI.const dOne).add (QI.const t)).inv.sub V).mul
    (((QI.const dTwo).mul (QI.const t)).inv)

theorem toQI_dPointMD (t : QR) (V : QI) :
    (dPointMD t V).toQI
      = (if t.toQ = 0 then QInterval.const (-(1 / 3))
        else (((QInterval.const 1).add (QInterval.const t.toQ)).inv.sub V.toQI).mul
          (((QInterval.const 2).mul (QInterval.const t.toQ)).inv)) := by
  by_cases h : t.toQ = 0
  · rw [if_pos h]
    have hn : t.n = 0 := (toQ_eq_zero_iff t).mp h
    rw [show dPointMD t V = QI.const dNegThird from by
      simp only [dPointMD, hn, if_true]]
    simp only [toQI_const, toQ_dNegThird]
  · rw [if_neg h]
    have hn : ¬ t.n = 0 := fun hh => h ((toQ_eq_zero_iff t).mpr hh)
    rw [show dPointMD t V
        = (((QI.const dOne).add (QI.const t)).inv.sub V).mul
          (((QI.const dTwo).mul (QI.const t)).inv) from by
      simp only [dPointMD, hn, if_false]]
    simp only [toQI_mul, toQI_add, toQI_inv, toQI_sub, toQI_const, toQ_dOne,
      toQ_dTwo]

/-- Point `matanDD` bracket from a point `matan` bracket (`lkBDDpt` shape,
`= −(3/(4t²))·(1/(1+t) − V) − 1/(2t(1+t)²)`); value zero is the exact
`matanDD 0 = 2/5`. -/
def dPointDD (t : QR) (V : QI) : QI :=
  if t.n = 0 then QI.const dTwoFifths
  else
    let c1 := QR.mul dThree (QR.inv (QR.mul dFour (QR.mul t t)))
    let c2 := QR.inv (QR.mul (QR.mul dTwo t)
      (QR.mul (QR.add dOne t) (QR.add dOne t)))
    (((QI.const c1).mul ((QI.const (QR.inv (QR.add dOne t))).sub V)).neg).sub
      (QI.const c2)

theorem toQ_dPointDD_c1 (t : QR) :
    (QR.mul dThree (QR.inv (QR.mul dFour (QR.mul t t)))).toQ
      = 3 / (4 * t.toQ * t.toQ) := by
  simp only [toQ_mul, toQ_inv, toQ_dFour, toQ_dThree]
  field_simp

theorem toQ_dPointDD_c2 (t : QR) :
    (QR.inv (QR.mul (QR.mul dTwo t)
      (QR.mul (QR.add dOne t) (QR.add dOne t)))).toQ
      = 1 / (2 * t.toQ * (1 + t.toQ) ^ 2) := by
  simp only [toQ_mul, toQ_inv, toQ_add, toQ_dOne, toQ_dTwo]
  field_simp

theorem toQI_dPointDD (t : QR) (V : QI) :
    (dPointDD t V).toQI
      = (if t.toQ = 0 then QInterval.const (2 / 5)
        else (((QInterval.const (3 / (4 * t.toQ * t.toQ))).mul
            ((QInterval.const (1 / (1 + t.toQ))).sub V.toQI)).neg).sub
          (QInterval.const (1 / (2 * t.toQ * (1 + t.toQ) ^ 2)))) := by
  by_cases h : t.toQ = 0
  · rw [if_pos h]
    have hn : t.n = 0 := (toQ_eq_zero_iff t).mp h
    rw [show dPointDD t V = QI.const dTwoFifths from by
      simp only [dPointDD, hn, if_true]]
    simp only [toQI_const, toQ_dTwoFifths]
  · rw [if_neg h]
    have hn : ¬ t.n = 0 := fun hh => h ((toQ_eq_zero_iff t).mpr hh)
    rw [show dPointDD t V
        = (((QI.const (QR.mul dThree (QR.inv (QR.mul dFour (QR.mul t t))))).mul
            ((QI.const (QR.inv (QR.add dOne t))).sub V)).neg).sub
          (QI.const (QR.inv (QR.mul (QR.mul dTwo t)
            (QR.mul (QR.add dOne t) (QR.add dOne t))))) from by
      simp only [dPointDD, hn, if_false]]
    simp only [toQI_sub, toQI_neg, toQI_mul, toQI_sub, toQI_const]
    rw [toQ_dPointDD_c1, toQ_dPointDD_c2, toQ_inv, toQ_add, toQ_dOne]
    simp only [one_div]

/-! ## The coherent envelopes (`gM`/`gMDD` of `LeafGenKit`) -/

/-- Coherent `matan` value interval from the two endpoint brackets. -/
def dGM (Plo Phi : QI) : QI := ⟨Phi.lo, Plo.hi⟩

theorem toQI_dGM (Plo Phi : QI) : (dGM Plo Phi).toQI = gM Plo.toQI Phi.toQI := by
  apply QInterval.ext'
  · simp only [dGM, gM, QI.toQI, QInterval.lo]
  · simp only [dGM, gM, QI.toQI, QInterval.hi]

/-- Coherent `matanDD` interval from the two endpoint `matanDD` brackets
(`lkBMDDslot` shape). -/
def dGMDD (Dl Dh : QI) : QI := ⟨Dh.lo, Dl.hi⟩

theorem toQI_dGMDD (Dl Dh : QI) : (dGMDD Dl Dh).toQI = gMDD Dl.toQI Dh.toQI := by
  apply QInterval.ext'
  · simp only [dGMDD, gMDD, QI.toQI, QInterval.lo]
  · simp only [dGMDD, gMDD, QI.toQI, QInterval.hi]

/-- First channel over a slot: shipped constant for `0 ≤ lo`, else the
increasing-`matanD` endpoint hull (`lkBMDslot` shape). -/
def dFBr (TI Plo Phi : QI) : QI :=
  if dZero.le TI.lo then dB13
  else ⟨(dPointMD TI.lo Plo).lo, (dPointMD TI.hi Phi).hi⟩

theorem toQI_dFBr (TI Plo Phi : QI) :
    (dFBr TI Plo Phi).toQI
      = (if (0 : ℚ) ≤ TI.lo.toQ then QInterval.mk (-(1 / 3)) 0
        else QInterval.mk (dPointMD TI.lo Plo).toQI.lo
          (dPointMD TI.hi Phi).toQI.hi) := by
  by_cases h : (0 : ℚ) ≤ TI.lo.toQ
  · have hz : dZero.toQ = (0 : ℚ) := toQ_dZero
    have hb : dZero.le TI.lo = true := (toQ_le dZero TI.lo).mpr (by rw [hz]; exact h)
    rw [if_pos h, show dFBr TI Plo Phi = dB13 from by unfold dFBr; rw [if_pos hb]]
    simp only [toQI_dB13]
  · have hz : dZero.toQ = (0 : ℚ) := toQ_dZero
    have hb : ¬ dZero.le TI.lo = true := fun hh => h (by
      have h' := (toQ_le dZero TI.lo).mp hh
      rw [toQ_dZero] at h'
      exact h')
    rw [if_neg h, show dFBr TI Plo Phi
        = ⟨(dPointMD TI.lo Plo).lo, (dPointMD TI.hi Phi).hi⟩ from by
      unfold dFBr; rw [if_neg hb]]
    simp only [QI.toQI]

/-- Second channel over a slot: shipped constant for `0 ≤ lo`, else the
antitone-`matanDD` endpoint hull. -/
def dSBr (TI Plo Phi : QI) : QI :=
  if dZero.le TI.lo then dB2
  else dGMDD (dPointDD TI.lo Plo) (dPointDD TI.hi Phi)

theorem toQI_dSBr (TI Plo Phi : QI) :
    (dSBr TI Plo Phi).toQI
      = (if (0 : ℚ) ≤ TI.lo.toQ then QInterval.mk 0 (2 / 5)
        else QInterval.mk (dPointDD TI.hi Phi).toQI.lo
          (dPointDD TI.lo Plo).toQI.hi) := by
  by_cases h : (0 : ℚ) ≤ TI.lo.toQ
  · have hz : dZero.toQ = (0 : ℚ) := toQ_dZero
    have hb : dZero.le TI.lo = true := (toQ_le dZero TI.lo).mpr (by rw [hz]; exact h)
    rw [if_pos h, show dSBr TI Plo Phi = dB2 from by unfold dSBr; rw [if_pos hb]]
    simp only [toQI_dB2]
  · have hz : dZero.toQ = (0 : ℚ) := toQ_dZero
    have hb : ¬ dZero.le TI.lo = true := fun hh => h (by
      have h' := (toQ_le dZero TI.lo).mp hh
      rw [toQ_dZero] at h'
      exact h')
    rw [if_neg h, show dSBr TI Plo Phi
        = dGMDD (dPointDD TI.lo Plo) (dPointDD TI.hi Phi) from by
      unfold dSBr; rw [if_neg hb]]
    simp only [dGMDD, QI.toQI]

/-! ## The `matan` data step -/

/-- The six boxes of a `matan` step: the two child-slot endpoint brackets, the
child-slot value hull, the child-slot first bracket, and the widened-slot
first/second brackets (the widened-slot value hull is only needed by the
soundness proof).  `(ql,qh)` is the rational `√` bracket of the child slot
`A.v` (w-form payload); the widened slot uses `(dZero,dZero)` (old branches). -/
def dMatanBoxes (w0 w1 w2 : QR) (A : JetD) (ql qh : QR) :
    QI × QI × QI × QI × QI × QI :=
  let Plo := dVPt A.v.lo ql qh
  let Phi := dVPt A.v.hi ql qh
  let V := dGM Plo Phi
  let UF := dFBr A.v Plo Phi
  let VB := dVB w0 w1 w2 A
  let Qlo := dVPt VB.lo dZero dZero
  let Qhi := dVPt VB.hi dZero dZero
  ⟨Plo, Phi, V, UF, dFBr VB Qlo Qhi, dSBr VB Qlo Qhi⟩

/-- **The `matan` data step** (four-branch boxes; with `ql = qh = dZero` every
channel is exactly the shipped three-branch cheap-P3 step). -/
def dMatan (w0 w1 w2 : QR) (A : JetD) (ql qh : QR) : JetD :=
  let Plo := dVPt A.v.lo ql qh
  let Phi := dVPt A.v.hi ql qh
  let V := dGM Plo Phi
  let UF := dFBr A.v Plo Phi
  let VB := dVB w0 w1 w2 A
  let Qlo := dVPt VB.lo dZero dZero
  let Qhi := dVPt VB.hi dZero dZero
  let UBF := dFBr VB Qlo Qhi
  let UBS := dSBr VB Qlo Qhi
  let PA : Fin 3 → QI := fun i => dPB w0 w1 w2 A i
  { v := roundQI V
    g0 := roundQI (QI.mul UF A.g0)
    g1 := roundQI (QI.mul UF A.g1)
    g2 := roundQI (QI.mul UF A.g2)
    e00 := roundQI (QI.add (QI.mul (QI.mul UBS (PA 0)) (PA 0)) (QI.mul UBF A.e00))
    e10 := roundQI (QI.add (QI.mul (QI.mul UBS (PA 0)) (PA 1)) (QI.mul UBF A.e10))
    e20 := roundQI (QI.add (QI.mul (QI.mul UBS (PA 0)) (PA 2)) (QI.mul UBF A.e20))
    e11 := roundQI (QI.add (QI.mul (QI.mul UBS (PA 1)) (PA 1)) (QI.mul UBF A.e11))
    e21 := roundQI (QI.add (QI.mul (QI.mul UBS (PA 1)) (PA 2)) (QI.mul UBF A.e21))
    e22 := roundQI (QI.add (QI.mul (QI.mul UBS (PA 2)) (PA 2)) (QI.mul UBF A.e22)) }

/-- The data side conditions of the `matan` step: both slots (`A.v` and the
widened `dVB`) lie inside the `matan` domain `(-1, ∞)` and are ordered.  This
replaces the shipped positivity gate `0 < A.v.lo ∧ 0 < (dVB A).lo`, which no
box containing a negative child value can satisfy. -/
def dMatanOK (w0 w1 w2 : QR) (A : JetD) : Bool :=
  dNegOne.lt A.v.lo && A.v.lo.le A.v.hi &&
    dNegOne.lt (dVB w0 w1 w2 A).lo && (dVB w0 w1 w2 A).lo.le (dVB w0 w1 w2 A).hi

/-! ## NLI6 jet data (relocated verbatim from the former top-level `lean/Wt0MatanData.lean`,
6D batch 1 `ed756f2c`; dedup 2026-11-30: top-level file deleted, its 17 clashing names
resolved in favour of the bank-verified bodies above. The shared scalar/box declarations
(`dThird`, `dFifth`, `dSeventh`, `dNinth`, `dThree`, `dGM`, `dGMDD`, `dMatan`,
`dMatanBoxes`, `dMatanOK`, …) are the ones in this module, not the old top-level forms. -/

/-! ## Small rational scalars (NLI6 extras; common scalars live above) -/

/-- `1/4`. -/
def dQuarter : QR := ⟨1, 3⟩
/-- `1/11`. -/
def dEleventh : QR := ⟨1, 10⟩

theorem toQ_dQuarter : dQuarter.toQ = (1 / 4 : ℚ) := by norm_num [dQuarter, QR.toQ]
theorem toQ_dEleventh : dEleventh.toQ = (1 / 11 : ℚ) := by norm_num [dEleventh, QR.toQ]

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

/-! ## The coherent envelopes (NLI6 `dGMD`; `gM`/`gMDD` companions above) -/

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

end Wt0Jet
end Kepler.Text.TaylorSecond
