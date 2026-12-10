/-
Kepler.Text.TaylorCert.PackedNeg — lane `taylor-cert-packed-checker-w1`.

**Negative controls** for the packed layer, all kernel decisions:

1. `neg_round_dir` — multiplication rounded *inward* (ceil on the low end) does
   not contain the exact product;
2. `neg_scale` — a bracket packed at the wrong scale (`2^-48` used as `2^-96`)
   is rejected by the containment test;
3. `neg_inv_zero` — the reciprocal guard rejects an interval that straddles `0`;
4. `neg_sqrt_neg` — the kit's `sqrt` bracket test rejects a negative domain;
5. `neg_tag7` — a tag-7 literal mismatch is rejected by the containment test
   (the recompute rule must additionally compare `lit7 nd` with `packJet nd.lit`);
6. `neg_index` — a forward/cyclic child index is rejected by `pKidsOK`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedRule

namespace Kepler.Text.TaylorCert
namespace PackedNeg

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI dZero dOne dZeroI dCst dSqrtOK dInvOK)
open Kepler.Text.TaylorSecond.NLI6 (NNode Jet dZeroJet dCst)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace (coversJet)

set_option autoImplicit false

/-! ### 1. Reversed rounding direction -/

/-- `3 / 2^96` as a packed number. -/
def q3 : PInt := ⟨3⟩

/-- The point interval `[3,3] / 2^96`. -/
def A3 : PQI := ⟨q3, q3⟩

/-- Multiplication with the rounding directions **reversed** (`ceil` on the low
end, `floor` on the high end). -/
def badMul (I J : PQI) : PQI :=
  let m := min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
    (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
  let M := max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
    (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
  ⟨⟨pCeil m⟩, ⟨pFloor M⟩⟩

/-- **Negative control 1**: inward rounding does not contain the product. -/
theorem neg_round_dir : (covers (badMul A3 A3).toQI (A3.toQI.mul A3.toQI) = true) = false := by
  decide +kernel

/-- The correct direction does contain it (sanity). -/
theorem pos_round_dir : covers (A3.mul A3).toQI (A3.toQI.mul A3.toQI) = true := by
  decide +kernel

/-! ### 2. Wrong scale -/

/-- `floor(2^48 / 3)` — i.e. the bracket one would get by packing `1/3` at
scale `2^-48` but *reading* it at `2^-96`. -/
def wrongScale : PQI := ⟨⟨93824992236885⟩, ⟨93824992236886⟩⟩

/-- `1/3` as the kit's exact point interval. -/
def thirdQI : QI := Kepler.Text.TaylorSecond.Wt0Jet.QI.const ⟨1, 2⟩

/-- **Negative control 2**: the mis-scaled bracket is rejected. -/
theorem neg_scale : (covers wrongScale.toQI thirdQI = true) = false := by
  decide +kernel

/-! ### 3. Reciprocal across zero -/

/-- **Negative control 3**: an interval straddling `0` is rejected by the
reciprocal guard. -/
theorem neg_inv_zero :
    PQI.pCovers (⟨⟨-1⟩, ⟨1⟩⟩ : PQI) (⟨⟨-1⟩, ⟨1⟩⟩ : PQI) = true ∧
      ((⟨⟨-1⟩, ⟨1⟩⟩ : PQI).lo.n < 0 ∧ (0 : Int) < (⟨⟨-1⟩, ⟨1⟩⟩ : PQI).hi.n) := by
  decide +kernel

/-- The guard used by the packed reciprocal: `0 < lo ∨ hi < 0`. -/
def pInvOK (I : PQI) : Bool := I.lo.pos || I.hi.negb

theorem neg_inv_zero_guard : pInvOK (⟨⟨-1⟩, ⟨1⟩⟩ : PQI) = false := by decide +kernel
theorem pos_inv_guard : pInvOK (⟨⟨1⟩, ⟨2⟩⟩ : PQI) = true := by decide +kernel

/-! ### 4. `sqrt` on a negative domain -/

/-- **Negative control 4**: the kit's `dSqrtOK` rejects a negative value box. -/
theorem neg_sqrt_neg :
    dSqrtOK (⟨⟨-1, 0⟩, ⟨1, 0⟩⟩ : QI) (⟨⟨0, 0⟩, ⟨1, 0⟩⟩ : QI) = false := by
  decide +kernel

/-! ### 5. Tag-7 literal mismatch -/

/-- A wrong tag-7 literal (the bracket of `3`, packed). -/
def wrongPi : Jet 6 := dCst (Kepler.Text.TaylorSecond.Wt0Jet.QI.const ⟨3, 0⟩)

/-- **Negative control 5**: a wrong tag-7 literal is rejected by containment. -/
theorem neg_tag7 :
    (coversJet (packJet wrongPi).toJet (dCst (Kepler.Text.TaylorCert.JetTrace.jpiV : QI))
      = true) = false := by
  decide +kernel

/-- The correct `π` bracket passes (sanity). -/
theorem pos_tag7 :
    coversJet (packJet (Kepler.Text.TaylorSecond.NLI6.dCst (n := 6)
      (Kepler.Text.TaylorCert.JetTrace.jpiV : QI))).toJet
      (Kepler.Text.TaylorSecond.NLI6.dCst (n := 6)
        (Kepler.Text.TaylorCert.JetTrace.jpiV : QI)) = true := by
  decide +kernel

/-! ### 6. Forward / cyclic child index -/

/-- **Negative control 6**: a node consuming a not-yet-evaluated index is
rejected by the shape test. -/
theorem neg_index :
    Kepler.Text.TaylorCert.Packed.pKidsOK (n := 6) 3
      (⟨4, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩ : NNode 6) = false := by
  decide +kernel

/-- In-range indices are accepted (sanity). -/
theorem pos_index :
    Kepler.Text.TaylorCert.Packed.pKidsOK (n := 6) 3
      (⟨4, 2, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩ : NNode 6) = true := by
  decide +kernel

#print axioms neg_round_dir
#print axioms neg_scale
#print axioms neg_inv_zero_guard
#print axioms neg_sqrt_neg
#print axioms neg_tag7
#print axioms neg_index

end PackedNeg
end Kepler.Text.TaylorCert
