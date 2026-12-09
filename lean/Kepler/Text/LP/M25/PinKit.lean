/-
  Kepler.Text.LP.M25.PinKit — reduced-pin packed decoders (lane `hlp-m25-faceonly-w1`).

  M-05 pins (`Kepler.LP.M05.PinKit`) decode columns with objective = `ln`
  indicator (bound certificates).  The M2.5 reduced pins are Farkas-shaped:
  the LPCM objective is identically zero, the terminal contradiction coming
  from the row system + main row instead of a `gamma < 12` bound.  This kit
  adds the zero-objective column decoder; `decRhss` is reused from
  `LpPackedCheck` and `decMultsI` from `Kepler.LP.M05.PinKit`.

  Trust: definitions only, no axiom/sorry/native_decide; the consumer's
  kernel `decide` is the trust boundary (these decoders are part of the
  checked data path).
-/
import Kepler.LP.M05.PinKit
import LpPackedCheck

set_option maxRecDepth 100000

namespace Kepler.Text.LP.M25

open Kepler.LP

/-- Decode `k` columns directly as `(objective, column)` pairs with the
objective identically zero (Farkas-shaped pins). -/
def decCsZero (Wc : Nat) (j : Nat) (s : Nat) (k : Nat) :
    List (Int × ColI) × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let c := s % 65536
      let s1 := s / 65536
      let (es, s2) := LpPackedCheck.decEntries Wc s1 c
      let (rest, s3) := decCsZero Wc (j + 1) s2 k
      ((0, es) :: rest, s3)

end Kepler.Text.LP.M25
