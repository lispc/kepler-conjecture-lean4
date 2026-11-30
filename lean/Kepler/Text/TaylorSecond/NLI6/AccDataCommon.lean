/-
Kepler.Text.TaylorSecond.NLI6.AccDataCommon — lane `nli6d-repr-w1` (2026-11-30).

Shared grid-literal helpers of the accumulator-chain data modules
(`AccData264` / `AccData229`): every `roundQI` endpoint carries the fixed
denominator `2^256 - 1`, so a grid endpoint is just its integer numerator.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.AccKit
import Kepler.Text.TaylorSecond.NLI6.Cert6Defs

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI)

set_option autoImplicit false

-- Grid-literal helpers, namespaced to avoid the Step-5 `ChainData264`
-- names (`Nli6d.qrB` etc. live there already).
namespace Acc

/-- The grid denominator every `roundQI` endpoint carries: `2^256 - 1`. -/
def denB : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639935

/-- A grid-rounded `QR` endpoint. -/
def qrB (n : Int) : QR := ⟨n, denB⟩

/-- A grid-rounded `QI` (both endpoints on the grid). -/
def qiB (a b : Int) : QI := ⟨qrB a, qrB b⟩

end Acc

end NLI6
end Kepler.Text.TaylorSecond
