import Kepler.Graphs.ProdCert.V2.Checker

/-!
# Pure-Kernel Negative Controls for `ProdCert` v2 (`checkPackedIsoDagV2` & `checkRootPathV2`)

Verifies via pure kernel reduction (`by decide +kernel`, zero `native_decide`) that
`ProdCert` v2 rejects tampered, truncated, and fabricated certificates on `Seed 3` (Hex).
-/

namespace Kepler.Graphs.ProdCert.V2.NegTest

open Kepler.Graphs.ProdCert.V2

/-- Negative control 1: truncated/empty certificate on Hex seed (`Seed 3`) is rejected. -/
theorem neg_truncated_seed :
    checkPackedIsoDagV2 3 [] [] (Seed 3) [] = false := by
  decide +kernel

/-- Negative control 2: fabricated `prunedB1` claim on Hex seed (`Seed 3`) is rejected. -/
theorem neg_fake_b1_seed :
    checkPackedIsoDagV2 3 [] [] (Seed 3) [16] = false := by
  decide +kernel

/-- Negative control 3: fabricated `b2SingleFast` claim (`v = 0`) on Hex seed is rejected. -/
theorem neg_fake_b2_single_seed :
    checkPackedIsoDagV2 3 [] [] (Seed 3) [1] = false := by
  decide +kernel

/-- Negative control 4: fabricated `b2PairFast` claim (`u = 0, v = 1`) on Hex seed is rejected. -/
theorem neg_fake_b2_pair_seed :
    checkPackedIsoDagV2 3 [] [] (Seed 3) [521] = false := by
  decide +kernel

/-- Negative control 5: fabricated `final` archive-hit claim on non-final Hex seed is rejected. -/
theorem neg_fake_final_seed :
    checkPackedIsoDagV2 3 [] [] (Seed 3) [6] = false := by
  decide +kernel

/-- Negative control 6: tampered `checkRootPathV2` claiming `Seed 3` equals its own child is rejected. -/
theorem neg_tampered_rootpath :
    checkRootPathV2 3 [(3, 0)] (Seed 3) = false := by
  decide +kernel

end Kepler.Graphs.ProdCert.V2.NegTest
