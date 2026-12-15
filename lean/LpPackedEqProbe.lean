/-
  LpPackedEqProbe — WO-2 acceptance probe (lane `lp-wo2-packed-landing-w1`,
  2026-12-08).  Samples 4 of the 672 landed packed batch modules (one per
  shard A–D, full precision spread p3–p7 over the sampled records), proves
  the batch-level packedEq conjunctions and the per-record decode faces
  (LP and dual `Y`) against the landed Phase A kit (`LpTermBBound`/`LpSemR`
  via `LpPackedEq`), and prints `#print axioms` on every face.

  Negative control: `PackedNegCtl` (same batch source, ONE payload hex
  digit flipped in the 3rd record's `LlC`) must fail to compile (rc=1) —
  the kernel `decide` binds the bytes.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; every new
  theorem here is a composition of landed facts plus `rfl`/congruence.
-/
import Kepler.LP.Legacy.LpTermBBound
import Kepler.LP.Legacy.LpSemR
import Kepler.LP.Legacy.LpPackedEq
import Kepler.LP.M05.Packed.PackedA0070
import Kepler.LP.M05.Packed.PackedB0111
import Kepler.LP.M05.Packed.PackedC0112
import Kepler.LP.M05.Packed.PackedD0145

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! ## §0 The generic packed-route wiring (from `LpPackedEq`) -/
#print axioms Kepler.Text.LP.G5.payload_of_packedEq
#print axioms Kepler.Text.LP.G5.TermB.ofPinPacked
#print axioms Kepler.Text.LP.G5.TermBound.sound_packed
#print axioms Kepler.Text.LP.G5.pinLpOf_congr
#print axioms Kepler.Text.LP.G5.pinYOf_congr

/-! ## §1 Batch `PackedA0070` (shard A, 64 records, precisions ['3', '4', '5', '6', '7']) -/

/-- Batch-level packedEq face: all 64 per-record kernel `decide`
theorems of the landed batch, aggregated (proof = projections of the
landed theorem names). -/
theorem packedEq_all_PackedA0070 :
    Kepler.LP.M05.T223336279535t2870.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2870_LlC ∧
    Kepler.LP.M05.T223336279535t2870.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2870_LlB ∧
    Kepler.LP.M05.T223336279535t2870.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2870_LlM ∧
    Kepler.LP.M05.T223336279535t2874.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2874_LlC ∧
    Kepler.LP.M05.T223336279535t2874.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2874_LlB ∧
    Kepler.LP.M05.T223336279535t2874.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2874_LlM ∧
    Kepler.LP.M05.T223336279535t2904.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2904_LlC ∧
    Kepler.LP.M05.T223336279535t2904.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2904_LlB ∧
    Kepler.LP.M05.T223336279535t2904.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2904_LlM ∧
    Kepler.LP.M05.T223336279535t2866.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2866_LlC ∧
    Kepler.LP.M05.T223336279535t2866.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2866_LlB ∧
    Kepler.LP.M05.T223336279535t2866.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2866_LlM ∧
    Kepler.LP.M05.T223336279535t2868.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2868_LlC ∧
    Kepler.LP.M05.T223336279535t2868.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2868_LlB ∧
    Kepler.LP.M05.T223336279535t2868.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2868_LlM ∧
    Kepler.LP.M05.T223336279535t2869.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2869_LlC ∧
    Kepler.LP.M05.T223336279535t2869.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2869_LlB ∧
    Kepler.LP.M05.T223336279535t2869.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2869_LlM ∧
    Kepler.LP.M05.T223336279535t2875.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2875_LlC ∧
    Kepler.LP.M05.T223336279535t2875.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2875_LlB ∧
    Kepler.LP.M05.T223336279535t2875.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2875_LlM ∧
    Kepler.LP.M05.T223336279535t2877.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2877_LlC ∧
    Kepler.LP.M05.T223336279535t2877.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2877_LlB ∧
    Kepler.LP.M05.T223336279535t2877.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2877_LlM ∧
    Kepler.LP.M05.T223336279535t2878.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2878_LlC ∧
    Kepler.LP.M05.T223336279535t2878.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2878_LlB ∧
    Kepler.LP.M05.T223336279535t2878.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2878_LlM ∧
    Kepler.LP.M05.T223336279535t2879.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2879_LlC ∧
    Kepler.LP.M05.T223336279535t2879.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2879_LlB ∧
    Kepler.LP.M05.T223336279535t2879.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2879_LlM ∧
    Kepler.LP.M05.T223336279535t2880.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2880_LlC ∧
    Kepler.LP.M05.T223336279535t2880.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2880_LlB ∧
    Kepler.LP.M05.T223336279535t2880.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2880_LlM ∧
    Kepler.LP.M05.T223336279535t2881.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2881_LlC ∧
    Kepler.LP.M05.T223336279535t2881.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2881_LlB ∧
    Kepler.LP.M05.T223336279535t2881.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2881_LlM ∧
    Kepler.LP.M05.T223336279535t2882.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2882_LlC ∧
    Kepler.LP.M05.T223336279535t2882.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2882_LlB ∧
    Kepler.LP.M05.T223336279535t2882.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2882_LlM ∧
    Kepler.LP.M05.T223336279535t2886.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2886_LlC ∧
    Kepler.LP.M05.T223336279535t2886.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2886_LlB ∧
    Kepler.LP.M05.T223336279535t2886.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2886_LlM ∧
    Kepler.LP.M05.T223336279535t2887.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2887_LlC ∧
    Kepler.LP.M05.T223336279535t2887.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2887_LlB ∧
    Kepler.LP.M05.T223336279535t2887.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2887_LlM ∧
    Kepler.LP.M05.T223336279535t2889.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2889_LlC ∧
    Kepler.LP.M05.T223336279535t2889.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2889_LlB ∧
    Kepler.LP.M05.T223336279535t2889.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2889_LlM ∧
    Kepler.LP.M05.T223336279535t2890.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2890_LlC ∧
    Kepler.LP.M05.T223336279535t2890.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2890_LlB ∧
    Kepler.LP.M05.T223336279535t2890.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2890_LlM ∧
    Kepler.LP.M05.T223336279535t2891.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2891_LlC ∧
    Kepler.LP.M05.T223336279535t2891.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2891_LlB ∧
    Kepler.LP.M05.T223336279535t2891.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2891_LlM ∧
    Kepler.LP.M05.T223336279535t2892.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2892_LlC ∧
    Kepler.LP.M05.T223336279535t2892.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2892_LlB ∧
    Kepler.LP.M05.T223336279535t2892.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2892_LlM ∧
    Kepler.LP.M05.T223336279535t2894.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2894_LlC ∧
    Kepler.LP.M05.T223336279535t2894.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2894_LlB ∧
    Kepler.LP.M05.T223336279535t2894.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2894_LlM ∧
    Kepler.LP.M05.T223336279535t2895.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2895_LlC ∧
    Kepler.LP.M05.T223336279535t2895.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2895_LlB ∧
    Kepler.LP.M05.T223336279535t2895.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2895_LlM ∧
    Kepler.LP.M05.T223336279535t2897.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2897_LlC ∧
    Kepler.LP.M05.T223336279535t2897.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2897_LlB ∧
    Kepler.LP.M05.T223336279535t2897.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2897_LlM ∧
    Kepler.LP.M05.T223336279535t2898.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2898_LlC ∧
    Kepler.LP.M05.T223336279535t2898.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2898_LlB ∧
    Kepler.LP.M05.T223336279535t2898.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2898_LlM ∧
    Kepler.LP.M05.T223336279535t2899.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2899_LlC ∧
    Kepler.LP.M05.T223336279535t2899.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2899_LlB ∧
    Kepler.LP.M05.T223336279535t2899.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2899_LlM ∧
    Kepler.LP.M05.T223336279535t2900.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2900_LlC ∧
    Kepler.LP.M05.T223336279535t2900.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2900_LlB ∧
    Kepler.LP.M05.T223336279535t2900.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2900_LlM ∧
    Kepler.LP.M05.T223336279535t2901.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2901_LlC ∧
    Kepler.LP.M05.T223336279535t2901.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2901_LlB ∧
    Kepler.LP.M05.T223336279535t2901.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2901_LlM ∧
    Kepler.LP.M05.T223336279535t2902.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2902_LlC ∧
    Kepler.LP.M05.T223336279535t2902.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2902_LlB ∧
    Kepler.LP.M05.T223336279535t2902.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2902_LlM ∧
    Kepler.LP.M05.T223336279535t2903.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2903_LlC ∧
    Kepler.LP.M05.T223336279535t2903.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2903_LlB ∧
    Kepler.LP.M05.T223336279535t2903.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2903_LlM ∧
    Kepler.LP.M05.T223336279535t2907.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2907_LlC ∧
    Kepler.LP.M05.T223336279535t2907.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2907_LlB ∧
    Kepler.LP.M05.T223336279535t2907.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2907_LlM ∧
    Kepler.LP.M05.T223336279535t2910.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2910_LlC ∧
    Kepler.LP.M05.T223336279535t2910.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2910_LlB ∧
    Kepler.LP.M05.T223336279535t2910.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2910_LlM ∧
    Kepler.LP.M05.T223336279535t2914.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2914_LlC ∧
    Kepler.LP.M05.T223336279535t2914.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2914_LlB ∧
    Kepler.LP.M05.T223336279535t2914.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2914_LlM ∧
    Kepler.LP.M05.T223336279535t2915.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2915_LlC ∧
    Kepler.LP.M05.T223336279535t2915.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2915_LlB ∧
    Kepler.LP.M05.T223336279535t2915.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2915_LlM ∧
    Kepler.LP.M05.T223336279535t2916.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2916_LlC ∧
    Kepler.LP.M05.T223336279535t2916.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2916_LlB ∧
    Kepler.LP.M05.T223336279535t2916.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2916_LlM ∧
    Kepler.LP.M05.T223336279535t2917.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2917_LlC ∧
    Kepler.LP.M05.T223336279535t2917.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2917_LlB ∧
    Kepler.LP.M05.T223336279535t2917.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2917_LlM ∧
    Kepler.LP.M05.T223336279535t2918.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2918_LlC ∧
    Kepler.LP.M05.T223336279535t2918.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2918_LlB ∧
    Kepler.LP.M05.T223336279535t2918.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2918_LlM ∧
    Kepler.LP.M05.T223336279535t2919.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2919_LlC ∧
    Kepler.LP.M05.T223336279535t2919.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2919_LlB ∧
    Kepler.LP.M05.T223336279535t2919.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2919_LlM ∧
    Kepler.LP.M05.T223336279535t2921.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2921_LlC ∧
    Kepler.LP.M05.T223336279535t2921.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2921_LlB ∧
    Kepler.LP.M05.T223336279535t2921.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2921_LlM ∧
    Kepler.LP.M05.T223336279535t2922.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2922_LlC ∧
    Kepler.LP.M05.T223336279535t2922.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2922_LlB ∧
    Kepler.LP.M05.T223336279535t2922.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2922_LlM ∧
    Kepler.LP.M05.T223336279535t2923.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2923_LlC ∧
    Kepler.LP.M05.T223336279535t2923.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2923_LlB ∧
    Kepler.LP.M05.T223336279535t2923.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2923_LlM ∧
    Kepler.LP.M05.T223336279535t2924.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2924_LlC ∧
    Kepler.LP.M05.T223336279535t2924.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2924_LlB ∧
    Kepler.LP.M05.T223336279535t2924.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2924_LlM ∧
    Kepler.LP.M05.T223336279535t2925.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2925_LlC ∧
    Kepler.LP.M05.T223336279535t2925.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2925_LlB ∧
    Kepler.LP.M05.T223336279535t2925.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2925_LlM ∧
    Kepler.LP.M05.T223336279535t2926.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2926_LlC ∧
    Kepler.LP.M05.T223336279535t2926.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2926_LlB ∧
    Kepler.LP.M05.T223336279535t2926.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2926_LlM ∧
    Kepler.LP.M05.T223336279535t2929.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2929_LlC ∧
    Kepler.LP.M05.T223336279535t2929.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2929_LlB ∧
    Kepler.LP.M05.T223336279535t2929.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2929_LlM ∧
    Kepler.LP.M05.T223336279535t2867.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2867_LlC ∧
    Kepler.LP.M05.T223336279535t2867.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2867_LlB ∧
    Kepler.LP.M05.T223336279535t2867.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2867_LlM ∧
    Kepler.LP.M05.T223336279535t2871.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2871_LlC ∧
    Kepler.LP.M05.T223336279535t2871.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2871_LlB ∧
    Kepler.LP.M05.T223336279535t2871.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2871_LlM ∧
    Kepler.LP.M05.T223336279535t2872.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2872_LlC ∧
    Kepler.LP.M05.T223336279535t2872.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2872_LlB ∧
    Kepler.LP.M05.T223336279535t2872.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2872_LlM ∧
    Kepler.LP.M05.T223336279535t2873.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2873_LlC ∧
    Kepler.LP.M05.T223336279535t2873.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2873_LlB ∧
    Kepler.LP.M05.T223336279535t2873.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2873_LlM ∧
    Kepler.LP.M05.T223336279535t2876.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2876_LlC ∧
    Kepler.LP.M05.T223336279535t2876.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2876_LlB ∧
    Kepler.LP.M05.T223336279535t2876.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2876_LlM ∧
    Kepler.LP.M05.T223336279535t2883.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2883_LlC ∧
    Kepler.LP.M05.T223336279535t2883.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2883_LlB ∧
    Kepler.LP.M05.T223336279535t2883.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2883_LlM ∧
    Kepler.LP.M05.T223336279535t2885.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2885_LlC ∧
    Kepler.LP.M05.T223336279535t2885.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2885_LlB ∧
    Kepler.LP.M05.T223336279535t2885.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2885_LlM ∧
    Kepler.LP.M05.T223336279535t2888.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2888_LlC ∧
    Kepler.LP.M05.T223336279535t2888.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2888_LlB ∧
    Kepler.LP.M05.T223336279535t2888.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2888_LlM ∧
    Kepler.LP.M05.T223336279535t2893.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2893_LlC ∧
    Kepler.LP.M05.T223336279535t2893.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2893_LlB ∧
    Kepler.LP.M05.T223336279535t2893.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2893_LlM ∧
    Kepler.LP.M05.T223336279535t2896.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2896_LlC ∧
    Kepler.LP.M05.T223336279535t2896.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2896_LlB ∧
    Kepler.LP.M05.T223336279535t2896.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2896_LlM ∧
    Kepler.LP.M05.T223336279535t2905.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2905_LlC ∧
    Kepler.LP.M05.T223336279535t2905.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2905_LlB ∧
    Kepler.LP.M05.T223336279535t2905.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2905_LlM ∧
    Kepler.LP.M05.T223336279535t2906.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2906_LlC ∧
    Kepler.LP.M05.T223336279535t2906.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2906_LlB ∧
    Kepler.LP.M05.T223336279535t2906.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2906_LlM ∧
    Kepler.LP.M05.T223336279535t2908.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2908_LlC ∧
    Kepler.LP.M05.T223336279535t2908.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2908_LlB ∧
    Kepler.LP.M05.T223336279535t2908.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2908_LlM ∧
    Kepler.LP.M05.T223336279535t2911.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2911_LlC ∧
    Kepler.LP.M05.T223336279535t2911.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2911_LlB ∧
    Kepler.LP.M05.T223336279535t2911.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2911_LlM ∧
    Kepler.LP.M05.T223336279535t2912.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2912_LlC ∧
    Kepler.LP.M05.T223336279535t2912.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2912_LlB ∧
    Kepler.LP.M05.T223336279535t2912.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2912_LlM ∧
    Kepler.LP.M05.T223336279535t2913.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2913_LlC ∧
    Kepler.LP.M05.T223336279535t2913.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2913_LlB ∧
    Kepler.LP.M05.T223336279535t2913.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2913_LlM ∧
    Kepler.LP.M05.T223336279535t2920.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2920_LlC ∧
    Kepler.LP.M05.T223336279535t2920.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2920_LlB ∧
    Kepler.LP.M05.T223336279535t2920.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2920_LlM ∧
    Kepler.LP.M05.T223336279535t2927.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2927_LlC ∧
    Kepler.LP.M05.T223336279535t2927.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2927_LlB ∧
    Kepler.LP.M05.T223336279535t2927.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2927_LlM ∧
    Kepler.LP.M05.T223336279535t2928.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2928_LlC ∧
    Kepler.LP.M05.T223336279535t2928.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2928_LlB ∧
    Kepler.LP.M05.T223336279535t2928.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2928_LlM ∧
    Kepler.LP.M05.T223336279535t2909.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2909_LlC ∧
    Kepler.LP.M05.T223336279535t2909.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2909_LlB ∧
    Kepler.LP.M05.T223336279535t2909.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2909_LlM ∧
    Kepler.LP.M05.T223336279535t2884.packedC = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2884_LlC ∧
    Kepler.LP.M05.T223336279535t2884.packedB = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2884_LlB ∧
    Kepler.LP.M05.T223336279535t2884.packedM = Kepler.LP.M05.Packed.PackedA0070.t223336279535t2884_LlM
    := ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2870_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2870_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2870_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2874_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2874_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2874_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2904_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2904_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2904_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2866_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2866_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2866_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2868_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2868_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2868_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2869_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2869_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2869_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2875_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2875_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2875_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2877_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2877_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2877_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2878_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2878_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2878_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2879_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2879_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2879_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2880_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2880_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2880_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2881_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2881_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2881_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2882_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2882_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2882_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2886_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2886_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2886_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2887_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2887_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2887_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2889_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2889_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2889_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2890_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2890_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2890_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2891_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2891_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2891_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2892_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2892_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2892_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2894_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2894_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2894_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2895_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2895_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2895_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2897_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2897_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2897_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2898_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2898_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2898_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2899_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2899_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2899_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2900_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2900_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2900_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2901_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2901_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2901_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2902_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2902_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2902_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2903_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2903_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2903_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2907_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2907_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2907_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2910_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2910_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2910_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2914_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2914_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2914_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2915_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2915_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2915_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2916_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2916_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2916_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2917_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2917_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2917_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2918_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2918_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2918_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2919_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2919_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2919_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2921_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2921_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2921_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2922_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2922_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2922_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2923_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2923_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2923_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2924_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2924_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2924_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2925_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2925_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2925_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2926_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2926_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2926_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2929_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2929_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2929_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2867_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2867_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2867_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2871_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2871_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2871_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2872_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2872_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2872_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2873_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2873_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2873_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2876_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2876_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2876_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2883_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2883_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2883_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2885_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2885_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2885_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2888_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2888_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2888_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2893_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2893_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2893_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2896_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2896_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2896_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2905_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2905_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2905_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2906_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2906_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2906_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2908_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2908_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2908_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2911_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2911_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2911_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2912_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2912_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2912_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2913_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2913_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2913_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2920_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2920_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2920_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2927_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2927_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2927_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2928_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2928_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2928_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2909_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2909_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2909_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2884_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedA0070.t223336279535t2884_packed.2.1,
     Kepler.LP.M05.Packed.PackedA0070.t223336279535t2884_packed.2.2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Decode face for `223336279535_t2870` (p3): the pin's LP is the
generic decode of its own packed bytes (`rfl` at the def level). -/
theorem decodeFace_223336279535t2870 :
    Kepler.LP.M05.T223336279535t2870.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T223336279535t2870.Wc Kepler.LP.M05.T223336279535t2870.Wr
        Kepler.LP.M05.T223336279535t2870.lnStart Kepler.LP.M05.T223336279535t2870.lnLen 484 776
        Kepler.LP.M05.T223336279535t2870.packedC Kepler.LP.M05.T223336279535t2870.packedB :=
  rfl

/-- Packed face composed with the decode face: the pin's LP decoded
from the batch's recipe-re-encoded bytes (`t223336279535t2870_LlC/LlB`). -/
theorem decodeEq_223336279535t2870 :
    Kepler.LP.M05.T223336279535t2870.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T223336279535t2870.Wc Kepler.LP.M05.T223336279535t2870.Wr
        Kepler.LP.M05.T223336279535t2870.lnStart Kepler.LP.M05.T223336279535t2870.lnLen 484 776
        Kepler.LP.M05.Packed.PackedA0070.t223336279535t2870_LlC Kepler.LP.M05.Packed.PackedA0070.t223336279535t2870_LlB :=
  decodeFace_223336279535t2870.trans (Kepler.Text.LP.G5.pinLpOf_congr
    Kepler.LP.M05.Packed.PackedA0070.t223336279535t2870_packed.1
    Kepler.LP.M05.Packed.PackedA0070.t223336279535t2870_packed.2.1)

/-- Dual-vector decode face for `223336279535_t2870` (`Y`/mults side). -/
theorem decodeYFace_223336279535t2870 :
    Kepler.LP.M05.T223336279535t2870.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T223336279535t2870.Wm 776 Kepler.LP.M05.T223336279535t2870.packedM :=
  rfl

theorem decodeYEq_223336279535t2870 :
    Kepler.LP.M05.T223336279535t2870.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T223336279535t2870.Wm 776 Kepler.LP.M05.Packed.PackedA0070.t223336279535t2870_LlM :=
  decodeYFace_223336279535t2870.trans
    (Kepler.Text.LP.G5.pinYOf_congr Kepler.LP.M05.Packed.PackedA0070.t223336279535t2870_packed.2.2)

/-- Decode face for `223336279535_t2884` (p7): the pin's LP is the
generic decode of its own packed bytes (`rfl` at the def level). -/
theorem decodeFace_223336279535t2884 :
    Kepler.LP.M05.T223336279535t2884.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T223336279535t2884.Wc Kepler.LP.M05.T223336279535t2884.Wr
        Kepler.LP.M05.T223336279535t2884.lnStart Kepler.LP.M05.T223336279535t2884.lnLen 531 880
        Kepler.LP.M05.T223336279535t2884.packedC Kepler.LP.M05.T223336279535t2884.packedB :=
  rfl

/-- Packed face composed with the decode face: the pin's LP decoded
from the batch's recipe-re-encoded bytes (`t223336279535t2884_LlC/LlB`). -/
theorem decodeEq_223336279535t2884 :
    Kepler.LP.M05.T223336279535t2884.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T223336279535t2884.Wc Kepler.LP.M05.T223336279535t2884.Wr
        Kepler.LP.M05.T223336279535t2884.lnStart Kepler.LP.M05.T223336279535t2884.lnLen 531 880
        Kepler.LP.M05.Packed.PackedA0070.t223336279535t2884_LlC Kepler.LP.M05.Packed.PackedA0070.t223336279535t2884_LlB :=
  decodeFace_223336279535t2884.trans (Kepler.Text.LP.G5.pinLpOf_congr
    Kepler.LP.M05.Packed.PackedA0070.t223336279535t2884_packed.1
    Kepler.LP.M05.Packed.PackedA0070.t223336279535t2884_packed.2.1)

/-- Dual-vector decode face for `223336279535_t2884` (`Y`/mults side). -/
theorem decodeYFace_223336279535t2884 :
    Kepler.LP.M05.T223336279535t2884.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T223336279535t2884.Wm 880 Kepler.LP.M05.T223336279535t2884.packedM :=
  rfl

theorem decodeYEq_223336279535t2884 :
    Kepler.LP.M05.T223336279535t2884.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T223336279535t2884.Wm 880 Kepler.LP.M05.Packed.PackedA0070.t223336279535t2884_LlM :=
  decodeYFace_223336279535t2884.trans
    (Kepler.Text.LP.G5.pinYOf_congr Kepler.LP.M05.Packed.PackedA0070.t223336279535t2884_packed.2.2)


/-! ## §2 Batch `PackedB0111` (shard B, 64 records, precisions ['3', '4', '5', '6', '7']) -/

/-- Batch-level packedEq face: all 64 per-record kernel `decide`
theorems of the landed batch, aggregated (proof = projections of the
landed theorem names). -/
theorem packedEq_all_PackedB0111 :
    Kepler.LP.M05.T215863975889t0154.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0154_LlC ∧
    Kepler.LP.M05.T215863975889t0154.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0154_LlB ∧
    Kepler.LP.M05.T215863975889t0154.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0154_LlM ∧
    Kepler.LP.M05.T215863975889t0161.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0161_LlC ∧
    Kepler.LP.M05.T215863975889t0161.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0161_LlB ∧
    Kepler.LP.M05.T215863975889t0161.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0161_LlM ∧
    Kepler.LP.M05.T215863975889t0174.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0174_LlC ∧
    Kepler.LP.M05.T215863975889t0174.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0174_LlB ∧
    Kepler.LP.M05.T215863975889t0174.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0174_LlM ∧
    Kepler.LP.M05.T215863975889t0177.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0177_LlC ∧
    Kepler.LP.M05.T215863975889t0177.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0177_LlB ∧
    Kepler.LP.M05.T215863975889t0177.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0177_LlM ∧
    Kepler.LP.M05.T215863975889t0179.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0179_LlC ∧
    Kepler.LP.M05.T215863975889t0179.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0179_LlB ∧
    Kepler.LP.M05.T215863975889t0179.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0179_LlM ∧
    Kepler.LP.M05.T100126458338t0000.packedC = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0000_LlC ∧
    Kepler.LP.M05.T100126458338t0000.packedB = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0000_LlB ∧
    Kepler.LP.M05.T100126458338t0000.packedM = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0000_LlM ∧
    Kepler.LP.M05.T100126458338t0001.packedC = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0001_LlC ∧
    Kepler.LP.M05.T100126458338t0001.packedB = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0001_LlB ∧
    Kepler.LP.M05.T100126458338t0001.packedM = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0001_LlM ∧
    Kepler.LP.M05.T100126458338t0003.packedC = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0003_LlC ∧
    Kepler.LP.M05.T100126458338t0003.packedB = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0003_LlB ∧
    Kepler.LP.M05.T100126458338t0003.packedM = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0003_LlM ∧
    Kepler.LP.M05.T100126458338t0004.packedC = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0004_LlC ∧
    Kepler.LP.M05.T100126458338t0004.packedB = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0004_LlB ∧
    Kepler.LP.M05.T100126458338t0004.packedM = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0004_LlM ∧
    Kepler.LP.M05.T100126458338t0005.packedC = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0005_LlC ∧
    Kepler.LP.M05.T100126458338t0005.packedB = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0005_LlB ∧
    Kepler.LP.M05.T100126458338t0005.packedM = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0005_LlM ∧
    Kepler.LP.M05.T100126458338t0006.packedC = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0006_LlC ∧
    Kepler.LP.M05.T100126458338t0006.packedB = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0006_LlB ∧
    Kepler.LP.M05.T100126458338t0006.packedM = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0006_LlM ∧
    Kepler.LP.M05.T100126458338t0007.packedC = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0007_LlC ∧
    Kepler.LP.M05.T100126458338t0007.packedB = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0007_LlB ∧
    Kepler.LP.M05.T100126458338t0007.packedM = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0007_LlM ∧
    Kepler.LP.M05.T100126458338t0008.packedC = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0008_LlC ∧
    Kepler.LP.M05.T100126458338t0008.packedB = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0008_LlB ∧
    Kepler.LP.M05.T100126458338t0008.packedM = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0008_LlM ∧
    Kepler.LP.M05.T100126458338t0009.packedC = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0009_LlC ∧
    Kepler.LP.M05.T100126458338t0009.packedB = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0009_LlB ∧
    Kepler.LP.M05.T100126458338t0009.packedM = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0009_LlM ∧
    Kepler.LP.M05.T100126458338t0010.packedC = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0010_LlC ∧
    Kepler.LP.M05.T100126458338t0010.packedB = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0010_LlB ∧
    Kepler.LP.M05.T100126458338t0010.packedM = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0010_LlM ∧
    Kepler.LP.M05.T100126458338t0011.packedC = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0011_LlC ∧
    Kepler.LP.M05.T100126458338t0011.packedB = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0011_LlB ∧
    Kepler.LP.M05.T100126458338t0011.packedM = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0011_LlM ∧
    Kepler.LP.M05.T215863975889t0125.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0125_LlC ∧
    Kepler.LP.M05.T215863975889t0125.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0125_LlB ∧
    Kepler.LP.M05.T215863975889t0125.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0125_LlM ∧
    Kepler.LP.M05.T215863975889t0126.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0126_LlC ∧
    Kepler.LP.M05.T215863975889t0126.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0126_LlB ∧
    Kepler.LP.M05.T215863975889t0126.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0126_LlM ∧
    Kepler.LP.M05.T215863975889t0127.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0127_LlC ∧
    Kepler.LP.M05.T215863975889t0127.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0127_LlB ∧
    Kepler.LP.M05.T215863975889t0127.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0127_LlM ∧
    Kepler.LP.M05.T215863975889t0129.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0129_LlC ∧
    Kepler.LP.M05.T215863975889t0129.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0129_LlB ∧
    Kepler.LP.M05.T215863975889t0129.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0129_LlM ∧
    Kepler.LP.M05.T215863975889t0130.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0130_LlC ∧
    Kepler.LP.M05.T215863975889t0130.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0130_LlB ∧
    Kepler.LP.M05.T215863975889t0130.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0130_LlM ∧
    Kepler.LP.M05.T215863975889t0131.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0131_LlC ∧
    Kepler.LP.M05.T215863975889t0131.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0131_LlB ∧
    Kepler.LP.M05.T215863975889t0131.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0131_LlM ∧
    Kepler.LP.M05.T215863975889t0132.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0132_LlC ∧
    Kepler.LP.M05.T215863975889t0132.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0132_LlB ∧
    Kepler.LP.M05.T215863975889t0132.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0132_LlM ∧
    Kepler.LP.M05.T215863975889t0133.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0133_LlC ∧
    Kepler.LP.M05.T215863975889t0133.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0133_LlB ∧
    Kepler.LP.M05.T215863975889t0133.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0133_LlM ∧
    Kepler.LP.M05.T215863975889t0135.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0135_LlC ∧
    Kepler.LP.M05.T215863975889t0135.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0135_LlB ∧
    Kepler.LP.M05.T215863975889t0135.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0135_LlM ∧
    Kepler.LP.M05.T215863975889t0137.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0137_LlC ∧
    Kepler.LP.M05.T215863975889t0137.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0137_LlB ∧
    Kepler.LP.M05.T215863975889t0137.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0137_LlM ∧
    Kepler.LP.M05.T215863975889t0138.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0138_LlC ∧
    Kepler.LP.M05.T215863975889t0138.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0138_LlB ∧
    Kepler.LP.M05.T215863975889t0138.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0138_LlM ∧
    Kepler.LP.M05.T215863975889t0139.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0139_LlC ∧
    Kepler.LP.M05.T215863975889t0139.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0139_LlB ∧
    Kepler.LP.M05.T215863975889t0139.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0139_LlM ∧
    Kepler.LP.M05.T215863975889t0140.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0140_LlC ∧
    Kepler.LP.M05.T215863975889t0140.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0140_LlB ∧
    Kepler.LP.M05.T215863975889t0140.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0140_LlM ∧
    Kepler.LP.M05.T215863975889t0143.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0143_LlC ∧
    Kepler.LP.M05.T215863975889t0143.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0143_LlB ∧
    Kepler.LP.M05.T215863975889t0143.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0143_LlM ∧
    Kepler.LP.M05.T215863975889t0145.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0145_LlC ∧
    Kepler.LP.M05.T215863975889t0145.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0145_LlB ∧
    Kepler.LP.M05.T215863975889t0145.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0145_LlM ∧
    Kepler.LP.M05.T215863975889t0147.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0147_LlC ∧
    Kepler.LP.M05.T215863975889t0147.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0147_LlB ∧
    Kepler.LP.M05.T215863975889t0147.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0147_LlM ∧
    Kepler.LP.M05.T215863975889t0150.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0150_LlC ∧
    Kepler.LP.M05.T215863975889t0150.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0150_LlB ∧
    Kepler.LP.M05.T215863975889t0150.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0150_LlM ∧
    Kepler.LP.M05.T215863975889t0151.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0151_LlC ∧
    Kepler.LP.M05.T215863975889t0151.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0151_LlB ∧
    Kepler.LP.M05.T215863975889t0151.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0151_LlM ∧
    Kepler.LP.M05.T215863975889t0152.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0152_LlC ∧
    Kepler.LP.M05.T215863975889t0152.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0152_LlB ∧
    Kepler.LP.M05.T215863975889t0152.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0152_LlM ∧
    Kepler.LP.M05.T215863975889t0155.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0155_LlC ∧
    Kepler.LP.M05.T215863975889t0155.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0155_LlB ∧
    Kepler.LP.M05.T215863975889t0155.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0155_LlM ∧
    Kepler.LP.M05.T215863975889t0156.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0156_LlC ∧
    Kepler.LP.M05.T215863975889t0156.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0156_LlB ∧
    Kepler.LP.M05.T215863975889t0156.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0156_LlM ∧
    Kepler.LP.M05.T215863975889t0157.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0157_LlC ∧
    Kepler.LP.M05.T215863975889t0157.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0157_LlB ∧
    Kepler.LP.M05.T215863975889t0157.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0157_LlM ∧
    Kepler.LP.M05.T215863975889t0158.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0158_LlC ∧
    Kepler.LP.M05.T215863975889t0158.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0158_LlB ∧
    Kepler.LP.M05.T215863975889t0158.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0158_LlM ∧
    Kepler.LP.M05.T215863975889t0159.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0159_LlC ∧
    Kepler.LP.M05.T215863975889t0159.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0159_LlB ∧
    Kepler.LP.M05.T215863975889t0159.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0159_LlM ∧
    Kepler.LP.M05.T215863975889t0160.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0160_LlC ∧
    Kepler.LP.M05.T215863975889t0160.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0160_LlB ∧
    Kepler.LP.M05.T215863975889t0160.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0160_LlM ∧
    Kepler.LP.M05.T215863975889t0162.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0162_LlC ∧
    Kepler.LP.M05.T215863975889t0162.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0162_LlB ∧
    Kepler.LP.M05.T215863975889t0162.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0162_LlM ∧
    Kepler.LP.M05.T215863975889t0163.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0163_LlC ∧
    Kepler.LP.M05.T215863975889t0163.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0163_LlB ∧
    Kepler.LP.M05.T215863975889t0163.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0163_LlM ∧
    Kepler.LP.M05.T215863975889t0164.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0164_LlC ∧
    Kepler.LP.M05.T215863975889t0164.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0164_LlB ∧
    Kepler.LP.M05.T215863975889t0164.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0164_LlM ∧
    Kepler.LP.M05.T215863975889t0165.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0165_LlC ∧
    Kepler.LP.M05.T215863975889t0165.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0165_LlB ∧
    Kepler.LP.M05.T215863975889t0165.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0165_LlM ∧
    Kepler.LP.M05.T215863975889t0166.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0166_LlC ∧
    Kepler.LP.M05.T215863975889t0166.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0166_LlB ∧
    Kepler.LP.M05.T215863975889t0166.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0166_LlM ∧
    Kepler.LP.M05.T215863975889t0168.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0168_LlC ∧
    Kepler.LP.M05.T215863975889t0168.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0168_LlB ∧
    Kepler.LP.M05.T215863975889t0168.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0168_LlM ∧
    Kepler.LP.M05.T215863975889t0169.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0169_LlC ∧
    Kepler.LP.M05.T215863975889t0169.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0169_LlB ∧
    Kepler.LP.M05.T215863975889t0169.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0169_LlM ∧
    Kepler.LP.M05.T215863975889t0171.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0171_LlC ∧
    Kepler.LP.M05.T215863975889t0171.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0171_LlB ∧
    Kepler.LP.M05.T215863975889t0171.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0171_LlM ∧
    Kepler.LP.M05.T215863975889t0172.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0172_LlC ∧
    Kepler.LP.M05.T215863975889t0172.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0172_LlB ∧
    Kepler.LP.M05.T215863975889t0172.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0172_LlM ∧
    Kepler.LP.M05.T215863975889t0173.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0173_LlC ∧
    Kepler.LP.M05.T215863975889t0173.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0173_LlB ∧
    Kepler.LP.M05.T215863975889t0173.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0173_LlM ∧
    Kepler.LP.M05.T215863975889t0176.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0176_LlC ∧
    Kepler.LP.M05.T215863975889t0176.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0176_LlB ∧
    Kepler.LP.M05.T215863975889t0176.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0176_LlM ∧
    Kepler.LP.M05.T215863975889t0181.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0181_LlC ∧
    Kepler.LP.M05.T215863975889t0181.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0181_LlB ∧
    Kepler.LP.M05.T215863975889t0181.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0181_LlM ∧
    Kepler.LP.M05.T215863975889t0124.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0124_LlC ∧
    Kepler.LP.M05.T215863975889t0124.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0124_LlB ∧
    Kepler.LP.M05.T215863975889t0124.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0124_LlM ∧
    Kepler.LP.M05.T215863975889t0128.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0128_LlC ∧
    Kepler.LP.M05.T215863975889t0128.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0128_LlB ∧
    Kepler.LP.M05.T215863975889t0128.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0128_LlM ∧
    Kepler.LP.M05.T215863975889t0144.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0144_LlC ∧
    Kepler.LP.M05.T215863975889t0144.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0144_LlB ∧
    Kepler.LP.M05.T215863975889t0144.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0144_LlM ∧
    Kepler.LP.M05.T215863975889t0146.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0146_LlC ∧
    Kepler.LP.M05.T215863975889t0146.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0146_LlB ∧
    Kepler.LP.M05.T215863975889t0146.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0146_LlM ∧
    Kepler.LP.M05.T215863975889t0148.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0148_LlC ∧
    Kepler.LP.M05.T215863975889t0148.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0148_LlB ∧
    Kepler.LP.M05.T215863975889t0148.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0148_LlM ∧
    Kepler.LP.M05.T215863975889t0153.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0153_LlC ∧
    Kepler.LP.M05.T215863975889t0153.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0153_LlB ∧
    Kepler.LP.M05.T215863975889t0153.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0153_LlM ∧
    Kepler.LP.M05.T215863975889t0167.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0167_LlC ∧
    Kepler.LP.M05.T215863975889t0167.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0167_LlB ∧
    Kepler.LP.M05.T215863975889t0167.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0167_LlM ∧
    Kepler.LP.M05.T215863975889t0170.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0170_LlC ∧
    Kepler.LP.M05.T215863975889t0170.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0170_LlB ∧
    Kepler.LP.M05.T215863975889t0170.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0170_LlM ∧
    Kepler.LP.M05.T100126458338t0002.packedC = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0002_LlC ∧
    Kepler.LP.M05.T100126458338t0002.packedB = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0002_LlB ∧
    Kepler.LP.M05.T100126458338t0002.packedM = Kepler.LP.M05.Packed.PackedB0111.t100126458338t0002_LlM ∧
    Kepler.LP.M05.T215863975889t0141.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0141_LlC ∧
    Kepler.LP.M05.T215863975889t0141.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0141_LlB ∧
    Kepler.LP.M05.T215863975889t0141.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0141_LlM ∧
    Kepler.LP.M05.T215863975889t0142.packedC = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0142_LlC ∧
    Kepler.LP.M05.T215863975889t0142.packedB = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0142_LlB ∧
    Kepler.LP.M05.T215863975889t0142.packedM = Kepler.LP.M05.Packed.PackedB0111.t215863975889t0142_LlM
    := ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0154_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0154_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0154_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0161_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0161_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0161_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0174_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0174_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0174_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0177_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0177_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0177_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0179_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0179_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0179_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0000_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0000_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0000_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0001_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0001_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0001_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0003_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0003_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0003_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0004_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0004_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0004_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0005_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0005_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0005_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0006_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0006_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0006_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0007_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0007_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0007_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0008_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0008_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0008_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0009_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0009_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0009_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0010_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0010_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0010_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0011_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0011_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0011_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0125_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0125_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0125_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0126_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0126_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0126_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0127_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0127_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0127_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0129_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0129_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0129_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0130_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0130_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0130_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0131_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0131_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0131_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0132_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0132_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0132_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0133_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0133_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0133_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0135_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0135_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0135_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0137_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0137_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0137_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0138_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0138_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0138_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0139_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0139_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0139_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0140_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0140_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0140_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0143_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0143_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0143_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0145_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0145_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0145_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0147_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0147_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0147_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0150_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0150_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0150_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0151_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0151_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0151_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0152_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0152_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0152_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0155_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0155_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0155_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0156_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0156_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0156_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0157_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0157_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0157_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0158_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0158_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0158_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0159_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0159_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0159_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0160_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0160_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0160_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0162_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0162_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0162_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0163_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0163_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0163_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0164_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0164_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0164_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0165_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0165_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0165_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0166_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0166_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0166_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0168_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0168_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0168_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0169_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0169_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0169_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0171_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0171_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0171_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0172_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0172_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0172_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0173_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0173_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0173_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0176_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0176_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0176_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0181_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0181_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0181_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0124_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0124_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0124_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0128_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0128_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0128_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0144_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0144_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0144_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0146_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0146_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0146_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0148_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0148_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0148_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0153_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0153_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0153_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0167_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0167_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0167_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0170_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0170_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0170_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0002_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0002_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t100126458338t0002_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0141_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0141_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0141_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0142_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedB0111.t215863975889t0142_packed.2.1,
     Kepler.LP.M05.Packed.PackedB0111.t215863975889t0142_packed.2.2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Decode face for `215863975889_t0154` (p3): the pin's LP is the
generic decode of its own packed bytes (`rfl` at the def level). -/
theorem decodeFace_215863975889t0154 :
    Kepler.LP.M05.T215863975889t0154.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T215863975889t0154.Wc Kepler.LP.M05.T215863975889t0154.Wr
        Kepler.LP.M05.T215863975889t0154.lnStart Kepler.LP.M05.T215863975889t0154.lnLen 513 846
        Kepler.LP.M05.T215863975889t0154.packedC Kepler.LP.M05.T215863975889t0154.packedB :=
  rfl

/-- Packed face composed with the decode face: the pin's LP decoded
from the batch's recipe-re-encoded bytes (`t215863975889t0154_LlC/LlB`). -/
theorem decodeEq_215863975889t0154 :
    Kepler.LP.M05.T215863975889t0154.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T215863975889t0154.Wc Kepler.LP.M05.T215863975889t0154.Wr
        Kepler.LP.M05.T215863975889t0154.lnStart Kepler.LP.M05.T215863975889t0154.lnLen 513 846
        Kepler.LP.M05.Packed.PackedB0111.t215863975889t0154_LlC Kepler.LP.M05.Packed.PackedB0111.t215863975889t0154_LlB :=
  decodeFace_215863975889t0154.trans (Kepler.Text.LP.G5.pinLpOf_congr
    Kepler.LP.M05.Packed.PackedB0111.t215863975889t0154_packed.1
    Kepler.LP.M05.Packed.PackedB0111.t215863975889t0154_packed.2.1)

/-- Dual-vector decode face for `215863975889_t0154` (`Y`/mults side). -/
theorem decodeYFace_215863975889t0154 :
    Kepler.LP.M05.T215863975889t0154.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T215863975889t0154.Wm 846 Kepler.LP.M05.T215863975889t0154.packedM :=
  rfl

theorem decodeYEq_215863975889t0154 :
    Kepler.LP.M05.T215863975889t0154.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T215863975889t0154.Wm 846 Kepler.LP.M05.Packed.PackedB0111.t215863975889t0154_LlM :=
  decodeYFace_215863975889t0154.trans
    (Kepler.Text.LP.G5.pinYOf_congr Kepler.LP.M05.Packed.PackedB0111.t215863975889t0154_packed.2.2)

/-- Decode face for `215863975889_t0142` (p7): the pin's LP is the
generic decode of its own packed bytes (`rfl` at the def level). -/
theorem decodeFace_215863975889t0142 :
    Kepler.LP.M05.T215863975889t0142.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T215863975889t0142.Wc Kepler.LP.M05.T215863975889t0142.Wr
        Kepler.LP.M05.T215863975889t0142.lnStart Kepler.LP.M05.T215863975889t0142.lnLen 472 770
        Kepler.LP.M05.T215863975889t0142.packedC Kepler.LP.M05.T215863975889t0142.packedB :=
  rfl

/-- Packed face composed with the decode face: the pin's LP decoded
from the batch's recipe-re-encoded bytes (`t215863975889t0142_LlC/LlB`). -/
theorem decodeEq_215863975889t0142 :
    Kepler.LP.M05.T215863975889t0142.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T215863975889t0142.Wc Kepler.LP.M05.T215863975889t0142.Wr
        Kepler.LP.M05.T215863975889t0142.lnStart Kepler.LP.M05.T215863975889t0142.lnLen 472 770
        Kepler.LP.M05.Packed.PackedB0111.t215863975889t0142_LlC Kepler.LP.M05.Packed.PackedB0111.t215863975889t0142_LlB :=
  decodeFace_215863975889t0142.trans (Kepler.Text.LP.G5.pinLpOf_congr
    Kepler.LP.M05.Packed.PackedB0111.t215863975889t0142_packed.1
    Kepler.LP.M05.Packed.PackedB0111.t215863975889t0142_packed.2.1)

/-- Dual-vector decode face for `215863975889_t0142` (`Y`/mults side). -/
theorem decodeYFace_215863975889t0142 :
    Kepler.LP.M05.T215863975889t0142.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T215863975889t0142.Wm 770 Kepler.LP.M05.T215863975889t0142.packedM :=
  rfl

theorem decodeYEq_215863975889t0142 :
    Kepler.LP.M05.T215863975889t0142.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T215863975889t0142.Wm 770 Kepler.LP.M05.Packed.PackedB0111.t215863975889t0142_LlM :=
  decodeYFace_215863975889t0142.trans
    (Kepler.Text.LP.G5.pinYOf_congr Kepler.LP.M05.Packed.PackedB0111.t215863975889t0142_packed.2.2)


/-! ## §3 Batch `PackedC0112` (shard C, 64 records, precisions ['3', '4', '5', '6', '7']) -/

/-- Batch-level packedEq face: all 64 per-record kernel `decide`
theorems of the landed batch, aggregated (proof = projections of the
landed theorem names). -/
theorem packedEq_all_PackedC0112 :
    Kepler.LP.M05.T161847242261t0191.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0191_LlC ∧
    Kepler.LP.M05.T161847242261t0191.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0191_LlB ∧
    Kepler.LP.M05.T161847242261t0191.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0191_LlM ∧
    Kepler.LP.M05.T161847242261t0194.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0194_LlC ∧
    Kepler.LP.M05.T161847242261t0194.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0194_LlB ∧
    Kepler.LP.M05.T161847242261t0194.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0194_LlM ∧
    Kepler.LP.M05.T161847242261t0221.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0221_LlC ∧
    Kepler.LP.M05.T161847242261t0221.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0221_LlB ∧
    Kepler.LP.M05.T161847242261t0221.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0221_LlM ∧
    Kepler.LP.M05.T161847242261t0236.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0236_LlC ∧
    Kepler.LP.M05.T161847242261t0236.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0236_LlB ∧
    Kepler.LP.M05.T161847242261t0236.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0236_LlM ∧
    Kepler.LP.M05.T161847242261t0239.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0239_LlC ∧
    Kepler.LP.M05.T161847242261t0239.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0239_LlB ∧
    Kepler.LP.M05.T161847242261t0239.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0239_LlM ∧
    Kepler.LP.M05.T161847242261t0240.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0240_LlC ∧
    Kepler.LP.M05.T161847242261t0240.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0240_LlB ∧
    Kepler.LP.M05.T161847242261t0240.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0240_LlM ∧
    Kepler.LP.M05.T161847242261t0178.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0178_LlC ∧
    Kepler.LP.M05.T161847242261t0178.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0178_LlB ∧
    Kepler.LP.M05.T161847242261t0178.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0178_LlM ∧
    Kepler.LP.M05.T161847242261t0179.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0179_LlC ∧
    Kepler.LP.M05.T161847242261t0179.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0179_LlB ∧
    Kepler.LP.M05.T161847242261t0179.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0179_LlM ∧
    Kepler.LP.M05.T161847242261t0180.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0180_LlC ∧
    Kepler.LP.M05.T161847242261t0180.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0180_LlB ∧
    Kepler.LP.M05.T161847242261t0180.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0180_LlM ∧
    Kepler.LP.M05.T161847242261t0181.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0181_LlC ∧
    Kepler.LP.M05.T161847242261t0181.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0181_LlB ∧
    Kepler.LP.M05.T161847242261t0181.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0181_LlM ∧
    Kepler.LP.M05.T161847242261t0184.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0184_LlC ∧
    Kepler.LP.M05.T161847242261t0184.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0184_LlB ∧
    Kepler.LP.M05.T161847242261t0184.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0184_LlM ∧
    Kepler.LP.M05.T161847242261t0185.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0185_LlC ∧
    Kepler.LP.M05.T161847242261t0185.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0185_LlB ∧
    Kepler.LP.M05.T161847242261t0185.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0185_LlM ∧
    Kepler.LP.M05.T161847242261t0186.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0186_LlC ∧
    Kepler.LP.M05.T161847242261t0186.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0186_LlB ∧
    Kepler.LP.M05.T161847242261t0186.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0186_LlM ∧
    Kepler.LP.M05.T161847242261t0187.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0187_LlC ∧
    Kepler.LP.M05.T161847242261t0187.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0187_LlB ∧
    Kepler.LP.M05.T161847242261t0187.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0187_LlM ∧
    Kepler.LP.M05.T161847242261t0188.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0188_LlC ∧
    Kepler.LP.M05.T161847242261t0188.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0188_LlB ∧
    Kepler.LP.M05.T161847242261t0188.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0188_LlM ∧
    Kepler.LP.M05.T161847242261t0189.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0189_LlC ∧
    Kepler.LP.M05.T161847242261t0189.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0189_LlB ∧
    Kepler.LP.M05.T161847242261t0189.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0189_LlM ∧
    Kepler.LP.M05.T161847242261t0190.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0190_LlC ∧
    Kepler.LP.M05.T161847242261t0190.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0190_LlB ∧
    Kepler.LP.M05.T161847242261t0190.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0190_LlM ∧
    Kepler.LP.M05.T161847242261t0196.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0196_LlC ∧
    Kepler.LP.M05.T161847242261t0196.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0196_LlB ∧
    Kepler.LP.M05.T161847242261t0196.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0196_LlM ∧
    Kepler.LP.M05.T161847242261t0197.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0197_LlC ∧
    Kepler.LP.M05.T161847242261t0197.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0197_LlB ∧
    Kepler.LP.M05.T161847242261t0197.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0197_LlM ∧
    Kepler.LP.M05.T161847242261t0201.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0201_LlC ∧
    Kepler.LP.M05.T161847242261t0201.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0201_LlB ∧
    Kepler.LP.M05.T161847242261t0201.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0201_LlM ∧
    Kepler.LP.M05.T161847242261t0203.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0203_LlC ∧
    Kepler.LP.M05.T161847242261t0203.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0203_LlB ∧
    Kepler.LP.M05.T161847242261t0203.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0203_LlM ∧
    Kepler.LP.M05.T161847242261t0204.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0204_LlC ∧
    Kepler.LP.M05.T161847242261t0204.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0204_LlB ∧
    Kepler.LP.M05.T161847242261t0204.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0204_LlM ∧
    Kepler.LP.M05.T161847242261t0207.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0207_LlC ∧
    Kepler.LP.M05.T161847242261t0207.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0207_LlB ∧
    Kepler.LP.M05.T161847242261t0207.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0207_LlM ∧
    Kepler.LP.M05.T161847242261t0208.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0208_LlC ∧
    Kepler.LP.M05.T161847242261t0208.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0208_LlB ∧
    Kepler.LP.M05.T161847242261t0208.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0208_LlM ∧
    Kepler.LP.M05.T161847242261t0209.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0209_LlC ∧
    Kepler.LP.M05.T161847242261t0209.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0209_LlB ∧
    Kepler.LP.M05.T161847242261t0209.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0209_LlM ∧
    Kepler.LP.M05.T161847242261t0210.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0210_LlC ∧
    Kepler.LP.M05.T161847242261t0210.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0210_LlB ∧
    Kepler.LP.M05.T161847242261t0210.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0210_LlM ∧
    Kepler.LP.M05.T161847242261t0212.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0212_LlC ∧
    Kepler.LP.M05.T161847242261t0212.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0212_LlB ∧
    Kepler.LP.M05.T161847242261t0212.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0212_LlM ∧
    Kepler.LP.M05.T161847242261t0213.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0213_LlC ∧
    Kepler.LP.M05.T161847242261t0213.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0213_LlB ∧
    Kepler.LP.M05.T161847242261t0213.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0213_LlM ∧
    Kepler.LP.M05.T161847242261t0215.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0215_LlC ∧
    Kepler.LP.M05.T161847242261t0215.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0215_LlB ∧
    Kepler.LP.M05.T161847242261t0215.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0215_LlM ∧
    Kepler.LP.M05.T161847242261t0216.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0216_LlC ∧
    Kepler.LP.M05.T161847242261t0216.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0216_LlB ∧
    Kepler.LP.M05.T161847242261t0216.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0216_LlM ∧
    Kepler.LP.M05.T161847242261t0217.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0217_LlC ∧
    Kepler.LP.M05.T161847242261t0217.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0217_LlB ∧
    Kepler.LP.M05.T161847242261t0217.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0217_LlM ∧
    Kepler.LP.M05.T161847242261t0218.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0218_LlC ∧
    Kepler.LP.M05.T161847242261t0218.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0218_LlB ∧
    Kepler.LP.M05.T161847242261t0218.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0218_LlM ∧
    Kepler.LP.M05.T161847242261t0219.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0219_LlC ∧
    Kepler.LP.M05.T161847242261t0219.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0219_LlB ∧
    Kepler.LP.M05.T161847242261t0219.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0219_LlM ∧
    Kepler.LP.M05.T161847242261t0222.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0222_LlC ∧
    Kepler.LP.M05.T161847242261t0222.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0222_LlB ∧
    Kepler.LP.M05.T161847242261t0222.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0222_LlM ∧
    Kepler.LP.M05.T161847242261t0223.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0223_LlC ∧
    Kepler.LP.M05.T161847242261t0223.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0223_LlB ∧
    Kepler.LP.M05.T161847242261t0223.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0223_LlM ∧
    Kepler.LP.M05.T161847242261t0224.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0224_LlC ∧
    Kepler.LP.M05.T161847242261t0224.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0224_LlB ∧
    Kepler.LP.M05.T161847242261t0224.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0224_LlM ∧
    Kepler.LP.M05.T161847242261t0225.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0225_LlC ∧
    Kepler.LP.M05.T161847242261t0225.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0225_LlB ∧
    Kepler.LP.M05.T161847242261t0225.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0225_LlM ∧
    Kepler.LP.M05.T161847242261t0226.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0226_LlC ∧
    Kepler.LP.M05.T161847242261t0226.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0226_LlB ∧
    Kepler.LP.M05.T161847242261t0226.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0226_LlM ∧
    Kepler.LP.M05.T161847242261t0227.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0227_LlC ∧
    Kepler.LP.M05.T161847242261t0227.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0227_LlB ∧
    Kepler.LP.M05.T161847242261t0227.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0227_LlM ∧
    Kepler.LP.M05.T161847242261t0228.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0228_LlC ∧
    Kepler.LP.M05.T161847242261t0228.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0228_LlB ∧
    Kepler.LP.M05.T161847242261t0228.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0228_LlM ∧
    Kepler.LP.M05.T161847242261t0229.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0229_LlC ∧
    Kepler.LP.M05.T161847242261t0229.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0229_LlB ∧
    Kepler.LP.M05.T161847242261t0229.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0229_LlM ∧
    Kepler.LP.M05.T161847242261t0230.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0230_LlC ∧
    Kepler.LP.M05.T161847242261t0230.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0230_LlB ∧
    Kepler.LP.M05.T161847242261t0230.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0230_LlM ∧
    Kepler.LP.M05.T161847242261t0231.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0231_LlC ∧
    Kepler.LP.M05.T161847242261t0231.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0231_LlB ∧
    Kepler.LP.M05.T161847242261t0231.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0231_LlM ∧
    Kepler.LP.M05.T161847242261t0232.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0232_LlC ∧
    Kepler.LP.M05.T161847242261t0232.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0232_LlB ∧
    Kepler.LP.M05.T161847242261t0232.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0232_LlM ∧
    Kepler.LP.M05.T161847242261t0233.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0233_LlC ∧
    Kepler.LP.M05.T161847242261t0233.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0233_LlB ∧
    Kepler.LP.M05.T161847242261t0233.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0233_LlM ∧
    Kepler.LP.M05.T161847242261t0234.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0234_LlC ∧
    Kepler.LP.M05.T161847242261t0234.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0234_LlB ∧
    Kepler.LP.M05.T161847242261t0234.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0234_LlM ∧
    Kepler.LP.M05.T161847242261t0235.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0235_LlC ∧
    Kepler.LP.M05.T161847242261t0235.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0235_LlB ∧
    Kepler.LP.M05.T161847242261t0235.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0235_LlM ∧
    Kepler.LP.M05.T161847242261t0237.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0237_LlC ∧
    Kepler.LP.M05.T161847242261t0237.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0237_LlB ∧
    Kepler.LP.M05.T161847242261t0237.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0237_LlM ∧
    Kepler.LP.M05.T161847242261t0238.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0238_LlC ∧
    Kepler.LP.M05.T161847242261t0238.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0238_LlB ∧
    Kepler.LP.M05.T161847242261t0238.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0238_LlM ∧
    Kepler.LP.M05.T161847242261t0182.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0182_LlC ∧
    Kepler.LP.M05.T161847242261t0182.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0182_LlB ∧
    Kepler.LP.M05.T161847242261t0182.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0182_LlM ∧
    Kepler.LP.M05.T161847242261t0192.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0192_LlC ∧
    Kepler.LP.M05.T161847242261t0192.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0192_LlB ∧
    Kepler.LP.M05.T161847242261t0192.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0192_LlM ∧
    Kepler.LP.M05.T161847242261t0193.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0193_LlC ∧
    Kepler.LP.M05.T161847242261t0193.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0193_LlB ∧
    Kepler.LP.M05.T161847242261t0193.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0193_LlM ∧
    Kepler.LP.M05.T161847242261t0195.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0195_LlC ∧
    Kepler.LP.M05.T161847242261t0195.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0195_LlB ∧
    Kepler.LP.M05.T161847242261t0195.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0195_LlM ∧
    Kepler.LP.M05.T161847242261t0198.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0198_LlC ∧
    Kepler.LP.M05.T161847242261t0198.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0198_LlB ∧
    Kepler.LP.M05.T161847242261t0198.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0198_LlM ∧
    Kepler.LP.M05.T161847242261t0199.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0199_LlC ∧
    Kepler.LP.M05.T161847242261t0199.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0199_LlB ∧
    Kepler.LP.M05.T161847242261t0199.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0199_LlM ∧
    Kepler.LP.M05.T161847242261t0200.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0200_LlC ∧
    Kepler.LP.M05.T161847242261t0200.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0200_LlB ∧
    Kepler.LP.M05.T161847242261t0200.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0200_LlM ∧
    Kepler.LP.M05.T161847242261t0205.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0205_LlC ∧
    Kepler.LP.M05.T161847242261t0205.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0205_LlB ∧
    Kepler.LP.M05.T161847242261t0205.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0205_LlM ∧
    Kepler.LP.M05.T161847242261t0206.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0206_LlC ∧
    Kepler.LP.M05.T161847242261t0206.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0206_LlB ∧
    Kepler.LP.M05.T161847242261t0206.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0206_LlM ∧
    Kepler.LP.M05.T161847242261t0214.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0214_LlC ∧
    Kepler.LP.M05.T161847242261t0214.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0214_LlB ∧
    Kepler.LP.M05.T161847242261t0214.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0214_LlM ∧
    Kepler.LP.M05.T161847242261t0220.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0220_LlC ∧
    Kepler.LP.M05.T161847242261t0220.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0220_LlB ∧
    Kepler.LP.M05.T161847242261t0220.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0220_LlM ∧
    Kepler.LP.M05.T161847242261t0241.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0241_LlC ∧
    Kepler.LP.M05.T161847242261t0241.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0241_LlB ∧
    Kepler.LP.M05.T161847242261t0241.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0241_LlM ∧
    Kepler.LP.M05.T161847242261t0183.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0183_LlC ∧
    Kepler.LP.M05.T161847242261t0183.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0183_LlB ∧
    Kepler.LP.M05.T161847242261t0183.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0183_LlM ∧
    Kepler.LP.M05.T161847242261t0211.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0211_LlC ∧
    Kepler.LP.M05.T161847242261t0211.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0211_LlB ∧
    Kepler.LP.M05.T161847242261t0211.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0211_LlM ∧
    Kepler.LP.M05.T161847242261t0202.packedC = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0202_LlC ∧
    Kepler.LP.M05.T161847242261t0202.packedB = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0202_LlB ∧
    Kepler.LP.M05.T161847242261t0202.packedM = Kepler.LP.M05.Packed.PackedC0112.t161847242261t0202_LlM
    := ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0191_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0191_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0191_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0194_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0194_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0194_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0221_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0221_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0221_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0236_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0236_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0236_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0239_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0239_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0239_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0240_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0240_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0240_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0178_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0178_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0178_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0179_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0179_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0179_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0180_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0180_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0180_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0181_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0181_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0181_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0184_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0184_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0184_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0185_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0185_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0185_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0186_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0186_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0186_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0187_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0187_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0187_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0188_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0188_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0188_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0189_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0189_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0189_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0190_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0190_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0190_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0196_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0196_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0196_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0197_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0197_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0197_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0201_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0201_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0201_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0203_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0203_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0203_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0204_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0204_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0204_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0207_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0207_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0207_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0208_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0208_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0208_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0209_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0209_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0209_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0210_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0210_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0210_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0212_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0212_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0212_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0213_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0213_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0213_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0215_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0215_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0215_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0216_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0216_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0216_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0217_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0217_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0217_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0218_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0218_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0218_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0219_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0219_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0219_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0222_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0222_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0222_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0223_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0223_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0223_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0224_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0224_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0224_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0225_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0225_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0225_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0226_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0226_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0226_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0227_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0227_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0227_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0228_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0228_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0228_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0229_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0229_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0229_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0230_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0230_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0230_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0231_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0231_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0231_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0232_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0232_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0232_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0233_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0233_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0233_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0234_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0234_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0234_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0235_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0235_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0235_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0237_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0237_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0237_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0238_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0238_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0238_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0182_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0182_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0182_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0192_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0192_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0192_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0193_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0193_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0193_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0195_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0195_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0195_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0198_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0198_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0198_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0199_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0199_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0199_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0200_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0200_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0200_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0205_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0205_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0205_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0206_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0206_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0206_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0214_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0214_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0214_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0220_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0220_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0220_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0241_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0241_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0241_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0183_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0183_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0183_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0211_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0211_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0211_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0202_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedC0112.t161847242261t0202_packed.2.1,
     Kepler.LP.M05.Packed.PackedC0112.t161847242261t0202_packed.2.2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Decode face for `161847242261_t0191` (p3): the pin's LP is the
generic decode of its own packed bytes (`rfl` at the def level). -/
theorem decodeFace_161847242261t0191 :
    Kepler.LP.M05.T161847242261t0191.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T161847242261t0191.Wc Kepler.LP.M05.T161847242261t0191.Wr
        Kepler.LP.M05.T161847242261t0191.lnStart Kepler.LP.M05.T161847242261t0191.lnLen 552 918
        Kepler.LP.M05.T161847242261t0191.packedC Kepler.LP.M05.T161847242261t0191.packedB :=
  rfl

/-- Packed face composed with the decode face: the pin's LP decoded
from the batch's recipe-re-encoded bytes (`t161847242261t0191_LlC/LlB`). -/
theorem decodeEq_161847242261t0191 :
    Kepler.LP.M05.T161847242261t0191.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T161847242261t0191.Wc Kepler.LP.M05.T161847242261t0191.Wr
        Kepler.LP.M05.T161847242261t0191.lnStart Kepler.LP.M05.T161847242261t0191.lnLen 552 918
        Kepler.LP.M05.Packed.PackedC0112.t161847242261t0191_LlC Kepler.LP.M05.Packed.PackedC0112.t161847242261t0191_LlB :=
  decodeFace_161847242261t0191.trans (Kepler.Text.LP.G5.pinLpOf_congr
    Kepler.LP.M05.Packed.PackedC0112.t161847242261t0191_packed.1
    Kepler.LP.M05.Packed.PackedC0112.t161847242261t0191_packed.2.1)

/-- Dual-vector decode face for `161847242261_t0191` (`Y`/mults side). -/
theorem decodeYFace_161847242261t0191 :
    Kepler.LP.M05.T161847242261t0191.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T161847242261t0191.Wm 918 Kepler.LP.M05.T161847242261t0191.packedM :=
  rfl

theorem decodeYEq_161847242261t0191 :
    Kepler.LP.M05.T161847242261t0191.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T161847242261t0191.Wm 918 Kepler.LP.M05.Packed.PackedC0112.t161847242261t0191_LlM :=
  decodeYFace_161847242261t0191.trans
    (Kepler.Text.LP.G5.pinYOf_congr Kepler.LP.M05.Packed.PackedC0112.t161847242261t0191_packed.2.2)

/-- Decode face for `161847242261_t0202` (p7): the pin's LP is the
generic decode of its own packed bytes (`rfl` at the def level). -/
theorem decodeFace_161847242261t0202 :
    Kepler.LP.M05.T161847242261t0202.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T161847242261t0202.Wc Kepler.LP.M05.T161847242261t0202.Wr
        Kepler.LP.M05.T161847242261t0202.lnStart Kepler.LP.M05.T161847242261t0202.lnLen 550 899
        Kepler.LP.M05.T161847242261t0202.packedC Kepler.LP.M05.T161847242261t0202.packedB :=
  rfl

/-- Packed face composed with the decode face: the pin's LP decoded
from the batch's recipe-re-encoded bytes (`t161847242261t0202_LlC/LlB`). -/
theorem decodeEq_161847242261t0202 :
    Kepler.LP.M05.T161847242261t0202.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T161847242261t0202.Wc Kepler.LP.M05.T161847242261t0202.Wr
        Kepler.LP.M05.T161847242261t0202.lnStart Kepler.LP.M05.T161847242261t0202.lnLen 550 899
        Kepler.LP.M05.Packed.PackedC0112.t161847242261t0202_LlC Kepler.LP.M05.Packed.PackedC0112.t161847242261t0202_LlB :=
  decodeFace_161847242261t0202.trans (Kepler.Text.LP.G5.pinLpOf_congr
    Kepler.LP.M05.Packed.PackedC0112.t161847242261t0202_packed.1
    Kepler.LP.M05.Packed.PackedC0112.t161847242261t0202_packed.2.1)

/-- Dual-vector decode face for `161847242261_t0202` (`Y`/mults side). -/
theorem decodeYFace_161847242261t0202 :
    Kepler.LP.M05.T161847242261t0202.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T161847242261t0202.Wm 899 Kepler.LP.M05.T161847242261t0202.packedM :=
  rfl

theorem decodeYEq_161847242261t0202 :
    Kepler.LP.M05.T161847242261t0202.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T161847242261t0202.Wm 899 Kepler.LP.M05.Packed.PackedC0112.t161847242261t0202_LlM :=
  decodeYFace_161847242261t0202.trans
    (Kepler.Text.LP.G5.pinYOf_congr Kepler.LP.M05.Packed.PackedC0112.t161847242261t0202_packed.2.2)


/-! ## §4 Batch `PackedD0145` (shard D, 64 records, precisions ['3', '4', '5', '6', '7']) -/

/-- Batch-level packedEq face: all 64 per-record kernel `decide`
theorems of the landed batch, aggregated (proof = projections of the
landed theorem names). -/
theorem packedEq_all_PackedD0145 :
    Kepler.LP.M05.T75641658977t0628.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0628_LlC ∧
    Kepler.LP.M05.T75641658977t0628.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0628_LlB ∧
    Kepler.LP.M05.T75641658977t0628.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0628_LlM ∧
    Kepler.LP.M05.T75641658977t0634.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0634_LlC ∧
    Kepler.LP.M05.T75641658977t0634.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0634_LlB ∧
    Kepler.LP.M05.T75641658977t0634.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0634_LlM ∧
    Kepler.LP.M05.T75641658977t0600.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0600_LlC ∧
    Kepler.LP.M05.T75641658977t0600.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0600_LlB ∧
    Kepler.LP.M05.T75641658977t0600.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0600_LlM ∧
    Kepler.LP.M05.T75641658977t0601.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0601_LlC ∧
    Kepler.LP.M05.T75641658977t0601.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0601_LlB ∧
    Kepler.LP.M05.T75641658977t0601.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0601_LlM ∧
    Kepler.LP.M05.T75641658977t0603.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0603_LlC ∧
    Kepler.LP.M05.T75641658977t0603.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0603_LlB ∧
    Kepler.LP.M05.T75641658977t0603.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0603_LlM ∧
    Kepler.LP.M05.T75641658977t0604.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0604_LlC ∧
    Kepler.LP.M05.T75641658977t0604.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0604_LlB ∧
    Kepler.LP.M05.T75641658977t0604.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0604_LlM ∧
    Kepler.LP.M05.T75641658977t0606.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0606_LlC ∧
    Kepler.LP.M05.T75641658977t0606.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0606_LlB ∧
    Kepler.LP.M05.T75641658977t0606.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0606_LlM ∧
    Kepler.LP.M05.T75641658977t0607.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0607_LlC ∧
    Kepler.LP.M05.T75641658977t0607.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0607_LlB ∧
    Kepler.LP.M05.T75641658977t0607.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0607_LlM ∧
    Kepler.LP.M05.T75641658977t0609.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0609_LlC ∧
    Kepler.LP.M05.T75641658977t0609.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0609_LlB ∧
    Kepler.LP.M05.T75641658977t0609.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0609_LlM ∧
    Kepler.LP.M05.T75641658977t0619.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0619_LlC ∧
    Kepler.LP.M05.T75641658977t0619.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0619_LlB ∧
    Kepler.LP.M05.T75641658977t0619.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0619_LlM ∧
    Kepler.LP.M05.T75641658977t0620.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0620_LlC ∧
    Kepler.LP.M05.T75641658977t0620.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0620_LlB ∧
    Kepler.LP.M05.T75641658977t0620.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0620_LlM ∧
    Kepler.LP.M05.T75641658977t0621.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0621_LlC ∧
    Kepler.LP.M05.T75641658977t0621.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0621_LlB ∧
    Kepler.LP.M05.T75641658977t0621.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0621_LlM ∧
    Kepler.LP.M05.T75641658977t0622.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0622_LlC ∧
    Kepler.LP.M05.T75641658977t0622.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0622_LlB ∧
    Kepler.LP.M05.T75641658977t0622.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0622_LlM ∧
    Kepler.LP.M05.T75641658977t0623.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0623_LlC ∧
    Kepler.LP.M05.T75641658977t0623.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0623_LlB ∧
    Kepler.LP.M05.T75641658977t0623.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0623_LlM ∧
    Kepler.LP.M05.T75641658977t0624.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0624_LlC ∧
    Kepler.LP.M05.T75641658977t0624.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0624_LlB ∧
    Kepler.LP.M05.T75641658977t0624.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0624_LlM ∧
    Kepler.LP.M05.T75641658977t0625.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0625_LlC ∧
    Kepler.LP.M05.T75641658977t0625.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0625_LlB ∧
    Kepler.LP.M05.T75641658977t0625.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0625_LlM ∧
    Kepler.LP.M05.T75641658977t0627.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0627_LlC ∧
    Kepler.LP.M05.T75641658977t0627.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0627_LlB ∧
    Kepler.LP.M05.T75641658977t0627.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0627_LlM ∧
    Kepler.LP.M05.T75641658977t0629.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0629_LlC ∧
    Kepler.LP.M05.T75641658977t0629.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0629_LlB ∧
    Kepler.LP.M05.T75641658977t0629.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0629_LlM ∧
    Kepler.LP.M05.T75641658977t0630.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0630_LlC ∧
    Kepler.LP.M05.T75641658977t0630.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0630_LlB ∧
    Kepler.LP.M05.T75641658977t0630.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0630_LlM ∧
    Kepler.LP.M05.T75641658977t0631.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0631_LlC ∧
    Kepler.LP.M05.T75641658977t0631.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0631_LlB ∧
    Kepler.LP.M05.T75641658977t0631.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0631_LlM ∧
    Kepler.LP.M05.T75641658977t0633.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0633_LlC ∧
    Kepler.LP.M05.T75641658977t0633.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0633_LlB ∧
    Kepler.LP.M05.T75641658977t0633.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0633_LlM ∧
    Kepler.LP.M05.T75641658977t0635.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0635_LlC ∧
    Kepler.LP.M05.T75641658977t0635.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0635_LlB ∧
    Kepler.LP.M05.T75641658977t0635.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0635_LlM ∧
    Kepler.LP.M05.T75641658977t0636.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0636_LlC ∧
    Kepler.LP.M05.T75641658977t0636.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0636_LlB ∧
    Kepler.LP.M05.T75641658977t0636.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0636_LlM ∧
    Kepler.LP.M05.T75641658977t0637.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0637_LlC ∧
    Kepler.LP.M05.T75641658977t0637.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0637_LlB ∧
    Kepler.LP.M05.T75641658977t0637.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0637_LlM ∧
    Kepler.LP.M05.T75641658977t0638.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0638_LlC ∧
    Kepler.LP.M05.T75641658977t0638.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0638_LlB ∧
    Kepler.LP.M05.T75641658977t0638.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0638_LlM ∧
    Kepler.LP.M05.T75641658977t0639.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0639_LlC ∧
    Kepler.LP.M05.T75641658977t0639.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0639_LlB ∧
    Kepler.LP.M05.T75641658977t0639.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0639_LlM ∧
    Kepler.LP.M05.T75641658977t0640.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0640_LlC ∧
    Kepler.LP.M05.T75641658977t0640.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0640_LlB ∧
    Kepler.LP.M05.T75641658977t0640.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0640_LlM ∧
    Kepler.LP.M05.T75641658977t0641.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0641_LlC ∧
    Kepler.LP.M05.T75641658977t0641.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0641_LlB ∧
    Kepler.LP.M05.T75641658977t0641.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0641_LlM ∧
    Kepler.LP.M05.T75641658977t0644.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0644_LlC ∧
    Kepler.LP.M05.T75641658977t0644.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0644_LlB ∧
    Kepler.LP.M05.T75641658977t0644.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0644_LlM ∧
    Kepler.LP.M05.T75641658977t0650.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0650_LlC ∧
    Kepler.LP.M05.T75641658977t0650.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0650_LlB ∧
    Kepler.LP.M05.T75641658977t0650.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0650_LlM ∧
    Kepler.LP.M05.T75641658977t0651.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0651_LlC ∧
    Kepler.LP.M05.T75641658977t0651.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0651_LlB ∧
    Kepler.LP.M05.T75641658977t0651.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0651_LlM ∧
    Kepler.LP.M05.T75641658977t0652.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0652_LlC ∧
    Kepler.LP.M05.T75641658977t0652.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0652_LlB ∧
    Kepler.LP.M05.T75641658977t0652.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0652_LlM ∧
    Kepler.LP.M05.T75641658977t0654.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0654_LlC ∧
    Kepler.LP.M05.T75641658977t0654.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0654_LlB ∧
    Kepler.LP.M05.T75641658977t0654.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0654_LlM ∧
    Kepler.LP.M05.T75641658977t0655.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0655_LlC ∧
    Kepler.LP.M05.T75641658977t0655.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0655_LlB ∧
    Kepler.LP.M05.T75641658977t0655.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0655_LlM ∧
    Kepler.LP.M05.T75641658977t0656.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0656_LlC ∧
    Kepler.LP.M05.T75641658977t0656.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0656_LlB ∧
    Kepler.LP.M05.T75641658977t0656.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0656_LlM ∧
    Kepler.LP.M05.T75641658977t0657.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0657_LlC ∧
    Kepler.LP.M05.T75641658977t0657.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0657_LlB ∧
    Kepler.LP.M05.T75641658977t0657.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0657_LlM ∧
    Kepler.LP.M05.T75641658977t0658.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0658_LlC ∧
    Kepler.LP.M05.T75641658977t0658.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0658_LlB ∧
    Kepler.LP.M05.T75641658977t0658.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0658_LlM ∧
    Kepler.LP.M05.T75641658977t0660.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0660_LlC ∧
    Kepler.LP.M05.T75641658977t0660.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0660_LlB ∧
    Kepler.LP.M05.T75641658977t0660.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0660_LlM ∧
    Kepler.LP.M05.T75641658977t0661.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0661_LlC ∧
    Kepler.LP.M05.T75641658977t0661.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0661_LlB ∧
    Kepler.LP.M05.T75641658977t0661.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0661_LlM ∧
    Kepler.LP.M05.T75641658977t0602.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0602_LlC ∧
    Kepler.LP.M05.T75641658977t0602.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0602_LlB ∧
    Kepler.LP.M05.T75641658977t0602.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0602_LlM ∧
    Kepler.LP.M05.T75641658977t0605.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0605_LlC ∧
    Kepler.LP.M05.T75641658977t0605.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0605_LlB ∧
    Kepler.LP.M05.T75641658977t0605.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0605_LlM ∧
    Kepler.LP.M05.T75641658977t0608.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0608_LlC ∧
    Kepler.LP.M05.T75641658977t0608.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0608_LlB ∧
    Kepler.LP.M05.T75641658977t0608.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0608_LlM ∧
    Kepler.LP.M05.T75641658977t0610.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0610_LlC ∧
    Kepler.LP.M05.T75641658977t0610.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0610_LlB ∧
    Kepler.LP.M05.T75641658977t0610.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0610_LlM ∧
    Kepler.LP.M05.T75641658977t0611.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0611_LlC ∧
    Kepler.LP.M05.T75641658977t0611.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0611_LlB ∧
    Kepler.LP.M05.T75641658977t0611.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0611_LlM ∧
    Kepler.LP.M05.T75641658977t0612.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0612_LlC ∧
    Kepler.LP.M05.T75641658977t0612.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0612_LlB ∧
    Kepler.LP.M05.T75641658977t0612.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0612_LlM ∧
    Kepler.LP.M05.T75641658977t0613.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0613_LlC ∧
    Kepler.LP.M05.T75641658977t0613.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0613_LlB ∧
    Kepler.LP.M05.T75641658977t0613.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0613_LlM ∧
    Kepler.LP.M05.T75641658977t0614.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0614_LlC ∧
    Kepler.LP.M05.T75641658977t0614.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0614_LlB ∧
    Kepler.LP.M05.T75641658977t0614.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0614_LlM ∧
    Kepler.LP.M05.T75641658977t0615.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0615_LlC ∧
    Kepler.LP.M05.T75641658977t0615.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0615_LlB ∧
    Kepler.LP.M05.T75641658977t0615.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0615_LlM ∧
    Kepler.LP.M05.T75641658977t0616.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0616_LlC ∧
    Kepler.LP.M05.T75641658977t0616.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0616_LlB ∧
    Kepler.LP.M05.T75641658977t0616.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0616_LlM ∧
    Kepler.LP.M05.T75641658977t0617.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0617_LlC ∧
    Kepler.LP.M05.T75641658977t0617.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0617_LlB ∧
    Kepler.LP.M05.T75641658977t0617.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0617_LlM ∧
    Kepler.LP.M05.T75641658977t0618.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0618_LlC ∧
    Kepler.LP.M05.T75641658977t0618.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0618_LlB ∧
    Kepler.LP.M05.T75641658977t0618.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0618_LlM ∧
    Kepler.LP.M05.T75641658977t0626.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0626_LlC ∧
    Kepler.LP.M05.T75641658977t0626.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0626_LlB ∧
    Kepler.LP.M05.T75641658977t0626.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0626_LlM ∧
    Kepler.LP.M05.T75641658977t0632.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0632_LlC ∧
    Kepler.LP.M05.T75641658977t0632.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0632_LlB ∧
    Kepler.LP.M05.T75641658977t0632.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0632_LlM ∧
    Kepler.LP.M05.T75641658977t0642.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0642_LlC ∧
    Kepler.LP.M05.T75641658977t0642.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0642_LlB ∧
    Kepler.LP.M05.T75641658977t0642.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0642_LlM ∧
    Kepler.LP.M05.T75641658977t0643.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0643_LlC ∧
    Kepler.LP.M05.T75641658977t0643.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0643_LlB ∧
    Kepler.LP.M05.T75641658977t0643.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0643_LlM ∧
    Kepler.LP.M05.T75641658977t0647.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0647_LlC ∧
    Kepler.LP.M05.T75641658977t0647.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0647_LlB ∧
    Kepler.LP.M05.T75641658977t0647.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0647_LlM ∧
    Kepler.LP.M05.T75641658977t0648.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0648_LlC ∧
    Kepler.LP.M05.T75641658977t0648.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0648_LlB ∧
    Kepler.LP.M05.T75641658977t0648.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0648_LlM ∧
    Kepler.LP.M05.T75641658977t0649.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0649_LlC ∧
    Kepler.LP.M05.T75641658977t0649.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0649_LlB ∧
    Kepler.LP.M05.T75641658977t0649.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0649_LlM ∧
    Kepler.LP.M05.T75641658977t0653.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0653_LlC ∧
    Kepler.LP.M05.T75641658977t0653.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0653_LlB ∧
    Kepler.LP.M05.T75641658977t0653.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0653_LlM ∧
    Kepler.LP.M05.T75641658977t0659.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0659_LlC ∧
    Kepler.LP.M05.T75641658977t0659.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0659_LlB ∧
    Kepler.LP.M05.T75641658977t0659.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0659_LlM ∧
    Kepler.LP.M05.T75641658977t0598.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0598_LlC ∧
    Kepler.LP.M05.T75641658977t0598.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0598_LlB ∧
    Kepler.LP.M05.T75641658977t0598.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0598_LlM ∧
    Kepler.LP.M05.T75641658977t0599.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0599_LlC ∧
    Kepler.LP.M05.T75641658977t0599.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0599_LlB ∧
    Kepler.LP.M05.T75641658977t0599.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0599_LlM ∧
    Kepler.LP.M05.T75641658977t0645.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0645_LlC ∧
    Kepler.LP.M05.T75641658977t0645.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0645_LlB ∧
    Kepler.LP.M05.T75641658977t0645.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0645_LlM ∧
    Kepler.LP.M05.T75641658977t0646.packedC = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0646_LlC ∧
    Kepler.LP.M05.T75641658977t0646.packedB = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0646_LlB ∧
    Kepler.LP.M05.T75641658977t0646.packedM = Kepler.LP.M05.Packed.PackedD0145.t75641658977t0646_LlM
    := ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0628_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0628_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0628_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0634_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0634_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0634_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0600_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0600_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0600_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0601_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0601_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0601_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0603_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0603_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0603_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0604_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0604_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0604_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0606_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0606_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0606_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0607_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0607_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0607_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0609_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0609_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0609_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0619_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0619_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0619_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0620_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0620_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0620_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0621_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0621_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0621_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0622_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0622_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0622_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0623_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0623_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0623_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0624_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0624_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0624_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0625_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0625_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0625_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0627_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0627_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0627_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0629_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0629_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0629_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0630_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0630_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0630_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0631_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0631_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0631_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0633_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0633_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0633_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0635_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0635_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0635_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0636_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0636_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0636_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0637_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0637_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0637_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0638_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0638_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0638_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0639_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0639_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0639_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0640_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0640_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0640_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0641_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0641_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0641_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0644_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0644_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0644_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0650_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0650_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0650_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0651_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0651_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0651_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0652_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0652_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0652_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0654_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0654_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0654_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0655_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0655_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0655_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0656_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0656_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0656_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0657_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0657_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0657_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0658_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0658_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0658_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0660_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0660_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0660_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0661_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0661_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0661_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0602_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0602_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0602_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0605_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0605_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0605_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0608_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0608_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0608_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0610_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0610_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0610_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0611_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0611_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0611_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0612_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0612_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0612_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0613_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0613_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0613_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0614_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0614_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0614_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0615_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0615_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0615_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0616_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0616_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0616_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0617_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0617_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0617_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0618_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0618_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0618_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0626_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0626_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0626_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0632_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0632_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0632_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0642_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0642_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0642_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0643_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0643_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0643_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0647_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0647_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0647_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0648_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0648_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0648_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0649_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0649_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0649_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0653_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0653_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0653_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0659_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0659_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0659_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0598_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0598_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0598_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0599_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0599_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0599_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0645_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0645_packed.2.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0645_packed.2.2,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0646_packed.1,
     ⟨Kepler.LP.M05.Packed.PackedD0145.t75641658977t0646_packed.2.1,
     Kepler.LP.M05.Packed.PackedD0145.t75641658977t0646_packed.2.2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Decode face for `75641658977_t0628` (p3): the pin's LP is the
generic decode of its own packed bytes (`rfl` at the def level). -/
theorem decodeFace_75641658977t0628 :
    Kepler.LP.M05.T75641658977t0628.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T75641658977t0628.Wc Kepler.LP.M05.T75641658977t0628.Wr
        Kepler.LP.M05.T75641658977t0628.lnStart Kepler.LP.M05.T75641658977t0628.lnLen 464 751
        Kepler.LP.M05.T75641658977t0628.packedC Kepler.LP.M05.T75641658977t0628.packedB :=
  rfl

/-- Packed face composed with the decode face: the pin's LP decoded
from the batch's recipe-re-encoded bytes (`t75641658977t0628_LlC/LlB`). -/
theorem decodeEq_75641658977t0628 :
    Kepler.LP.M05.T75641658977t0628.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T75641658977t0628.Wc Kepler.LP.M05.T75641658977t0628.Wr
        Kepler.LP.M05.T75641658977t0628.lnStart Kepler.LP.M05.T75641658977t0628.lnLen 464 751
        Kepler.LP.M05.Packed.PackedD0145.t75641658977t0628_LlC Kepler.LP.M05.Packed.PackedD0145.t75641658977t0628_LlB :=
  decodeFace_75641658977t0628.trans (Kepler.Text.LP.G5.pinLpOf_congr
    Kepler.LP.M05.Packed.PackedD0145.t75641658977t0628_packed.1
    Kepler.LP.M05.Packed.PackedD0145.t75641658977t0628_packed.2.1)

/-- Dual-vector decode face for `75641658977_t0628` (`Y`/mults side). -/
theorem decodeYFace_75641658977t0628 :
    Kepler.LP.M05.T75641658977t0628.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T75641658977t0628.Wm 751 Kepler.LP.M05.T75641658977t0628.packedM :=
  rfl

theorem decodeYEq_75641658977t0628 :
    Kepler.LP.M05.T75641658977t0628.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T75641658977t0628.Wm 751 Kepler.LP.M05.Packed.PackedD0145.t75641658977t0628_LlM :=
  decodeYFace_75641658977t0628.trans
    (Kepler.Text.LP.G5.pinYOf_congr Kepler.LP.M05.Packed.PackedD0145.t75641658977t0628_packed.2.2)

/-- Decode face for `75641658977_t0646` (p7): the pin's LP is the
generic decode of its own packed bytes (`rfl` at the def level). -/
theorem decodeFace_75641658977t0646 :
    Kepler.LP.M05.T75641658977t0646.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T75641658977t0646.Wc Kepler.LP.M05.T75641658977t0646.Wr
        Kepler.LP.M05.T75641658977t0646.lnStart Kepler.LP.M05.T75641658977t0646.lnLen 469 776
        Kepler.LP.M05.T75641658977t0646.packedC Kepler.LP.M05.T75641658977t0646.packedB :=
  rfl

/-- Packed face composed with the decode face: the pin's LP decoded
from the batch's recipe-re-encoded bytes (`t75641658977t0646_LlC/LlB`). -/
theorem decodeEq_75641658977t0646 :
    Kepler.LP.M05.T75641658977t0646.lp = Kepler.Text.LP.G5.pinLpOf Kepler.LP.M05.T75641658977t0646.Wc Kepler.LP.M05.T75641658977t0646.Wr
        Kepler.LP.M05.T75641658977t0646.lnStart Kepler.LP.M05.T75641658977t0646.lnLen 469 776
        Kepler.LP.M05.Packed.PackedD0145.t75641658977t0646_LlC Kepler.LP.M05.Packed.PackedD0145.t75641658977t0646_LlB :=
  decodeFace_75641658977t0646.trans (Kepler.Text.LP.G5.pinLpOf_congr
    Kepler.LP.M05.Packed.PackedD0145.t75641658977t0646_packed.1
    Kepler.LP.M05.Packed.PackedD0145.t75641658977t0646_packed.2.1)

/-- Dual-vector decode face for `75641658977_t0646` (`Y`/mults side). -/
theorem decodeYFace_75641658977t0646 :
    Kepler.LP.M05.T75641658977t0646.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T75641658977t0646.Wm 776 Kepler.LP.M05.T75641658977t0646.packedM :=
  rfl

theorem decodeYEq_75641658977t0646 :
    Kepler.LP.M05.T75641658977t0646.Y = Kepler.Text.LP.G5.pinYOf Kepler.LP.M05.T75641658977t0646.Wm 776 Kepler.LP.M05.Packed.PackedD0145.t75641658977t0646_LlM :=
  decodeYFace_75641658977t0646.trans
    (Kepler.Text.LP.G5.pinYOf_congr Kepler.LP.M05.Packed.PackedD0145.t75641658977t0646_packed.2.2)


/-! ## §5 Axiom faces -/
#print axioms packedEq_all_PackedA0070
#print axioms decodeEq_223336279535t2870
#print axioms decodeYEq_223336279535t2870
#print axioms decodeEq_223336279535t2884
#print axioms decodeYEq_223336279535t2884
#print axioms packedEq_all_PackedB0111
#print axioms decodeEq_215863975889t0154
#print axioms decodeYEq_215863975889t0154
#print axioms decodeEq_215863975889t0142
#print axioms decodeYEq_215863975889t0142
#print axioms packedEq_all_PackedC0112
#print axioms decodeEq_161847242261t0191
#print axioms decodeYEq_161847242261t0191
#print axioms decodeEq_161847242261t0202
#print axioms decodeYEq_161847242261t0202
#print axioms packedEq_all_PackedD0145
#print axioms decodeEq_75641658977t0628
#print axioms decodeYEq_75641658977t0628
#print axioms decodeEq_75641658977t0646
#print axioms decodeYEq_75641658977t0646

