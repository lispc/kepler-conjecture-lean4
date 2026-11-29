/-
R1 formula bridge for `QZECFIC wt0`: the y-space kernel `pc3` equals the
cell emitter's `f263` at `x = (y4², y5², y6²)` — lane `wt0-cells7-r1-w1`.

Both sides are the same HOL formula (`gamma3f_x_div_sqrtdelta 1 1 1`):
* `wt0_pc3_eq_slots` expands `pc3` through the public `nb18_unfold`
  (no private `nb18_pc3_unfold`);
* `wt0_f263_eq_slots` expands the 264 `f` defs of `Wt0Instance` and closes by
  `ring_nf` (which descends into `Real.sqrt` / `matan` / `lfun` arguments);
* `wt0_pc3_eq_f263` reconciles `√(y²) = y` for the three `lfun` slots.

No `axiom` / `sorry` / `admit` / `native_decide`; no statement change.
-/
import Kepler.Text.TaylorSecond.Wt0W.Wt0Instance
import Kepler.Nli.Banks.Cell3.NliBanks18

namespace Kepler.Text.TaylorSecond
namespace Wt0Cell7

open Kepler.Text
open Kepler.NliBanks18
open Wt0GI

/-! ## 1. The 264-node DAG as the six explicit slots -/

theorem wt0_f263_eq_slots (x : Fin 3 → ℝ) :
    f263 x =
      1 / 12 - (2 * mm1 / Real.pi) *
        (solEulerXDivSqrtdelta (x 1) 2 (x 0) 2 (x 2) 2 +
          solEulerXDivSqrtdelta (x 2) 2 (x 1) 2 (x 0) 2 +
          solEulerXDivSqrtdelta (x 0) 2 (x 2) 2 (x 1) 2) +
        (8 * mm2 / Real.pi) *
          (lfun (Real.sqrt (x 0) / 2) * dihXDivSqrtdeltaPosbranch (x 0) 2 (x 2) 2 (x 1) 2 +
            lfun (Real.sqrt (x 1) / 2) * dihXDivSqrtdeltaPosbranch (x 1) 2 (x 0) 2 (x 2) 2 +
            lfun (Real.sqrt (x 2) / 2) * dihXDivSqrtdeltaPosbranch (x 2) 2 (x 1) 2 (x 0) 2) := by
  simp only [lfun, h0, solEulerXDivSqrtdelta, dihXDivSqrtdeltaPosbranch, deltaX, deltaX4,
    f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, f70, f71, f72, f73, f74, f75, f76, f77, f78, f79, f80, f81, f82, f83, f84, f85, f86, f87, f88, f89, f90, f91, f92, f93, f94, f95, f96, f97, f98, f99, f100, f101, f102, f103, f104, f105, f106, f107, f108, f109, f110, f111, f112, f113, f114, f115, f116, f117, f118, f119, f120, f121, f122, f123, f124, f125, f126, f127, f128, f129, f130, f131, f132, f133, f134, f135, f136, f137, f138, f139, f140, f141, f142, f143, f144, f145, f146, f147, f148, f149, f150, f151, f152, f153, f154, f155, f156, f157, f158, f159, f160, f161, f162, f163, f164, f165, f166, f167, f168, f169, f170, f171, f172, f173, f174, f175, f176, f177, f178, f179, f180, f181, f182, f183, f184, f185, f186, f187, f188, f189, f190, f191, f192, f193, f194, f195, f196, f197, f198, f199, f200, f201, f202, f203, f204, f205, f206, f207, f208, f209, f210, f211, f212, f213, f214, f215, f216, f217, f218, f219, f220, f221, f222, f223, f224, f225, f226, f227, f228, f229, f230, f231, f232, f233, f234, f235, f236, f237, f238, f239, f240, f241, f242, f243, f244, f245, f246, f247, f248, f249, f250, f251, f252, f253, f254, f255, f256, f257, f258, f259, f260, f261, f262, f263]
  ring_nf

/-! ## 2. `pc3` in y-space, six explicit slots -/

theorem wt0_pc3_eq_slots (y4 y5 y6 : ℝ) (h4 : 0 < y4) (h5 : 0 < y5) (h6 : 0 < y6) :
    pc3 y4 y5 y6 =
      1 / 12 - (2 * mm1 / Real.pi) *
        (solEulerXDivSqrtdelta (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2 +
          solEulerXDivSqrtdelta (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2 +
          solEulerXDivSqrtdelta (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2) +
        (8 * mm2 / Real.pi) *
          (lfun (y4 / 2) * dihXDivSqrtdeltaPosbranch (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 +
            lfun (y5 / 2) * dihXDivSqrtdeltaPosbranch (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2 +
            lfun (y6 / 2) * dihXDivSqrtdeltaPosbranch (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2) := by
  rw [pc3, yOfX, nb18_unfold]
  have e4 : Real.sqrt ((y4:ℝ) * y4) = y4 := by
    rw [show ((y4:ℝ) * y4) = y4 ^ 2 from (sq y4).symm]
    exact Real.sqrt_sq (le_of_lt h4)
  have e5 : Real.sqrt ((y5:ℝ) * y5) = y5 := by
    rw [show ((y5:ℝ) * y5) = y5 ^ 2 from (sq y5).symm]
    exact Real.sqrt_sq (le_of_lt h5)
  have e6 : Real.sqrt ((y6:ℝ) * y6) = y6 := by
    rw [show ((y6:ℝ) * y6) = y6 ^ 2 from (sq y6).symm]
    exact Real.sqrt_sq (le_of_lt h6)
  simp only [e4, e5, e6]
  simp only [show ((y4:ℝ) * 0.5) = y4 / 2 from by ring,
    show ((y5:ℝ) * 0.5) = y5 / 2 from by ring,
    show ((y6:ℝ) * 0.5) = y6 / 2 from by ring]

/-! ## 3. The bridge -/

/-- **R1 bridge**: on positive `y4,y5,y6`, the bank kernel `pc3` is the cell
emitter's `f263` at `x = (y4², y5², y6²)`. -/
theorem wt0_pc3_eq_f263 (y4 y5 y6 : ℝ) (h4 : 0 < y4) (h5 : 0 < y5) (h6 : 0 < y6) :
    pc3 y4 y5 y6 = f263 ![y4 * y4, y5 * y5, y6 * y6] := by
  have hL := wt0_pc3_eq_slots y4 y5 y6 h4 h5 h6
  let x : Fin 3 → ℝ := ![y4 * y4, y5 * y5, y6 * y6]
  have hx0 : x 0 = y4 * y4 := rfl
  have hx1 : x 1 = y5 * y5 := rfl
  have hx2 : x 2 = y6 * y6 := rfl
  have hR := wt0_f263_eq_slots x
  rw [hL, show ((![y4 * y4, y5 * y5, y6 * y6] : Fin 3 → ℝ)) = x from rfl, hR, hx0, hx1, hx2]
  have e4 : Real.sqrt ((y4:ℝ) * y4) = y4 := by
    rw [show ((y4:ℝ) * y4) = y4 ^ 2 from (sq y4).symm]
    exact Real.sqrt_sq (le_of_lt h4)
  have e5 : Real.sqrt ((y5:ℝ) * y5) = y5 := by
    rw [show ((y5:ℝ) * y5) = y5 ^ 2 from (sq y5).symm]
    exact Real.sqrt_sq (le_of_lt h5)
  have e6 : Real.sqrt ((y6:ℝ) * y6) = y6 := by
    rw [show ((y6:ℝ) * y6) = y6 ^ 2 from (sq y6).symm]
    exact Real.sqrt_sq (le_of_lt h6)
  simp only [e4, e5, e6]

#print axioms wt0_f263_eq_slots
#print axioms wt0_pc3_eq_slots
#print axioms wt0_pc3_eq_f263

end Wt0Cell7
end Kepler.Text.TaylorSecond
