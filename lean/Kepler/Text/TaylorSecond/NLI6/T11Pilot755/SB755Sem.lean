/-
SB755Sem — lane `t11-222-land-w1` (2026-12-06).

**The semantic bridge**: `0 < Fcert x` ⟹ `r755Body_t11 2 2 2 (sqrt x)`.

Staged (the `SemProbe` recipe): per-node atom identities with `simp only`
(spine only) + `ring`, then `atn2_eq_arctan` for the `dih`/`atan` step, then the
top-level identity and the disjunct.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.F755Main
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common
import Kepler.Text.TaylorSecond.Wt0W.Wt0JetKit
import Kepler.Text.TaylorSecond.NLI6.T11Branch755

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-! ## The atoms in semantic notation -/

/-- `dih` in x-space with the plain-`arctan` quotient form (the emitter's tag-11
`atn` argument). -/
def dihA1 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan ((-(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) /
    Real.sqrt (4 * (x 0) * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

def dihA2 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan ((-(deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3))) /
    Real.sqrt (4 * (x 1) * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

def dihA3 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan ((-(deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4))) /
    Real.sqrt (4 * (x 2) * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

/-- `ly` at `sqrt x_i` in the emitter's literal form. -/
def lyA (i : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  ((63 : ℝ) / 25 - Real.sqrt (x i)) * ((25 : ℝ) / 13)

/-- The certificate's `taum` in x-space (emitter grouping). -/
def taumA (x : Fin 6 → ℝ) : ℝ :=
  (dihA1 x + dihA2 x + dihA3 x - Real.pi) * (1 + const1) -
    const1 * (lyA 0 x * dihA1 x + lyA 1 x * dihA2 x + lyA 2 x * dihA3 x)

/-- The certificate root's meaning: `(taum + Σ (mud - sol0)) - 0.712` (the
main disjunct's left-hand side; `Fcert = targetFun`). -/
def targetFun (x : Fin 6 → ℝ) : ℝ :=
  (taumA x +
      (muY_t11 2 (Real.sqrt (x 1)) (Real.sqrt (x 2)) *
          Real.sqrt (deltaX 4 (x 1) (x 2) (x 3) 4 4) - sol0) +
      (muY_t11 2 (Real.sqrt (x 0)) (Real.sqrt (x 1)) *
          Real.sqrt (deltaX (x 0) (x 1) 4 4 4 (x 5)) - sol0) +
      (muY_t11 2 (Real.sqrt (x 0)) (Real.sqrt (x 2)) *
          Real.sqrt (deltaX (x 0) 4 (x 2) 4 (x 4) 4) - sol0)) -
    (712 : ℝ) / 1000

/-! ## Atom identities (DAG node -> semantic polynomial) -/

theorem h_deltaX (x : Fin 6 → ℝ) :
    f81 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp only [f0, f6, f7, f10, f11, f15, f18, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, f70, f71, f72, f73, f74, f75, f76, f77, f78, f79, f80, f81]
  unfold deltaX
  ring

theorem h_d4_1 (x : Fin 6 → ℝ) :
    f32 x = deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp only [f0, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32]
  unfold deltaX4
  ring

theorem h_d4_2 (x : Fin 6 → ℝ) :
    f111 x = deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) := by
  simp only [f0, f6, f7, f10, f11, f15, f18, f91, f92, f93, f94, f95, f96, f97, f98, f99, f100, f101, f102, f103, f104, f105, f106, f107, f108, f109, f110, f111]
  unfold deltaX4
  ring

theorem h_d4_3 (x : Fin 6 → ℝ) :
    f146 x = deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) := by
  simp only [f0, f6, f7, f10, f11, f15, f18, f126, f127, f128, f129, f130, f131, f132, f133, f134, f135, f136, f137, f138, f139, f140, f141, f142, f143, f144, f145, f146]
  unfold deltaX4
  ring

theorem h_dih1 (x : Fin 6 → ℝ) : f87 x = dihA1 x := by
  simp only [f0, f2, f3, f4, f5, f33, f34, f35, f36, f82, f83, f84, f85, f86, f87]
  rw [h_d4_1, h_deltaX]
  unfold dihA1
  congr 1
  · ring
  · congr 1
    rw [div_eq_mul_inv]
    ring

theorem h_dih2 (x : Fin 6 → ℝ) : f121 x = dihA2 x := by
  simp only [f0, f2, f88, f89, f90, f112, f113, f114, f115, f116, f117, f118, f119, f120, f121]
  rw [h_d4_2, h_deltaX]
  unfold dihA2
  congr 1
  · ring
  · congr 1
    rw [div_eq_mul_inv]
    ring

theorem h_dih3 (x : Fin 6 → ℝ) : f156 x = dihA3 x := by
  simp only [f0, f2, f123, f124, f125, f147, f148, f149, f150, f151, f152, f153, f154, f155, f156]
  rw [h_d4_3, h_deltaX]
  unfold dihA3
  congr 1
  · ring
  · congr 1
    rw [div_eq_mul_inv]
    ring

theorem h_mu234 (x : Fin 6 → ℝ) :
    f204 x = muY_t11 2 (Real.sqrt (x 1)) (Real.sqrt (x 2)) := by
  simp only [f188, f189, f190, f191, f192, f193, f194, f195, f196, f197, f198, f199, f200, f201, f202, f203, f204]
  unfold muY_t11
  ring

theorem h_mu126 (x : Fin 6 → ℝ) :
    f277 x = muY_t11 2 (Real.sqrt (x 0)) (Real.sqrt (x 1)) := by
  simp only [f261, f262, f263, f264, f265, f266, f267, f268, f269, f270, f271, f272, f273, f274, f275, f276, f277]
  unfold muY_t11
  ring

theorem h_mu135 (x : Fin 6 → ℝ) :
    f349 x = muY_t11 2 (Real.sqrt (x 0)) (Real.sqrt (x 2)) := by
  simp only [f333, f334, f335, f336, f337, f338, f339, f340, f341, f342, f343, f344, f345, f346, f347, f348, f349]
  unfold muY_t11
  ring

theorem h_d234 (x : Fin 6 → ℝ) :
    f255 x = deltaX 4 (x 1) (x 2) (x 3) 4 4 := by
  simp only [f0, f205, f206, f207, f208, f209, f210, f211, f212, f213, f214, f215, f216, f217, f218, f219, f220, f221, f222, f223, f224, f225, f226, f227, f228, f229, f230, f231, f232, f233, f234, f235, f236, f237, f238, f239, f240, f241, f242, f243, f244, f245, f246, f247, f248, f249, f250, f251, f252, f253, f254, f255]
  unfold deltaX
  ring

theorem h_d126 (x : Fin 6 → ℝ) :
    f328 x = deltaX (x 0) (x 1) 4 4 4 (x 5) := by
  simp only [f0, f278, f279, f280, f281, f282, f283, f284, f285, f286, f287, f288, f289, f290, f291, f292, f293, f294, f295, f296, f297, f298, f299, f300, f301, f302, f303, f304, f305, f306, f307, f308, f309, f310, f311, f312, f313, f314, f315, f316, f317, f318, f319, f320, f321, f322, f323, f324, f325, f326, f327, f328]
  unfold deltaX
  ring

theorem h_d135 (x : Fin 6 → ℝ) :
    f400 x = deltaX (x 0) 4 (x 2) 4 (x 4) 4 := by
  simp only [f0, f350, f351, f352, f353, f354, f355, f356, f357, f358, f359, f360, f361, f362, f363, f364, f365, f366, f367, f368, f369, f370, f371, f372, f373, f374, f375, f376, f377, f378, f379, f380, f381, f382, f383, f384, f385, f386, f387, f388, f389, f390, f391, f392, f393, f394, f395, f396, f397, f398, f399, f400]
  unfold deltaX
  ring

/-! ## The `taum` and the three `mud - sol0` slots -/

theorem h_taum (x : Fin 6 → ℝ) : f187 x = taumA x := by
  simp only [f2, f122, f157, f158, f159, f160, f161, f162, f163, f164, f165, f166, f167, f168, f169, f170, f171, f172, f173, f174, f175, f176, f177, f178, f179, f180, f181, f182, f183, f184, f185, f186, f187]
  rw [h_dih1, h_dih2, h_dih3]
  unfold taumA lyA
  ring

theorem h_dl234 (x : Fin 6 → ℝ) :
    f259 x = muY_t11 2 (Real.sqrt (x 1)) (Real.sqrt (x 2)) *
      Real.sqrt (deltaX 4 (x 1) (x 2) (x 3) 4 4) - sol0 := by
  simp only [f256, f257, f258, f259]
  rw [h_mu234, h_d234]

theorem h_dl126 (x : Fin 6 → ℝ) :
    f331 x = muY_t11 2 (Real.sqrt (x 0)) (Real.sqrt (x 1)) *
      Real.sqrt (deltaX (x 0) (x 1) 4 4 4 (x 5)) - sol0 := by
  simp only [f258, f329, f330, f331]
  rw [h_mu126, h_d126]

theorem h_dl135 (x : Fin 6 → ℝ) :
    f403 x = muY_t11 2 (Real.sqrt (x 0)) (Real.sqrt (x 2)) *
      Real.sqrt (deltaX (x 0) 4 (x 2) 4 (x 4) 4) - sol0 := by
  simp only [f258, f401, f402, f403]
  rw [h_mu135, h_d135]

/-- **The certificate root is the target.** -/
theorem Fcert_eq_target (x : Fin 6 → ℝ) : Fcert x = targetFun x := by
  simp only [Fcert, f0, f1, f260, f332, f404, f405, f406]
  rw [h_taum, h_dl234, h_dl126, h_dl135]
  unfold targetFun
  ring


/-! ## The semantic layer: `targetFun` in the frozen statement's notation -/

/-- `dihXf`'s `atn2` is the emitter's `arctan` quotient (positivity of the
square-root argument). -/
theorem dihA1_eq_dihXf {x : Fin 6 → ℝ} (hx0 : 0 < x 0)
    (hd : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    dihA1 x = dihXf (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have hpos : 0 < Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :=
    Real.sqrt_pos.mpr (by nlinarith)
  unfold dihA1 dihXf
  rw [Kepler.Text.TaylorSecond.NLI6.T11Pilot.atn2_eq_arctan hpos]

theorem dihA2_eq_dihXf {x : Fin 6 → ℝ} (hx1 : 0 < x 1)
    (hd : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hd2 : deltaX (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)
      = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    dihA2 x = dihXf (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) := by
  have hpos : 0 < Real.sqrt (4 * x 1 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :=
    Real.sqrt_pos.mpr (by nlinarith)
  unfold dihA2 dihXf
  rw [hd2, Kepler.Text.TaylorSecond.NLI6.T11Pilot.atn2_eq_arctan hpos]

theorem dihA3_eq_dihXf {x : Fin 6 → ℝ} (hx2 : 0 < x 2)
    (hd : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hd3 : deltaX (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)
      = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    dihA3 x = dihXf (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) := by
  have hpos : 0 < Real.sqrt (4 * x 2 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :=
    Real.sqrt_pos.mpr (by nlinarith)
  unfold dihA3 dihXf
  rw [hd3, Kepler.Text.TaylorSecond.NLI6.T11Pilot.atn2_eq_arctan hpos]

theorem deltaX_rot2 (x : Fin 6 → ℝ) :
    deltaX (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)
      = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  unfold deltaX; ring

theorem deltaX_rot3 (x : Fin 6 → ℝ) :
    deltaX (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)
      = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  unfold deltaX; ring

/-- `taumA` is the semantic `taum` at `y = sqrt x`. -/
theorem taumA_eq_taum {x : Fin 6 → ℝ} (hp : ∀ i : Fin 6, 0 < x i)
    (hd : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    taumA x = taum (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2))
      (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  have hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i :=
    fun i => Real.mul_self_sqrt (le_of_lt (hp i))
  have h1 := dihA1_eq_dihXf (hp 0) hd
  have h2 := dihA2_eq_dihXf (hp 1) hd (deltaX_rot2 x)
  have h3 := dihA3_eq_dihXf (hp 2) hd (deltaX_rot3 x)
  unfold taumA taum solY lnazim ly lyA dihY
  rw [h1, h2, h3]
  simp only [hsq]
  ring

/-- The three `mud` slots are the semantic `yOfX mud` at `y = sqrt x`. -/
theorem mudA234_eq {x : Fin 6 → ℝ} (hp : ∀ i : Fin 6, 0 < x i) :
    muY_t11 2 (Real.sqrt (x 1)) (Real.sqrt (x 2)) *
        Real.sqrt (deltaX 4 (x 1) (x 2) (x 3) 4 4)
      = yOfX (mud234xV1_t11 2 2 2) (Real.sqrt (x 0)) (Real.sqrt (x 1))
          (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  have hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i :=
    fun i => Real.mul_self_sqrt (le_of_lt (hp i))
  unfold yOfX mud234xV1_t11 delta234x_t11
  simp only [hsq]
  norm_num

theorem mudA126_eq {x : Fin 6 → ℝ} (hp : ∀ i : Fin 6, 0 < x i) :
    muY_t11 2 (Real.sqrt (x 0)) (Real.sqrt (x 1)) *
        Real.sqrt (deltaX (x 0) (x 1) 4 4 4 (x 5))
      = yOfX (mud126xV1_t11 2 2 2) (Real.sqrt (x 0)) (Real.sqrt (x 1))
          (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  have hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i :=
    fun i => Real.mul_self_sqrt (le_of_lt (hp i))
  unfold yOfX mud126xV1_t11 delta126x_t11
  simp only [hsq]
  norm_num

theorem mudA135_eq {x : Fin 6 → ℝ} (hp : ∀ i : Fin 6, 0 < x i) :
    muY_t11 2 (Real.sqrt (x 0)) (Real.sqrt (x 2)) *
        Real.sqrt (deltaX (x 0) 4 (x 2) 4 (x 4) 4)
      = yOfX (mud135xV1_t11 2 2 2) (Real.sqrt (x 0)) (Real.sqrt (x 1))
          (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  have hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i :=
    fun i => Real.mul_self_sqrt (le_of_lt (hp i))
  unfold yOfX mud135xV1_t11 delta135x_t11
  simp only [hsq]
  norm_num

/-- **The main disjunct from the certificate root's positivity.** -/
theorem disj_ok_main {x : Fin 6 → ℝ} (hp : ∀ i : Fin 6, 0 < x i)
    (hd : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hpos : 0 < Fcert x) :
    r755Body_t11 2 2 2 (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2))
      (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  rw [Kepler.Text.T11Branch755.r755Body_2_2_2_iff]
  refine Or.inl ?_
  have hfe := Fcert_eq_target x
  have ht := taumA_eq_taum hp hd
  have hm1 := mudA234_eq hp
  have hm2 := mudA126_eq hp
  have hm3 := mudA135_eq hp
  unfold targetFun at hfe
  rw [ht, hm1, hm2, hm3] at hfe
  linarith


/-! ## `deltaX > 0` on cell 19, and the cell-19 semantic statement -/

/-! ## `deltaX > 0` on cell 19 (open: numeric-bound lemma)

The corner minimum is `deltaX (6469/1250)^3 (975493/80000)^3 ≈ 495.4104772`
(center 765.30); `deltaX` is strictly increasing in `x0`,`x1`,`x2`
(partials 91.6–168.6) and strictly decreasing in `x3`,`x4`,`x5` on the face
`x0=x1=x2=6469/1250` (partials −22.2–−3.0), so the minimum is that corner.

The two monotone steps in `x0..x2` are already `nlinarith`-provable
(`sb0`-style, see `DeltaProbe.lean`); the `x3..x5` steps need the factored form
`deltaX(x_i) − deltaX(b) = (b − x_i)·(l(x_i+b) + x_j x_k − 2l(x_j+x_k))` with a
quadratic factor bound (margin ≈ 3–22). Left as an explicit hypothesis. -/

/-- The corner value is positive (kernel arithmetic). -/
theorem deltaX_corner_pos :
    (0:ℝ) < deltaX (6469/1250) (6469/1250) (6469/1250) (975493/80000) (975493/80000) (975493/80000) := by
  unfold deltaX
  norm_num

#print axioms deltaX_corner_pos
#print axioms taumA_eq_taum
#print axioms disj_ok_main
#print axioms Fcert_eq_target

end

end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
