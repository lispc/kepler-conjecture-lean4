/-
Kepler.Text.TaylorSecond.NLI6.C4652969746.C2.Num1.N — lane `lp-batchA-close-w2` (2026-12-09).

c50_2 num1 / LP #124 y5-slot (4652969746 2): the 64-node pure-polynomial y-space certificate chain
f0..fN-1 (zero sqrt / inv / atan), the Z-form target `Ztarget`, and the
num1-form target `num1Target = (y1·y2·y3)² · num1(...) / 4` with bridges:
  * `Ncert_eq_Zt`   : DAG root = Z-form (pure `ring` over `rho_eq`);
  * `Zt_eq_target`  : Z-form = num1-form (`field_simp` over nonzero coords);
  * `num1_swap23`   : the (e2↔e3, x5↔x6) invariance of `num1`.

Generated whole-file by `emit_num1.py`. Trust: standard three only; zero new axioms.
-/
import Kepler.Text.SphereKit
import Kepler.Nli.Kc.TaumMonoBridge

namespace Kepler.Text.TaylorSecond.NLI6.C4652969746.C2.Num1

open Kepler.Text

set_option autoImplicit false

/-- The embedded combo coefficient `a = ((-312 : ℝ) / 1000)` (bit-exact with the stage0 DAG). -/
noncomputable def aC : ℝ := ((-312 : ℝ) / 1000)

/-- e1 = rho y2, e2 = rho y3, e3 = rho y1 + a (perm y5). -/
noncomputable def ee1 (x : Fin 6 → ℝ) : ℝ := rho (x 1)
noncomputable def ee2 (x : Fin 6 → ℝ) : ℝ := rho (x 2)
noncomputable def ee3 (x : Fin 6 → ℝ) : ℝ := rho (x 0) + aC

/-- `P = y1·y2·y3`. -/
noncomputable def ppP (x : Fin 6 → ℝ) : ℝ := x 0 * x 1 * x 2
/-- `Z4 = 4·y1·(y4² − (y2−y3)²)`. -/
noncomputable def zz4 (x : Fin 6 → ℝ) : ℝ :=
  4 * x 0 * ((x 3 * x 3) - (x 1 - x 2) * (x 1 - x 2))
/-- `Z5 = 4·y2·(y5² − (y1−y3)²)`. -/
noncomputable def zz5 (x : Fin 6 → ℝ) : ℝ :=
  4 * x 1 * ((x 4 * x 4) - (x 0 - x 2) * (x 0 - x 2))
/-- `Z6 = 4·y3·(y6² − (y1−y2)²)`. -/
noncomputable def zz6 (x : Fin 6 → ℝ) : ℝ :=
  4 * x 2 * ((x 5 * x 5) - (x 0 - x 1) * (x 0 - x 1))

/-- Z-form target: the pure-polynomial expansion of
    `(y1y2y3)² · num1(e1,e2,e3, Za/P, Zb/P, Zc/P) / 4` (identity verified
    symbolically; the (Za,Zb,Zc) slot assignment is perm-dependent: for
    `perm y4` it is `(zz4,zz5,zz6)`, for `perm y5` it is `(zz5,zz6,zz4)`,
    matching the `num1Target` xrr arguments. -/
noncomputable def Ztarget (x : Fin 6 → ℝ) : ℝ :=
  zz5 x * ((16 : ℝ) * ppP x * ee1 x + (zz6 x - 8 * ppP x) * ee2 x
      + (zz4 x - 8 * ppP x) * ee3 x)
    - (ee1 x * (zz5 x * zz5 x)
      + 8 * ppP x * (zz6 x - zz4 x) * (ee2 x - ee3 x))

/-- num1-form target: `(y1·y2·y3)² · num1(e1,e2,e3, xrr-form) / 4`. -/
noncomputable def num1Target (x : Fin 6 → ℝ) : ℝ :=
  ppP x ^ 2 * num1 (ee1 x) (ee2 x) (ee3 x)
    (xrr (x 0) (x 2) (x 4)) (xrr (x 0) (x 1) (x 5)) (xrr (x 1) (x 2) (x 3)) / 4

/-! ## The 64-node polynomial chain -/
noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun _ => const1
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => f9 x * f7 x
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f8 x
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f12 x
noncomputable def f14 : (Fin 6 → ℝ) → ℝ := fun x => f11 x + f13 x
noncomputable def f15 : (Fin 6 → ℝ) → ℝ := fun _ => (((-39 : ℚ) / 125 : ℚ) : ℝ)
noncomputable def f16 : (Fin 6 → ℝ) → ℝ := fun x => f14 x + f15 x
noncomputable def f17 : (Fin 6 → ℝ) → ℝ := fun x => f2 x - f8 x
noncomputable def f18 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f17 x
noncomputable def f19 : (Fin 6 → ℝ) → ℝ := fun x => f11 x + f18 x
noncomputable def f20 : (Fin 6 → ℝ) → ℝ := fun x => f3 x - f8 x
noncomputable def f21 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f20 x
noncomputable def f22 : (Fin 6 → ℝ) → ℝ := fun x => f11 x + f21 x
noncomputable def f23 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f2 x
noncomputable def f24 : (Fin 6 → ℝ) → ℝ := fun x => f23 x * f3 x
noncomputable def f25 : (Fin 6 → ℝ) → ℝ := fun x => f2 x - f3 x
noncomputable def f26 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f27 : (Fin 6 → ℝ) → ℝ := fun x => f26 x * f1 x
noncomputable def f28 : (Fin 6 → ℝ) → ℝ := fun x => f4 x * f4 x
noncomputable def f29 : (Fin 6 → ℝ) → ℝ := fun x => f25 x * f25 x
noncomputable def f30 : (Fin 6 → ℝ) → ℝ := fun x => f28 x - f29 x
noncomputable def f31 : (Fin 6 → ℝ) → ℝ := fun x => f27 x * f30 x
noncomputable def f32 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f3 x
noncomputable def f33 : (Fin 6 → ℝ) → ℝ := fun x => f26 x * f2 x
noncomputable def f34 : (Fin 6 → ℝ) → ℝ := fun x => f5 x * f5 x
noncomputable def f35 : (Fin 6 → ℝ) → ℝ := fun x => f32 x * f32 x
noncomputable def f36 : (Fin 6 → ℝ) → ℝ := fun x => f34 x - f35 x
noncomputable def f37 : (Fin 6 → ℝ) → ℝ := fun x => f33 x * f36 x
noncomputable def f38 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f2 x
noncomputable def f39 : (Fin 6 → ℝ) → ℝ := fun x => f26 x * f3 x
noncomputable def f40 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f6 x
noncomputable def f41 : (Fin 6 → ℝ) → ℝ := fun x => f38 x * f38 x
noncomputable def f42 : (Fin 6 → ℝ) → ℝ := fun x => f40 x - f41 x
noncomputable def f43 : (Fin 6 → ℝ) → ℝ := fun x => f39 x * f42 x
noncomputable def f44 : (Fin 6 → ℝ) → ℝ := fun _ => (((8 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f45 : (Fin 6 → ℝ) → ℝ := fun x => f44 x * f24 x
noncomputable def f46 : (Fin 6 → ℝ) → ℝ := fun _ => (((16 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f47 : (Fin 6 → ℝ) → ℝ := fun x => f46 x * f24 x
noncomputable def f48 : (Fin 6 → ℝ) → ℝ := fun x => f47 x * f19 x
noncomputable def f49 : (Fin 6 → ℝ) → ℝ := fun x => f43 x - f45 x
noncomputable def f50 : (Fin 6 → ℝ) → ℝ := fun x => f49 x * f22 x
noncomputable def f51 : (Fin 6 → ℝ) → ℝ := fun x => f31 x - f45 x
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun x => f51 x * f16 x
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f48 x + f50 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f53 x + f52 x
noncomputable def f55 : (Fin 6 → ℝ) → ℝ := fun x => f37 x * f54 x
noncomputable def f56 : (Fin 6 → ℝ) → ℝ := fun x => f37 x * f37 x
noncomputable def f57 : (Fin 6 → ℝ) → ℝ := fun x => f19 x * f56 x
noncomputable def f58 : (Fin 6 → ℝ) → ℝ := fun x => f43 x - f31 x
noncomputable def f59 : (Fin 6 → ℝ) → ℝ := fun x => f45 x * f58 x
noncomputable def f60 : (Fin 6 → ℝ) → ℝ := fun x => f22 x - f16 x
noncomputable def f61 : (Fin 6 → ℝ) → ℝ := fun x => f59 x * f60 x
noncomputable def f62 : (Fin 6 → ℝ) → ℝ := fun x => f57 x + f61 x
noncomputable def f63 : (Fin 6 → ℝ) → ℝ := fun x => f55 x - f62 x

noncomputable def Ncert : (Fin 6 → ℝ) → ℝ := f63

set_option maxHeartbeats 4000000 in
theorem Ncert_eq_Zt : Ncert = Ztarget := by
  funext x
  have hR0 : rho (x 0) = 1 + (25 / 13) * const1 * (x 0 - 2) := Kepler.Nli.Kc.rho_eq _
  have hR1 : rho (x 1) = 1 + (25 / 13) * const1 * (x 1 - 2) := Kepler.Nli.Kc.rho_eq _
  have hR2 : rho (x 2) = 1 + (25 / 13) * const1 * (x 2 - 2) := Kepler.Nli.Kc.rho_eq _
  unfold Ncert Ztarget zz4 zz5 zz6 ppP ee1 ee2 ee3 aC
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, hR0, hR1, hR2]
  ring

-- The Z-form = num1-form bridge (needs nonzero y1 y2 y3, e.g. on `[2,2.52]³`).
set_option maxHeartbeats 4000000 in
theorem Zt_eq_target (x : Fin 6 → ℝ) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : x 2 ≠ 0) :
    Ztarget x = num1Target x := by
  unfold num1Target Ztarget zz4 zz5 zz6 ppP ee1 ee2 ee3 aC num1 xrr
  have hR0 : rho (x 0) = 1 + (25 / 13) * const1 * (x 0 - 2) := Kepler.Nli.Kc.rho_eq _
  have hR1 : rho (x 1) = 1 + (25 / 13) * const1 * (x 1 - 2) := Kepler.Nli.Kc.rho_eq _
  have hR2 : rho (x 2) = 1 + (25 / 13) * const1 * (x 2 - 2) := Kepler.Nli.Kc.rho_eq _
  simp only [hR0, hR1, hR2]
  field_simp
  ring

/-- `num1` is invariant under the simultaneous swap `(e2↔e3, x5↔x6)`. -/
theorem num1_swap23 (e1 e2 e3 x4 x5 x6 : ℝ) :
    num1 e1 e3 e2 x4 x6 x5 = num1 e1 e2 e3 x4 x5 x6 := by
  unfold num1
  ring

/-- `xrr` symmetry in the first two arguments. -/
theorem xrr_sym12 (a b c : ℝ) : xrr a b c = xrr b a c := by
  unfold xrr
  ring

#print axioms Ncert_eq_Zt
#print axioms Zt_eq_target
#print axioms num1_swap23

end Kepler.Text.TaylorSecond.NLI6.C4652969746.C2.Num1