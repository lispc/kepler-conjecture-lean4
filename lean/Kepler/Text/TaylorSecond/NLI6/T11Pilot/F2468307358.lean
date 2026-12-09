/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.F2468307358 — lane `t11-boxb-emitter-w1` (pipeline inherited from t11-fastwin-fleet-w1) (2026-12-01).

F-chain(s) and algebraic bridges for T11 B-farm entry `2468307358` (1 disjunct target(s)).
Trust: pure proof terms; no trust-bypassing declarations; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.LocalAuto1
import Kepler.Text.SphereKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace F2468307358

open Kepler.Text

set_option autoImplicit false

/-- `dih_x` in x-space via `Real.arctan` (right-half-plane branch). -/
noncomputable def dihAtn1 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan ((-(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) /
    Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

noncomputable def dihAtn2 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan ((-(deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3))) /
    Real.sqrt (4 * x 1 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

noncomputable def dihAtn3 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan ((-(deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4))) /
    Real.sqrt (4 * x 2 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

noncomputable def solAtn (x : Fin 6 → ℝ) : ℝ :=
  dihAtn1 x + dihAtn2 x + dihAtn3 x - Real.pi

noncomputable def lyAtn (t : ℝ) : ℝ :=
  ((63 : ℝ) / 25 - Real.sqrt t) * ((25 : ℝ) / 13)

noncomputable def taumAtn (x : Fin 6 → ℝ) : ℝ :=
  solAtn x * (1 + const1) -
    const1 * (lyAtn (x 0) * dihAtn1 x + lyAtn (x 1) * dihAtn2 x + lyAtn (x 2) * dihAtn3 x)

/-- Target function for disjunct 0: `target - 0.2565`. -/
noncomputable def targetFun0 (x : Fin 6 → ℝ) : ℝ :=
  taumAtn x - (0.2565 : ℝ)

/-! ## Disjunct 0 f-chain (pattern 10_10_10, 190 nodes) -/

noncomputable def f0_0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_1 : (Fin 6 → ℝ) → ℝ := fun _ => (((513 : ℚ) / 2000 : ℚ) : ℝ)
noncomputable def f0_2 : (Fin 6 → ℝ) → ℝ := fun _ => Real.pi
noncomputable def f0_3 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_4 : (Fin 6 → ℝ) → ℝ := fun x => (f0_3 x)⁻¹
noncomputable def f0_5 : (Fin 6 → ℝ) → ℝ := fun x => f0_2 x * f0_4 x
noncomputable def f0_6 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f0_7 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f0_8 : (Fin 6 → ℝ) → ℝ := fun x => f0_6 x * f0_7 x
noncomputable def f0_9 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_8 x
noncomputable def f0_10 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f0_11 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f0_12 : (Fin 6 → ℝ) → ℝ := fun x => f0_10 x * f0_11 x
noncomputable def f0_13 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_12 x
noncomputable def f0_14 : (Fin 6 → ℝ) → ℝ := fun x => f0_9 x + f0_13 x
noncomputable def f0_15 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f0_16 : (Fin 6 → ℝ) → ℝ := fun x => f0_6 x * f0_15 x
noncomputable def f0_17 : (Fin 6 → ℝ) → ℝ := fun x => f0_14 x + f0_16 x
noncomputable def f0_18 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f0_19 : (Fin 6 → ℝ) → ℝ := fun x => f0_7 x * f0_18 x
noncomputable def f0_20 : (Fin 6 → ℝ) → ℝ := fun x => f0_17 x + f0_19 x
noncomputable def f0_21 : (Fin 6 → ℝ) → ℝ := fun x => f0_15 x * f0_18 x
noncomputable def f0_22 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_21 x
noncomputable def f0_23 : (Fin 6 → ℝ) → ℝ := fun x => f0_20 x + f0_22 x
noncomputable def f0_24 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_10 x
noncomputable def f0_25 : (Fin 6 → ℝ) → ℝ := fun x => f0_24 x + f0_6 x
noncomputable def f0_26 : (Fin 6 → ℝ) → ℝ := fun x => f0_25 x + f0_7 x
noncomputable def f0_27 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_11 x
noncomputable def f0_28 : (Fin 6 → ℝ) → ℝ := fun x => f0_26 x + f0_27 x
noncomputable def f0_29 : (Fin 6 → ℝ) → ℝ := fun x => f0_28 x + f0_15 x
noncomputable def f0_30 : (Fin 6 → ℝ) → ℝ := fun x => f0_29 x + f0_18 x
noncomputable def f0_31 : (Fin 6 → ℝ) → ℝ := fun x => f0_10 x * f0_30 x
noncomputable def f0_32 : (Fin 6 → ℝ) → ℝ := fun x => f0_23 x + f0_31 x
noncomputable def f0_33 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_32 x
noncomputable def f0_34 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_35 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f0_36 : (Fin 6 → ℝ) → ℝ := fun x => f0_34 x * f0_35 x
noncomputable def f0_37 : (Fin 6 → ℝ) → ℝ := fun x => f0_10 x * f0_11 x
noncomputable def f0_38 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_10 x
noncomputable def f0_39 : (Fin 6 → ℝ) → ℝ := fun x => f0_38 x + f0_6 x
noncomputable def f0_40 : (Fin 6 → ℝ) → ℝ := fun x => f0_39 x + f0_7 x
noncomputable def f0_41 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_11 x
noncomputable def f0_42 : (Fin 6 → ℝ) → ℝ := fun x => f0_40 x + f0_41 x
noncomputable def f0_43 : (Fin 6 → ℝ) → ℝ := fun x => f0_42 x + f0_15 x
noncomputable def f0_44 : (Fin 6 → ℝ) → ℝ := fun x => f0_43 x + f0_18 x
noncomputable def f0_45 : (Fin 6 → ℝ) → ℝ := fun x => f0_37 x * f0_44 x
noncomputable def f0_46 : (Fin 6 → ℝ) → ℝ := fun x => f0_6 x * f0_15 x
noncomputable def f0_47 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_6 x
noncomputable def f0_48 : (Fin 6 → ℝ) → ℝ := fun x => f0_10 x + f0_47 x
noncomputable def f0_49 : (Fin 6 → ℝ) → ℝ := fun x => f0_48 x + f0_7 x
noncomputable def f0_50 : (Fin 6 → ℝ) → ℝ := fun x => f0_49 x + f0_11 x
noncomputable def f0_51 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_15 x
noncomputable def f0_52 : (Fin 6 → ℝ) → ℝ := fun x => f0_50 x + f0_51 x
noncomputable def f0_53 : (Fin 6 → ℝ) → ℝ := fun x => f0_52 x + f0_18 x
noncomputable def f0_54 : (Fin 6 → ℝ) → ℝ := fun x => f0_46 x * f0_53 x
noncomputable def f0_55 : (Fin 6 → ℝ) → ℝ := fun x => f0_45 x + f0_54 x
noncomputable def f0_56 : (Fin 6 → ℝ) → ℝ := fun x => f0_7 x * f0_18 x
noncomputable def f0_57 : (Fin 6 → ℝ) → ℝ := fun x => f0_10 x + f0_6 x
noncomputable def f0_58 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_7 x
noncomputable def f0_59 : (Fin 6 → ℝ) → ℝ := fun x => f0_57 x + f0_58 x
noncomputable def f0_60 : (Fin 6 → ℝ) → ℝ := fun x => f0_59 x + f0_11 x
noncomputable def f0_61 : (Fin 6 → ℝ) → ℝ := fun x => f0_60 x + f0_15 x
noncomputable def f0_62 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_18 x
noncomputable def f0_63 : (Fin 6 → ℝ) → ℝ := fun x => f0_61 x + f0_62 x
noncomputable def f0_64 : (Fin 6 → ℝ) → ℝ := fun x => f0_56 x * f0_63 x
noncomputable def f0_65 : (Fin 6 → ℝ) → ℝ := fun x => f0_55 x + f0_64 x
noncomputable def f0_66 : (Fin 6 → ℝ) → ℝ := fun x => f0_6 x * f0_7 x
noncomputable def f0_67 : (Fin 6 → ℝ) → ℝ := fun x => f0_66 x * f0_11 x
noncomputable def f0_68 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_67 x
noncomputable def f0_69 : (Fin 6 → ℝ) → ℝ := fun x => f0_65 x + f0_68 x
noncomputable def f0_70 : (Fin 6 → ℝ) → ℝ := fun x => f0_10 x * f0_7 x
noncomputable def f0_71 : (Fin 6 → ℝ) → ℝ := fun x => f0_70 x * f0_15 x
noncomputable def f0_72 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_71 x
noncomputable def f0_73 : (Fin 6 → ℝ) → ℝ := fun x => f0_69 x + f0_72 x
noncomputable def f0_74 : (Fin 6 → ℝ) → ℝ := fun x => f0_10 x * f0_6 x
noncomputable def f0_75 : (Fin 6 → ℝ) → ℝ := fun x => f0_74 x * f0_18 x
noncomputable def f0_76 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_75 x
noncomputable def f0_77 : (Fin 6 → ℝ) → ℝ := fun x => f0_73 x + f0_76 x
noncomputable def f0_78 : (Fin 6 → ℝ) → ℝ := fun x => f0_11 x * f0_15 x
noncomputable def f0_79 : (Fin 6 → ℝ) → ℝ := fun x => f0_78 x * f0_18 x
noncomputable def f0_80 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_79 x
noncomputable def f0_81 : (Fin 6 → ℝ) → ℝ := fun x => f0_77 x + f0_80 x
noncomputable def f0_82 : (Fin 6 → ℝ) → ℝ := fun x => f0_36 x * f0_81 x
noncomputable def f0_83 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_82 x)
noncomputable def f0_84 : (Fin 6 → ℝ) → ℝ := fun x => (f0_83 x)⁻¹
noncomputable def f0_85 : (Fin 6 → ℝ) → ℝ := fun x => f0_33 x * f0_84 x
noncomputable def f0_86 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f0_85 x)
noncomputable def f0_87 : (Fin 6 → ℝ) → ℝ := fun x => f0_5 x + f0_86 x
noncomputable def f0_88 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_89 : (Fin 6 → ℝ) → ℝ := fun x => (f0_88 x)⁻¹
noncomputable def f0_90 : (Fin 6 → ℝ) → ℝ := fun x => f0_2 x * f0_89 x
noncomputable def f0_91 : (Fin 6 → ℝ) → ℝ := fun x => f0_7 x * f0_10 x
noncomputable def f0_92 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_91 x
noncomputable def f0_93 : (Fin 6 → ℝ) → ℝ := fun x => f0_6 x * f0_15 x
noncomputable def f0_94 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_93 x
noncomputable def f0_95 : (Fin 6 → ℝ) → ℝ := fun x => f0_92 x + f0_94 x
noncomputable def f0_96 : (Fin 6 → ℝ) → ℝ := fun x => f0_7 x * f0_18 x
noncomputable def f0_97 : (Fin 6 → ℝ) → ℝ := fun x => f0_95 x + f0_96 x
noncomputable def f0_98 : (Fin 6 → ℝ) → ℝ := fun x => f0_10 x * f0_11 x
noncomputable def f0_99 : (Fin 6 → ℝ) → ℝ := fun x => f0_97 x + f0_98 x
noncomputable def f0_100 : (Fin 6 → ℝ) → ℝ := fun x => f0_18 x * f0_11 x
noncomputable def f0_101 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_100 x
noncomputable def f0_102 : (Fin 6 → ℝ) → ℝ := fun x => f0_99 x + f0_101 x
noncomputable def f0_103 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_6 x
noncomputable def f0_104 : (Fin 6 → ℝ) → ℝ := fun x => f0_103 x + f0_7 x
noncomputable def f0_105 : (Fin 6 → ℝ) → ℝ := fun x => f0_104 x + f0_10 x
noncomputable def f0_106 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_15 x
noncomputable def f0_107 : (Fin 6 → ℝ) → ℝ := fun x => f0_105 x + f0_106 x
noncomputable def f0_108 : (Fin 6 → ℝ) → ℝ := fun x => f0_107 x + f0_18 x
noncomputable def f0_109 : (Fin 6 → ℝ) → ℝ := fun x => f0_108 x + f0_11 x
noncomputable def f0_110 : (Fin 6 → ℝ) → ℝ := fun x => f0_6 x * f0_109 x
noncomputable def f0_111 : (Fin 6 → ℝ) → ℝ := fun x => f0_102 x + f0_110 x
noncomputable def f0_112 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_111 x
noncomputable def f0_113 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_114 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f0_115 : (Fin 6 → ℝ) → ℝ := fun x => f0_113 x * f0_114 x
noncomputable def f0_116 : (Fin 6 → ℝ) → ℝ := fun x => f0_115 x * f0_81 x
noncomputable def f0_117 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_116 x)
noncomputable def f0_118 : (Fin 6 → ℝ) → ℝ := fun x => (f0_117 x)⁻¹
noncomputable def f0_119 : (Fin 6 → ℝ) → ℝ := fun x => f0_112 x * f0_118 x
noncomputable def f0_120 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f0_119 x)
noncomputable def f0_121 : (Fin 6 → ℝ) → ℝ := fun x => f0_90 x + f0_120 x
noncomputable def f0_122 : (Fin 6 → ℝ) → ℝ := fun x => f0_87 x + f0_121 x
noncomputable def f0_123 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_124 : (Fin 6 → ℝ) → ℝ := fun x => (f0_123 x)⁻¹
noncomputable def f0_125 : (Fin 6 → ℝ) → ℝ := fun x => f0_2 x * f0_124 x
noncomputable def f0_126 : (Fin 6 → ℝ) → ℝ := fun x => f0_10 x * f0_6 x
noncomputable def f0_127 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_126 x
noncomputable def f0_128 : (Fin 6 → ℝ) → ℝ := fun x => f0_7 x * f0_18 x
noncomputable def f0_129 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_128 x
noncomputable def f0_130 : (Fin 6 → ℝ) → ℝ := fun x => f0_127 x + f0_129 x
noncomputable def f0_131 : (Fin 6 → ℝ) → ℝ := fun x => f0_10 x * f0_11 x
noncomputable def f0_132 : (Fin 6 → ℝ) → ℝ := fun x => f0_130 x + f0_131 x
noncomputable def f0_133 : (Fin 6 → ℝ) → ℝ := fun x => f0_6 x * f0_15 x
noncomputable def f0_134 : (Fin 6 → ℝ) → ℝ := fun x => f0_132 x + f0_133 x
noncomputable def f0_135 : (Fin 6 → ℝ) → ℝ := fun x => f0_11 x * f0_15 x
noncomputable def f0_136 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_135 x
noncomputable def f0_137 : (Fin 6 → ℝ) → ℝ := fun x => f0_134 x + f0_136 x
noncomputable def f0_138 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_7 x
noncomputable def f0_139 : (Fin 6 → ℝ) → ℝ := fun x => f0_138 x + f0_10 x
noncomputable def f0_140 : (Fin 6 → ℝ) → ℝ := fun x => f0_139 x + f0_6 x
noncomputable def f0_141 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_18 x
noncomputable def f0_142 : (Fin 6 → ℝ) → ℝ := fun x => f0_140 x + f0_141 x
noncomputable def f0_143 : (Fin 6 → ℝ) → ℝ := fun x => f0_142 x + f0_11 x
noncomputable def f0_144 : (Fin 6 → ℝ) → ℝ := fun x => f0_143 x + f0_15 x
noncomputable def f0_145 : (Fin 6 → ℝ) → ℝ := fun x => f0_7 x * f0_144 x
noncomputable def f0_146 : (Fin 6 → ℝ) → ℝ := fun x => f0_137 x + f0_145 x
noncomputable def f0_147 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_146 x
noncomputable def f0_148 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_149 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f0_150 : (Fin 6 → ℝ) → ℝ := fun x => f0_148 x * f0_149 x
noncomputable def f0_151 : (Fin 6 → ℝ) → ℝ := fun x => f0_150 x * f0_81 x
noncomputable def f0_152 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_151 x)
noncomputable def f0_153 : (Fin 6 → ℝ) → ℝ := fun x => (f0_152 x)⁻¹
noncomputable def f0_154 : (Fin 6 → ℝ) → ℝ := fun x => f0_147 x * f0_153 x
noncomputable def f0_155 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f0_154 x)
noncomputable def f0_156 : (Fin 6 → ℝ) → ℝ := fun x => f0_125 x + f0_155 x
noncomputable def f0_157 : (Fin 6 → ℝ) → ℝ := fun x => f0_122 x + f0_156 x
noncomputable def f0_158 : (Fin 6 → ℝ) → ℝ := fun x => f0_157 x - f0_2 x
noncomputable def f0_159 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_160 : (Fin 6 → ℝ) → ℝ := fun _ => const1
noncomputable def f0_161 : (Fin 6 → ℝ) → ℝ := fun x => f0_159 x + f0_160 x
noncomputable def f0_162 : (Fin 6 → ℝ) → ℝ := fun x => f0_158 x * f0_161 x
noncomputable def f0_163 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f0_164 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f0_165 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_164 x)
noncomputable def f0_166 : (Fin 6 → ℝ) → ℝ := fun x => f0_163 x - f0_165 x
noncomputable def f0_167 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f0_168 : (Fin 6 → ℝ) → ℝ := fun x => f0_166 x * f0_167 x
noncomputable def f0_169 : (Fin 6 → ℝ) → ℝ := fun x => f0_168 x * f0_87 x
noncomputable def f0_170 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f0_171 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f0_172 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_171 x)
noncomputable def f0_173 : (Fin 6 → ℝ) → ℝ := fun x => f0_170 x - f0_172 x
noncomputable def f0_174 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f0_175 : (Fin 6 → ℝ) → ℝ := fun x => f0_173 x * f0_174 x
noncomputable def f0_176 : (Fin 6 → ℝ) → ℝ := fun x => f0_175 x * f0_121 x
noncomputable def f0_177 : (Fin 6 → ℝ) → ℝ := fun x => f0_169 x + f0_176 x
noncomputable def f0_178 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f0_179 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f0_180 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_179 x)
noncomputable def f0_181 : (Fin 6 → ℝ) → ℝ := fun x => f0_178 x - f0_180 x
noncomputable def f0_182 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f0_183 : (Fin 6 → ℝ) → ℝ := fun x => f0_181 x * f0_182 x
noncomputable def f0_184 : (Fin 6 → ℝ) → ℝ := fun x => f0_183 x * f0_156 x
noncomputable def f0_185 : (Fin 6 → ℝ) → ℝ := fun x => f0_177 x + f0_184 x
noncomputable def f0_186 : (Fin 6 → ℝ) → ℝ := fun x => f0_160 x * f0_185 x
noncomputable def f0_187 : (Fin 6 → ℝ) → ℝ := fun x => f0_162 x - f0_186 x
noncomputable def f0_188 : (Fin 6 → ℝ) → ℝ := fun x => f0_1 x - f0_187 x
noncomputable def f0_189 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_188 x
noncomputable def Fcert0 : (Fin 6 → ℝ) → ℝ := f0_189

theorem Fcert_eq_target_0 : Fcert0 = targetFun0 := by
  funext x
  show f0_189 x = targetFun0 x
  have h0 : f0_0 x = (0 : ℝ) := by norm_num [f0_0]
  have h1 : f0_1 x = (0.2565 : ℝ) := by norm_num [f0_1]
  have h2 : f0_2 x = Real.pi := rfl
  have h3 : f0_3 x = (2 : ℝ) := by norm_num [f0_3]
  have h6 : f0_6 x = x 1 := rfl
  have h7 : f0_7 x = x 2 := rfl
  have h10 : f0_10 x = x 0 := rfl
  have h11 : f0_11 x = x 3 := rfl
  have h15 : f0_15 x = x 4 := rfl
  have h18 : f0_18 x = x 5 := rfl
  have h32 : f0_32 x = deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0_0, f0_6, f0_7, f0_8, f0_9, f0_10, f0_11, f0_12, f0_13, f0_14, f0_15, f0_16, f0_17, f0_18, f0_19, f0_20, f0_21, f0_22, f0_23, f0_24, f0_25, f0_26, f0_27, f0_28, f0_29, f0_30, f0_31, f0_32, h0]
    unfold deltaX4
    ring
  have h34 : f0_34 x = (4 : ℝ) := by norm_num [f0_34]
  have h35 : f0_35 x = x 0 := rfl
  have h81 : f0_81 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0_0, f0_6, f0_7, f0_10, f0_11, f0_15, f0_18, f0_37, f0_38, f0_39, f0_40, f0_41, f0_42, f0_43, f0_44, f0_45, f0_46, f0_47, f0_48, f0_49, f0_50, f0_51, f0_52, f0_53, f0_54, f0_55, f0_56, f0_57, f0_58, f0_59, f0_60, f0_61, f0_62, f0_63, f0_64, f0_65, f0_66, f0_67, f0_68, f0_69, f0_70, f0_71, f0_72, f0_73, f0_74, f0_75, f0_76, f0_77, f0_78, f0_79, f0_80, f0_81, h0]
    unfold deltaX
    ring
  have h87 : f0_87 x = dihAtn1 x := by
    rw [show f0_87 x = f0_5 x + f0_86 x from rfl,
      show f0_5 x = f0_2 x * f0_4 x from rfl,
      h2,
      show f0_4 x = (f0_3 x)⁻¹ from rfl,
      h3,
      show f0_86 x = Real.arctan (f0_85 x) from rfl,
      show f0_85 x = f0_33 x * f0_84 x from rfl,
      show f0_33 x = f0_0 x - f0_32 x from rfl,
      h0,
      h32,
      show f0_84 x = (f0_83 x)⁻¹ from rfl,
      show f0_83 x = Real.sqrt (f0_82 x) from rfl,
      show f0_82 x = f0_36 x * f0_81 x from rfl,
      show f0_36 x = f0_34 x * f0_35 x from rfl,
      h34,
      h35,
      h81]
    congr 2
    rw [div_eq_mul_inv]
    ring
  have h81 : f0_81 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0_0, f0_6, f0_7, f0_10, f0_11, f0_15, f0_18, f0_37, f0_38, f0_39, f0_40, f0_41, f0_42, f0_43, f0_44, f0_45, f0_46, f0_47, f0_48, f0_49, f0_50, f0_51, f0_52, f0_53, f0_54, f0_55, f0_56, f0_57, f0_58, f0_59, f0_60, f0_61, f0_62, f0_63, f0_64, f0_65, f0_66, f0_67, f0_68, f0_69, f0_70, f0_71, f0_72, f0_73, f0_74, f0_75, f0_76, f0_77, f0_78, f0_79, f0_80, f0_81, h0]
    unfold deltaX
    ring
  have h88 : f0_88 x = (2 : ℝ) := by norm_num [f0_88]
  have h111 : f0_111 x = deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) := by
    simp only [f0_0, f0_6, f0_7, f0_10, f0_11, f0_15, f0_18, f0_91, f0_92, f0_93, f0_94, f0_95, f0_96, f0_97, f0_98, f0_99, f0_100, f0_101, f0_102, f0_103, f0_104, f0_105, f0_106, f0_107, f0_108, f0_109, f0_110, f0_111, h0]
    unfold deltaX4
    ring
  have h113 : f0_113 x = (4 : ℝ) := by norm_num [f0_113]
  have h114 : f0_114 x = x 1 := rfl
  have h121 : f0_121 x = dihAtn2 x := by
    rw [show f0_121 x = f0_90 x + f0_120 x from rfl,
      show f0_90 x = f0_2 x * f0_89 x from rfl,
      h2,
      show f0_89 x = (f0_88 x)⁻¹ from rfl,
      h88,
      show f0_120 x = Real.arctan (f0_119 x) from rfl,
      show f0_119 x = f0_112 x * f0_118 x from rfl,
      show f0_112 x = f0_0 x - f0_111 x from rfl,
      h0,
      h111,
      show f0_118 x = (f0_117 x)⁻¹ from rfl,
      show f0_117 x = Real.sqrt (f0_116 x) from rfl,
      show f0_116 x = f0_115 x * f0_81 x from rfl,
      show f0_115 x = f0_113 x * f0_114 x from rfl,
      h113,
      h114,
      h81]
    congr 2
    rw [div_eq_mul_inv]
    ring
  have h81 : f0_81 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0_0, f0_6, f0_7, f0_10, f0_11, f0_15, f0_18, f0_37, f0_38, f0_39, f0_40, f0_41, f0_42, f0_43, f0_44, f0_45, f0_46, f0_47, f0_48, f0_49, f0_50, f0_51, f0_52, f0_53, f0_54, f0_55, f0_56, f0_57, f0_58, f0_59, f0_60, f0_61, f0_62, f0_63, f0_64, f0_65, f0_66, f0_67, f0_68, f0_69, f0_70, f0_71, f0_72, f0_73, f0_74, f0_75, f0_76, f0_77, f0_78, f0_79, f0_80, f0_81, h0]
    unfold deltaX
    ring
  have h123 : f0_123 x = (2 : ℝ) := by norm_num [f0_123]
  have h146 : f0_146 x = deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) := by
    simp only [f0_0, f0_6, f0_7, f0_10, f0_11, f0_15, f0_18, f0_126, f0_127, f0_128, f0_129, f0_130, f0_131, f0_132, f0_133, f0_134, f0_135, f0_136, f0_137, f0_138, f0_139, f0_140, f0_141, f0_142, f0_143, f0_144, f0_145, f0_146, h0]
    unfold deltaX4
    ring
  have h148 : f0_148 x = (4 : ℝ) := by norm_num [f0_148]
  have h149 : f0_149 x = x 2 := rfl
  have h156 : f0_156 x = dihAtn3 x := by
    rw [show f0_156 x = f0_125 x + f0_155 x from rfl,
      show f0_125 x = f0_2 x * f0_124 x from rfl,
      h2,
      show f0_124 x = (f0_123 x)⁻¹ from rfl,
      h123,
      show f0_155 x = Real.arctan (f0_154 x) from rfl,
      show f0_154 x = f0_147 x * f0_153 x from rfl,
      show f0_147 x = f0_0 x - f0_146 x from rfl,
      h0,
      h146,
      show f0_153 x = (f0_152 x)⁻¹ from rfl,
      show f0_152 x = Real.sqrt (f0_151 x) from rfl,
      show f0_151 x = f0_150 x * f0_81 x from rfl,
      show f0_150 x = f0_148 x * f0_149 x from rfl,
      h148,
      h149,
      h81]
    congr 2
    rw [div_eq_mul_inv]
    ring
  have h159 : f0_159 x = (1 : ℝ) := by norm_num [f0_159]
  have h160 : f0_160 x = const1 := rfl
  have h163 : f0_163 x = (2.52 : ℝ) := by norm_num [f0_163]
  have h164 : f0_164 x = x 0 := rfl
  have h167 : f0_167 x = (25 / 13 : ℝ) := by norm_num [f0_167]
  have h170 : f0_170 x = (2.52 : ℝ) := by norm_num [f0_170]
  have h171 : f0_171 x = x 1 := rfl
  have h174 : f0_174 x = (25 / 13 : ℝ) := by norm_num [f0_174]
  have h178 : f0_178 x = (2.52 : ℝ) := by norm_num [f0_178]
  have h179 : f0_179 x = x 2 := rfl
  have h182 : f0_182 x = (25 / 13 : ℝ) := by norm_num [f0_182]
  rw [show f0_189 x = f0_0 x - f0_188 x from rfl,
    h0,
    show f0_188 x = f0_1 x - f0_187 x from rfl,
    h1,
    show f0_187 x = f0_162 x - f0_186 x from rfl,
    show f0_162 x = f0_158 x * f0_161 x from rfl,
    show f0_158 x = f0_157 x - f0_2 x from rfl,
    show f0_157 x = f0_122 x + f0_156 x from rfl,
    show f0_122 x = f0_87 x + f0_121 x from rfl,
    h87,
    h121,
    h156,
    h2,
    show f0_161 x = f0_159 x + f0_160 x from rfl,
    h159,
    h160,
    show f0_186 x = f0_160 x * f0_185 x from rfl,
    h160,
    show f0_185 x = f0_177 x + f0_184 x from rfl,
    show f0_177 x = f0_169 x + f0_176 x from rfl,
    show f0_169 x = f0_168 x * f0_87 x from rfl,
    show f0_168 x = f0_166 x * f0_167 x from rfl,
    show f0_166 x = f0_163 x - f0_165 x from rfl,
    h163,
    show f0_165 x = Real.sqrt (f0_164 x) from rfl,
    h164,
    h167,
    h87,
    show f0_176 x = f0_175 x * f0_121 x from rfl,
    show f0_175 x = f0_173 x * f0_174 x from rfl,
    show f0_173 x = f0_170 x - f0_172 x from rfl,
    h170,
    show f0_172 x = Real.sqrt (f0_171 x) from rfl,
    h171,
    h174,
    h121,
    show f0_184 x = f0_183 x * f0_156 x from rfl,
    show f0_183 x = f0_181 x * f0_182 x from rfl,
    show f0_181 x = f0_178 x - f0_180 x from rfl,
    h178,
    show f0_180 x = Real.sqrt (f0_179 x) from rfl,
    h179,
    h182,
    h156]
  unfold targetFun0 taumAtn solAtn lyAtn dihAtn1 dihAtn2 dihAtn3 deltaX4 deltaX
  ring

#print axioms Fcert_eq_target_0

end F2468307358
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
