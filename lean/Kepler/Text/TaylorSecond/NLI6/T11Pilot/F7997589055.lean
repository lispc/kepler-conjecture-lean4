/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.F7997589055 — lane `t11-boxb-compact-f7fix-w1` (emitter lineage: t11-boxb-emitter-w1 -> t11-5546-atan-bracket-w1 fixes, 2026-12-08).

F-chain(s) and algebraic bridges for T11 B-farm entry `7997589055` (1 disjunct target(s)).
Trust: pure proof terms; no trust-bypassing declarations; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.LocalAuto1
import Kepler.Text.SphereKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace F7997589055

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

/-- Target function for disjunct 0: `target - ((77 : ℝ) / 125)`. -/
noncomputable def targetFun0 (x : Fin 6 → ℝ) : ℝ :=
  taumAtn x + mud126xV1_t11 (((2 : ℝ) / 1) : ℝ) (((2 : ℝ) / 1) : ℝ) (((2 : ℝ) / 1) : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + -(sol0) + mud135xV1_t11 (((2 : ℝ) / 1) : ℝ) (((2 : ℝ) / 1) : ℝ) (((2 : ℝ) / 1) : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + -(sol0) - (((77 : ℝ) / 125) : ℝ)

/-! ## Disjunct 0 f-chain (pattern 10_10_10, 341 nodes) -/

noncomputable def f0_0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_1 : (Fin 6 → ℝ) → ℝ := fun _ => (((77 : ℚ) / 125 : ℚ) : ℝ)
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
noncomputable def f0_188 : (Fin 6 → ℝ) → ℝ := fun _ => (((3 : ℚ) / 250 : ℚ) : ℝ)
noncomputable def f0_189 : (Fin 6 → ℝ) → ℝ := fun _ => (((7 : ℚ) / 100 : ℚ) : ℝ)
noncomputable def f0_190 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f0_191 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_192 : (Fin 6 → ℝ) → ℝ := fun x => f0_190 x - f0_191 x
noncomputable def f0_193 : (Fin 6 → ℝ) → ℝ := fun x => f0_189 x * f0_192 x
noncomputable def f0_194 : (Fin 6 → ℝ) → ℝ := fun x => f0_188 x + f0_193 x
noncomputable def f0_195 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 100 : ℚ) : ℝ)
noncomputable def f0_196 : (Fin 6 → ℝ) → ℝ := fun _ => (((126 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f0_197 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f0_198 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_197 x)
noncomputable def f0_199 : (Fin 6 → ℝ) → ℝ := fun x => f0_196 x - f0_198 x
noncomputable def f0_200 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f0_201 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_200 x)
noncomputable def f0_202 : (Fin 6 → ℝ) → ℝ := fun x => f0_199 x - f0_201 x
noncomputable def f0_203 : (Fin 6 → ℝ) → ℝ := fun x => f0_195 x * f0_202 x
noncomputable def f0_204 : (Fin 6 → ℝ) → ℝ := fun x => f0_194 x + f0_203 x
noncomputable def f0_205 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f0_206 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_207 : (Fin 6 → ℝ) → ℝ := fun x => f0_206 x * f0_206 x
noncomputable def f0_208 : (Fin 6 → ℝ) → ℝ := fun x => f0_205 x * f0_207 x
noncomputable def f0_209 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_205 x
noncomputable def f0_210 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f0_211 : (Fin 6 → ℝ) → ℝ := fun x => f0_209 x + f0_210 x
noncomputable def f0_212 : (Fin 6 → ℝ) → ℝ := fun x => f0_191 x * f0_191 x
noncomputable def f0_213 : (Fin 6 → ℝ) → ℝ := fun x => f0_211 x + f0_212 x
noncomputable def f0_214 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_207 x
noncomputable def f0_215 : (Fin 6 → ℝ) → ℝ := fun x => f0_213 x + f0_214 x
noncomputable def f0_216 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_217 : (Fin 6 → ℝ) → ℝ := fun x => f0_216 x * f0_216 x
noncomputable def f0_218 : (Fin 6 → ℝ) → ℝ := fun x => f0_215 x + f0_217 x
noncomputable def f0_219 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f0_220 : (Fin 6 → ℝ) → ℝ := fun x => f0_218 x + f0_219 x
noncomputable def f0_221 : (Fin 6 → ℝ) → ℝ := fun x => f0_208 x * f0_220 x
noncomputable def f0_222 : (Fin 6 → ℝ) → ℝ := fun x => f0_210 x * f0_217 x
noncomputable def f0_223 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_210 x
noncomputable def f0_224 : (Fin 6 → ℝ) → ℝ := fun x => f0_205 x + f0_223 x
noncomputable def f0_225 : (Fin 6 → ℝ) → ℝ := fun x => f0_224 x + f0_212 x
noncomputable def f0_226 : (Fin 6 → ℝ) → ℝ := fun x => f0_225 x + f0_207 x
noncomputable def f0_227 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_217 x
noncomputable def f0_228 : (Fin 6 → ℝ) → ℝ := fun x => f0_226 x + f0_227 x
noncomputable def f0_229 : (Fin 6 → ℝ) → ℝ := fun x => f0_228 x + f0_219 x
noncomputable def f0_230 : (Fin 6 → ℝ) → ℝ := fun x => f0_222 x * f0_229 x
noncomputable def f0_231 : (Fin 6 → ℝ) → ℝ := fun x => f0_221 x + f0_230 x
noncomputable def f0_232 : (Fin 6 → ℝ) → ℝ := fun x => f0_212 x * f0_219 x
noncomputable def f0_233 : (Fin 6 → ℝ) → ℝ := fun x => f0_205 x + f0_210 x
noncomputable def f0_234 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_212 x
noncomputable def f0_235 : (Fin 6 → ℝ) → ℝ := fun x => f0_233 x + f0_234 x
noncomputable def f0_236 : (Fin 6 → ℝ) → ℝ := fun x => f0_235 x + f0_207 x
noncomputable def f0_237 : (Fin 6 → ℝ) → ℝ := fun x => f0_236 x + f0_217 x
noncomputable def f0_238 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_219 x
noncomputable def f0_239 : (Fin 6 → ℝ) → ℝ := fun x => f0_237 x + f0_238 x
noncomputable def f0_240 : (Fin 6 → ℝ) → ℝ := fun x => f0_232 x * f0_239 x
noncomputable def f0_241 : (Fin 6 → ℝ) → ℝ := fun x => f0_231 x + f0_240 x
noncomputable def f0_242 : (Fin 6 → ℝ) → ℝ := fun x => f0_210 x * f0_212 x
noncomputable def f0_243 : (Fin 6 → ℝ) → ℝ := fun x => f0_242 x * f0_207 x
noncomputable def f0_244 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_243 x
noncomputable def f0_245 : (Fin 6 → ℝ) → ℝ := fun x => f0_241 x + f0_244 x
noncomputable def f0_246 : (Fin 6 → ℝ) → ℝ := fun x => f0_205 x * f0_212 x
noncomputable def f0_247 : (Fin 6 → ℝ) → ℝ := fun x => f0_246 x * f0_217 x
noncomputable def f0_248 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_247 x
noncomputable def f0_249 : (Fin 6 → ℝ) → ℝ := fun x => f0_245 x + f0_248 x
noncomputable def f0_250 : (Fin 6 → ℝ) → ℝ := fun x => f0_205 x * f0_210 x
noncomputable def f0_251 : (Fin 6 → ℝ) → ℝ := fun x => f0_250 x * f0_219 x
noncomputable def f0_252 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_251 x
noncomputable def f0_253 : (Fin 6 → ℝ) → ℝ := fun x => f0_249 x + f0_252 x
noncomputable def f0_254 : (Fin 6 → ℝ) → ℝ := fun x => f0_207 x * f0_217 x
noncomputable def f0_255 : (Fin 6 → ℝ) → ℝ := fun x => f0_254 x * f0_219 x
noncomputable def f0_256 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_255 x
noncomputable def f0_257 : (Fin 6 → ℝ) → ℝ := fun x => f0_253 x + f0_256 x
noncomputable def f0_258 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_257 x)
noncomputable def f0_259 : (Fin 6 → ℝ) → ℝ := fun x => f0_204 x * f0_258 x
noncomputable def f0_260 : (Fin 6 → ℝ) → ℝ := fun x => f0_187 x + f0_259 x
noncomputable def f0_261 : (Fin 6 → ℝ) → ℝ := fun _ => sol0
noncomputable def f0_262 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_261 x
noncomputable def f0_263 : (Fin 6 → ℝ) → ℝ := fun x => f0_260 x + f0_262 x
noncomputable def f0_264 : (Fin 6 → ℝ) → ℝ := fun _ => (((3 : ℚ) / 250 : ℚ) : ℝ)
noncomputable def f0_265 : (Fin 6 → ℝ) → ℝ := fun _ => (((7 : ℚ) / 100 : ℚ) : ℝ)
noncomputable def f0_266 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f0_267 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_268 : (Fin 6 → ℝ) → ℝ := fun x => f0_266 x - f0_267 x
noncomputable def f0_269 : (Fin 6 → ℝ) → ℝ := fun x => f0_265 x * f0_268 x
noncomputable def f0_270 : (Fin 6 → ℝ) → ℝ := fun x => f0_264 x + f0_269 x
noncomputable def f0_271 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 100 : ℚ) : ℝ)
noncomputable def f0_272 : (Fin 6 → ℝ) → ℝ := fun _ => (((126 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f0_273 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f0_274 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_273 x)
noncomputable def f0_275 : (Fin 6 → ℝ) → ℝ := fun x => f0_272 x - f0_274 x
noncomputable def f0_276 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f0_277 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_276 x)
noncomputable def f0_278 : (Fin 6 → ℝ) → ℝ := fun x => f0_275 x - f0_277 x
noncomputable def f0_279 : (Fin 6 → ℝ) → ℝ := fun x => f0_271 x * f0_278 x
noncomputable def f0_280 : (Fin 6 → ℝ) → ℝ := fun x => f0_270 x + f0_279 x
noncomputable def f0_281 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f0_282 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_283 : (Fin 6 → ℝ) → ℝ := fun x => f0_282 x * f0_282 x
noncomputable def f0_284 : (Fin 6 → ℝ) → ℝ := fun x => f0_281 x * f0_283 x
noncomputable def f0_285 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_281 x
noncomputable def f0_286 : (Fin 6 → ℝ) → ℝ := fun x => f0_267 x * f0_267 x
noncomputable def f0_287 : (Fin 6 → ℝ) → ℝ := fun x => f0_285 x + f0_286 x
noncomputable def f0_288 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f0_289 : (Fin 6 → ℝ) → ℝ := fun x => f0_287 x + f0_288 x
noncomputable def f0_290 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_283 x
noncomputable def f0_291 : (Fin 6 → ℝ) → ℝ := fun x => f0_289 x + f0_290 x
noncomputable def f0_292 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f0_293 : (Fin 6 → ℝ) → ℝ := fun x => f0_291 x + f0_292 x
noncomputable def f0_294 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_295 : (Fin 6 → ℝ) → ℝ := fun x => f0_294 x * f0_294 x
noncomputable def f0_296 : (Fin 6 → ℝ) → ℝ := fun x => f0_293 x + f0_295 x
noncomputable def f0_297 : (Fin 6 → ℝ) → ℝ := fun x => f0_284 x * f0_296 x
noncomputable def f0_298 : (Fin 6 → ℝ) → ℝ := fun x => f0_286 x * f0_292 x
noncomputable def f0_299 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_286 x
noncomputable def f0_300 : (Fin 6 → ℝ) → ℝ := fun x => f0_281 x + f0_299 x
noncomputable def f0_301 : (Fin 6 → ℝ) → ℝ := fun x => f0_300 x + f0_288 x
noncomputable def f0_302 : (Fin 6 → ℝ) → ℝ := fun x => f0_301 x + f0_283 x
noncomputable def f0_303 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_292 x
noncomputable def f0_304 : (Fin 6 → ℝ) → ℝ := fun x => f0_302 x + f0_303 x
noncomputable def f0_305 : (Fin 6 → ℝ) → ℝ := fun x => f0_304 x + f0_295 x
noncomputable def f0_306 : (Fin 6 → ℝ) → ℝ := fun x => f0_298 x * f0_305 x
noncomputable def f0_307 : (Fin 6 → ℝ) → ℝ := fun x => f0_297 x + f0_306 x
noncomputable def f0_308 : (Fin 6 → ℝ) → ℝ := fun x => f0_288 x * f0_295 x
noncomputable def f0_309 : (Fin 6 → ℝ) → ℝ := fun x => f0_281 x + f0_286 x
noncomputable def f0_310 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_288 x
noncomputable def f0_311 : (Fin 6 → ℝ) → ℝ := fun x => f0_309 x + f0_310 x
noncomputable def f0_312 : (Fin 6 → ℝ) → ℝ := fun x => f0_311 x + f0_283 x
noncomputable def f0_313 : (Fin 6 → ℝ) → ℝ := fun x => f0_312 x + f0_292 x
noncomputable def f0_314 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_295 x
noncomputable def f0_315 : (Fin 6 → ℝ) → ℝ := fun x => f0_313 x + f0_314 x
noncomputable def f0_316 : (Fin 6 → ℝ) → ℝ := fun x => f0_308 x * f0_315 x
noncomputable def f0_317 : (Fin 6 → ℝ) → ℝ := fun x => f0_307 x + f0_316 x
noncomputable def f0_318 : (Fin 6 → ℝ) → ℝ := fun x => f0_286 x * f0_288 x
noncomputable def f0_319 : (Fin 6 → ℝ) → ℝ := fun x => f0_318 x * f0_283 x
noncomputable def f0_320 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_319 x
noncomputable def f0_321 : (Fin 6 → ℝ) → ℝ := fun x => f0_317 x + f0_320 x
noncomputable def f0_322 : (Fin 6 → ℝ) → ℝ := fun x => f0_281 x * f0_288 x
noncomputable def f0_323 : (Fin 6 → ℝ) → ℝ := fun x => f0_322 x * f0_292 x
noncomputable def f0_324 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_323 x
noncomputable def f0_325 : (Fin 6 → ℝ) → ℝ := fun x => f0_321 x + f0_324 x
noncomputable def f0_326 : (Fin 6 → ℝ) → ℝ := fun x => f0_281 x * f0_286 x
noncomputable def f0_327 : (Fin 6 → ℝ) → ℝ := fun x => f0_326 x * f0_295 x
noncomputable def f0_328 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_327 x
noncomputable def f0_329 : (Fin 6 → ℝ) → ℝ := fun x => f0_325 x + f0_328 x
noncomputable def f0_330 : (Fin 6 → ℝ) → ℝ := fun x => f0_283 x * f0_292 x
noncomputable def f0_331 : (Fin 6 → ℝ) → ℝ := fun x => f0_330 x * f0_295 x
noncomputable def f0_332 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_331 x
noncomputable def f0_333 : (Fin 6 → ℝ) → ℝ := fun x => f0_329 x + f0_332 x
noncomputable def f0_334 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_333 x)
noncomputable def f0_335 : (Fin 6 → ℝ) → ℝ := fun x => f0_280 x * f0_334 x
noncomputable def f0_336 : (Fin 6 → ℝ) → ℝ := fun x => f0_263 x + f0_335 x
noncomputable def f0_337 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_261 x
noncomputable def f0_338 : (Fin 6 → ℝ) → ℝ := fun x => f0_336 x + f0_337 x
noncomputable def f0_339 : (Fin 6 → ℝ) → ℝ := fun x => f0_1 x - f0_338 x
noncomputable def f0_340 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_339 x
noncomputable def Fcert0 : (Fin 6 → ℝ) → ℝ := f0_340

theorem Fcert_eq_target_0 : Fcert0 = targetFun0 := by
  funext x
  show f0_340 x = targetFun0 x
  have h294 : f0_294 x = (((2 : ℝ) / 1) : ℝ) := by norm_num [f0_294]
  have h292 : f0_292 x = x 4 := rfl
  have h288 : f0_288 x = x 2 := rfl
  have h282 : f0_282 x = (((2 : ℝ) / 1) : ℝ) := by norm_num [f0_282]
  have h281 : f0_281 x = x 0 := rfl
  have h276 : f0_276 x = x 2 := rfl
  have h277 : f0_277 x = Real.sqrt (x 2) := by
    rw [show f0_277 x = Real.sqrt (f0_276 x) from rfl, h276]
  have h273 : f0_273 x = x 0 := rfl
  have h274 : f0_274 x = Real.sqrt (x 0) := by
    rw [show f0_274 x = Real.sqrt (f0_273 x) from rfl, h273]
  have h272 : f0_272 x = (((126 : ℝ) / 25) : ℝ) := by norm_num [f0_272]
  have h271 : f0_271 x = (((1 : ℝ) / 100) : ℝ) := by norm_num [f0_271]
  have h267 : f0_267 x = (((2 : ℝ) / 1) : ℝ) := by norm_num [f0_267]
  have h266 : f0_266 x = (((63 : ℝ) / 25) : ℝ) := by norm_num [f0_266]
  have h265 : f0_265 x = (((7 : ℝ) / 100) : ℝ) := by norm_num [f0_265]
  have h264 : f0_264 x = (((3 : ℝ) / 250) : ℝ) := by norm_num [f0_264]
  have h261 : f0_261 x = sol0 := rfl
  have h219 : f0_219 x = x 5 := rfl
  have h216 : f0_216 x = (((2 : ℝ) / 1) : ℝ) := by norm_num [f0_216]
  have h210 : f0_210 x = x 1 := rfl
  have h206 : f0_206 x = (((2 : ℝ) / 1) : ℝ) := by norm_num [f0_206]
  have h205 : f0_205 x = x 0 := rfl
  have h200 : f0_200 x = x 1 := rfl
  have h201 : f0_201 x = Real.sqrt (x 1) := by
    rw [show f0_201 x = Real.sqrt (f0_200 x) from rfl, h200]
  have h197 : f0_197 x = x 0 := rfl
  have h198 : f0_198 x = Real.sqrt (x 0) := by
    rw [show f0_198 x = Real.sqrt (f0_197 x) from rfl, h197]
  have h196 : f0_196 x = (((126 : ℝ) / 25) : ℝ) := by norm_num [f0_196]
  have h195 : f0_195 x = (((1 : ℝ) / 100) : ℝ) := by norm_num [f0_195]
  have h191 : f0_191 x = (((2 : ℝ) / 1) : ℝ) := by norm_num [f0_191]
  have h190 : f0_190 x = (((63 : ℝ) / 25) : ℝ) := by norm_num [f0_190]
  have h189 : f0_189 x = (((7 : ℝ) / 100) : ℝ) := by norm_num [f0_189]
  have h188 : f0_188 x = (((3 : ℝ) / 250) : ℝ) := by norm_num [f0_188]
  have h182 : f0_182 x = (((25 : ℝ) / 13) : ℝ) := by norm_num [f0_182]
  have h179 : f0_179 x = x 2 := rfl
  have h178 : f0_178 x = (((63 : ℝ) / 25) : ℝ) := by norm_num [f0_178]
  have h174 : f0_174 x = (((25 : ℝ) / 13) : ℝ) := by norm_num [f0_174]
  have h171 : f0_171 x = x 1 := rfl
  have h170 : f0_170 x = (((63 : ℝ) / 25) : ℝ) := by norm_num [f0_170]
  have h167 : f0_167 x = (((25 : ℝ) / 13) : ℝ) := by norm_num [f0_167]
  have h164 : f0_164 x = x 0 := rfl
  have h163 : f0_163 x = (((63 : ℝ) / 25) : ℝ) := by norm_num [f0_163]
  have h160 : f0_160 x = const1 := rfl
  have h159 : f0_159 x = (1 : ℝ) := by norm_num [f0_159]
  have h0 : f0_0 x = (0 : ℝ) := by norm_num [f0_0]
  have h2 : f0_2 x = Real.pi := rfl
  have h6 : f0_6 x = x 1 := rfl
  have h7 : f0_7 x = x 2 := rfl
  have h10 : f0_10 x = x 0 := rfl
  have h11 : f0_11 x = x 3 := rfl
  have h15 : f0_15 x = x 4 := rfl
  have h18 : f0_18 x = x 5 := rfl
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
      show f0_155 x = Real.arctan (f0_154 x) from rfl,
      show f0_154 x = f0_147 x * f0_153 x from rfl,
      show f0_153 x = (f0_152 x)⁻¹ from rfl,
      show f0_152 x = Real.sqrt (f0_151 x) from rfl,
      show f0_151 x = f0_150 x * f0_81 x from rfl,
      show f0_150 x = f0_148 x * f0_149 x from rfl,
      h149,
      h148,
      show f0_147 x = f0_0 x - f0_146 x from rfl,
      h146,
      show f0_125 x = f0_2 x * f0_124 x from rfl,
      show f0_124 x = (f0_123 x)⁻¹ from rfl,
      h123,
      h81,
      h2,
      h0]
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
      show f0_120 x = Real.arctan (f0_119 x) from rfl,
      show f0_119 x = f0_112 x * f0_118 x from rfl,
      show f0_118 x = (f0_117 x)⁻¹ from rfl,
      show f0_117 x = Real.sqrt (f0_116 x) from rfl,
      show f0_116 x = f0_115 x * f0_81 x from rfl,
      show f0_115 x = f0_113 x * f0_114 x from rfl,
      h114,
      h113,
      show f0_112 x = f0_0 x - f0_111 x from rfl,
      h111,
      show f0_90 x = f0_2 x * f0_89 x from rfl,
      show f0_89 x = (f0_88 x)⁻¹ from rfl,
      h88,
      h81,
      h2,
      h0]
    congr 2
    rw [div_eq_mul_inv]
    ring
  have h3 : f0_3 x = (2 : ℝ) := by norm_num [f0_3]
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
      show f0_86 x = Real.arctan (f0_85 x) from rfl,
      show f0_85 x = f0_33 x * f0_84 x from rfl,
      show f0_84 x = (f0_83 x)⁻¹ from rfl,
      show f0_83 x = Real.sqrt (f0_82 x) from rfl,
      show f0_82 x = f0_36 x * f0_81 x from rfl,
      h81,
      show f0_36 x = f0_34 x * f0_35 x from rfl,
      h35,
      h34,
      show f0_33 x = f0_0 x - f0_32 x from rfl,
      h32,
      show f0_5 x = f0_2 x * f0_4 x from rfl,
      show f0_4 x = (f0_3 x)⁻¹ from rfl,
      h3,
      h2,
      h0]
    congr 2
    rw [div_eq_mul_inv]
    ring
  have h1 : f0_1 x = (((77 : ℝ) / 125) : ℝ) := by norm_num [f0_1]
  rw [show f0_340 x = f0_0 x - f0_339 x from rfl,
    show f0_339 x = f0_1 x - f0_338 x from rfl,
    show f0_338 x = f0_336 x + f0_337 x from rfl,
    show f0_337 x = f0_0 x - f0_261 x from rfl,
    show f0_336 x = f0_263 x + f0_335 x from rfl,
    show f0_335 x = f0_280 x * f0_334 x from rfl,
    show f0_334 x = Real.sqrt (f0_333 x) from rfl,
    show f0_333 x = f0_329 x + f0_332 x from rfl,
    show f0_332 x = f0_0 x - f0_331 x from rfl,
    show f0_331 x = f0_330 x * f0_295 x from rfl,
    show f0_330 x = f0_283 x * f0_292 x from rfl,
    show f0_329 x = f0_325 x + f0_328 x from rfl,
    show f0_328 x = f0_0 x - f0_327 x from rfl,
    show f0_327 x = f0_326 x * f0_295 x from rfl,
    show f0_326 x = f0_281 x * f0_286 x from rfl,
    show f0_325 x = f0_321 x + f0_324 x from rfl,
    show f0_324 x = f0_0 x - f0_323 x from rfl,
    show f0_323 x = f0_322 x * f0_292 x from rfl,
    show f0_322 x = f0_281 x * f0_288 x from rfl,
    show f0_321 x = f0_317 x + f0_320 x from rfl,
    show f0_320 x = f0_0 x - f0_319 x from rfl,
    show f0_319 x = f0_318 x * f0_283 x from rfl,
    show f0_318 x = f0_286 x * f0_288 x from rfl,
    show f0_317 x = f0_307 x + f0_316 x from rfl,
    show f0_316 x = f0_308 x * f0_315 x from rfl,
    show f0_315 x = f0_313 x + f0_314 x from rfl,
    show f0_314 x = f0_0 x - f0_295 x from rfl,
    show f0_313 x = f0_312 x + f0_292 x from rfl,
    show f0_312 x = f0_311 x + f0_283 x from rfl,
    show f0_311 x = f0_309 x + f0_310 x from rfl,
    show f0_310 x = f0_0 x - f0_288 x from rfl,
    show f0_309 x = f0_281 x + f0_286 x from rfl,
    show f0_308 x = f0_288 x * f0_295 x from rfl,
    show f0_307 x = f0_297 x + f0_306 x from rfl,
    show f0_306 x = f0_298 x * f0_305 x from rfl,
    show f0_305 x = f0_304 x + f0_295 x from rfl,
    show f0_304 x = f0_302 x + f0_303 x from rfl,
    show f0_303 x = f0_0 x - f0_292 x from rfl,
    show f0_302 x = f0_301 x + f0_283 x from rfl,
    show f0_301 x = f0_300 x + f0_288 x from rfl,
    show f0_300 x = f0_281 x + f0_299 x from rfl,
    show f0_299 x = f0_0 x - f0_286 x from rfl,
    show f0_298 x = f0_286 x * f0_292 x from rfl,
    show f0_297 x = f0_284 x * f0_296 x from rfl,
    show f0_296 x = f0_293 x + f0_295 x from rfl,
    show f0_295 x = f0_294 x * f0_294 x from rfl,
    h294,
    show f0_293 x = f0_291 x + f0_292 x from rfl,
    h292,
    show f0_291 x = f0_289 x + f0_290 x from rfl,
    show f0_290 x = f0_0 x - f0_283 x from rfl,
    show f0_289 x = f0_287 x + f0_288 x from rfl,
    h288,
    show f0_287 x = f0_285 x + f0_286 x from rfl,
    show f0_286 x = f0_267 x * f0_267 x from rfl,
    show f0_285 x = f0_0 x - f0_281 x from rfl,
    show f0_284 x = f0_281 x * f0_283 x from rfl,
    show f0_283 x = f0_282 x * f0_282 x from rfl,
    h282,
    h281,
    show f0_280 x = f0_270 x + f0_279 x from rfl,
    show f0_279 x = f0_271 x * f0_278 x from rfl,
    show f0_278 x = f0_275 x - f0_277 x from rfl,
    h277,
    show f0_275 x = f0_272 x - f0_274 x from rfl,
    h274,
    h272,
    h271,
    show f0_270 x = f0_264 x + f0_269 x from rfl,
    show f0_269 x = f0_265 x * f0_268 x from rfl,
    show f0_268 x = f0_266 x - f0_267 x from rfl,
    h267,
    h266,
    h265,
    h264,
    show f0_263 x = f0_260 x + f0_262 x from rfl,
    show f0_262 x = f0_0 x - f0_261 x from rfl,
    h261,
    show f0_260 x = f0_187 x + f0_259 x from rfl,
    show f0_259 x = f0_204 x * f0_258 x from rfl,
    show f0_258 x = Real.sqrt (f0_257 x) from rfl,
    show f0_257 x = f0_253 x + f0_256 x from rfl,
    show f0_256 x = f0_0 x - f0_255 x from rfl,
    show f0_255 x = f0_254 x * f0_219 x from rfl,
    show f0_254 x = f0_207 x * f0_217 x from rfl,
    show f0_253 x = f0_249 x + f0_252 x from rfl,
    show f0_252 x = f0_0 x - f0_251 x from rfl,
    show f0_251 x = f0_250 x * f0_219 x from rfl,
    show f0_250 x = f0_205 x * f0_210 x from rfl,
    show f0_249 x = f0_245 x + f0_248 x from rfl,
    show f0_248 x = f0_0 x - f0_247 x from rfl,
    show f0_247 x = f0_246 x * f0_217 x from rfl,
    show f0_246 x = f0_205 x * f0_212 x from rfl,
    show f0_245 x = f0_241 x + f0_244 x from rfl,
    show f0_244 x = f0_0 x - f0_243 x from rfl,
    show f0_243 x = f0_242 x * f0_207 x from rfl,
    show f0_242 x = f0_210 x * f0_212 x from rfl,
    show f0_241 x = f0_231 x + f0_240 x from rfl,
    show f0_240 x = f0_232 x * f0_239 x from rfl,
    show f0_239 x = f0_237 x + f0_238 x from rfl,
    show f0_238 x = f0_0 x - f0_219 x from rfl,
    show f0_237 x = f0_236 x + f0_217 x from rfl,
    show f0_236 x = f0_235 x + f0_207 x from rfl,
    show f0_235 x = f0_233 x + f0_234 x from rfl,
    show f0_234 x = f0_0 x - f0_212 x from rfl,
    show f0_233 x = f0_205 x + f0_210 x from rfl,
    show f0_232 x = f0_212 x * f0_219 x from rfl,
    show f0_231 x = f0_221 x + f0_230 x from rfl,
    show f0_230 x = f0_222 x * f0_229 x from rfl,
    show f0_229 x = f0_228 x + f0_219 x from rfl,
    show f0_228 x = f0_226 x + f0_227 x from rfl,
    show f0_227 x = f0_0 x - f0_217 x from rfl,
    show f0_226 x = f0_225 x + f0_207 x from rfl,
    show f0_225 x = f0_224 x + f0_212 x from rfl,
    show f0_224 x = f0_205 x + f0_223 x from rfl,
    show f0_223 x = f0_0 x - f0_210 x from rfl,
    show f0_222 x = f0_210 x * f0_217 x from rfl,
    show f0_221 x = f0_208 x * f0_220 x from rfl,
    show f0_220 x = f0_218 x + f0_219 x from rfl,
    h219,
    show f0_218 x = f0_215 x + f0_217 x from rfl,
    show f0_217 x = f0_216 x * f0_216 x from rfl,
    h216,
    show f0_215 x = f0_213 x + f0_214 x from rfl,
    show f0_214 x = f0_0 x - f0_207 x from rfl,
    show f0_213 x = f0_211 x + f0_212 x from rfl,
    show f0_212 x = f0_191 x * f0_191 x from rfl,
    show f0_211 x = f0_209 x + f0_210 x from rfl,
    h210,
    show f0_209 x = f0_0 x - f0_205 x from rfl,
    show f0_208 x = f0_205 x * f0_207 x from rfl,
    show f0_207 x = f0_206 x * f0_206 x from rfl,
    h206,
    h205,
    show f0_204 x = f0_194 x + f0_203 x from rfl,
    show f0_203 x = f0_195 x * f0_202 x from rfl,
    show f0_202 x = f0_199 x - f0_201 x from rfl,
    h201,
    show f0_199 x = f0_196 x - f0_198 x from rfl,
    h198,
    h196,
    h195,
    show f0_194 x = f0_188 x + f0_193 x from rfl,
    show f0_193 x = f0_189 x * f0_192 x from rfl,
    show f0_192 x = f0_190 x - f0_191 x from rfl,
    h191,
    h190,
    h189,
    h188,
    show f0_187 x = f0_162 x - f0_186 x from rfl,
    show f0_186 x = f0_160 x * f0_185 x from rfl,
    show f0_185 x = f0_177 x + f0_184 x from rfl,
    show f0_184 x = f0_183 x * f0_156 x from rfl,
    show f0_183 x = f0_181 x * f0_182 x from rfl,
    h182,
    show f0_181 x = f0_178 x - f0_180 x from rfl,
    show f0_180 x = Real.sqrt (f0_179 x) from rfl,
    h179,
    h178,
    show f0_177 x = f0_169 x + f0_176 x from rfl,
    show f0_176 x = f0_175 x * f0_121 x from rfl,
    show f0_175 x = f0_173 x * f0_174 x from rfl,
    h174,
    show f0_173 x = f0_170 x - f0_172 x from rfl,
    show f0_172 x = Real.sqrt (f0_171 x) from rfl,
    h171,
    h170,
    show f0_169 x = f0_168 x * f0_87 x from rfl,
    show f0_168 x = f0_166 x * f0_167 x from rfl,
    h167,
    show f0_166 x = f0_163 x - f0_165 x from rfl,
    show f0_165 x = Real.sqrt (f0_164 x) from rfl,
    h164,
    h163,
    show f0_162 x = f0_158 x * f0_161 x from rfl,
    show f0_161 x = f0_159 x + f0_160 x from rfl,
    h160,
    h159,
    show f0_158 x = f0_157 x - f0_2 x from rfl,
    show f0_157 x = f0_122 x + f0_156 x from rfl,
    h156,
    show f0_122 x = f0_87 x + f0_121 x from rfl,
    h121,
    h87,
    h2,
    h1,
    h0]
  unfold targetFun0 mud126xV1_t11 delta126x_t11 mud135xV1_t11 delta135x_t11 taumAtn solAtn lyAtn dihAtn1 dihAtn2 dihAtn3 deltaX4 deltaX muY_t11
  ring_nf

#print axioms Fcert_eq_target_0

end F7997589055
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
