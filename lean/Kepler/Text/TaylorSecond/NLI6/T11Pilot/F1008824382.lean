/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.F1008824382 — lane `t11-boxb-compact-f7fix-w1` (emitter lineage: t11-boxb-emitter-w1 -> t11-5546-atan-bracket-w1 fixes, 2026-12-08).

F-chain(s) and algebraic bridges for T11 B-farm entry `1008824382` (3 disjunct target(s)).
Trust: pure proof terms; no trust-bypassing declarations; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.LocalAuto1
import Kepler.Text.SphereKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace F1008824382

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
  taumAtn x + (((141 : ℝ) / 200)) * (flatTerm2_135x_t11 (((20 : ℝ) / 1) : ℝ) (((4 : ℝ) / 1) : ℝ) (((4 : ℝ) / 1) : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) + ((((3 : ℝ) / 250) : ℝ) + (((1 : ℝ) / 100) : ℝ) * ((((63 : ℝ) / 25) : ℝ) * (2 : ℝ) - Real.sqrt (x 0) - Real.sqrt (x 2))) * (((447 : ℝ) / 100) : ℝ) + flatTerm2_126x_t11 (((0 : ℝ) / 1) : ℝ) (((4 : ℝ) / 1) : ℝ) (((4 : ℝ) / 1) : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - (((77 : ℝ) / 125) : ℝ)

/-- Target function for disjunct 1: `target - ((20 : ℝ) / 1)`. -/
noncomputable def targetFun1 (x : Fin 6 → ℝ) : ℝ :=
  delta135x_t11 (((3969 : ℝ) / 625) : ℝ) (((4 : ℝ) / 1) : ℝ) (((4 : ℝ) / 1) : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - (((20 : ℝ) / 1) : ℝ)

/-- Target function for disjunct 2: `target - ((0 : ℝ) / 1)`. -/
noncomputable def targetFun2 (x : Fin 6 → ℝ) : ℝ :=
  delta126x_t11 (((3969 : ℝ) / 625) : ℝ) (((4 : ℝ) / 1) : ℝ) (((4 : ℝ) / 1) : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - (((0 : ℝ) / 1) : ℝ)

/-! ## Disjunct 0 f-chain (pattern 10_10_10, 559 nodes) -/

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
noncomputable def f0_188 : (Fin 6 → ℝ) → ℝ := fun _ => (((141 : ℚ) / 200 : ℚ) : ℝ)
noncomputable def f0_189 : (Fin 6 → ℝ) → ℝ := fun _ => sol0
noncomputable def f0_190 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_191 : (Fin 6 → ℝ) → ℝ := fun x => (f0_190 x)⁻¹
noncomputable def f0_192 : (Fin 6 → ℝ) → ℝ := fun _ => (((20 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_193 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_194 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f0_195 : (Fin 6 → ℝ) → ℝ := fun x => f0_193 x * f0_194 x
noncomputable def f0_196 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_193 x
noncomputable def f0_197 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f0_198 : (Fin 6 → ℝ) → ℝ := fun x => f0_196 x + f0_197 x
noncomputable def f0_199 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f0_200 : (Fin 6 → ℝ) → ℝ := fun x => f0_198 x + f0_199 x
noncomputable def f0_201 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_194 x
noncomputable def f0_202 : (Fin 6 → ℝ) → ℝ := fun x => f0_200 x + f0_201 x
noncomputable def f0_203 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_204 : (Fin 6 → ℝ) → ℝ := fun x => f0_202 x + f0_203 x
noncomputable def f0_205 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_206 : (Fin 6 → ℝ) → ℝ := fun x => f0_204 x + f0_205 x
noncomputable def f0_207 : (Fin 6 → ℝ) → ℝ := fun x => f0_195 x * f0_206 x
noncomputable def f0_208 : (Fin 6 → ℝ) → ℝ := fun x => f0_197 x * f0_203 x
noncomputable def f0_209 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_197 x
noncomputable def f0_210 : (Fin 6 → ℝ) → ℝ := fun x => f0_193 x + f0_209 x
noncomputable def f0_211 : (Fin 6 → ℝ) → ℝ := fun x => f0_210 x + f0_199 x
noncomputable def f0_212 : (Fin 6 → ℝ) → ℝ := fun x => f0_211 x + f0_194 x
noncomputable def f0_213 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_203 x
noncomputable def f0_214 : (Fin 6 → ℝ) → ℝ := fun x => f0_212 x + f0_213 x
noncomputable def f0_215 : (Fin 6 → ℝ) → ℝ := fun x => f0_214 x + f0_205 x
noncomputable def f0_216 : (Fin 6 → ℝ) → ℝ := fun x => f0_208 x * f0_215 x
noncomputable def f0_217 : (Fin 6 → ℝ) → ℝ := fun x => f0_207 x + f0_216 x
noncomputable def f0_218 : (Fin 6 → ℝ) → ℝ := fun x => f0_199 x * f0_205 x
noncomputable def f0_219 : (Fin 6 → ℝ) → ℝ := fun x => f0_193 x + f0_197 x
noncomputable def f0_220 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_199 x
noncomputable def f0_221 : (Fin 6 → ℝ) → ℝ := fun x => f0_219 x + f0_220 x
noncomputable def f0_222 : (Fin 6 → ℝ) → ℝ := fun x => f0_221 x + f0_194 x
noncomputable def f0_223 : (Fin 6 → ℝ) → ℝ := fun x => f0_222 x + f0_203 x
noncomputable def f0_224 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_205 x
noncomputable def f0_225 : (Fin 6 → ℝ) → ℝ := fun x => f0_223 x + f0_224 x
noncomputable def f0_226 : (Fin 6 → ℝ) → ℝ := fun x => f0_218 x * f0_225 x
noncomputable def f0_227 : (Fin 6 → ℝ) → ℝ := fun x => f0_217 x + f0_226 x
noncomputable def f0_228 : (Fin 6 → ℝ) → ℝ := fun x => f0_197 x * f0_199 x
noncomputable def f0_229 : (Fin 6 → ℝ) → ℝ := fun x => f0_228 x * f0_194 x
noncomputable def f0_230 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_229 x
noncomputable def f0_231 : (Fin 6 → ℝ) → ℝ := fun x => f0_227 x + f0_230 x
noncomputable def f0_232 : (Fin 6 → ℝ) → ℝ := fun x => f0_193 x * f0_199 x
noncomputable def f0_233 : (Fin 6 → ℝ) → ℝ := fun x => f0_232 x * f0_203 x
noncomputable def f0_234 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_233 x
noncomputable def f0_235 : (Fin 6 → ℝ) → ℝ := fun x => f0_231 x + f0_234 x
noncomputable def f0_236 : (Fin 6 → ℝ) → ℝ := fun x => f0_193 x * f0_197 x
noncomputable def f0_237 : (Fin 6 → ℝ) → ℝ := fun x => f0_236 x * f0_205 x
noncomputable def f0_238 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_237 x
noncomputable def f0_239 : (Fin 6 → ℝ) → ℝ := fun x => f0_235 x + f0_238 x
noncomputable def f0_240 : (Fin 6 → ℝ) → ℝ := fun x => f0_194 x * f0_203 x
noncomputable def f0_241 : (Fin 6 → ℝ) → ℝ := fun x => f0_240 x * f0_205 x
noncomputable def f0_242 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_241 x
noncomputable def f0_243 : (Fin 6 → ℝ) → ℝ := fun x => f0_239 x + f0_242 x
noncomputable def f0_244 : (Fin 6 → ℝ) → ℝ := fun x => f0_192 x - f0_243 x
noncomputable def f0_245 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_246 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_245 x
noncomputable def f0_247 : (Fin 6 → ℝ) → ℝ := fun x => f0_246 x * f0_194 x
noncomputable def f0_248 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_246 x
noncomputable def f0_249 : (Fin 6 → ℝ) → ℝ := fun x => f0_248 x + f0_197 x
noncomputable def f0_250 : (Fin 6 → ℝ) → ℝ := fun x => f0_249 x + f0_199 x
noncomputable def f0_251 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_194 x
noncomputable def f0_252 : (Fin 6 → ℝ) → ℝ := fun x => f0_250 x + f0_251 x
noncomputable def f0_253 : (Fin 6 → ℝ) → ℝ := fun x => f0_252 x + f0_203 x
noncomputable def f0_254 : (Fin 6 → ℝ) → ℝ := fun x => f0_253 x + f0_205 x
noncomputable def f0_255 : (Fin 6 → ℝ) → ℝ := fun x => f0_247 x * f0_254 x
noncomputable def f0_256 : (Fin 6 → ℝ) → ℝ := fun x => f0_197 x * f0_203 x
noncomputable def f0_257 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_197 x
noncomputable def f0_258 : (Fin 6 → ℝ) → ℝ := fun x => f0_246 x + f0_257 x
noncomputable def f0_259 : (Fin 6 → ℝ) → ℝ := fun x => f0_258 x + f0_199 x
noncomputable def f0_260 : (Fin 6 → ℝ) → ℝ := fun x => f0_259 x + f0_194 x
noncomputable def f0_261 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_203 x
noncomputable def f0_262 : (Fin 6 → ℝ) → ℝ := fun x => f0_260 x + f0_261 x
noncomputable def f0_263 : (Fin 6 → ℝ) → ℝ := fun x => f0_262 x + f0_205 x
noncomputable def f0_264 : (Fin 6 → ℝ) → ℝ := fun x => f0_256 x * f0_263 x
noncomputable def f0_265 : (Fin 6 → ℝ) → ℝ := fun x => f0_255 x + f0_264 x
noncomputable def f0_266 : (Fin 6 → ℝ) → ℝ := fun x => f0_199 x * f0_205 x
noncomputable def f0_267 : (Fin 6 → ℝ) → ℝ := fun x => f0_246 x + f0_197 x
noncomputable def f0_268 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_199 x
noncomputable def f0_269 : (Fin 6 → ℝ) → ℝ := fun x => f0_267 x + f0_268 x
noncomputable def f0_270 : (Fin 6 → ℝ) → ℝ := fun x => f0_269 x + f0_194 x
noncomputable def f0_271 : (Fin 6 → ℝ) → ℝ := fun x => f0_270 x + f0_203 x
noncomputable def f0_272 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_205 x
noncomputable def f0_273 : (Fin 6 → ℝ) → ℝ := fun x => f0_271 x + f0_272 x
noncomputable def f0_274 : (Fin 6 → ℝ) → ℝ := fun x => f0_266 x * f0_273 x
noncomputable def f0_275 : (Fin 6 → ℝ) → ℝ := fun x => f0_265 x + f0_274 x
noncomputable def f0_276 : (Fin 6 → ℝ) → ℝ := fun x => f0_197 x * f0_199 x
noncomputable def f0_277 : (Fin 6 → ℝ) → ℝ := fun x => f0_276 x * f0_194 x
noncomputable def f0_278 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_277 x
noncomputable def f0_279 : (Fin 6 → ℝ) → ℝ := fun x => f0_275 x + f0_278 x
noncomputable def f0_280 : (Fin 6 → ℝ) → ℝ := fun x => f0_246 x * f0_199 x
noncomputable def f0_281 : (Fin 6 → ℝ) → ℝ := fun x => f0_280 x * f0_203 x
noncomputable def f0_282 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_281 x
noncomputable def f0_283 : (Fin 6 → ℝ) → ℝ := fun x => f0_279 x + f0_282 x
noncomputable def f0_284 : (Fin 6 → ℝ) → ℝ := fun x => f0_246 x * f0_197 x
noncomputable def f0_285 : (Fin 6 → ℝ) → ℝ := fun x => f0_284 x * f0_205 x
noncomputable def f0_286 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_285 x
noncomputable def f0_287 : (Fin 6 → ℝ) → ℝ := fun x => f0_283 x + f0_286 x
noncomputable def f0_288 : (Fin 6 → ℝ) → ℝ := fun x => f0_194 x * f0_203 x
noncomputable def f0_289 : (Fin 6 → ℝ) → ℝ := fun x => f0_288 x * f0_205 x
noncomputable def f0_290 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_289 x
noncomputable def f0_291 : (Fin 6 → ℝ) → ℝ := fun x => f0_287 x + f0_290 x
noncomputable def f0_292 : (Fin 6 → ℝ) → ℝ := fun x => f0_192 x - f0_291 x
noncomputable def f0_293 : (Fin 6 → ℝ) → ℝ := fun x => f0_244 x - f0_292 x
noncomputable def f0_294 : (Fin 6 → ℝ) → ℝ := fun x => f0_191 x * f0_293 x
noncomputable def f0_295 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_294 x
noncomputable def f0_296 : (Fin 6 → ℝ) → ℝ := fun x => f0_294 x * f0_294 x
noncomputable def f0_297 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_298 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_299 : (Fin 6 → ℝ) → ℝ := fun x => (f0_298 x)⁻¹
noncomputable def f0_300 : (Fin 6 → ℝ) → ℝ := fun x => f0_244 x + f0_292 x
noncomputable def f0_301 : (Fin 6 → ℝ) → ℝ := fun x => f0_299 x * f0_300 x
noncomputable def f0_302 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_303 : (Fin 6 → ℝ) → ℝ := fun x => f0_302 x * f0_194 x
noncomputable def f0_304 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_302 x
noncomputable def f0_305 : (Fin 6 → ℝ) → ℝ := fun x => f0_304 x + f0_197 x
noncomputable def f0_306 : (Fin 6 → ℝ) → ℝ := fun x => f0_305 x + f0_199 x
noncomputable def f0_307 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_194 x
noncomputable def f0_308 : (Fin 6 → ℝ) → ℝ := fun x => f0_306 x + f0_307 x
noncomputable def f0_309 : (Fin 6 → ℝ) → ℝ := fun x => f0_308 x + f0_203 x
noncomputable def f0_310 : (Fin 6 → ℝ) → ℝ := fun x => f0_309 x + f0_205 x
noncomputable def f0_311 : (Fin 6 → ℝ) → ℝ := fun x => f0_303 x * f0_310 x
noncomputable def f0_312 : (Fin 6 → ℝ) → ℝ := fun x => f0_197 x * f0_203 x
noncomputable def f0_313 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_197 x
noncomputable def f0_314 : (Fin 6 → ℝ) → ℝ := fun x => f0_302 x + f0_313 x
noncomputable def f0_315 : (Fin 6 → ℝ) → ℝ := fun x => f0_314 x + f0_199 x
noncomputable def f0_316 : (Fin 6 → ℝ) → ℝ := fun x => f0_315 x + f0_194 x
noncomputable def f0_317 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_203 x
noncomputable def f0_318 : (Fin 6 → ℝ) → ℝ := fun x => f0_316 x + f0_317 x
noncomputable def f0_319 : (Fin 6 → ℝ) → ℝ := fun x => f0_318 x + f0_205 x
noncomputable def f0_320 : (Fin 6 → ℝ) → ℝ := fun x => f0_312 x * f0_319 x
noncomputable def f0_321 : (Fin 6 → ℝ) → ℝ := fun x => f0_311 x + f0_320 x
noncomputable def f0_322 : (Fin 6 → ℝ) → ℝ := fun x => f0_199 x * f0_205 x
noncomputable def f0_323 : (Fin 6 → ℝ) → ℝ := fun x => f0_302 x + f0_197 x
noncomputable def f0_324 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_199 x
noncomputable def f0_325 : (Fin 6 → ℝ) → ℝ := fun x => f0_323 x + f0_324 x
noncomputable def f0_326 : (Fin 6 → ℝ) → ℝ := fun x => f0_325 x + f0_194 x
noncomputable def f0_327 : (Fin 6 → ℝ) → ℝ := fun x => f0_326 x + f0_203 x
noncomputable def f0_328 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_205 x
noncomputable def f0_329 : (Fin 6 → ℝ) → ℝ := fun x => f0_327 x + f0_328 x
noncomputable def f0_330 : (Fin 6 → ℝ) → ℝ := fun x => f0_322 x * f0_329 x
noncomputable def f0_331 : (Fin 6 → ℝ) → ℝ := fun x => f0_321 x + f0_330 x
noncomputable def f0_332 : (Fin 6 → ℝ) → ℝ := fun x => f0_197 x * f0_199 x
noncomputable def f0_333 : (Fin 6 → ℝ) → ℝ := fun x => f0_332 x * f0_194 x
noncomputable def f0_334 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_333 x
noncomputable def f0_335 : (Fin 6 → ℝ) → ℝ := fun x => f0_331 x + f0_334 x
noncomputable def f0_336 : (Fin 6 → ℝ) → ℝ := fun x => f0_302 x * f0_199 x
noncomputable def f0_337 : (Fin 6 → ℝ) → ℝ := fun x => f0_336 x * f0_203 x
noncomputable def f0_338 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_337 x
noncomputable def f0_339 : (Fin 6 → ℝ) → ℝ := fun x => f0_335 x + f0_338 x
noncomputable def f0_340 : (Fin 6 → ℝ) → ℝ := fun x => f0_302 x * f0_197 x
noncomputable def f0_341 : (Fin 6 → ℝ) → ℝ := fun x => f0_340 x * f0_205 x
noncomputable def f0_342 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_341 x
noncomputable def f0_343 : (Fin 6 → ℝ) → ℝ := fun x => f0_339 x + f0_342 x
noncomputable def f0_344 : (Fin 6 → ℝ) → ℝ := fun x => f0_194 x * f0_203 x
noncomputable def f0_345 : (Fin 6 → ℝ) → ℝ := fun x => f0_344 x * f0_205 x
noncomputable def f0_346 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_345 x
noncomputable def f0_347 : (Fin 6 → ℝ) → ℝ := fun x => f0_343 x + f0_346 x
noncomputable def f0_348 : (Fin 6 → ℝ) → ℝ := fun x => f0_192 x - f0_347 x
noncomputable def f0_349 : (Fin 6 → ℝ) → ℝ := fun x => f0_301 x - f0_348 x
noncomputable def f0_350 : (Fin 6 → ℝ) → ℝ := fun x => f0_349 x * f0_348 x
noncomputable def f0_351 : (Fin 6 → ℝ) → ℝ := fun x => f0_297 x * f0_350 x
noncomputable def f0_352 : (Fin 6 → ℝ) → ℝ := fun x => f0_296 x - f0_351 x
noncomputable def f0_353 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_352 x)
noncomputable def f0_354 : (Fin 6 → ℝ) → ℝ := fun x => f0_295 x + f0_353 x
noncomputable def f0_355 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_356 : (Fin 6 → ℝ) → ℝ := fun x => f0_355 x * f0_349 x
noncomputable def f0_357 : (Fin 6 → ℝ) → ℝ := fun x => (f0_356 x)⁻¹
noncomputable def f0_358 : (Fin 6 → ℝ) → ℝ := fun x => f0_354 x * f0_357 x
noncomputable def f0_359 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_358 x)
noncomputable def f0_360 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f0_361 : (Fin 6 → ℝ) → ℝ := fun x => f0_359 x - f0_360 x
noncomputable def f0_362 : (Fin 6 → ℝ) → ℝ := fun x => f0_189 x * f0_361 x
noncomputable def f0_363 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f0_364 : (Fin 6 → ℝ) → ℝ := fun x => f0_362 x * f0_363 x
noncomputable def f0_365 : (Fin 6 → ℝ) → ℝ := fun x => f0_188 x * f0_364 x
noncomputable def f0_366 : (Fin 6 → ℝ) → ℝ := fun x => f0_187 x + f0_365 x
noncomputable def f0_367 : (Fin 6 → ℝ) → ℝ := fun _ => (((3 : ℚ) / 250 : ℚ) : ℝ)
noncomputable def f0_368 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 100 : ℚ) : ℝ)
noncomputable def f0_369 : (Fin 6 → ℝ) → ℝ := fun _ => (((126 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f0_370 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f0_371 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_370 x)
noncomputable def f0_372 : (Fin 6 → ℝ) → ℝ := fun x => f0_369 x - f0_371 x
noncomputable def f0_373 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f0_374 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_373 x)
noncomputable def f0_375 : (Fin 6 → ℝ) → ℝ := fun x => f0_372 x - f0_374 x
noncomputable def f0_376 : (Fin 6 → ℝ) → ℝ := fun x => f0_368 x * f0_375 x
noncomputable def f0_377 : (Fin 6 → ℝ) → ℝ := fun x => f0_367 x + f0_376 x
noncomputable def f0_378 : (Fin 6 → ℝ) → ℝ := fun _ => (((447 : ℚ) / 100 : ℚ) : ℝ)
noncomputable def f0_379 : (Fin 6 → ℝ) → ℝ := fun x => f0_377 x * f0_378 x
noncomputable def f0_380 : (Fin 6 → ℝ) → ℝ := fun x => f0_366 x + f0_379 x
noncomputable def f0_381 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_382 : (Fin 6 → ℝ) → ℝ := fun x => (f0_381 x)⁻¹
noncomputable def f0_383 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_384 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_385 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f0_386 : (Fin 6 → ℝ) → ℝ := fun x => f0_384 x * f0_385 x
noncomputable def f0_387 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_384 x
noncomputable def f0_388 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f0_389 : (Fin 6 → ℝ) → ℝ := fun x => f0_387 x + f0_388 x
noncomputable def f0_390 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f0_391 : (Fin 6 → ℝ) → ℝ := fun x => f0_389 x + f0_390 x
noncomputable def f0_392 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_385 x
noncomputable def f0_393 : (Fin 6 → ℝ) → ℝ := fun x => f0_391 x + f0_392 x
noncomputable def f0_394 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_395 : (Fin 6 → ℝ) → ℝ := fun x => f0_393 x + f0_394 x
noncomputable def f0_396 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_397 : (Fin 6 → ℝ) → ℝ := fun x => f0_395 x + f0_396 x
noncomputable def f0_398 : (Fin 6 → ℝ) → ℝ := fun x => f0_386 x * f0_397 x
noncomputable def f0_399 : (Fin 6 → ℝ) → ℝ := fun x => f0_388 x * f0_394 x
noncomputable def f0_400 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_388 x
noncomputable def f0_401 : (Fin 6 → ℝ) → ℝ := fun x => f0_384 x + f0_400 x
noncomputable def f0_402 : (Fin 6 → ℝ) → ℝ := fun x => f0_401 x + f0_390 x
noncomputable def f0_403 : (Fin 6 → ℝ) → ℝ := fun x => f0_402 x + f0_385 x
noncomputable def f0_404 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_394 x
noncomputable def f0_405 : (Fin 6 → ℝ) → ℝ := fun x => f0_403 x + f0_404 x
noncomputable def f0_406 : (Fin 6 → ℝ) → ℝ := fun x => f0_405 x + f0_396 x
noncomputable def f0_407 : (Fin 6 → ℝ) → ℝ := fun x => f0_399 x * f0_406 x
noncomputable def f0_408 : (Fin 6 → ℝ) → ℝ := fun x => f0_398 x + f0_407 x
noncomputable def f0_409 : (Fin 6 → ℝ) → ℝ := fun x => f0_390 x * f0_396 x
noncomputable def f0_410 : (Fin 6 → ℝ) → ℝ := fun x => f0_384 x + f0_388 x
noncomputable def f0_411 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_390 x
noncomputable def f0_412 : (Fin 6 → ℝ) → ℝ := fun x => f0_410 x + f0_411 x
noncomputable def f0_413 : (Fin 6 → ℝ) → ℝ := fun x => f0_412 x + f0_385 x
noncomputable def f0_414 : (Fin 6 → ℝ) → ℝ := fun x => f0_413 x + f0_394 x
noncomputable def f0_415 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_396 x
noncomputable def f0_416 : (Fin 6 → ℝ) → ℝ := fun x => f0_414 x + f0_415 x
noncomputable def f0_417 : (Fin 6 → ℝ) → ℝ := fun x => f0_409 x * f0_416 x
noncomputable def f0_418 : (Fin 6 → ℝ) → ℝ := fun x => f0_408 x + f0_417 x
noncomputable def f0_419 : (Fin 6 → ℝ) → ℝ := fun x => f0_388 x * f0_390 x
noncomputable def f0_420 : (Fin 6 → ℝ) → ℝ := fun x => f0_419 x * f0_385 x
noncomputable def f0_421 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_420 x
noncomputable def f0_422 : (Fin 6 → ℝ) → ℝ := fun x => f0_418 x + f0_421 x
noncomputable def f0_423 : (Fin 6 → ℝ) → ℝ := fun x => f0_384 x * f0_390 x
noncomputable def f0_424 : (Fin 6 → ℝ) → ℝ := fun x => f0_423 x * f0_394 x
noncomputable def f0_425 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_424 x
noncomputable def f0_426 : (Fin 6 → ℝ) → ℝ := fun x => f0_422 x + f0_425 x
noncomputable def f0_427 : (Fin 6 → ℝ) → ℝ := fun x => f0_384 x * f0_388 x
noncomputable def f0_428 : (Fin 6 → ℝ) → ℝ := fun x => f0_427 x * f0_396 x
noncomputable def f0_429 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_428 x
noncomputable def f0_430 : (Fin 6 → ℝ) → ℝ := fun x => f0_426 x + f0_429 x
noncomputable def f0_431 : (Fin 6 → ℝ) → ℝ := fun x => f0_385 x * f0_394 x
noncomputable def f0_432 : (Fin 6 → ℝ) → ℝ := fun x => f0_431 x * f0_396 x
noncomputable def f0_433 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_432 x
noncomputable def f0_434 : (Fin 6 → ℝ) → ℝ := fun x => f0_430 x + f0_433 x
noncomputable def f0_435 : (Fin 6 → ℝ) → ℝ := fun x => f0_383 x - f0_434 x
noncomputable def f0_436 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_437 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_436 x
noncomputable def f0_438 : (Fin 6 → ℝ) → ℝ := fun x => f0_437 x * f0_385 x
noncomputable def f0_439 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_437 x
noncomputable def f0_440 : (Fin 6 → ℝ) → ℝ := fun x => f0_439 x + f0_388 x
noncomputable def f0_441 : (Fin 6 → ℝ) → ℝ := fun x => f0_440 x + f0_390 x
noncomputable def f0_442 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_385 x
noncomputable def f0_443 : (Fin 6 → ℝ) → ℝ := fun x => f0_441 x + f0_442 x
noncomputable def f0_444 : (Fin 6 → ℝ) → ℝ := fun x => f0_443 x + f0_394 x
noncomputable def f0_445 : (Fin 6 → ℝ) → ℝ := fun x => f0_444 x + f0_396 x
noncomputable def f0_446 : (Fin 6 → ℝ) → ℝ := fun x => f0_438 x * f0_445 x
noncomputable def f0_447 : (Fin 6 → ℝ) → ℝ := fun x => f0_388 x * f0_394 x
noncomputable def f0_448 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_388 x
noncomputable def f0_449 : (Fin 6 → ℝ) → ℝ := fun x => f0_437 x + f0_448 x
noncomputable def f0_450 : (Fin 6 → ℝ) → ℝ := fun x => f0_449 x + f0_390 x
noncomputable def f0_451 : (Fin 6 → ℝ) → ℝ := fun x => f0_450 x + f0_385 x
noncomputable def f0_452 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_394 x
noncomputable def f0_453 : (Fin 6 → ℝ) → ℝ := fun x => f0_451 x + f0_452 x
noncomputable def f0_454 : (Fin 6 → ℝ) → ℝ := fun x => f0_453 x + f0_396 x
noncomputable def f0_455 : (Fin 6 → ℝ) → ℝ := fun x => f0_447 x * f0_454 x
noncomputable def f0_456 : (Fin 6 → ℝ) → ℝ := fun x => f0_446 x + f0_455 x
noncomputable def f0_457 : (Fin 6 → ℝ) → ℝ := fun x => f0_390 x * f0_396 x
noncomputable def f0_458 : (Fin 6 → ℝ) → ℝ := fun x => f0_437 x + f0_388 x
noncomputable def f0_459 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_390 x
noncomputable def f0_460 : (Fin 6 → ℝ) → ℝ := fun x => f0_458 x + f0_459 x
noncomputable def f0_461 : (Fin 6 → ℝ) → ℝ := fun x => f0_460 x + f0_385 x
noncomputable def f0_462 : (Fin 6 → ℝ) → ℝ := fun x => f0_461 x + f0_394 x
noncomputable def f0_463 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_396 x
noncomputable def f0_464 : (Fin 6 → ℝ) → ℝ := fun x => f0_462 x + f0_463 x
noncomputable def f0_465 : (Fin 6 → ℝ) → ℝ := fun x => f0_457 x * f0_464 x
noncomputable def f0_466 : (Fin 6 → ℝ) → ℝ := fun x => f0_456 x + f0_465 x
noncomputable def f0_467 : (Fin 6 → ℝ) → ℝ := fun x => f0_388 x * f0_390 x
noncomputable def f0_468 : (Fin 6 → ℝ) → ℝ := fun x => f0_467 x * f0_385 x
noncomputable def f0_469 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_468 x
noncomputable def f0_470 : (Fin 6 → ℝ) → ℝ := fun x => f0_466 x + f0_469 x
noncomputable def f0_471 : (Fin 6 → ℝ) → ℝ := fun x => f0_437 x * f0_390 x
noncomputable def f0_472 : (Fin 6 → ℝ) → ℝ := fun x => f0_471 x * f0_394 x
noncomputable def f0_473 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_472 x
noncomputable def f0_474 : (Fin 6 → ℝ) → ℝ := fun x => f0_470 x + f0_473 x
noncomputable def f0_475 : (Fin 6 → ℝ) → ℝ := fun x => f0_437 x * f0_388 x
noncomputable def f0_476 : (Fin 6 → ℝ) → ℝ := fun x => f0_475 x * f0_396 x
noncomputable def f0_477 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_476 x
noncomputable def f0_478 : (Fin 6 → ℝ) → ℝ := fun x => f0_474 x + f0_477 x
noncomputable def f0_479 : (Fin 6 → ℝ) → ℝ := fun x => f0_385 x * f0_394 x
noncomputable def f0_480 : (Fin 6 → ℝ) → ℝ := fun x => f0_479 x * f0_396 x
noncomputable def f0_481 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_480 x
noncomputable def f0_482 : (Fin 6 → ℝ) → ℝ := fun x => f0_478 x + f0_481 x
noncomputable def f0_483 : (Fin 6 → ℝ) → ℝ := fun x => f0_383 x - f0_482 x
noncomputable def f0_484 : (Fin 6 → ℝ) → ℝ := fun x => f0_435 x - f0_483 x
noncomputable def f0_485 : (Fin 6 → ℝ) → ℝ := fun x => f0_382 x * f0_484 x
noncomputable def f0_486 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_485 x
noncomputable def f0_487 : (Fin 6 → ℝ) → ℝ := fun x => f0_485 x * f0_485 x
noncomputable def f0_488 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_489 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_490 : (Fin 6 → ℝ) → ℝ := fun x => (f0_489 x)⁻¹
noncomputable def f0_491 : (Fin 6 → ℝ) → ℝ := fun x => f0_435 x + f0_483 x
noncomputable def f0_492 : (Fin 6 → ℝ) → ℝ := fun x => f0_490 x * f0_491 x
noncomputable def f0_493 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_494 : (Fin 6 → ℝ) → ℝ := fun x => f0_493 x * f0_385 x
noncomputable def f0_495 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_493 x
noncomputable def f0_496 : (Fin 6 → ℝ) → ℝ := fun x => f0_495 x + f0_388 x
noncomputable def f0_497 : (Fin 6 → ℝ) → ℝ := fun x => f0_496 x + f0_390 x
noncomputable def f0_498 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_385 x
noncomputable def f0_499 : (Fin 6 → ℝ) → ℝ := fun x => f0_497 x + f0_498 x
noncomputable def f0_500 : (Fin 6 → ℝ) → ℝ := fun x => f0_499 x + f0_394 x
noncomputable def f0_501 : (Fin 6 → ℝ) → ℝ := fun x => f0_500 x + f0_396 x
noncomputable def f0_502 : (Fin 6 → ℝ) → ℝ := fun x => f0_494 x * f0_501 x
noncomputable def f0_503 : (Fin 6 → ℝ) → ℝ := fun x => f0_388 x * f0_394 x
noncomputable def f0_504 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_388 x
noncomputable def f0_505 : (Fin 6 → ℝ) → ℝ := fun x => f0_493 x + f0_504 x
noncomputable def f0_506 : (Fin 6 → ℝ) → ℝ := fun x => f0_505 x + f0_390 x
noncomputable def f0_507 : (Fin 6 → ℝ) → ℝ := fun x => f0_506 x + f0_385 x
noncomputable def f0_508 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_394 x
noncomputable def f0_509 : (Fin 6 → ℝ) → ℝ := fun x => f0_507 x + f0_508 x
noncomputable def f0_510 : (Fin 6 → ℝ) → ℝ := fun x => f0_509 x + f0_396 x
noncomputable def f0_511 : (Fin 6 → ℝ) → ℝ := fun x => f0_503 x * f0_510 x
noncomputable def f0_512 : (Fin 6 → ℝ) → ℝ := fun x => f0_502 x + f0_511 x
noncomputable def f0_513 : (Fin 6 → ℝ) → ℝ := fun x => f0_390 x * f0_396 x
noncomputable def f0_514 : (Fin 6 → ℝ) → ℝ := fun x => f0_493 x + f0_388 x
noncomputable def f0_515 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_390 x
noncomputable def f0_516 : (Fin 6 → ℝ) → ℝ := fun x => f0_514 x + f0_515 x
noncomputable def f0_517 : (Fin 6 → ℝ) → ℝ := fun x => f0_516 x + f0_385 x
noncomputable def f0_518 : (Fin 6 → ℝ) → ℝ := fun x => f0_517 x + f0_394 x
noncomputable def f0_519 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_396 x
noncomputable def f0_520 : (Fin 6 → ℝ) → ℝ := fun x => f0_518 x + f0_519 x
noncomputable def f0_521 : (Fin 6 → ℝ) → ℝ := fun x => f0_513 x * f0_520 x
noncomputable def f0_522 : (Fin 6 → ℝ) → ℝ := fun x => f0_512 x + f0_521 x
noncomputable def f0_523 : (Fin 6 → ℝ) → ℝ := fun x => f0_388 x * f0_390 x
noncomputable def f0_524 : (Fin 6 → ℝ) → ℝ := fun x => f0_523 x * f0_385 x
noncomputable def f0_525 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_524 x
noncomputable def f0_526 : (Fin 6 → ℝ) → ℝ := fun x => f0_522 x + f0_525 x
noncomputable def f0_527 : (Fin 6 → ℝ) → ℝ := fun x => f0_493 x * f0_390 x
noncomputable def f0_528 : (Fin 6 → ℝ) → ℝ := fun x => f0_527 x * f0_394 x
noncomputable def f0_529 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_528 x
noncomputable def f0_530 : (Fin 6 → ℝ) → ℝ := fun x => f0_526 x + f0_529 x
noncomputable def f0_531 : (Fin 6 → ℝ) → ℝ := fun x => f0_493 x * f0_388 x
noncomputable def f0_532 : (Fin 6 → ℝ) → ℝ := fun x => f0_531 x * f0_396 x
noncomputable def f0_533 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_532 x
noncomputable def f0_534 : (Fin 6 → ℝ) → ℝ := fun x => f0_530 x + f0_533 x
noncomputable def f0_535 : (Fin 6 → ℝ) → ℝ := fun x => f0_385 x * f0_394 x
noncomputable def f0_536 : (Fin 6 → ℝ) → ℝ := fun x => f0_535 x * f0_396 x
noncomputable def f0_537 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_536 x
noncomputable def f0_538 : (Fin 6 → ℝ) → ℝ := fun x => f0_534 x + f0_537 x
noncomputable def f0_539 : (Fin 6 → ℝ) → ℝ := fun x => f0_383 x - f0_538 x
noncomputable def f0_540 : (Fin 6 → ℝ) → ℝ := fun x => f0_492 x - f0_539 x
noncomputable def f0_541 : (Fin 6 → ℝ) → ℝ := fun x => f0_540 x * f0_539 x
noncomputable def f0_542 : (Fin 6 → ℝ) → ℝ := fun x => f0_488 x * f0_541 x
noncomputable def f0_543 : (Fin 6 → ℝ) → ℝ := fun x => f0_487 x - f0_542 x
noncomputable def f0_544 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_543 x)
noncomputable def f0_545 : (Fin 6 → ℝ) → ℝ := fun x => f0_486 x + f0_544 x
noncomputable def f0_546 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f0_547 : (Fin 6 → ℝ) → ℝ := fun x => f0_546 x * f0_540 x
noncomputable def f0_548 : (Fin 6 → ℝ) → ℝ := fun x => (f0_547 x)⁻¹
noncomputable def f0_549 : (Fin 6 → ℝ) → ℝ := fun x => f0_545 x * f0_548 x
noncomputable def f0_550 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f0_549 x)
noncomputable def f0_551 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f0_552 : (Fin 6 → ℝ) → ℝ := fun x => f0_550 x - f0_551 x
noncomputable def f0_553 : (Fin 6 → ℝ) → ℝ := fun x => f0_189 x * f0_552 x
noncomputable def f0_554 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f0_555 : (Fin 6 → ℝ) → ℝ := fun x => f0_553 x * f0_554 x
noncomputable def f0_556 : (Fin 6 → ℝ) → ℝ := fun x => f0_380 x + f0_555 x
noncomputable def f0_557 : (Fin 6 → ℝ) → ℝ := fun x => f0_1 x - f0_556 x
noncomputable def f0_558 : (Fin 6 → ℝ) → ℝ := fun x => f0_0 x - f0_557 x
noncomputable def Fcert0 : (Fin 6 → ℝ) → ℝ := f0_558

theorem Fcert_eq_target_0 : Fcert0 = targetFun0 := by
  funext x
  show f0_558 x = targetFun0 x
  have h554 : f0_554 x = (((25 : ℝ) / 13) : ℝ) := by norm_num [f0_554]
  have h551 : f0_551 x = (((63 : ℝ) / 25) : ℝ) := by norm_num [f0_551]
  have h546 : f0_546 x = (2 : ℝ) := by norm_num [f0_546]
  have h493 : f0_493 x = (0 : ℝ) := by norm_num [f0_493]
  have h489 : f0_489 x = (2 : ℝ) := by norm_num [f0_489]
  have h488 : f0_488 x = (4 : ℝ) := by norm_num [f0_488]
  have h436 : f0_436 x = (1 : ℝ) := by norm_num [f0_436]
  have h396 : f0_396 x = (((4 : ℝ) / 1) : ℝ) := by norm_num [f0_396]
  have h394 : f0_394 x = (((4 : ℝ) / 1) : ℝ) := by norm_num [f0_394]
  have h390 : f0_390 x = x 1 := rfl
  have h388 : f0_388 x = x 0 := rfl
  have h385 : f0_385 x = x 5 := rfl
  have h384 : f0_384 x = (1 : ℝ) := by norm_num [f0_384]
  have h383 : f0_383 x = (((0 : ℝ) / 1) : ℝ) := by norm_num [f0_383]
  have h381 : f0_381 x = (2 : ℝ) := by norm_num [f0_381]
  have h378 : f0_378 x = (((447 : ℝ) / 100) : ℝ) := by norm_num [f0_378]
  have h373 : f0_373 x = x 2 := rfl
  have h374 : f0_374 x = Real.sqrt (x 2) := by
    rw [show f0_374 x = Real.sqrt (f0_373 x) from rfl, h373]
  have h370 : f0_370 x = x 0 := rfl
  have h371 : f0_371 x = Real.sqrt (x 0) := by
    rw [show f0_371 x = Real.sqrt (f0_370 x) from rfl, h370]
  have h369 : f0_369 x = (((126 : ℝ) / 25) : ℝ) := by norm_num [f0_369]
  have h368 : f0_368 x = (((1 : ℝ) / 100) : ℝ) := by norm_num [f0_368]
  have h367 : f0_367 x = (((3 : ℝ) / 250) : ℝ) := by norm_num [f0_367]
  have h363 : f0_363 x = (((25 : ℝ) / 13) : ℝ) := by norm_num [f0_363]
  have h360 : f0_360 x = (((63 : ℝ) / 25) : ℝ) := by norm_num [f0_360]
  have h355 : f0_355 x = (2 : ℝ) := by norm_num [f0_355]
  have h302 : f0_302 x = (0 : ℝ) := by norm_num [f0_302]
  have h298 : f0_298 x = (2 : ℝ) := by norm_num [f0_298]
  have h297 : f0_297 x = (4 : ℝ) := by norm_num [f0_297]
  have h245 : f0_245 x = (1 : ℝ) := by norm_num [f0_245]
  have h205 : f0_205 x = (((4 : ℝ) / 1) : ℝ) := by norm_num [f0_205]
  have h203 : f0_203 x = (((4 : ℝ) / 1) : ℝ) := by norm_num [f0_203]
  have h199 : f0_199 x = x 2 := rfl
  have h197 : f0_197 x = x 0 := rfl
  have h194 : f0_194 x = x 4 := rfl
  have h193 : f0_193 x = (1 : ℝ) := by norm_num [f0_193]
  have h192 : f0_192 x = (((20 : ℝ) / 1) : ℝ) := by norm_num [f0_192]
  have h190 : f0_190 x = (2 : ℝ) := by norm_num [f0_190]
  have h189 : f0_189 x = sol0 := rfl
  have h188 : f0_188 x = (((141 : ℝ) / 200) : ℝ) := by norm_num [f0_188]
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
  rw [show f0_558 x = f0_0 x - f0_557 x from rfl,
    show f0_557 x = f0_1 x - f0_556 x from rfl,
    show f0_556 x = f0_380 x + f0_555 x from rfl,
    show f0_555 x = f0_553 x * f0_554 x from rfl,
    h554,
    show f0_553 x = f0_189 x * f0_552 x from rfl,
    show f0_552 x = f0_550 x - f0_551 x from rfl,
    h551,
    show f0_550 x = Real.sqrt (f0_549 x) from rfl,
    show f0_549 x = f0_545 x * f0_548 x from rfl,
    show f0_548 x = (f0_547 x)⁻¹ from rfl,
    show f0_547 x = f0_546 x * f0_540 x from rfl,
    h546,
    show f0_545 x = f0_486 x + f0_544 x from rfl,
    show f0_544 x = Real.sqrt (f0_543 x) from rfl,
    show f0_543 x = f0_487 x - f0_542 x from rfl,
    show f0_542 x = f0_488 x * f0_541 x from rfl,
    show f0_541 x = f0_540 x * f0_539 x from rfl,
    show f0_540 x = f0_492 x - f0_539 x from rfl,
    show f0_539 x = f0_383 x - f0_538 x from rfl,
    show f0_538 x = f0_534 x + f0_537 x from rfl,
    show f0_537 x = f0_0 x - f0_536 x from rfl,
    show f0_536 x = f0_535 x * f0_396 x from rfl,
    show f0_535 x = f0_385 x * f0_394 x from rfl,
    show f0_534 x = f0_530 x + f0_533 x from rfl,
    show f0_533 x = f0_0 x - f0_532 x from rfl,
    show f0_532 x = f0_531 x * f0_396 x from rfl,
    show f0_531 x = f0_493 x * f0_388 x from rfl,
    show f0_530 x = f0_526 x + f0_529 x from rfl,
    show f0_529 x = f0_0 x - f0_528 x from rfl,
    show f0_528 x = f0_527 x * f0_394 x from rfl,
    show f0_527 x = f0_493 x * f0_390 x from rfl,
    show f0_526 x = f0_522 x + f0_525 x from rfl,
    show f0_525 x = f0_0 x - f0_524 x from rfl,
    show f0_524 x = f0_523 x * f0_385 x from rfl,
    show f0_523 x = f0_388 x * f0_390 x from rfl,
    show f0_522 x = f0_512 x + f0_521 x from rfl,
    show f0_521 x = f0_513 x * f0_520 x from rfl,
    show f0_520 x = f0_518 x + f0_519 x from rfl,
    show f0_519 x = f0_0 x - f0_396 x from rfl,
    show f0_518 x = f0_517 x + f0_394 x from rfl,
    show f0_517 x = f0_516 x + f0_385 x from rfl,
    show f0_516 x = f0_514 x + f0_515 x from rfl,
    show f0_515 x = f0_0 x - f0_390 x from rfl,
    show f0_514 x = f0_493 x + f0_388 x from rfl,
    show f0_513 x = f0_390 x * f0_396 x from rfl,
    show f0_512 x = f0_502 x + f0_511 x from rfl,
    show f0_511 x = f0_503 x * f0_510 x from rfl,
    show f0_510 x = f0_509 x + f0_396 x from rfl,
    show f0_509 x = f0_507 x + f0_508 x from rfl,
    show f0_508 x = f0_0 x - f0_394 x from rfl,
    show f0_507 x = f0_506 x + f0_385 x from rfl,
    show f0_506 x = f0_505 x + f0_390 x from rfl,
    show f0_505 x = f0_493 x + f0_504 x from rfl,
    show f0_504 x = f0_0 x - f0_388 x from rfl,
    show f0_503 x = f0_388 x * f0_394 x from rfl,
    show f0_502 x = f0_494 x * f0_501 x from rfl,
    show f0_501 x = f0_500 x + f0_396 x from rfl,
    show f0_500 x = f0_499 x + f0_394 x from rfl,
    show f0_499 x = f0_497 x + f0_498 x from rfl,
    show f0_498 x = f0_0 x - f0_385 x from rfl,
    show f0_497 x = f0_496 x + f0_390 x from rfl,
    show f0_496 x = f0_495 x + f0_388 x from rfl,
    show f0_495 x = f0_0 x - f0_493 x from rfl,
    show f0_494 x = f0_493 x * f0_385 x from rfl,
    h493,
    show f0_492 x = f0_490 x * f0_491 x from rfl,
    show f0_491 x = f0_435 x + f0_483 x from rfl,
    show f0_490 x = (f0_489 x)⁻¹ from rfl,
    h489,
    h488,
    show f0_487 x = f0_485 x * f0_485 x from rfl,
    show f0_486 x = f0_0 x - f0_485 x from rfl,
    show f0_485 x = f0_382 x * f0_484 x from rfl,
    show f0_484 x = f0_435 x - f0_483 x from rfl,
    show f0_483 x = f0_383 x - f0_482 x from rfl,
    show f0_482 x = f0_478 x + f0_481 x from rfl,
    show f0_481 x = f0_0 x - f0_480 x from rfl,
    show f0_480 x = f0_479 x * f0_396 x from rfl,
    show f0_479 x = f0_385 x * f0_394 x from rfl,
    show f0_478 x = f0_474 x + f0_477 x from rfl,
    show f0_477 x = f0_0 x - f0_476 x from rfl,
    show f0_476 x = f0_475 x * f0_396 x from rfl,
    show f0_475 x = f0_437 x * f0_388 x from rfl,
    show f0_474 x = f0_470 x + f0_473 x from rfl,
    show f0_473 x = f0_0 x - f0_472 x from rfl,
    show f0_472 x = f0_471 x * f0_394 x from rfl,
    show f0_471 x = f0_437 x * f0_390 x from rfl,
    show f0_470 x = f0_466 x + f0_469 x from rfl,
    show f0_469 x = f0_0 x - f0_468 x from rfl,
    show f0_468 x = f0_467 x * f0_385 x from rfl,
    show f0_467 x = f0_388 x * f0_390 x from rfl,
    show f0_466 x = f0_456 x + f0_465 x from rfl,
    show f0_465 x = f0_457 x * f0_464 x from rfl,
    show f0_464 x = f0_462 x + f0_463 x from rfl,
    show f0_463 x = f0_0 x - f0_396 x from rfl,
    show f0_462 x = f0_461 x + f0_394 x from rfl,
    show f0_461 x = f0_460 x + f0_385 x from rfl,
    show f0_460 x = f0_458 x + f0_459 x from rfl,
    show f0_459 x = f0_0 x - f0_390 x from rfl,
    show f0_458 x = f0_437 x + f0_388 x from rfl,
    show f0_457 x = f0_390 x * f0_396 x from rfl,
    show f0_456 x = f0_446 x + f0_455 x from rfl,
    show f0_455 x = f0_447 x * f0_454 x from rfl,
    show f0_454 x = f0_453 x + f0_396 x from rfl,
    show f0_453 x = f0_451 x + f0_452 x from rfl,
    show f0_452 x = f0_0 x - f0_394 x from rfl,
    show f0_451 x = f0_450 x + f0_385 x from rfl,
    show f0_450 x = f0_449 x + f0_390 x from rfl,
    show f0_449 x = f0_437 x + f0_448 x from rfl,
    show f0_448 x = f0_0 x - f0_388 x from rfl,
    show f0_447 x = f0_388 x * f0_394 x from rfl,
    show f0_446 x = f0_438 x * f0_445 x from rfl,
    show f0_445 x = f0_444 x + f0_396 x from rfl,
    show f0_444 x = f0_443 x + f0_394 x from rfl,
    show f0_443 x = f0_441 x + f0_442 x from rfl,
    show f0_442 x = f0_0 x - f0_385 x from rfl,
    show f0_441 x = f0_440 x + f0_390 x from rfl,
    show f0_440 x = f0_439 x + f0_388 x from rfl,
    show f0_439 x = f0_0 x - f0_437 x from rfl,
    show f0_438 x = f0_437 x * f0_385 x from rfl,
    show f0_437 x = f0_0 x - f0_436 x from rfl,
    h436,
    show f0_435 x = f0_383 x - f0_434 x from rfl,
    show f0_434 x = f0_430 x + f0_433 x from rfl,
    show f0_433 x = f0_0 x - f0_432 x from rfl,
    show f0_432 x = f0_431 x * f0_396 x from rfl,
    show f0_431 x = f0_385 x * f0_394 x from rfl,
    show f0_430 x = f0_426 x + f0_429 x from rfl,
    show f0_429 x = f0_0 x - f0_428 x from rfl,
    show f0_428 x = f0_427 x * f0_396 x from rfl,
    show f0_427 x = f0_384 x * f0_388 x from rfl,
    show f0_426 x = f0_422 x + f0_425 x from rfl,
    show f0_425 x = f0_0 x - f0_424 x from rfl,
    show f0_424 x = f0_423 x * f0_394 x from rfl,
    show f0_423 x = f0_384 x * f0_390 x from rfl,
    show f0_422 x = f0_418 x + f0_421 x from rfl,
    show f0_421 x = f0_0 x - f0_420 x from rfl,
    show f0_420 x = f0_419 x * f0_385 x from rfl,
    show f0_419 x = f0_388 x * f0_390 x from rfl,
    show f0_418 x = f0_408 x + f0_417 x from rfl,
    show f0_417 x = f0_409 x * f0_416 x from rfl,
    show f0_416 x = f0_414 x + f0_415 x from rfl,
    show f0_415 x = f0_0 x - f0_396 x from rfl,
    show f0_414 x = f0_413 x + f0_394 x from rfl,
    show f0_413 x = f0_412 x + f0_385 x from rfl,
    show f0_412 x = f0_410 x + f0_411 x from rfl,
    show f0_411 x = f0_0 x - f0_390 x from rfl,
    show f0_410 x = f0_384 x + f0_388 x from rfl,
    show f0_409 x = f0_390 x * f0_396 x from rfl,
    show f0_408 x = f0_398 x + f0_407 x from rfl,
    show f0_407 x = f0_399 x * f0_406 x from rfl,
    show f0_406 x = f0_405 x + f0_396 x from rfl,
    show f0_405 x = f0_403 x + f0_404 x from rfl,
    show f0_404 x = f0_0 x - f0_394 x from rfl,
    show f0_403 x = f0_402 x + f0_385 x from rfl,
    show f0_402 x = f0_401 x + f0_390 x from rfl,
    show f0_401 x = f0_384 x + f0_400 x from rfl,
    show f0_400 x = f0_0 x - f0_388 x from rfl,
    show f0_399 x = f0_388 x * f0_394 x from rfl,
    show f0_398 x = f0_386 x * f0_397 x from rfl,
    show f0_397 x = f0_395 x + f0_396 x from rfl,
    h396,
    show f0_395 x = f0_393 x + f0_394 x from rfl,
    h394,
    show f0_393 x = f0_391 x + f0_392 x from rfl,
    show f0_392 x = f0_0 x - f0_385 x from rfl,
    show f0_391 x = f0_389 x + f0_390 x from rfl,
    h390,
    show f0_389 x = f0_387 x + f0_388 x from rfl,
    h388,
    show f0_387 x = f0_0 x - f0_384 x from rfl,
    show f0_386 x = f0_384 x * f0_385 x from rfl,
    h385,
    h384,
    h383,
    show f0_382 x = (f0_381 x)⁻¹ from rfl,
    h381,
    show f0_380 x = f0_366 x + f0_379 x from rfl,
    show f0_379 x = f0_377 x * f0_378 x from rfl,
    h378,
    show f0_377 x = f0_367 x + f0_376 x from rfl,
    show f0_376 x = f0_368 x * f0_375 x from rfl,
    show f0_375 x = f0_372 x - f0_374 x from rfl,
    h374,
    show f0_372 x = f0_369 x - f0_371 x from rfl,
    h371,
    h369,
    h368,
    h367,
    show f0_366 x = f0_187 x + f0_365 x from rfl,
    show f0_365 x = f0_188 x * f0_364 x from rfl,
    show f0_364 x = f0_362 x * f0_363 x from rfl,
    h363,
    show f0_362 x = f0_189 x * f0_361 x from rfl,
    show f0_361 x = f0_359 x - f0_360 x from rfl,
    h360,
    show f0_359 x = Real.sqrt (f0_358 x) from rfl,
    show f0_358 x = f0_354 x * f0_357 x from rfl,
    show f0_357 x = (f0_356 x)⁻¹ from rfl,
    show f0_356 x = f0_355 x * f0_349 x from rfl,
    h355,
    show f0_354 x = f0_295 x + f0_353 x from rfl,
    show f0_353 x = Real.sqrt (f0_352 x) from rfl,
    show f0_352 x = f0_296 x - f0_351 x from rfl,
    show f0_351 x = f0_297 x * f0_350 x from rfl,
    show f0_350 x = f0_349 x * f0_348 x from rfl,
    show f0_349 x = f0_301 x - f0_348 x from rfl,
    show f0_348 x = f0_192 x - f0_347 x from rfl,
    show f0_347 x = f0_343 x + f0_346 x from rfl,
    show f0_346 x = f0_0 x - f0_345 x from rfl,
    show f0_345 x = f0_344 x * f0_205 x from rfl,
    show f0_344 x = f0_194 x * f0_203 x from rfl,
    show f0_343 x = f0_339 x + f0_342 x from rfl,
    show f0_342 x = f0_0 x - f0_341 x from rfl,
    show f0_341 x = f0_340 x * f0_205 x from rfl,
    show f0_340 x = f0_302 x * f0_197 x from rfl,
    show f0_339 x = f0_335 x + f0_338 x from rfl,
    show f0_338 x = f0_0 x - f0_337 x from rfl,
    show f0_337 x = f0_336 x * f0_203 x from rfl,
    show f0_336 x = f0_302 x * f0_199 x from rfl,
    show f0_335 x = f0_331 x + f0_334 x from rfl,
    show f0_334 x = f0_0 x - f0_333 x from rfl,
    show f0_333 x = f0_332 x * f0_194 x from rfl,
    show f0_332 x = f0_197 x * f0_199 x from rfl,
    show f0_331 x = f0_321 x + f0_330 x from rfl,
    show f0_330 x = f0_322 x * f0_329 x from rfl,
    show f0_329 x = f0_327 x + f0_328 x from rfl,
    show f0_328 x = f0_0 x - f0_205 x from rfl,
    show f0_327 x = f0_326 x + f0_203 x from rfl,
    show f0_326 x = f0_325 x + f0_194 x from rfl,
    show f0_325 x = f0_323 x + f0_324 x from rfl,
    show f0_324 x = f0_0 x - f0_199 x from rfl,
    show f0_323 x = f0_302 x + f0_197 x from rfl,
    show f0_322 x = f0_199 x * f0_205 x from rfl,
    show f0_321 x = f0_311 x + f0_320 x from rfl,
    show f0_320 x = f0_312 x * f0_319 x from rfl,
    show f0_319 x = f0_318 x + f0_205 x from rfl,
    show f0_318 x = f0_316 x + f0_317 x from rfl,
    show f0_317 x = f0_0 x - f0_203 x from rfl,
    show f0_316 x = f0_315 x + f0_194 x from rfl,
    show f0_315 x = f0_314 x + f0_199 x from rfl,
    show f0_314 x = f0_302 x + f0_313 x from rfl,
    show f0_313 x = f0_0 x - f0_197 x from rfl,
    show f0_312 x = f0_197 x * f0_203 x from rfl,
    show f0_311 x = f0_303 x * f0_310 x from rfl,
    show f0_310 x = f0_309 x + f0_205 x from rfl,
    show f0_309 x = f0_308 x + f0_203 x from rfl,
    show f0_308 x = f0_306 x + f0_307 x from rfl,
    show f0_307 x = f0_0 x - f0_194 x from rfl,
    show f0_306 x = f0_305 x + f0_199 x from rfl,
    show f0_305 x = f0_304 x + f0_197 x from rfl,
    show f0_304 x = f0_0 x - f0_302 x from rfl,
    show f0_303 x = f0_302 x * f0_194 x from rfl,
    h302,
    show f0_301 x = f0_299 x * f0_300 x from rfl,
    show f0_300 x = f0_244 x + f0_292 x from rfl,
    show f0_299 x = (f0_298 x)⁻¹ from rfl,
    h298,
    h297,
    show f0_296 x = f0_294 x * f0_294 x from rfl,
    show f0_295 x = f0_0 x - f0_294 x from rfl,
    show f0_294 x = f0_191 x * f0_293 x from rfl,
    show f0_293 x = f0_244 x - f0_292 x from rfl,
    show f0_292 x = f0_192 x - f0_291 x from rfl,
    show f0_291 x = f0_287 x + f0_290 x from rfl,
    show f0_290 x = f0_0 x - f0_289 x from rfl,
    show f0_289 x = f0_288 x * f0_205 x from rfl,
    show f0_288 x = f0_194 x * f0_203 x from rfl,
    show f0_287 x = f0_283 x + f0_286 x from rfl,
    show f0_286 x = f0_0 x - f0_285 x from rfl,
    show f0_285 x = f0_284 x * f0_205 x from rfl,
    show f0_284 x = f0_246 x * f0_197 x from rfl,
    show f0_283 x = f0_279 x + f0_282 x from rfl,
    show f0_282 x = f0_0 x - f0_281 x from rfl,
    show f0_281 x = f0_280 x * f0_203 x from rfl,
    show f0_280 x = f0_246 x * f0_199 x from rfl,
    show f0_279 x = f0_275 x + f0_278 x from rfl,
    show f0_278 x = f0_0 x - f0_277 x from rfl,
    show f0_277 x = f0_276 x * f0_194 x from rfl,
    show f0_276 x = f0_197 x * f0_199 x from rfl,
    show f0_275 x = f0_265 x + f0_274 x from rfl,
    show f0_274 x = f0_266 x * f0_273 x from rfl,
    show f0_273 x = f0_271 x + f0_272 x from rfl,
    show f0_272 x = f0_0 x - f0_205 x from rfl,
    show f0_271 x = f0_270 x + f0_203 x from rfl,
    show f0_270 x = f0_269 x + f0_194 x from rfl,
    show f0_269 x = f0_267 x + f0_268 x from rfl,
    show f0_268 x = f0_0 x - f0_199 x from rfl,
    show f0_267 x = f0_246 x + f0_197 x from rfl,
    show f0_266 x = f0_199 x * f0_205 x from rfl,
    show f0_265 x = f0_255 x + f0_264 x from rfl,
    show f0_264 x = f0_256 x * f0_263 x from rfl,
    show f0_263 x = f0_262 x + f0_205 x from rfl,
    show f0_262 x = f0_260 x + f0_261 x from rfl,
    show f0_261 x = f0_0 x - f0_203 x from rfl,
    show f0_260 x = f0_259 x + f0_194 x from rfl,
    show f0_259 x = f0_258 x + f0_199 x from rfl,
    show f0_258 x = f0_246 x + f0_257 x from rfl,
    show f0_257 x = f0_0 x - f0_197 x from rfl,
    show f0_256 x = f0_197 x * f0_203 x from rfl,
    show f0_255 x = f0_247 x * f0_254 x from rfl,
    show f0_254 x = f0_253 x + f0_205 x from rfl,
    show f0_253 x = f0_252 x + f0_203 x from rfl,
    show f0_252 x = f0_250 x + f0_251 x from rfl,
    show f0_251 x = f0_0 x - f0_194 x from rfl,
    show f0_250 x = f0_249 x + f0_199 x from rfl,
    show f0_249 x = f0_248 x + f0_197 x from rfl,
    show f0_248 x = f0_0 x - f0_246 x from rfl,
    show f0_247 x = f0_246 x * f0_194 x from rfl,
    show f0_246 x = f0_0 x - f0_245 x from rfl,
    h245,
    show f0_244 x = f0_192 x - f0_243 x from rfl,
    show f0_243 x = f0_239 x + f0_242 x from rfl,
    show f0_242 x = f0_0 x - f0_241 x from rfl,
    show f0_241 x = f0_240 x * f0_205 x from rfl,
    show f0_240 x = f0_194 x * f0_203 x from rfl,
    show f0_239 x = f0_235 x + f0_238 x from rfl,
    show f0_238 x = f0_0 x - f0_237 x from rfl,
    show f0_237 x = f0_236 x * f0_205 x from rfl,
    show f0_236 x = f0_193 x * f0_197 x from rfl,
    show f0_235 x = f0_231 x + f0_234 x from rfl,
    show f0_234 x = f0_0 x - f0_233 x from rfl,
    show f0_233 x = f0_232 x * f0_203 x from rfl,
    show f0_232 x = f0_193 x * f0_199 x from rfl,
    show f0_231 x = f0_227 x + f0_230 x from rfl,
    show f0_230 x = f0_0 x - f0_229 x from rfl,
    show f0_229 x = f0_228 x * f0_194 x from rfl,
    show f0_228 x = f0_197 x * f0_199 x from rfl,
    show f0_227 x = f0_217 x + f0_226 x from rfl,
    show f0_226 x = f0_218 x * f0_225 x from rfl,
    show f0_225 x = f0_223 x + f0_224 x from rfl,
    show f0_224 x = f0_0 x - f0_205 x from rfl,
    show f0_223 x = f0_222 x + f0_203 x from rfl,
    show f0_222 x = f0_221 x + f0_194 x from rfl,
    show f0_221 x = f0_219 x + f0_220 x from rfl,
    show f0_220 x = f0_0 x - f0_199 x from rfl,
    show f0_219 x = f0_193 x + f0_197 x from rfl,
    show f0_218 x = f0_199 x * f0_205 x from rfl,
    show f0_217 x = f0_207 x + f0_216 x from rfl,
    show f0_216 x = f0_208 x * f0_215 x from rfl,
    show f0_215 x = f0_214 x + f0_205 x from rfl,
    show f0_214 x = f0_212 x + f0_213 x from rfl,
    show f0_213 x = f0_0 x - f0_203 x from rfl,
    show f0_212 x = f0_211 x + f0_194 x from rfl,
    show f0_211 x = f0_210 x + f0_199 x from rfl,
    show f0_210 x = f0_193 x + f0_209 x from rfl,
    show f0_209 x = f0_0 x - f0_197 x from rfl,
    show f0_208 x = f0_197 x * f0_203 x from rfl,
    show f0_207 x = f0_195 x * f0_206 x from rfl,
    show f0_206 x = f0_204 x + f0_205 x from rfl,
    h205,
    show f0_204 x = f0_202 x + f0_203 x from rfl,
    h203,
    show f0_202 x = f0_200 x + f0_201 x from rfl,
    show f0_201 x = f0_0 x - f0_194 x from rfl,
    show f0_200 x = f0_198 x + f0_199 x from rfl,
    h199,
    show f0_198 x = f0_196 x + f0_197 x from rfl,
    h197,
    show f0_196 x = f0_0 x - f0_193 x from rfl,
    show f0_195 x = f0_193 x * f0_194 x from rfl,
    h194,
    h193,
    h192,
    show f0_191 x = (f0_190 x)⁻¹ from rfl,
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
  unfold targetFun0 flatTerm2_135x_t11 flatTerm2_126x_t11 edge2FlatDX1_t11 abcOfQuadratic_t11 quadraticRootPlus flatTermX_t11 flatTerm_t11 taumAtn solAtn lyAtn dihAtn1 dihAtn2 dihAtn3 deltaX4 deltaX Kepler.Text.h0
  ring_nf

#print axioms Fcert_eq_target_0

/-! ## Disjunct 1 f-chain (pattern , 55 nodes) -/

noncomputable def f1_0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1_1 : (Fin 6 → ℝ) → ℝ := fun _ => (((20 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1_2 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f1_3 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1_4 : (Fin 6 → ℝ) → ℝ := fun x => f1_2 x * f1_3 x
noncomputable def f1_5 : (Fin 6 → ℝ) → ℝ := fun x => f1_0 x - f1_2 x
noncomputable def f1_6 : (Fin 6 → ℝ) → ℝ := fun _ => (((3969 : ℚ) / 625 : ℚ) : ℝ)
noncomputable def f1_7 : (Fin 6 → ℝ) → ℝ := fun x => f1_5 x + f1_6 x
noncomputable def f1_8 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f1_9 : (Fin 6 → ℝ) → ℝ := fun x => f1_7 x + f1_8 x
noncomputable def f1_10 : (Fin 6 → ℝ) → ℝ := fun x => f1_0 x - f1_3 x
noncomputable def f1_11 : (Fin 6 → ℝ) → ℝ := fun x => f1_9 x + f1_10 x
noncomputable def f1_12 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f1_13 : (Fin 6 → ℝ) → ℝ := fun x => f1_11 x + f1_12 x
noncomputable def f1_14 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1_15 : (Fin 6 → ℝ) → ℝ := fun x => f1_13 x + f1_14 x
noncomputable def f1_16 : (Fin 6 → ℝ) → ℝ := fun x => f1_4 x * f1_15 x
noncomputable def f1_17 : (Fin 6 → ℝ) → ℝ := fun x => f1_6 x * f1_12 x
noncomputable def f1_18 : (Fin 6 → ℝ) → ℝ := fun x => f1_0 x - f1_6 x
noncomputable def f1_19 : (Fin 6 → ℝ) → ℝ := fun x => f1_2 x + f1_18 x
noncomputable def f1_20 : (Fin 6 → ℝ) → ℝ := fun x => f1_19 x + f1_8 x
noncomputable def f1_21 : (Fin 6 → ℝ) → ℝ := fun x => f1_20 x + f1_3 x
noncomputable def f1_22 : (Fin 6 → ℝ) → ℝ := fun x => f1_0 x - f1_12 x
noncomputable def f1_23 : (Fin 6 → ℝ) → ℝ := fun x => f1_21 x + f1_22 x
noncomputable def f1_24 : (Fin 6 → ℝ) → ℝ := fun x => f1_23 x + f1_14 x
noncomputable def f1_25 : (Fin 6 → ℝ) → ℝ := fun x => f1_17 x * f1_24 x
noncomputable def f1_26 : (Fin 6 → ℝ) → ℝ := fun x => f1_16 x + f1_25 x
noncomputable def f1_27 : (Fin 6 → ℝ) → ℝ := fun x => f1_8 x * f1_14 x
noncomputable def f1_28 : (Fin 6 → ℝ) → ℝ := fun x => f1_2 x + f1_6 x
noncomputable def f1_29 : (Fin 6 → ℝ) → ℝ := fun x => f1_0 x - f1_8 x
noncomputable def f1_30 : (Fin 6 → ℝ) → ℝ := fun x => f1_28 x + f1_29 x
noncomputable def f1_31 : (Fin 6 → ℝ) → ℝ := fun x => f1_30 x + f1_3 x
noncomputable def f1_32 : (Fin 6 → ℝ) → ℝ := fun x => f1_31 x + f1_12 x
noncomputable def f1_33 : (Fin 6 → ℝ) → ℝ := fun x => f1_0 x - f1_14 x
noncomputable def f1_34 : (Fin 6 → ℝ) → ℝ := fun x => f1_32 x + f1_33 x
noncomputable def f1_35 : (Fin 6 → ℝ) → ℝ := fun x => f1_27 x * f1_34 x
noncomputable def f1_36 : (Fin 6 → ℝ) → ℝ := fun x => f1_26 x + f1_35 x
noncomputable def f1_37 : (Fin 6 → ℝ) → ℝ := fun x => f1_6 x * f1_8 x
noncomputable def f1_38 : (Fin 6 → ℝ) → ℝ := fun x => f1_37 x * f1_3 x
noncomputable def f1_39 : (Fin 6 → ℝ) → ℝ := fun x => f1_0 x - f1_38 x
noncomputable def f1_40 : (Fin 6 → ℝ) → ℝ := fun x => f1_36 x + f1_39 x
noncomputable def f1_41 : (Fin 6 → ℝ) → ℝ := fun x => f1_2 x * f1_8 x
noncomputable def f1_42 : (Fin 6 → ℝ) → ℝ := fun x => f1_41 x * f1_12 x
noncomputable def f1_43 : (Fin 6 → ℝ) → ℝ := fun x => f1_0 x - f1_42 x
noncomputable def f1_44 : (Fin 6 → ℝ) → ℝ := fun x => f1_40 x + f1_43 x
noncomputable def f1_45 : (Fin 6 → ℝ) → ℝ := fun x => f1_2 x * f1_6 x
noncomputable def f1_46 : (Fin 6 → ℝ) → ℝ := fun x => f1_45 x * f1_14 x
noncomputable def f1_47 : (Fin 6 → ℝ) → ℝ := fun x => f1_0 x - f1_46 x
noncomputable def f1_48 : (Fin 6 → ℝ) → ℝ := fun x => f1_44 x + f1_47 x
noncomputable def f1_49 : (Fin 6 → ℝ) → ℝ := fun x => f1_3 x * f1_12 x
noncomputable def f1_50 : (Fin 6 → ℝ) → ℝ := fun x => f1_49 x * f1_14 x
noncomputable def f1_51 : (Fin 6 → ℝ) → ℝ := fun x => f1_0 x - f1_50 x
noncomputable def f1_52 : (Fin 6 → ℝ) → ℝ := fun x => f1_48 x + f1_51 x
noncomputable def f1_53 : (Fin 6 → ℝ) → ℝ := fun x => f1_1 x - f1_52 x
noncomputable def f1_54 : (Fin 6 → ℝ) → ℝ := fun x => f1_0 x - f1_53 x
noncomputable def Fcert1 : (Fin 6 → ℝ) → ℝ := f1_54

theorem Fcert_eq_target_1 : Fcert1 = targetFun1 := by
  funext x
  show f1_54 x = targetFun1 x
  have h14 : f1_14 x = (((4 : ℝ) / 1) : ℝ) := by norm_num [f1_14]
  have h12 : f1_12 x = x 4 := rfl
  have h8 : f1_8 x = x 2 := rfl
  have h6 : f1_6 x = (((3969 : ℝ) / 625) : ℝ) := by norm_num [f1_6]
  have h3 : f1_3 x = (((4 : ℝ) / 1) : ℝ) := by norm_num [f1_3]
  have h2 : f1_2 x = x 0 := rfl
  have h1 : f1_1 x = (((20 : ℝ) / 1) : ℝ) := by norm_num [f1_1]
  have h0 : f1_0 x = (0 : ℝ) := by norm_num [f1_0]
  rw [show f1_54 x = f1_0 x - f1_53 x from rfl,
    show f1_53 x = f1_1 x - f1_52 x from rfl,
    show f1_52 x = f1_48 x + f1_51 x from rfl,
    show f1_51 x = f1_0 x - f1_50 x from rfl,
    show f1_50 x = f1_49 x * f1_14 x from rfl,
    show f1_49 x = f1_3 x * f1_12 x from rfl,
    show f1_48 x = f1_44 x + f1_47 x from rfl,
    show f1_47 x = f1_0 x - f1_46 x from rfl,
    show f1_46 x = f1_45 x * f1_14 x from rfl,
    show f1_45 x = f1_2 x * f1_6 x from rfl,
    show f1_44 x = f1_40 x + f1_43 x from rfl,
    show f1_43 x = f1_0 x - f1_42 x from rfl,
    show f1_42 x = f1_41 x * f1_12 x from rfl,
    show f1_41 x = f1_2 x * f1_8 x from rfl,
    show f1_40 x = f1_36 x + f1_39 x from rfl,
    show f1_39 x = f1_0 x - f1_38 x from rfl,
    show f1_38 x = f1_37 x * f1_3 x from rfl,
    show f1_37 x = f1_6 x * f1_8 x from rfl,
    show f1_36 x = f1_26 x + f1_35 x from rfl,
    show f1_35 x = f1_27 x * f1_34 x from rfl,
    show f1_34 x = f1_32 x + f1_33 x from rfl,
    show f1_33 x = f1_0 x - f1_14 x from rfl,
    show f1_32 x = f1_31 x + f1_12 x from rfl,
    show f1_31 x = f1_30 x + f1_3 x from rfl,
    show f1_30 x = f1_28 x + f1_29 x from rfl,
    show f1_29 x = f1_0 x - f1_8 x from rfl,
    show f1_28 x = f1_2 x + f1_6 x from rfl,
    show f1_27 x = f1_8 x * f1_14 x from rfl,
    show f1_26 x = f1_16 x + f1_25 x from rfl,
    show f1_25 x = f1_17 x * f1_24 x from rfl,
    show f1_24 x = f1_23 x + f1_14 x from rfl,
    show f1_23 x = f1_21 x + f1_22 x from rfl,
    show f1_22 x = f1_0 x - f1_12 x from rfl,
    show f1_21 x = f1_20 x + f1_3 x from rfl,
    show f1_20 x = f1_19 x + f1_8 x from rfl,
    show f1_19 x = f1_2 x + f1_18 x from rfl,
    show f1_18 x = f1_0 x - f1_6 x from rfl,
    show f1_17 x = f1_6 x * f1_12 x from rfl,
    show f1_16 x = f1_4 x * f1_15 x from rfl,
    show f1_15 x = f1_13 x + f1_14 x from rfl,
    h14,
    show f1_13 x = f1_11 x + f1_12 x from rfl,
    h12,
    show f1_11 x = f1_9 x + f1_10 x from rfl,
    show f1_10 x = f1_0 x - f1_3 x from rfl,
    show f1_9 x = f1_7 x + f1_8 x from rfl,
    h8,
    show f1_7 x = f1_5 x + f1_6 x from rfl,
    h6,
    show f1_5 x = f1_0 x - f1_2 x from rfl,
    show f1_4 x = f1_2 x * f1_3 x from rfl,
    h3,
    h2,
    h1,
    h0]
  unfold targetFun1 delta135x_t11 deltaX
  ring_nf

#print axioms Fcert_eq_target_1

/-! ## Disjunct 2 f-chain (pattern , 55 nodes) -/

noncomputable def f2_0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f2_1 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f2_2 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f2_3 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f2_4 : (Fin 6 → ℝ) → ℝ := fun x => f2_2 x * f2_3 x
noncomputable def f2_5 : (Fin 6 → ℝ) → ℝ := fun x => f2_0 x - f2_2 x
noncomputable def f2_6 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f2_7 : (Fin 6 → ℝ) → ℝ := fun x => f2_5 x + f2_6 x
noncomputable def f2_8 : (Fin 6 → ℝ) → ℝ := fun _ => (((3969 : ℚ) / 625 : ℚ) : ℝ)
noncomputable def f2_9 : (Fin 6 → ℝ) → ℝ := fun x => f2_7 x + f2_8 x
noncomputable def f2_10 : (Fin 6 → ℝ) → ℝ := fun x => f2_0 x - f2_3 x
noncomputable def f2_11 : (Fin 6 → ℝ) → ℝ := fun x => f2_9 x + f2_10 x
noncomputable def f2_12 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f2_13 : (Fin 6 → ℝ) → ℝ := fun x => f2_11 x + f2_12 x
noncomputable def f2_14 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f2_15 : (Fin 6 → ℝ) → ℝ := fun x => f2_13 x + f2_14 x
noncomputable def f2_16 : (Fin 6 → ℝ) → ℝ := fun x => f2_4 x * f2_15 x
noncomputable def f2_17 : (Fin 6 → ℝ) → ℝ := fun x => f2_6 x * f2_12 x
noncomputable def f2_18 : (Fin 6 → ℝ) → ℝ := fun x => f2_0 x - f2_6 x
noncomputable def f2_19 : (Fin 6 → ℝ) → ℝ := fun x => f2_2 x + f2_18 x
noncomputable def f2_20 : (Fin 6 → ℝ) → ℝ := fun x => f2_19 x + f2_8 x
noncomputable def f2_21 : (Fin 6 → ℝ) → ℝ := fun x => f2_20 x + f2_3 x
noncomputable def f2_22 : (Fin 6 → ℝ) → ℝ := fun x => f2_0 x - f2_12 x
noncomputable def f2_23 : (Fin 6 → ℝ) → ℝ := fun x => f2_21 x + f2_22 x
noncomputable def f2_24 : (Fin 6 → ℝ) → ℝ := fun x => f2_23 x + f2_14 x
noncomputable def f2_25 : (Fin 6 → ℝ) → ℝ := fun x => f2_17 x * f2_24 x
noncomputable def f2_26 : (Fin 6 → ℝ) → ℝ := fun x => f2_16 x + f2_25 x
noncomputable def f2_27 : (Fin 6 → ℝ) → ℝ := fun x => f2_8 x * f2_14 x
noncomputable def f2_28 : (Fin 6 → ℝ) → ℝ := fun x => f2_2 x + f2_6 x
noncomputable def f2_29 : (Fin 6 → ℝ) → ℝ := fun x => f2_0 x - f2_8 x
noncomputable def f2_30 : (Fin 6 → ℝ) → ℝ := fun x => f2_28 x + f2_29 x
noncomputable def f2_31 : (Fin 6 → ℝ) → ℝ := fun x => f2_30 x + f2_3 x
noncomputable def f2_32 : (Fin 6 → ℝ) → ℝ := fun x => f2_31 x + f2_12 x
noncomputable def f2_33 : (Fin 6 → ℝ) → ℝ := fun x => f2_0 x - f2_14 x
noncomputable def f2_34 : (Fin 6 → ℝ) → ℝ := fun x => f2_32 x + f2_33 x
noncomputable def f2_35 : (Fin 6 → ℝ) → ℝ := fun x => f2_27 x * f2_34 x
noncomputable def f2_36 : (Fin 6 → ℝ) → ℝ := fun x => f2_26 x + f2_35 x
noncomputable def f2_37 : (Fin 6 → ℝ) → ℝ := fun x => f2_6 x * f2_8 x
noncomputable def f2_38 : (Fin 6 → ℝ) → ℝ := fun x => f2_37 x * f2_3 x
noncomputable def f2_39 : (Fin 6 → ℝ) → ℝ := fun x => f2_0 x - f2_38 x
noncomputable def f2_40 : (Fin 6 → ℝ) → ℝ := fun x => f2_36 x + f2_39 x
noncomputable def f2_41 : (Fin 6 → ℝ) → ℝ := fun x => f2_2 x * f2_8 x
noncomputable def f2_42 : (Fin 6 → ℝ) → ℝ := fun x => f2_41 x * f2_12 x
noncomputable def f2_43 : (Fin 6 → ℝ) → ℝ := fun x => f2_0 x - f2_42 x
noncomputable def f2_44 : (Fin 6 → ℝ) → ℝ := fun x => f2_40 x + f2_43 x
noncomputable def f2_45 : (Fin 6 → ℝ) → ℝ := fun x => f2_2 x * f2_6 x
noncomputable def f2_46 : (Fin 6 → ℝ) → ℝ := fun x => f2_45 x * f2_14 x
noncomputable def f2_47 : (Fin 6 → ℝ) → ℝ := fun x => f2_0 x - f2_46 x
noncomputable def f2_48 : (Fin 6 → ℝ) → ℝ := fun x => f2_44 x + f2_47 x
noncomputable def f2_49 : (Fin 6 → ℝ) → ℝ := fun x => f2_3 x * f2_12 x
noncomputable def f2_50 : (Fin 6 → ℝ) → ℝ := fun x => f2_49 x * f2_14 x
noncomputable def f2_51 : (Fin 6 → ℝ) → ℝ := fun x => f2_0 x - f2_50 x
noncomputable def f2_52 : (Fin 6 → ℝ) → ℝ := fun x => f2_48 x + f2_51 x
noncomputable def f2_53 : (Fin 6 → ℝ) → ℝ := fun x => f2_1 x - f2_52 x
noncomputable def f2_54 : (Fin 6 → ℝ) → ℝ := fun x => f2_0 x - f2_53 x
noncomputable def Fcert2 : (Fin 6 → ℝ) → ℝ := f2_54

theorem Fcert_eq_target_2 : Fcert2 = targetFun2 := by
  funext x
  show f2_54 x = targetFun2 x
  have h14 : f2_14 x = x 5 := rfl
  have h12 : f2_12 x = (((4 : ℝ) / 1) : ℝ) := by norm_num [f2_12]
  have h8 : f2_8 x = (((3969 : ℝ) / 625) : ℝ) := by norm_num [f2_8]
  have h6 : f2_6 x = x 1 := rfl
  have h3 : f2_3 x = (((4 : ℝ) / 1) : ℝ) := by norm_num [f2_3]
  have h2 : f2_2 x = x 0 := rfl
  have h1 : f2_1 x = (0 : ℝ) := by norm_num [f2_1]
  have h0 : f2_0 x = (0 : ℝ) := by norm_num [f2_0]
  rw [show f2_54 x = f2_0 x - f2_53 x from rfl,
    show f2_53 x = f2_1 x - f2_52 x from rfl,
    show f2_52 x = f2_48 x + f2_51 x from rfl,
    show f2_51 x = f2_0 x - f2_50 x from rfl,
    show f2_50 x = f2_49 x * f2_14 x from rfl,
    show f2_49 x = f2_3 x * f2_12 x from rfl,
    show f2_48 x = f2_44 x + f2_47 x from rfl,
    show f2_47 x = f2_0 x - f2_46 x from rfl,
    show f2_46 x = f2_45 x * f2_14 x from rfl,
    show f2_45 x = f2_2 x * f2_6 x from rfl,
    show f2_44 x = f2_40 x + f2_43 x from rfl,
    show f2_43 x = f2_0 x - f2_42 x from rfl,
    show f2_42 x = f2_41 x * f2_12 x from rfl,
    show f2_41 x = f2_2 x * f2_8 x from rfl,
    show f2_40 x = f2_36 x + f2_39 x from rfl,
    show f2_39 x = f2_0 x - f2_38 x from rfl,
    show f2_38 x = f2_37 x * f2_3 x from rfl,
    show f2_37 x = f2_6 x * f2_8 x from rfl,
    show f2_36 x = f2_26 x + f2_35 x from rfl,
    show f2_35 x = f2_27 x * f2_34 x from rfl,
    show f2_34 x = f2_32 x + f2_33 x from rfl,
    show f2_33 x = f2_0 x - f2_14 x from rfl,
    show f2_32 x = f2_31 x + f2_12 x from rfl,
    show f2_31 x = f2_30 x + f2_3 x from rfl,
    show f2_30 x = f2_28 x + f2_29 x from rfl,
    show f2_29 x = f2_0 x - f2_8 x from rfl,
    show f2_28 x = f2_2 x + f2_6 x from rfl,
    show f2_27 x = f2_8 x * f2_14 x from rfl,
    show f2_26 x = f2_16 x + f2_25 x from rfl,
    show f2_25 x = f2_17 x * f2_24 x from rfl,
    show f2_24 x = f2_23 x + f2_14 x from rfl,
    show f2_23 x = f2_21 x + f2_22 x from rfl,
    show f2_22 x = f2_0 x - f2_12 x from rfl,
    show f2_21 x = f2_20 x + f2_3 x from rfl,
    show f2_20 x = f2_19 x + f2_8 x from rfl,
    show f2_19 x = f2_2 x + f2_18 x from rfl,
    show f2_18 x = f2_0 x - f2_6 x from rfl,
    show f2_17 x = f2_6 x * f2_12 x from rfl,
    show f2_16 x = f2_4 x * f2_15 x from rfl,
    show f2_15 x = f2_13 x + f2_14 x from rfl,
    h14,
    show f2_13 x = f2_11 x + f2_12 x from rfl,
    h12,
    show f2_11 x = f2_9 x + f2_10 x from rfl,
    show f2_10 x = f2_0 x - f2_3 x from rfl,
    show f2_9 x = f2_7 x + f2_8 x from rfl,
    h8,
    show f2_7 x = f2_5 x + f2_6 x from rfl,
    h6,
    show f2_5 x = f2_0 x - f2_2 x from rfl,
    show f2_4 x = f2_2 x * f2_3 x from rfl,
    h3,
    h2,
    h1,
    h0]
  unfold targetFun2 delta126x_t11 deltaX
  ring_nf

#print axioms Fcert_eq_target_2

end F1008824382
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
