/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivAlign — lane `tsk-wkguesb-2d-close-w2`
(2026-12-09).  6D derivative-Q certificate: 155-node zero-sqrt zero-atan DAG (Euclidean Schlaefli + Pade [3/2]); mechanical mirror `QexprF`, `preW` proof, and the exact `evalFunW` fold alignment.
Generated whole-file by `emit_aligns.py`; DAG from scout lane
`tsk-wkguesb-2d-mono-scout-w1` (WKGUESB-2D-GO), re-verified leaf-by-leaf
through the packed K2 mirror (330/330, `logs/verify_all_w2.log`).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgKit
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivAlign

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero)
open Kepler.Text.TaylorSecond.NLI6.Wkg2D

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! ## 1. The declarative root: mechanical let-chain mirror of the 155-node DAG -/

noncomputable def QexprF (x : Fin 6 → ℝ) : ℝ :=
  let v0 := x ⟨0, by omega⟩
  let v1 := x ⟨1, by omega⟩
  let v2 := x ⟨2, by omega⟩
  let v3 := x ⟨3, by omega⟩
  let v4 := x ⟨4, by omega⟩
  let v5 := x ⟨5, by omega⟩
  let v6 := v0 * v0
  let v7 := v1 * v1
  let v8 := v2 * v2
  let v9 := v3 * v3
  let v10 := v4 * v4
  let v11 := v5 * v5
  let v12 := (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v13 := v6 + v9
  let v14 := v7 + v10
  let v15 := v8 + v11
  let v16 := v6 * v9
  let v17 := v7 * v10
  let v18 := v8 * v11
  let v19 := v14 + v15
  let v20 := v19 - v13
  let v21 := v13 + v15
  let v22 := v21 - v14
  let v23 := v13 + v14
  let v24 := v23 - v15
  let v25 := v6 * v7
  let v26 := v6 * v8
  let v27 := v6 * v10
  let v28 := v6 * v11
  let v29 := v7 * v8
  let v30 := v7 * v9
  let v31 := v7 * v11
  let v32 := v8 * v9
  let v33 := v8 * v10
  let v34 := v9 * v10
  let v35 := v9 * v11
  let v36 := v10 * v11
  let v37 := v16 * v20
  let v38 := v17 * v22
  let v39 := v37 + v38
  let v40 := v18 * v24
  let v41 := v39 + v40
  let v42 := v29 * v9
  let v43 := v26 * v10
  let v44 := v42 + v43
  let v45 := v25 * v11
  let v46 := v34 * v11
  let v47 := v45 + v46
  let v48 := v44 + v47
  let v49 := v41 - v48
  let v50 := v17 + v18
  let v51 := v16 + v18
  let v52 := v16 + v17
  let v53 := v20 - v6
  let v54 := v9 * v53
  let v55 := v54 + v50
  let v56 := v33 + v31
  let v57 := v55 - v56
  let v58 := v20 - v9
  let v59 := v6 * v58
  let v60 := v59 + v50
  let v61 := v29 + v36
  let v62 := v60 - v61
  let v63 := v22 - v7
  let v64 := v10 * v63
  let v65 := v64 + v51
  let v66 := v32 + v28
  let v67 := v65 - v66
  let v68 := v22 - v10
  let v69 := v7 * v68
  let v70 := v69 + v51
  let v71 := v26 + v35
  let v72 := v70 - v71
  let v73 := v24 - v8
  let v74 := v11 * v73
  let v75 := v74 + v52
  let v76 := v30 + v27
  let v77 := v75 - v76
  let v78 := v24 - v11
  let v79 := v8 * v78
  let v80 := v79 + v52
  let v81 := v25 + v34
  let v82 := v80 - v81
  let v83 := (((((⟨(4 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(4 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v84 := v6 + v7
  let v85 := v84 - v11
  let v86 := v83 * v25
  let v87 := v85 * v85
  let v88 := v86 - v87
  let v89 := v9 + v7
  let v90 := v89 - v8
  let v91 := v83 * v30
  let v92 := v90 * v90
  let v93 := v91 - v92
  let v94 := wVal 0
  let v95 := wVal 1
  let v96 := wVal 2
  let v97 := v0 * v1
  let v98 := v3 * v1
  let v99 := v96 * v0
  let v100 := v95 - v99
  let v101 := v100 * v97
  let v102 := v94 * v6
  let v103 := v101 - v102
  let v104 := v96 * v3
  let v105 := v95 - v104
  let v106 := v105 * v98
  let v107 := v94 * v9
  let v108 := v106 - v107
  let v109 := v1 - v5
  let v110 := v5 * v109
  let v111 := v94 * v110
  let v112 := v1 - v2
  let v113 := v2 * v112
  let v114 := v94 * v113
  let v115 := v4 - v1
  let v116 := v4 * v115
  let v117 := v94 * v116
  let v118 := v103 * v77
  let v119 := v111 * v62
  let v120 := v118 + v119
  let v121 := v114 * v57
  let v122 := v108 * v82
  let v123 := v121 + v122
  let v124 := (((((⟨(1 : Int), 11⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 11⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v125 := v1 * v67
  let v126 := v124 * v125
  let v127 := (v88)⁻¹
  let v128 := (v93)⁻¹
  let v129 := v120 * v127
  let v130 := v123 * v128
  let v131 := v129 + v130
  let v132 := v131 + v117
  let v133 := v12 * v132
  let v134 := v126 + v133
  let v135 := v1 * v49
  let v136 := v72 * v72
  let v137 := v7 * v49
  let v138 := (((((⟨(5 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(5 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v139 := (((((⟨(12 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(12 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v140 := v138 * v136
  let v141 := v139 * v137
  let v142 := v140 + v141
  let v143 := (v72)⁻¹
  let v144 := (v142)⁻¹
  let v145 := (((((⟨(8 : Int), 8⟩ : QR).n : ℚ) / ((((⟨(8 : Int), 8⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v146 := (((((⟨(50 : Int), 8⟩ : QR).n : ℚ) / ((((⟨(50 : Int), 8⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
  let v147 := v135 * v143
  let v148 := v145 * v147
  let v149 := v135 * v72
  let v150 := v149 * v144
  let v151 := v146 * v150
  let v152 := v148 + v151
  let v153 := v96 * v152
  let v154 := v134 - v153
  v154

/-! ## 2. The shared DAG template -/

def nodesW : List (NNode 6) := [
  ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 1, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 2, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 3, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 4, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 5, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 8, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 14, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 19, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 13, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 21, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 13, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 23, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 8, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 8, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 9, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 10, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 16, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 17, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 37, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 18, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 39, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 29, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 26, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 42, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 25, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 34, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 45, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 44, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 41, 48, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 17, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 16, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 16, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 20, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 9, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 54, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 33, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 55, 56, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 20, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 6, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 59, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 29, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 60, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 22, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 10, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 64, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 32, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 65, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 22, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 69, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 26, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 70, 71, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 24, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 11, 73, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 74, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 30, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 75, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 24, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 8, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 79, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 25, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 80, 81, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 6, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 84, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 83, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 85, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 86, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 9, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 89, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 83, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 90, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 91, 92, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, (litW 0)⟩,
  ⟨7, 1, 0, dZero, dZero, dZero, dZero, 0, 0, (litW 1)⟩,
  ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, (litW 2)⟩,
  ⟨4, 0, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 3, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 96, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 95, 99, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 100, 97, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 94, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 101, 102, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 96, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 95, 104, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 105, 98, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 94, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 106, 107, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 1, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 5, 109, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 94, 110, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 1, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 2, 112, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 94, 113, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 4, 1, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 4, 115, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 94, 116, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 103, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 111, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 118, 119, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 114, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 108, 82, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 121, 122, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(1 : Int), 11⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 1, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 124, 125, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨5, 88, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨5, 93, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 120, 127, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 123, 128, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 129, 130, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 131, 117, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 12, 132, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 126, 133, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 1, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 72, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 7, 49, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(5 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(12 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 138, 136, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 139, 137, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 140, 141, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨5, 72, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨5, 142, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(8 : Int), 8⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨0, 0, 0, ⟨(50 : Int), 8⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 135, 143, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 145, 147, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 135, 72, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 149, 144, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 146, 150, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨2, 148, 151, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨4, 96, 152, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ⟨3, 134, 153, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
]

theorem nodesW_preW : nodesW.all preW = true := by decide +kernel

/-! ## 3. Positional function fold -/

private noncomputable def fW0 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨0, by omega⟩
private noncomputable def fW1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨1, by omega⟩
private noncomputable def fW2 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨2, by omega⟩
private noncomputable def fW3 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨3, by omega⟩
private noncomputable def fW4 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨4, by omega⟩
private noncomputable def fW5 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨5, by omega⟩
private noncomputable def fW6 : (Fin 6 → ℝ) → ℝ := fun x => fW0 x * fW0 x
private noncomputable def fW7 : (Fin 6 → ℝ) → ℝ := fun x => fW1 x * fW1 x
private noncomputable def fW8 : (Fin 6 → ℝ) → ℝ := fun x => fW2 x * fW2 x
private noncomputable def fW9 : (Fin 6 → ℝ) → ℝ := fun x => fW3 x * fW3 x
private noncomputable def fW10 : (Fin 6 → ℝ) → ℝ := fun x => fW4 x * fW4 x
private noncomputable def fW11 : (Fin 6 → ℝ) → ℝ := fun x => fW5 x * fW5 x
private noncomputable def fW12 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW13 : (Fin 6 → ℝ) → ℝ := fun x => fW6 x + fW9 x
private noncomputable def fW14 : (Fin 6 → ℝ) → ℝ := fun x => fW7 x + fW10 x
private noncomputable def fW15 : (Fin 6 → ℝ) → ℝ := fun x => fW8 x + fW11 x
private noncomputable def fW16 : (Fin 6 → ℝ) → ℝ := fun x => fW6 x * fW9 x
private noncomputable def fW17 : (Fin 6 → ℝ) → ℝ := fun x => fW7 x * fW10 x
private noncomputable def fW18 : (Fin 6 → ℝ) → ℝ := fun x => fW8 x * fW11 x
private noncomputable def fW19 : (Fin 6 → ℝ) → ℝ := fun x => fW14 x + fW15 x
private noncomputable def fW20 : (Fin 6 → ℝ) → ℝ := fun x => fW19 x - fW13 x
private noncomputable def fW21 : (Fin 6 → ℝ) → ℝ := fun x => fW13 x + fW15 x
private noncomputable def fW22 : (Fin 6 → ℝ) → ℝ := fun x => fW21 x - fW14 x
private noncomputable def fW23 : (Fin 6 → ℝ) → ℝ := fun x => fW13 x + fW14 x
private noncomputable def fW24 : (Fin 6 → ℝ) → ℝ := fun x => fW23 x - fW15 x
private noncomputable def fW25 : (Fin 6 → ℝ) → ℝ := fun x => fW6 x * fW7 x
private noncomputable def fW26 : (Fin 6 → ℝ) → ℝ := fun x => fW6 x * fW8 x
private noncomputable def fW27 : (Fin 6 → ℝ) → ℝ := fun x => fW6 x * fW10 x
private noncomputable def fW28 : (Fin 6 → ℝ) → ℝ := fun x => fW6 x * fW11 x
private noncomputable def fW29 : (Fin 6 → ℝ) → ℝ := fun x => fW7 x * fW8 x
private noncomputable def fW30 : (Fin 6 → ℝ) → ℝ := fun x => fW7 x * fW9 x
private noncomputable def fW31 : (Fin 6 → ℝ) → ℝ := fun x => fW7 x * fW11 x
private noncomputable def fW32 : (Fin 6 → ℝ) → ℝ := fun x => fW8 x * fW9 x
private noncomputable def fW33 : (Fin 6 → ℝ) → ℝ := fun x => fW8 x * fW10 x
private noncomputable def fW34 : (Fin 6 → ℝ) → ℝ := fun x => fW9 x * fW10 x
private noncomputable def fW35 : (Fin 6 → ℝ) → ℝ := fun x => fW9 x * fW11 x
private noncomputable def fW36 : (Fin 6 → ℝ) → ℝ := fun x => fW10 x * fW11 x
private noncomputable def fW37 : (Fin 6 → ℝ) → ℝ := fun x => fW16 x * fW20 x
private noncomputable def fW38 : (Fin 6 → ℝ) → ℝ := fun x => fW17 x * fW22 x
private noncomputable def fW39 : (Fin 6 → ℝ) → ℝ := fun x => fW37 x + fW38 x
private noncomputable def fW40 : (Fin 6 → ℝ) → ℝ := fun x => fW18 x * fW24 x
private noncomputable def fW41 : (Fin 6 → ℝ) → ℝ := fun x => fW39 x + fW40 x
private noncomputable def fW42 : (Fin 6 → ℝ) → ℝ := fun x => fW29 x * fW9 x
private noncomputable def fW43 : (Fin 6 → ℝ) → ℝ := fun x => fW26 x * fW10 x
private noncomputable def fW44 : (Fin 6 → ℝ) → ℝ := fun x => fW42 x + fW43 x
private noncomputable def fW45 : (Fin 6 → ℝ) → ℝ := fun x => fW25 x * fW11 x
private noncomputable def fW46 : (Fin 6 → ℝ) → ℝ := fun x => fW34 x * fW11 x
private noncomputable def fW47 : (Fin 6 → ℝ) → ℝ := fun x => fW45 x + fW46 x
private noncomputable def fW48 : (Fin 6 → ℝ) → ℝ := fun x => fW44 x + fW47 x
private noncomputable def fW49 : (Fin 6 → ℝ) → ℝ := fun x => fW41 x - fW48 x
private noncomputable def fW50 : (Fin 6 → ℝ) → ℝ := fun x => fW17 x + fW18 x
private noncomputable def fW51 : (Fin 6 → ℝ) → ℝ := fun x => fW16 x + fW18 x
private noncomputable def fW52 : (Fin 6 → ℝ) → ℝ := fun x => fW16 x + fW17 x
private noncomputable def fW53 : (Fin 6 → ℝ) → ℝ := fun x => fW20 x - fW6 x
private noncomputable def fW54 : (Fin 6 → ℝ) → ℝ := fun x => fW9 x * fW53 x
private noncomputable def fW55 : (Fin 6 → ℝ) → ℝ := fun x => fW54 x + fW50 x
private noncomputable def fW56 : (Fin 6 → ℝ) → ℝ := fun x => fW33 x + fW31 x
private noncomputable def fW57 : (Fin 6 → ℝ) → ℝ := fun x => fW55 x - fW56 x
private noncomputable def fW58 : (Fin 6 → ℝ) → ℝ := fun x => fW20 x - fW9 x
private noncomputable def fW59 : (Fin 6 → ℝ) → ℝ := fun x => fW6 x * fW58 x
private noncomputable def fW60 : (Fin 6 → ℝ) → ℝ := fun x => fW59 x + fW50 x
private noncomputable def fW61 : (Fin 6 → ℝ) → ℝ := fun x => fW29 x + fW36 x
private noncomputable def fW62 : (Fin 6 → ℝ) → ℝ := fun x => fW60 x - fW61 x
private noncomputable def fW63 : (Fin 6 → ℝ) → ℝ := fun x => fW22 x - fW7 x
private noncomputable def fW64 : (Fin 6 → ℝ) → ℝ := fun x => fW10 x * fW63 x
private noncomputable def fW65 : (Fin 6 → ℝ) → ℝ := fun x => fW64 x + fW51 x
private noncomputable def fW66 : (Fin 6 → ℝ) → ℝ := fun x => fW32 x + fW28 x
private noncomputable def fW67 : (Fin 6 → ℝ) → ℝ := fun x => fW65 x - fW66 x
private noncomputable def fW68 : (Fin 6 → ℝ) → ℝ := fun x => fW22 x - fW10 x
private noncomputable def fW69 : (Fin 6 → ℝ) → ℝ := fun x => fW7 x * fW68 x
private noncomputable def fW70 : (Fin 6 → ℝ) → ℝ := fun x => fW69 x + fW51 x
private noncomputable def fW71 : (Fin 6 → ℝ) → ℝ := fun x => fW26 x + fW35 x
private noncomputable def fW72 : (Fin 6 → ℝ) → ℝ := fun x => fW70 x - fW71 x
private noncomputable def fW73 : (Fin 6 → ℝ) → ℝ := fun x => fW24 x - fW8 x
private noncomputable def fW74 : (Fin 6 → ℝ) → ℝ := fun x => fW11 x * fW73 x
private noncomputable def fW75 : (Fin 6 → ℝ) → ℝ := fun x => fW74 x + fW52 x
private noncomputable def fW76 : (Fin 6 → ℝ) → ℝ := fun x => fW30 x + fW27 x
private noncomputable def fW77 : (Fin 6 → ℝ) → ℝ := fun x => fW75 x - fW76 x
private noncomputable def fW78 : (Fin 6 → ℝ) → ℝ := fun x => fW24 x - fW11 x
private noncomputable def fW79 : (Fin 6 → ℝ) → ℝ := fun x => fW8 x * fW78 x
private noncomputable def fW80 : (Fin 6 → ℝ) → ℝ := fun x => fW79 x + fW52 x
private noncomputable def fW81 : (Fin 6 → ℝ) → ℝ := fun x => fW25 x + fW34 x
private noncomputable def fW82 : (Fin 6 → ℝ) → ℝ := fun x => fW80 x - fW81 x
private noncomputable def fW83 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(4 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(4 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW84 : (Fin 6 → ℝ) → ℝ := fun x => fW6 x + fW7 x
private noncomputable def fW85 : (Fin 6 → ℝ) → ℝ := fun x => fW84 x - fW11 x
private noncomputable def fW86 : (Fin 6 → ℝ) → ℝ := fun x => fW83 x * fW25 x
private noncomputable def fW87 : (Fin 6 → ℝ) → ℝ := fun x => fW85 x * fW85 x
private noncomputable def fW88 : (Fin 6 → ℝ) → ℝ := fun x => fW86 x - fW87 x
private noncomputable def fW89 : (Fin 6 → ℝ) → ℝ := fun x => fW9 x + fW7 x
private noncomputable def fW90 : (Fin 6 → ℝ) → ℝ := fun x => fW89 x - fW8 x
private noncomputable def fW91 : (Fin 6 → ℝ) → ℝ := fun x => fW83 x * fW30 x
private noncomputable def fW92 : (Fin 6 → ℝ) → ℝ := fun x => fW90 x * fW90 x
private noncomputable def fW93 : (Fin 6 → ℝ) → ℝ := fun x => fW91 x - fW92 x
private noncomputable def fW94 : (Fin 6 → ℝ) → ℝ := fun _ => wVal 0
private noncomputable def fW95 : (Fin 6 → ℝ) → ℝ := fun _ => wVal 1
private noncomputable def fW96 : (Fin 6 → ℝ) → ℝ := fun _ => wVal 2
private noncomputable def fW97 : (Fin 6 → ℝ) → ℝ := fun x => fW0 x * fW1 x
private noncomputable def fW98 : (Fin 6 → ℝ) → ℝ := fun x => fW3 x * fW1 x
private noncomputable def fW99 : (Fin 6 → ℝ) → ℝ := fun x => fW96 x * fW0 x
private noncomputable def fW100 : (Fin 6 → ℝ) → ℝ := fun x => fW95 x - fW99 x
private noncomputable def fW101 : (Fin 6 → ℝ) → ℝ := fun x => fW100 x * fW97 x
private noncomputable def fW102 : (Fin 6 → ℝ) → ℝ := fun x => fW94 x * fW6 x
private noncomputable def fW103 : (Fin 6 → ℝ) → ℝ := fun x => fW101 x - fW102 x
private noncomputable def fW104 : (Fin 6 → ℝ) → ℝ := fun x => fW96 x * fW3 x
private noncomputable def fW105 : (Fin 6 → ℝ) → ℝ := fun x => fW95 x - fW104 x
private noncomputable def fW106 : (Fin 6 → ℝ) → ℝ := fun x => fW105 x * fW98 x
private noncomputable def fW107 : (Fin 6 → ℝ) → ℝ := fun x => fW94 x * fW9 x
private noncomputable def fW108 : (Fin 6 → ℝ) → ℝ := fun x => fW106 x - fW107 x
private noncomputable def fW109 : (Fin 6 → ℝ) → ℝ := fun x => fW1 x - fW5 x
private noncomputable def fW110 : (Fin 6 → ℝ) → ℝ := fun x => fW5 x * fW109 x
private noncomputable def fW111 : (Fin 6 → ℝ) → ℝ := fun x => fW94 x * fW110 x
private noncomputable def fW112 : (Fin 6 → ℝ) → ℝ := fun x => fW1 x - fW2 x
private noncomputable def fW113 : (Fin 6 → ℝ) → ℝ := fun x => fW2 x * fW112 x
private noncomputable def fW114 : (Fin 6 → ℝ) → ℝ := fun x => fW94 x * fW113 x
private noncomputable def fW115 : (Fin 6 → ℝ) → ℝ := fun x => fW4 x - fW1 x
private noncomputable def fW116 : (Fin 6 → ℝ) → ℝ := fun x => fW4 x * fW115 x
private noncomputable def fW117 : (Fin 6 → ℝ) → ℝ := fun x => fW94 x * fW116 x
private noncomputable def fW118 : (Fin 6 → ℝ) → ℝ := fun x => fW103 x * fW77 x
private noncomputable def fW119 : (Fin 6 → ℝ) → ℝ := fun x => fW111 x * fW62 x
private noncomputable def fW120 : (Fin 6 → ℝ) → ℝ := fun x => fW118 x + fW119 x
private noncomputable def fW121 : (Fin 6 → ℝ) → ℝ := fun x => fW114 x * fW57 x
private noncomputable def fW122 : (Fin 6 → ℝ) → ℝ := fun x => fW108 x * fW82 x
private noncomputable def fW123 : (Fin 6 → ℝ) → ℝ := fun x => fW121 x + fW122 x
private noncomputable def fW124 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(1 : Int), 11⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 11⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW125 : (Fin 6 → ℝ) → ℝ := fun x => fW1 x * fW67 x
private noncomputable def fW126 : (Fin 6 → ℝ) → ℝ := fun x => fW124 x * fW125 x
private noncomputable def fW127 : (Fin 6 → ℝ) → ℝ := fun x => (fW88 x)⁻¹
private noncomputable def fW128 : (Fin 6 → ℝ) → ℝ := fun x => (fW93 x)⁻¹
private noncomputable def fW129 : (Fin 6 → ℝ) → ℝ := fun x => fW120 x * fW127 x
private noncomputable def fW130 : (Fin 6 → ℝ) → ℝ := fun x => fW123 x * fW128 x
private noncomputable def fW131 : (Fin 6 → ℝ) → ℝ := fun x => fW129 x + fW130 x
private noncomputable def fW132 : (Fin 6 → ℝ) → ℝ := fun x => fW131 x + fW117 x
private noncomputable def fW133 : (Fin 6 → ℝ) → ℝ := fun x => fW12 x * fW132 x
private noncomputable def fW134 : (Fin 6 → ℝ) → ℝ := fun x => fW126 x + fW133 x
private noncomputable def fW135 : (Fin 6 → ℝ) → ℝ := fun x => fW1 x * fW49 x
private noncomputable def fW136 : (Fin 6 → ℝ) → ℝ := fun x => fW72 x * fW72 x
private noncomputable def fW137 : (Fin 6 → ℝ) → ℝ := fun x => fW7 x * fW49 x
private noncomputable def fW138 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(5 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(5 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW139 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(12 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(12 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW140 : (Fin 6 → ℝ) → ℝ := fun x => fW138 x * fW136 x
private noncomputable def fW141 : (Fin 6 → ℝ) → ℝ := fun x => fW139 x * fW137 x
private noncomputable def fW142 : (Fin 6 → ℝ) → ℝ := fun x => fW140 x + fW141 x
private noncomputable def fW143 : (Fin 6 → ℝ) → ℝ := fun x => (fW72 x)⁻¹
private noncomputable def fW144 : (Fin 6 → ℝ) → ℝ := fun x => (fW142 x)⁻¹
private noncomputable def fW145 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(8 : Int), 8⟩ : QR).n : ℚ) / ((((⟨(8 : Int), 8⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW146 : (Fin 6 → ℝ) → ℝ := fun _ => (((((⟨(50 : Int), 8⟩ : QR).n : ℚ) / ((((⟨(50 : Int), 8⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ))
private noncomputable def fW147 : (Fin 6 → ℝ) → ℝ := fun x => fW135 x * fW143 x
private noncomputable def fW148 : (Fin 6 → ℝ) → ℝ := fun x => fW145 x * fW147 x
private noncomputable def fW149 : (Fin 6 → ℝ) → ℝ := fun x => fW135 x * fW72 x
private noncomputable def fW150 : (Fin 6 → ℝ) → ℝ := fun x => fW149 x * fW144 x
private noncomputable def fW151 : (Fin 6 → ℝ) → ℝ := fun x => fW146 x * fW150 x
private noncomputable def fW152 : (Fin 6 → ℝ) → ℝ := fun x => fW148 x + fW151 x
private noncomputable def fW153 : (Fin 6 → ℝ) → ℝ := fun x => fW96 x * fW152 x
private noncomputable def fW154 : (Fin 6 → ℝ) → ℝ := fun x => fW134 x - fW153 x

private theorem fold_step {acc : List ((Fin 6 → ℝ) → ℝ)} {nd : NNode 6}
    {rest : List (NNode 6)} {f : (Fin 6 → ℝ) → ℝ}
    {out : Option (List ((Fin 6 → ℝ) → ℝ))}
    (h1 : evalFunW acc nd = some f) (h2 : Fold evalFunW rest (f :: acc) = out) :
    Fold evalFunW (nd :: rest) acc = out := by simp only [Fold, h1, h2]

private theorem fold_nodesW_raw : Fold evalFunW nodesW [] =
    some (fW154 :: [fW153, fW152, fW151, fW150, fW149, fW148, fW147, fW146, fW145, fW144, fW143, fW142, fW141, fW140, fW139, fW138, fW137, fW136, fW135, fW134, fW133, fW132, fW131, fW130, fW129, fW128, fW127, fW126, fW125, fW124, fW123, fW122, fW121, fW120, fW119, fW118, fW117, fW116, fW115, fW114, fW113, fW112, fW111, fW110, fW109, fW108, fW107, fW106, fW105, fW104, fW103, fW102, fW101, fW100, fW99, fW98, fW97, fW96, fW95, fW94, fW93, fW92, fW91, fW90, fW89, fW88, fW87, fW86, fW85, fW84, fW83, fW82, fW81, fW80, fW79, fW78, fW77, fW76, fW75, fW74, fW73, fW72, fW71, fW70, fW69, fW68, fW67, fW66, fW65, fW64, fW63, fW62, fW61, fW60, fW59, fW58, fW57, fW56, fW55, fW54, fW53, fW52, fW51, fW50, fW49, fW48, fW47, fW46, fW45, fW44, fW43, fW42, fW41, fW40, fW39, fW38, fW37, fW36, fW35, fW34, fW33, fW32, fW31, fW30, fW29, fW28, fW27, fW26, fW25, fW24, fW23, fW22, fW21, fW20, fW19, fW18, fW17, fW16, fW15, fW14, fW13, fW12, fW11, fW10, fW9, fW8, fW7, fW6, fW5, fW4, fW3, fW2, fW1, fW0]) := by
  dsimp only [nodesW, List.cons_append, List.nil_append]
  refine fold_step (f := fW0) rfl ?_
  refine fold_step (f := fW1) rfl ?_
  refine fold_step (f := fW2) rfl ?_
  refine fold_step (f := fW3) rfl ?_
  refine fold_step (f := fW4) rfl ?_
  refine fold_step (f := fW5) rfl ?_
  refine fold_step (f := fW6) rfl ?_
  refine fold_step (f := fW7) rfl ?_
  refine fold_step (f := fW8) rfl ?_
  refine fold_step (f := fW9) rfl ?_
  refine fold_step (f := fW10) rfl ?_
  refine fold_step (f := fW11) rfl ?_
  refine fold_step (f := fW12) rfl ?_
  refine fold_step (f := fW13) rfl ?_
  refine fold_step (f := fW14) rfl ?_
  refine fold_step (f := fW15) rfl ?_
  refine fold_step (f := fW16) rfl ?_
  refine fold_step (f := fW17) rfl ?_
  refine fold_step (f := fW18) rfl ?_
  refine fold_step (f := fW19) rfl ?_
  refine fold_step (f := fW20) rfl ?_
  refine fold_step (f := fW21) rfl ?_
  refine fold_step (f := fW22) rfl ?_
  refine fold_step (f := fW23) rfl ?_
  refine fold_step (f := fW24) rfl ?_
  refine fold_step (f := fW25) rfl ?_
  refine fold_step (f := fW26) rfl ?_
  refine fold_step (f := fW27) rfl ?_
  refine fold_step (f := fW28) rfl ?_
  refine fold_step (f := fW29) rfl ?_
  refine fold_step (f := fW30) rfl ?_
  refine fold_step (f := fW31) rfl ?_
  refine fold_step (f := fW32) rfl ?_
  refine fold_step (f := fW33) rfl ?_
  refine fold_step (f := fW34) rfl ?_
  refine fold_step (f := fW35) rfl ?_
  refine fold_step (f := fW36) rfl ?_
  refine fold_step (f := fW37) rfl ?_
  refine fold_step (f := fW38) rfl ?_
  refine fold_step (f := fW39) rfl ?_
  refine fold_step (f := fW40) rfl ?_
  refine fold_step (f := fW41) rfl ?_
  refine fold_step (f := fW42) rfl ?_
  refine fold_step (f := fW43) rfl ?_
  refine fold_step (f := fW44) rfl ?_
  refine fold_step (f := fW45) rfl ?_
  refine fold_step (f := fW46) rfl ?_
  refine fold_step (f := fW47) rfl ?_
  refine fold_step (f := fW48) rfl ?_
  refine fold_step (f := fW49) rfl ?_
  refine fold_step (f := fW50) rfl ?_
  refine fold_step (f := fW51) rfl ?_
  refine fold_step (f := fW52) rfl ?_
  refine fold_step (f := fW53) rfl ?_
  refine fold_step (f := fW54) rfl ?_
  refine fold_step (f := fW55) rfl ?_
  refine fold_step (f := fW56) rfl ?_
  refine fold_step (f := fW57) rfl ?_
  refine fold_step (f := fW58) rfl ?_
  refine fold_step (f := fW59) rfl ?_
  refine fold_step (f := fW60) rfl ?_
  refine fold_step (f := fW61) rfl ?_
  refine fold_step (f := fW62) rfl ?_
  refine fold_step (f := fW63) rfl ?_
  refine fold_step (f := fW64) rfl ?_
  refine fold_step (f := fW65) rfl ?_
  refine fold_step (f := fW66) rfl ?_
  refine fold_step (f := fW67) rfl ?_
  refine fold_step (f := fW68) rfl ?_
  refine fold_step (f := fW69) rfl ?_
  refine fold_step (f := fW70) rfl ?_
  refine fold_step (f := fW71) rfl ?_
  refine fold_step (f := fW72) rfl ?_
  refine fold_step (f := fW73) rfl ?_
  refine fold_step (f := fW74) rfl ?_
  refine fold_step (f := fW75) rfl ?_
  refine fold_step (f := fW76) rfl ?_
  refine fold_step (f := fW77) rfl ?_
  refine fold_step (f := fW78) rfl ?_
  refine fold_step (f := fW79) rfl ?_
  refine fold_step (f := fW80) rfl ?_
  refine fold_step (f := fW81) rfl ?_
  refine fold_step (f := fW82) rfl ?_
  refine fold_step (f := fW83) rfl ?_
  refine fold_step (f := fW84) rfl ?_
  refine fold_step (f := fW85) rfl ?_
  refine fold_step (f := fW86) rfl ?_
  refine fold_step (f := fW87) rfl ?_
  refine fold_step (f := fW88) rfl ?_
  refine fold_step (f := fW89) rfl ?_
  refine fold_step (f := fW90) rfl ?_
  refine fold_step (f := fW91) rfl ?_
  refine fold_step (f := fW92) rfl ?_
  refine fold_step (f := fW93) rfl ?_
  refine fold_step (f := fW94) rfl ?_
  refine fold_step (f := fW95) rfl ?_
  refine fold_step (f := fW96) rfl ?_
  refine fold_step (f := fW97) rfl ?_
  refine fold_step (f := fW98) rfl ?_
  refine fold_step (f := fW99) rfl ?_
  refine fold_step (f := fW100) rfl ?_
  refine fold_step (f := fW101) rfl ?_
  refine fold_step (f := fW102) rfl ?_
  refine fold_step (f := fW103) rfl ?_
  refine fold_step (f := fW104) rfl ?_
  refine fold_step (f := fW105) rfl ?_
  refine fold_step (f := fW106) rfl ?_
  refine fold_step (f := fW107) rfl ?_
  refine fold_step (f := fW108) rfl ?_
  refine fold_step (f := fW109) rfl ?_
  refine fold_step (f := fW110) rfl ?_
  refine fold_step (f := fW111) rfl ?_
  refine fold_step (f := fW112) rfl ?_
  refine fold_step (f := fW113) rfl ?_
  refine fold_step (f := fW114) rfl ?_
  refine fold_step (f := fW115) rfl ?_
  refine fold_step (f := fW116) rfl ?_
  refine fold_step (f := fW117) rfl ?_
  refine fold_step (f := fW118) rfl ?_
  refine fold_step (f := fW119) rfl ?_
  refine fold_step (f := fW120) rfl ?_
  refine fold_step (f := fW121) rfl ?_
  refine fold_step (f := fW122) rfl ?_
  refine fold_step (f := fW123) rfl ?_
  refine fold_step (f := fW124) rfl ?_
  refine fold_step (f := fW125) rfl ?_
  refine fold_step (f := fW126) rfl ?_
  refine fold_step (f := fW127) rfl ?_
  refine fold_step (f := fW128) rfl ?_
  refine fold_step (f := fW129) rfl ?_
  refine fold_step (f := fW130) rfl ?_
  refine fold_step (f := fW131) rfl ?_
  refine fold_step (f := fW132) rfl ?_
  refine fold_step (f := fW133) rfl ?_
  refine fold_step (f := fW134) rfl ?_
  refine fold_step (f := fW135) rfl ?_
  refine fold_step (f := fW136) rfl ?_
  refine fold_step (f := fW137) rfl ?_
  refine fold_step (f := fW138) rfl ?_
  refine fold_step (f := fW139) rfl ?_
  refine fold_step (f := fW140) rfl ?_
  refine fold_step (f := fW141) rfl ?_
  refine fold_step (f := fW142) rfl ?_
  refine fold_step (f := fW143) rfl ?_
  refine fold_step (f := fW144) rfl ?_
  refine fold_step (f := fW145) rfl ?_
  refine fold_step (f := fW146) rfl ?_
  refine fold_step (f := fW147) rfl ?_
  refine fold_step (f := fW148) rfl ?_
  refine fold_step (f := fW149) rfl ?_
  refine fold_step (f := fW150) rfl ?_
  refine fold_step (f := fW151) rfl ?_
  refine fold_step (f := fW152) rfl ?_
  refine fold_step (f := fW153) rfl ?_
  refine fold_step (f := fW154) rfl ?_
  rfl

private theorem fW_root_eq : fW154 = QexprF := by
  funext x
  simp only [QexprF, fW154, fW153, fW152, fW151, fW150, fW149, fW148, fW147, fW146, fW145, fW144, fW143, fW142, fW141, fW140, fW139, fW138, fW137, fW136, fW135, fW134, fW133, fW132, fW131, fW130, fW129, fW128, fW127, fW126, fW125, fW124, fW123, fW122, fW121, fW120, fW119, fW118, fW117, fW116, fW115, fW114, fW113, fW112, fW111, fW110, fW109, fW108, fW107, fW106, fW105, fW104, fW103, fW102, fW101, fW100, fW99, fW98, fW97, fW96, fW95, fW94, fW93, fW92, fW91, fW90, fW89, fW88, fW87, fW86, fW85, fW84, fW83, fW82, fW81, fW80, fW79, fW78, fW77, fW76, fW75, fW74, fW73, fW72, fW71, fW70, fW69, fW68, fW67, fW66, fW65, fW64, fW63, fW62, fW61, fW60, fW59, fW58, fW57, fW56, fW55, fW54, fW53, fW52, fW51, fW50, fW49, fW48, fW47, fW46, fW45, fW44, fW43, fW42, fW41, fW40, fW39, fW38, fW37, fW36, fW35, fW34, fW33, fW32, fW31, fW30, fW29, fW28, fW27, fW26, fW25, fW24, fW23, fW22, fW21, fW20, fW19, fW18, fW17, fW16, fW15, fW14, fW13, fW12, fW11, fW10, fW9, fW8, fW7, fW6, fW5, fW4, fW3, fW2, fW1, fW0]

theorem fold_nodesW : ∃ fs, Fold evalFunW nodesW [] = some (QexprF :: fs) := by
  rw [← fW_root_eq]
  exact ⟨_, fold_nodesW_raw⟩

#print axioms fold_nodesW

end Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivAlign
