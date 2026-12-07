/-
P2RT49 — lane `t11-222-land-w1` (2026-12-06).

Cell 49: 33 leaves (main:33).
Per-leaf disjunct dispatch + the cell cover through `CT755Cell49.coverTree`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.DeltaXTaylor
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Disj
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB179
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB180
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2LmainB181

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755
namespace RT755Cell49

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero toQ_lt toQ_dZero)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- Every cell leaf box has a strictly positive lower corner. -/
theorem leafLo_pos (j : Fin 33) (i : Fin 6) :
    (0 : ℚ) < ((CT755Cell49.leafLo j i).toQ) := by
  have h : (dZero.lt (CT755Cell49.leafLo j i)) = true := by
    revert j i
    decide +kernel
  have h2 := (toQ_lt dZero (CT755Cell49.leafLo j i)).mp h
  rwa [toQ_dZero] at h2

/-- Leaf 8076 (main, cell 49 pos 0): `deltaX > 0` on the leaf box. -/
theorem dxp_8076 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨0, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨0, by decide⟩ i)
      (CT755Cell49.leafHi ⟨0, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨0, by decide⟩ i)
      (CT755Cell49.leafHi ⟨0, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8077 (main, cell 49 pos 1): `deltaX > 0` on the leaf box. -/
theorem dxp_8077 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨1, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨1, by decide⟩ i)
      (CT755Cell49.leafHi ⟨1, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨1, by decide⟩ i)
      (CT755Cell49.leafHi ⟨1, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8078 (main, cell 49 pos 2): `deltaX > 0` on the leaf box. -/
theorem dxp_8078 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨2, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨2, by decide⟩ i)
      (CT755Cell49.leafHi ⟨2, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨2, by decide⟩ i)
      (CT755Cell49.leafHi ⟨2, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8079 (main, cell 49 pos 3): `deltaX > 0` on the leaf box. -/
theorem dxp_8079 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨3, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨3, by decide⟩ i)
      (CT755Cell49.leafHi ⟨3, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨3, by decide⟩ i)
      (CT755Cell49.leafHi ⟨3, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8080 (main, cell 49 pos 4): `deltaX > 0` on the leaf box. -/
theorem dxp_8080 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨4, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨4, by decide⟩ i)
      (CT755Cell49.leafHi ⟨4, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨4, by decide⟩ i)
      (CT755Cell49.leafHi ⟨4, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8081 (main, cell 49 pos 5): `deltaX > 0` on the leaf box. -/
theorem dxp_8081 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨5, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨5, by decide⟩ i)
      (CT755Cell49.leafHi ⟨5, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨5, by decide⟩ i)
      (CT755Cell49.leafHi ⟨5, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8082 (main, cell 49 pos 6): `deltaX > 0` on the leaf box. -/
theorem dxp_8082 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨6, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨6, by decide⟩ i)
      (CT755Cell49.leafHi ⟨6, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨6, by decide⟩ i)
      (CT755Cell49.leafHi ⟨6, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8083 (main, cell 49 pos 7): `deltaX > 0` on the leaf box. -/
theorem dxp_8083 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨7, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨7, by decide⟩ i)
      (CT755Cell49.leafHi ⟨7, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨7, by decide⟩ i)
      (CT755Cell49.leafHi ⟨7, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8084 (main, cell 49 pos 8): `deltaX > 0` on the leaf box. -/
theorem dxp_8084 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨8, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨8, by decide⟩ i)
      (CT755Cell49.leafHi ⟨8, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨8, by decide⟩ i)
      (CT755Cell49.leafHi ⟨8, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8085 (main, cell 49 pos 9): `deltaX > 0` on the leaf box. -/
theorem dxp_8085 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨9, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨9, by decide⟩ i)
      (CT755Cell49.leafHi ⟨9, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨9, by decide⟩ i)
      (CT755Cell49.leafHi ⟨9, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8086 (main, cell 49 pos 10): `deltaX > 0` on the leaf box. -/
theorem dxp_8086 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨10, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨10, by decide⟩ i)
      (CT755Cell49.leafHi ⟨10, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨10, by decide⟩ i)
      (CT755Cell49.leafHi ⟨10, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8087 (main, cell 49 pos 11): `deltaX > 0` on the leaf box. -/
theorem dxp_8087 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨11, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨11, by decide⟩ i)
      (CT755Cell49.leafHi ⟨11, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨11, by decide⟩ i)
      (CT755Cell49.leafHi ⟨11, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8088 (main, cell 49 pos 12): `deltaX > 0` on the leaf box. -/
theorem dxp_8088 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨12, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨12, by decide⟩ i)
      (CT755Cell49.leafHi ⟨12, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨12, by decide⟩ i)
      (CT755Cell49.leafHi ⟨12, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8089 (main, cell 49 pos 13): `deltaX > 0` on the leaf box. -/
theorem dxp_8089 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨13, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨13, by decide⟩ i)
      (CT755Cell49.leafHi ⟨13, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨13, by decide⟩ i)
      (CT755Cell49.leafHi ⟨13, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8090 (main, cell 49 pos 14): `deltaX > 0` on the leaf box. -/
theorem dxp_8090 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨14, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨14, by decide⟩ i)
      (CT755Cell49.leafHi ⟨14, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨14, by decide⟩ i)
      (CT755Cell49.leafHi ⟨14, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8091 (main, cell 49 pos 15): `deltaX > 0` on the leaf box. -/
theorem dxp_8091 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨15, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨15, by decide⟩ i)
      (CT755Cell49.leafHi ⟨15, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨15, by decide⟩ i)
      (CT755Cell49.leafHi ⟨15, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8092 (main, cell 49 pos 16): `deltaX > 0` on the leaf box. -/
theorem dxp_8092 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨16, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨16, by decide⟩ i)
      (CT755Cell49.leafHi ⟨16, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨16, by decide⟩ i)
      (CT755Cell49.leafHi ⟨16, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8093 (main, cell 49 pos 17): `deltaX > 0` on the leaf box. -/
theorem dxp_8093 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨17, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨17, by decide⟩ i)
      (CT755Cell49.leafHi ⟨17, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨17, by decide⟩ i)
      (CT755Cell49.leafHi ⟨17, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8094 (main, cell 49 pos 18): `deltaX > 0` on the leaf box. -/
theorem dxp_8094 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨18, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨18, by decide⟩ i)
      (CT755Cell49.leafHi ⟨18, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨18, by decide⟩ i)
      (CT755Cell49.leafHi ⟨18, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8095 (main, cell 49 pos 19): `deltaX > 0` on the leaf box. -/
theorem dxp_8095 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨19, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨19, by decide⟩ i)
      (CT755Cell49.leafHi ⟨19, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨19, by decide⟩ i)
      (CT755Cell49.leafHi ⟨19, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8096 (main, cell 49 pos 20): `deltaX > 0` on the leaf box. -/
theorem dxp_8096 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨20, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨20, by decide⟩ i)
      (CT755Cell49.leafHi ⟨20, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨20, by decide⟩ i)
      (CT755Cell49.leafHi ⟨20, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8097 (main, cell 49 pos 21): `deltaX > 0` on the leaf box. -/
theorem dxp_8097 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨21, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨21, by decide⟩ i)
      (CT755Cell49.leafHi ⟨21, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨21, by decide⟩ i)
      (CT755Cell49.leafHi ⟨21, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8098 (main, cell 49 pos 22): `deltaX > 0` on the leaf box. -/
theorem dxp_8098 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨22, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨22, by decide⟩ i)
      (CT755Cell49.leafHi ⟨22, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨22, by decide⟩ i)
      (CT755Cell49.leafHi ⟨22, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8099 (main, cell 49 pos 23): `deltaX > 0` on the leaf box. -/
theorem dxp_8099 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨23, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨23, by decide⟩ i)
      (CT755Cell49.leafHi ⟨23, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨23, by decide⟩ i)
      (CT755Cell49.leafHi ⟨23, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8100 (main, cell 49 pos 24): `deltaX > 0` on the leaf box. -/
theorem dxp_8100 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨24, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨24, by decide⟩ i)
      (CT755Cell49.leafHi ⟨24, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨24, by decide⟩ i)
      (CT755Cell49.leafHi ⟨24, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8101 (main, cell 49 pos 25): `deltaX > 0` on the leaf box. -/
theorem dxp_8101 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨25, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨25, by decide⟩ i)
      (CT755Cell49.leafHi ⟨25, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨25, by decide⟩ i)
      (CT755Cell49.leafHi ⟨25, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8102 (main, cell 49 pos 26): `deltaX > 0` on the leaf box. -/
theorem dxp_8102 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨26, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨26, by decide⟩ i)
      (CT755Cell49.leafHi ⟨26, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨26, by decide⟩ i)
      (CT755Cell49.leafHi ⟨26, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8103 (main, cell 49 pos 27): `deltaX > 0` on the leaf box. -/
theorem dxp_8103 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨27, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨27, by decide⟩ i)
      (CT755Cell49.leafHi ⟨27, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨27, by decide⟩ i)
      (CT755Cell49.leafHi ⟨27, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8104 (main, cell 49 pos 28): `deltaX > 0` on the leaf box. -/
theorem dxp_8104 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨28, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨28, by decide⟩ i)
      (CT755Cell49.leafHi ⟨28, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨28, by decide⟩ i)
      (CT755Cell49.leafHi ⟨28, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8105 (main, cell 49 pos 29): `deltaX > 0` on the leaf box. -/
theorem dxp_8105 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨29, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨29, by decide⟩ i)
      (CT755Cell49.leafHi ⟨29, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨29, by decide⟩ i)
      (CT755Cell49.leafHi ⟨29, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8106 (main, cell 49 pos 30): `deltaX > 0` on the leaf box. -/
theorem dxp_8106 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨30, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨30, by decide⟩ i)
      (CT755Cell49.leafHi ⟨30, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨30, by decide⟩ i)
      (CT755Cell49.leafHi ⟨30, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8107 (main, cell 49 pos 31): `deltaX > 0` on the leaf box. -/
theorem dxp_8107 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨31, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨31, by decide⟩ i)
      (CT755Cell49.leafHi ⟨31, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨31, by decide⟩ i)
      (CT755Cell49.leafHi ⟨31, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- Leaf 8108 (main, cell 49 pos 32): `deltaX > 0` on the leaf box. -/
theorem dxp_8108 (x : Fin 6 → ℝ)
    (hx : (CT755Cell49.leafB ⟨32, by decide⟩).mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  deltaX_pos_of_taylor
    (fun i => midQ (CT755Cell49.leafLo ⟨32, by decide⟩ i)
      (CT755Cell49.leafHi ⟨32, by decide⟩ i))
    (fun i => halfQ (CT755Cell49.leafLo ⟨32, by decide⟩ i)
      (CT755Cell49.leafHi ⟨32, by decide⟩ i))
    x
    (by decide +kernel)
    (fun i => abs_center_of_mem (hx i).1 (hx i).2)
    (fun i => w_nonneg_of_mem (hx i).1 (hx i).2)

/-- The cell leaves as one dispatch. -/
theorem all_leaves (j : Fin 33) : ∀ x : Fin 6 → ℝ,
    (CT755Cell49.leafB j).mem x → SB755.P x := by
  intro x hx
  fin_cases j
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨0, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨0, by decide⟩ i)
        (hx i).1)
      (dxp_8076 x hx)
      (P2LmainB179.L8076.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨1, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨1, by decide⟩ i)
        (hx i).1)
      (dxp_8077 x hx)
      (P2LmainB179.L8077.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨2, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨2, by decide⟩ i)
        (hx i).1)
      (dxp_8078 x hx)
      (P2LmainB179.L8078.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨3, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨3, by decide⟩ i)
        (hx i).1)
      (dxp_8079 x hx)
      (P2LmainB179.L8079.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨4, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨4, by decide⟩ i)
        (hx i).1)
      (dxp_8080 x hx)
      (P2LmainB179.L8080.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨5, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨5, by decide⟩ i)
        (hx i).1)
      (dxp_8081 x hx)
      (P2LmainB179.L8081.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨6, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨6, by decide⟩ i)
        (hx i).1)
      (dxp_8082 x hx)
      (P2LmainB180.L8082.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨7, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨7, by decide⟩ i)
        (hx i).1)
      (dxp_8083 x hx)
      (P2LmainB180.L8083.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨8, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨8, by decide⟩ i)
        (hx i).1)
      (dxp_8084 x hx)
      (P2LmainB180.L8084.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨9, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨9, by decide⟩ i)
        (hx i).1)
      (dxp_8085 x hx)
      (P2LmainB180.L8085.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨10, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨10, by decide⟩ i)
        (hx i).1)
      (dxp_8086 x hx)
      (P2LmainB180.L8086.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨11, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨11, by decide⟩ i)
        (hx i).1)
      (dxp_8087 x hx)
      (P2LmainB180.L8087.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨12, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨12, by decide⟩ i)
        (hx i).1)
      (dxp_8088 x hx)
      (P2LmainB180.L8088.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨13, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨13, by decide⟩ i)
        (hx i).1)
      (dxp_8089 x hx)
      (P2LmainB180.L8089.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨14, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨14, by decide⟩ i)
        (hx i).1)
      (dxp_8090 x hx)
      (P2LmainB180.L8090.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨15, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨15, by decide⟩ i)
        (hx i).1)
      (dxp_8091 x hx)
      (P2LmainB180.L8091.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨16, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨16, by decide⟩ i)
        (hx i).1)
      (dxp_8092 x hx)
      (P2LmainB180.L8092.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨17, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨17, by decide⟩ i)
        (hx i).1)
      (dxp_8093 x hx)
      (P2LmainB180.L8093.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨18, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨18, by decide⟩ i)
        (hx i).1)
      (dxp_8094 x hx)
      (P2LmainB180.L8094.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨19, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨19, by decide⟩ i)
        (hx i).1)
      (dxp_8095 x hx)
      (P2LmainB180.L8095.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨20, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨20, by decide⟩ i)
        (hx i).1)
      (dxp_8096 x hx)
      (P2LmainB180.L8096.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨21, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨21, by decide⟩ i)
        (hx i).1)
      (dxp_8097 x hx)
      (P2LmainB180.L8097.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨22, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨22, by decide⟩ i)
        (hx i).1)
      (dxp_8098 x hx)
      (P2LmainB180.L8098.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨23, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨23, by decide⟩ i)
        (hx i).1)
      (dxp_8099 x hx)
      (P2LmainB180.L8099.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨24, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨24, by decide⟩ i)
        (hx i).1)
      (dxp_8100 x hx)
      (P2LmainB180.L8100.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨25, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨25, by decide⟩ i)
        (hx i).1)
      (dxp_8101 x hx)
      (P2LmainB180.L8101.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨26, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨26, by decide⟩ i)
        (hx i).1)
      (dxp_8102 x hx)
      (P2LmainB180.L8102.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨27, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨27, by decide⟩ i)
        (hx i).1)
      (dxp_8103 x hx)
      (P2LmainB180.L8103.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨28, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨28, by decide⟩ i)
        (hx i).1)
      (dxp_8104 x hx)
      (P2LmainB180.L8104.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨29, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨29, by decide⟩ i)
        (hx i).1)
      (dxp_8105 x hx)
      (P2LmainB180.L8105.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨30, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨30, by decide⟩ i)
        (hx i).1)
      (dxp_8106 x hx)
      (P2LmainB180.L8106.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨31, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨31, by decide⟩ i)
        (hx i).1)
      (dxp_8107 x hx)
      (P2LmainB181.L8107.target_pos x hx)
  ·
    exact disj_main
      (fun i => lt_of_lt_of_le
        (show (0 : ℝ) < ((CT755Cell49.leafLo ⟨32, by decide⟩ i).toQ : ℝ) by
          exact_mod_cast leafLo_pos ⟨32, by decide⟩ i)
        (hx i).1)
      (dxp_8108 x hx)
      (P2LmainB181.L8108.target_pos x hx)

/-- **Cell cover**: the whole cell box satisfies the cover predicate. -/
theorem cell_cover (x : Fin 6 → ℝ) (hx : (SB755.cellBox 49).mem x) :
    SB755.P x :=
  CT755Cell49.coverTree_covers (fun j => all_leaves j) x hx

end

#print axioms cell_cover

end RT755Cell49
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
