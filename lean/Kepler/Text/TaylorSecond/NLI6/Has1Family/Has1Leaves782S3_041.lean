/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Leaves782S3_041 — lane
`t11-782-s3-close-w1` (2026-12-09).  782 S3 cert shard 041 (T1 z-design): 64 leaves.
Generated whole-file by `emit_s3_782.py`; T1 corner certificates are exact
ℚ arithmetic (kernel decide), T3 face certificates run the bit-exact packed
K2 mirror (2^-96, allow_tag12=False), T5 transports are symmetry rewrites.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1DeltaZ
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Dag782ea
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Perm782

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem leafT1_24108_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 2560000, 25, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 2560000, 2560000, 25, 4, 4] ![2560000, 640000, 640000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24108 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24108_hc hx


theorem leafT1_24109_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 2560000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 4, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 2560000, 2560000, 25, 1, 4] ![2560000, 640000, 640000, 4, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24109 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24109_hc hx


theorem leafT1_24111_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 4000000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 4000000, 640000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 2560000, 4000000, 25, 1, 1] ![160000, 4000000, 640000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24111 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24111_hc hx


theorem leafT1_24112_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 4000000, 2560000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 4000000, 2560000, 25, 1, 1] ![160000, 640000, 640000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24112 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24112_hc hx


theorem leafT1_24113_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 2560000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 2560000, 2560000, 25, 1, 1] ![2560000, 640000, 640000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24113 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24113_hc hx


theorem leafT1_24114_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 160000, 4, 1, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 2560000, 1, 16, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 160000, 4, 1, 1] ![640000, 160000, 2560000, 1, 16, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24114 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24114_hc hx


theorem leafT1_24115_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 4, 1, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 1, 16, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 640000, 4, 1, 1] ![640000, 2560000, 2560000, 1, 16, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24115 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24115_hc hx


theorem leafT1_24116_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 640000, 640000, 1, 4, 4] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 16, 1, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![1600000000, 640000, 640000, 1, 4, 4] ![640000, 2560000, 2560000, 16, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24116 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24116_hc hx


theorem leafT1_24117_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 2560000, 4, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 2560000, 2560000, 4, 16, 4] ![640000, 640000, 640000, 1, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24117 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24117_hc hx


theorem leafT1_24118_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 10240000, 10240000, 16, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 16000000, 16000000, 1, 100, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 10240000, 10240000, 16, 64, 4] ![640000, 16000000, 16000000, 1, 100, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24118 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24118_hc hx


theorem leafT1_24120_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 4000000, 4, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 4000000, 640000, 1, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 2560000, 4000000, 4, 16, 1] ![160000, 4000000, 640000, 1, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24120 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24120_hc hx


theorem leafT1_24121_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 2560000, 4, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 1, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 4000000, 2560000, 4, 16, 1] ![160000, 640000, 640000, 1, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24121 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24121_hc hx


theorem leafT1_24122_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 2560000, 4, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 2560000, 2560000, 4, 16, 1] ![640000, 640000, 640000, 1, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24122 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24122_hc hx


theorem leafT1_24123_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 10240000, 10240000, 16, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 16000000, 16000000, 1, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 10240000, 10240000, 16, 100, 16] ![640000, 16000000, 16000000, 1, 16, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24123 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24123_hc hx


theorem leafT1_24125_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 4000000, 4, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 4000000, 640000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 2560000, 4000000, 4, 25, 4] ![160000, 4000000, 640000, 1, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24125 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24125_hc hx


theorem leafT1_24126_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 2560000, 4, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 4000000, 2560000, 4, 25, 4] ![160000, 640000, 640000, 1, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24126 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24126_hc hx


theorem leafT1_24127_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 2560000, 4, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 2560000, 2560000, 4, 25, 4] ![640000, 640000, 640000, 1, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24127 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24127_hc hx


theorem leafT1_24129_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 16000000, 10240000, 16, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 16000000, 1, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 16000000, 10240000, 16, 100, 4] ![640000, 2560000, 16000000, 1, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24129 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24129_hc hx


theorem leafT1_24131_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 4000000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 4000000, 4000000, 4, 25, 1] ![160000, 640000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24131 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24131_hc hx


theorem leafT1_24132_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 10240000, 10240000, 16, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 16000000, 16000000, 1, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 10240000, 10240000, 16, 100, 4] ![2560000, 16000000, 16000000, 1, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24132 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24132_hc hx


theorem leafT1_24134_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 4000000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 4000000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 2560000, 4000000, 4, 25, 1] ![640000, 4000000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24134 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24134_hc hx


theorem leafT1_24135_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 4000000, 2560000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 4000000, 2560000, 4, 25, 1] ![640000, 640000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24135 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24135_hc hx


theorem leafT1_24136_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 10240000, 10240000, 4, 64, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 16000000, 16000000, 25, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 10240000, 10240000, 4, 64, 16] ![640000, 16000000, 16000000, 25, 100, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24136 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24136_hc hx


theorem leafT1_24138_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 4000000, 1, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 4000000, 640000, 64, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 2560000, 4000000, 1, 16, 4] ![160000, 4000000, 640000, 64, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24138 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24138_hc hx


theorem leafT1_24139_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 2560000, 1, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 64, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 4000000, 2560000, 1, 16, 4] ![160000, 640000, 640000, 64, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24139 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24139_hc hx


theorem leafT1_24140_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 2560000, 1, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 64, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 2560000, 2560000, 1, 16, 4] ![640000, 640000, 640000, 64, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24140 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24140_hc hx


theorem leafT1_24142_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 10240000, 16000000, 4, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 16000000, 2560000, 25, 100, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 10240000, 16000000, 4, 64, 4] ![640000, 16000000, 2560000, 25, 100, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24142 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24142_hc hx


theorem leafT1_24144_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 16000000, 10240000, 4, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 16000000, 25, 100, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 16000000, 10240000, 4, 64, 4] ![640000, 2560000, 16000000, 25, 100, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24144 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24144_hc hx


theorem leafT1_24146_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 4000000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 64, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 4000000, 4000000, 1, 16, 1] ![160000, 640000, 640000, 64, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24146 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24146_hc hx


theorem leafT1_24147_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 10240000, 10240000, 4, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 16000000, 16000000, 25, 100, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 10240000, 10240000, 4, 64, 4] ![2560000, 16000000, 16000000, 25, 100, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24147 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24147_hc hx


theorem leafT1_24149_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 4000000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 4000000, 640000, 64, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 2560000, 4000000, 1, 16, 1] ![640000, 4000000, 640000, 64, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24149 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24149_hc hx


theorem leafT1_24150_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 4000000, 2560000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 64, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 4000000, 2560000, 1, 16, 1] ![640000, 640000, 640000, 64, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24150 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24150_hc hx


theorem leafT1_24152_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 10240000, 16000000, 4, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 16000000, 2560000, 25, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 10240000, 16000000, 4, 100, 16] ![640000, 16000000, 2560000, 25, 16, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24152 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24152_hc hx


theorem leafT1_24154_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 2560000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 64, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 4000000, 2560000, 1, 25, 4] ![160000, 640000, 640000, 64, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24154 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24154_hc hx


theorem leafT1_24155_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 2560000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 64, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 2560000, 2560000, 1, 25, 4] ![640000, 640000, 640000, 64, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24155 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24155_hc hx


theorem leafT1_24158_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 16000000, 16000000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 25, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 16000000, 16000000, 4, 100, 4] ![640000, 2560000, 2560000, 25, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24158 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24158_hc hx


theorem leafT1_24161_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 16000000, 10240000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 16000000, 25, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 16000000, 10240000, 4, 100, 4] ![2560000, 2560000, 16000000, 25, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24161 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24161_hc hx


theorem leafT1_24163_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 4000000, 4000000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 64, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 4000000, 4000000, 1, 25, 1] ![640000, 640000, 640000, 64, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24163 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24163_hc hx


theorem leafT1_24164_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 640000, 4, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 2560000, 640000, 4, 16, 4] ![640000, 640000, 10240000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24164 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24164_hc hx


theorem leafT1_24165_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 640000, 1, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 64, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 2560000, 640000, 1, 16, 4] ![640000, 640000, 10240000, 64, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24165 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24165_hc hx


theorem leafT1_24166_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 640000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 64, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 2560000, 640000, 1, 25, 4] ![640000, 640000, 10240000, 64, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24166 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24166_hc hx


theorem leafT1_24168_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 160000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 4000000, 10240000, 64, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 2560000, 160000, 1, 25, 1] ![160000, 4000000, 10240000, 64, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24168 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24168_hc hx


theorem leafT1_24169_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 640000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 64, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 4000000, 640000, 1, 25, 1] ![160000, 640000, 10240000, 64, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24169 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24169_hc hx


theorem leafT1_24170_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 640000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 64, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 2560000, 640000, 1, 25, 1] ![640000, 640000, 10240000, 64, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24170 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24170_hc hx


theorem leafT1_24171_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 2560000, 4, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 640000, 2560000, 4, 16, 4] ![640000, 10240000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24171 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24171_hc hx


theorem leafT1_24172_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 2560000, 1, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 64, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 640000, 2560000, 1, 16, 4] ![640000, 10240000, 640000, 64, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24172 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24172_hc hx


theorem leafT1_24173_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 2560000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 64, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 640000, 2560000, 1, 16, 1] ![640000, 10240000, 640000, 64, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24173 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24173_hc hx


theorem leafT1_24174_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 10240000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 25, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 10240000, 4, 100, 4] ![640000, 640000, 16000000, 25, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24174 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24174_hc hx


theorem leafT1_24176_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(93 : Int), 39⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 2560000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 10240000, 4000000, 64, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(93 : Int), 39⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(93 : Int), 39⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 160000, 2560000, 1, 25, 1] ![160000, 10240000, 4000000, 64, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24176 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(93 : Int), 39⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(93 : Int), 39⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24176_hc hx


theorem leafT1_24177_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 4000000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 10240000, 640000, 64, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 640000, 4000000, 1, 25, 1] ![160000, 10240000, 640000, 64, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24177 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24177_hc hx


theorem leafT1_24178_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 2560000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 64, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 2560000, 1, 25, 1] ![640000, 10240000, 640000, 64, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24178 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24178_hc hx


theorem leafT1_24179_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 160000, 160000, 1, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 2560000, 16, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![1600000000, 160000, 160000, 1, 4, 1] ![160000, 2560000, 2560000, 16, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24179 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24179_hc hx


theorem leafT1_24180_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 2560000, 4, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 2560000, 2560000, 4, 16, 4] ![2560000, 640000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24180 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24180_hc hx


theorem leafT1_24181_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 2560000, 1, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 64, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 2560000, 2560000, 1, 16, 4] ![2560000, 640000, 640000, 64, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24181 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24181_hc hx


theorem leafT1_24182_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 2560000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 64, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 2560000, 2560000, 1, 25, 4] ![2560000, 640000, 640000, 64, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24182 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24182_hc hx


theorem leafT1_24183_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 10240000, 10240000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 16000000, 16000000, 25, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 10240000, 10240000, 4, 100, 4] ![640000, 16000000, 16000000, 25, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24183 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24183_hc hx


theorem leafT1_24185_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 4000000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 4000000, 640000, 64, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 2560000, 4000000, 1, 25, 1] ![160000, 4000000, 640000, 64, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24185 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24185_hc hx


theorem leafT1_24186_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 4000000, 2560000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 64, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 4000000, 2560000, 1, 25, 1] ![160000, 640000, 640000, 64, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24186 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24186_hc hx


theorem leafT1_24187_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 2560000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 64, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 2560000, 2560000, 1, 25, 1] ![2560000, 640000, 640000, 64, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24187 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24187_hc hx


theorem leafT1_24188_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 160000, 1, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 2560000, 16, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 160000, 1, 4, 1] ![640000, 160000, 2560000, 16, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24188 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24188_hc hx


theorem leafT1_24189_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 1, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 16, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 640000, 1, 4, 1] ![640000, 2560000, 2560000, 16, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24189 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24189_hc hx


theorem leafT1_24264_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 10240000, 16000000, 16, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 16000000, 2560000, 1, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 10240000, 16000000, 16, 16, 16] ![640000, 16000000, 2560000, 1, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24264 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24264_hc hx


theorem leafT1_24268_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 4000000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 4000000, 4000000, 4, 4, 4] ![160000, 640000, 640000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24268 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24268_hc hx


theorem leafT1_24269_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 10240000, 10240000, 16, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 16000000, 16000000, 1, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 10240000, 10240000, 16, 16, 16] ![2560000, 16000000, 16000000, 1, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24269 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24269_hc hx


#print axioms leafT1_24108

end Kepler.Text.TaylorSecond.NLI6.Has1Family
