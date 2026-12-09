/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Leaves782S3_005 — lane
`t11-782-s3-close-w1` (2026-12-09).  782 S3 cert shard 005 (T1 z-design): 64 leaves.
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

theorem leafT1_908_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 160000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 16, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 640000, 160000, 1, 4, 4] ![160000, 2560000, 640000, 16, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_908 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_908_hc hx


theorem leafT1_909_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 6400000000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 16, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 640000, 6400000000, 1, 4, 4] ![640000, 2560000, 640000, 16, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_909 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_909_hc hx


theorem leafT1_911_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 25600000000, 4, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 1, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 640000, 25600000000, 4, 4, 16] ![640000, 10240000, 640000, 1, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_911 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_911_hc hx


theorem leafT1_912_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 25600000000, 1, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 64, 64, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩] ![25600000000, 640000, 25600000000, 1, 4, 16] ![640000, 10240000, 640000, 64, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_912 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_912_hc hx


theorem leafT1_914_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 640000, 4, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 2560000, 640000, 4, 4, 16] ![640000, 640000, 2560000, 1, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_914 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_914_hc hx


theorem leafT1_916_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 1, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 16, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 160000, 160000, 1, 1, 4] ![160000, 2560000, 640000, 16, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_916 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_916_hc hx


theorem leafT1_917_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 25600000000, 4, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 64, 64, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩] ![640000, 2560000, 25600000000, 4, 4, 16] ![2560000, 640000, 640000, 64, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_917 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_917_hc hx


theorem leafT1_918_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 25600000000, 4, 4, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 2560000, 25600000000, 4, 4, 1] ![2560000, 640000, 640000, 1, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_918 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_918_hc hx


theorem leafT1_920_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 6400000000, 1, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 160000, 16, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 6400000000, 1, 1, 4] ![640000, 2560000, 160000, 16, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_920 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_920_hc hx


theorem leafT1_921_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 160000, 1, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 16, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 640000, 160000, 1, 1, 4] ![640000, 2560000, 640000, 16, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_921 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_921_hc hx


theorem leafT1_923_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 25600000000, 4, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 1, 4, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 640000, 25600000000, 4, 16, 4] ![640000, 10240000, 640000, 1, 4, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_923 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_923_hc hx


theorem leafT1_925_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 640000, 4, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 4, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 2560000, 640000, 4, 16, 4] ![640000, 640000, 2560000, 1, 4, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_925 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_925_hc hx


theorem leafT1_928_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 16, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 160000, 160000, 1, 4, 1] ![160000, 2560000, 640000, 16, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_928 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_928_hc hx


theorem leafT1_929_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 25600000000, 4, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 64, 4, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![640000, 2560000, 25600000000, 4, 16, 4] ![2560000, 640000, 640000, 64, 4, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_929 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_929_hc hx


theorem leafT1_931_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 6400000000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 160000, 16, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 6400000000, 1, 4, 1] ![640000, 2560000, 160000, 16, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_931 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_931_hc hx


theorem leafT1_932_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 160000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 16, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 160000, 1, 4, 1] ![640000, 2560000, 640000, 16, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_932 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_932_hc hx


theorem leafT1_935_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 640000, 4, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 2560000, 1, 64, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 640000, 640000, 4, 4, 4] ![640000, 10240000, 2560000, 1, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_935 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_935_hc hx


theorem leafT1_939_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 25600000000, 4, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 10240000, 640000, 64, 64, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![640000, 640000, 25600000000, 4, 4, 4] ![2560000, 10240000, 640000, 64, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_939 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_939_hc hx


theorem leafT1_941_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 640000, 4, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 2560000, 1, 64, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 2560000, 640000, 4, 4, 4] ![2560000, 640000, 2560000, 1, 64, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_941 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_941_hc hx


theorem leafT1_943_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 16, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 160000, 1, 1, 1] ![640000, 2560000, 640000, 16, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_943 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_943_hc hx


theorem leafT1_944_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 640000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 1, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 640000, 640000, 4, 4, 4] ![640000, 2560000, 2560000, 1, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_944 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_944_hc hx


theorem leafT1_945_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 640000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 16, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 640000, 640000, 1, 4, 4] ![640000, 2560000, 2560000, 16, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_945 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_945_hc hx


theorem leafT1_946_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 640000, 1, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 16, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 640000, 640000, 1, 1, 4] ![640000, 2560000, 2560000, 16, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_946 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_946_hc hx


theorem leafT1_947_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 2560000, 4, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 2560000, 4, 4, 4] ![640000, 640000, 640000, 1, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_947 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_947_hc hx


theorem leafT1_950_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 160000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 2560000, 16, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 640000, 160000, 1, 1, 1] ![160000, 160000, 2560000, 16, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_950 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_950_hc hx


theorem leafT1_951_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 640000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 2560000, 16, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 160000, 640000, 1, 1, 1] ![160000, 2560000, 2560000, 16, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_951 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_951_hc hx


theorem leafT1_952_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 640000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 16, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 640000, 1, 1, 1] ![640000, 2560000, 2560000, 16, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_952 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_952_hc hx


theorem leafT1_1027_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 6400000000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 16, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 640000, 6400000000, 4, 4, 4] ![2560000, 2560000, 640000, 16, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1027 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1027_hc hx


theorem leafT1_1028_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 6400000000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 1, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 6400000000, 4, 4, 1] ![2560000, 2560000, 640000, 1, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1028 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1028_hc hx


theorem leafT1_1029_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 6400000000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 16, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 6400000000, 1, 4, 1] ![2560000, 2560000, 640000, 16, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1029 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1029_hc hx


theorem leafT1_1030_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 2560000, 25600000000, 4, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 64, 64, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![2560000, 2560000, 25600000000, 4, 4, 4] ![640000, 640000, 640000, 64, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1030 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1030_hc hx


theorem leafT1_1032_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 6400000000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 160000, 16, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 6400000000, 1, 1, 1] ![160000, 2560000, 160000, 16, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1032 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1032_hc hx


theorem leafT1_1033_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 6400000000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 160000, 16, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 6400000000, 1, 1, 1] ![2560000, 2560000, 160000, 16, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1033 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1033_hc hx


theorem leafT1_1034_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 160000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 16, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 160000, 1, 1, 1] ![2560000, 2560000, 640000, 16, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1034 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1034_hc hx


theorem leafT1_1035_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 1, 1, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 4, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 160000, 1, 1, 1] ![640000, 640000, 640000, 4, 4, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1035 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1035_hc hx


theorem leafT1_1036_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 1600000000, 640000, 1600000000, 1600000000, 4] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![1600000000, 1600000000, 640000, 1600000000, 1600000000, 4] ![640000, 640000, 2560000, 1, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1036 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1036_hc hx


theorem leafT1_1037_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 1600000000, 640000, 1600000000, 1, 4] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![1600000000, 1600000000, 640000, 1600000000, 1, 4] ![640000, 640000, 2560000, 1, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1037 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1037_hc hx


theorem leafT1_1038_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 2560000, 6400000000, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 6400000000, 2560000, 6400000000, 4, 4] ![640000, 640000, 640000, 1, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1038 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1038_hc hx


theorem leafT1_1039_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 2560000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 6400000000, 2560000, 1, 4, 4] ![640000, 640000, 640000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1039 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1039_hc hx


theorem leafT1_1040_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 2560000, 1, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 6400000000, 2560000, 1, 1, 4] ![640000, 640000, 640000, 4, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1040 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1040_hc hx


theorem leafT1_1041_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 10240000, 4, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 25600000000, 10240000, 4, 4, 4] ![640000, 640000, 16000000, 1, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1041 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1041_hc hx


theorem leafT1_1042_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 10240000, 4, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 64, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 25600000000, 10240000, 4, 1, 4] ![640000, 640000, 16000000, 1, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1042 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1042_hc hx


theorem leafT1_1044_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 160000, 10240000, 4, 1, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 16000000, 1, 64, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 160000, 10240000, 4, 1, 25] ![160000, 640000, 16000000, 1, 64, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1044 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1044_hc hx


theorem leafT1_1045_hc : corner64OK ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 25600000000, 10240000, 4, 1, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 64, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 25600000000, 10240000, 4, 1, 25] ![640000, 640000, 16000000, 1, 64, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1045 : ∀ x, (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1045_hc hx


theorem leafT1_1046_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 10240000, 1, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 16, 1, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 25600000000, 10240000, 1, 4, 4] ![640000, 640000, 16000000, 16, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1046 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1046_hc hx


theorem leafT1_1048_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 160000, 10240000, 1, 4, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 16000000, 16, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 160000, 10240000, 1, 4, 25] ![160000, 640000, 16000000, 16, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1048 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1048_hc hx


theorem leafT1_1049_hc : corner64OK ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 25600000000, 10240000, 1, 4, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 16, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 25600000000, 10240000, 1, 4, 25] ![640000, 640000, 16000000, 16, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1049 : ∀ x, (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1049_hc hx


theorem leafT1_1050_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 10240000, 1, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 16, 64, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 25600000000, 10240000, 1, 1, 4] ![640000, 640000, 16000000, 16, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1050 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1050_hc hx


theorem leafT1_1052_hc : corner64OK ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 25600000000, 10240000, 1, 1, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 16, 64, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 25600000000, 10240000, 1, 1, 25] ![640000, 640000, 16000000, 16, 64, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1052 : ∀ x, (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1052_hc hx


theorem leafT1_1053_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 4000000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 4, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 6400000000, 4000000, 1, 1, 1] ![160000, 160000, 640000, 4, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1053 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1053_hc hx


theorem leafT1_1054_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 2560000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 4, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 160000, 2560000, 1, 1, 1] ![160000, 640000, 640000, 4, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1054 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1054_hc hx


theorem leafT1_1055_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 2560000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 16, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 6400000000, 2560000, 1, 1, 1] ![640000, 640000, 640000, 4, 16, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1055 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1055_hc hx


theorem leafT1_1056_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 1600000000, 160000, 1600000000, 1, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 2560000, 1, 4, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![1600000000, 1600000000, 160000, 1600000000, 1, 1] ![160000, 160000, 2560000, 1, 4, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1056 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1056_hc hx


theorem leafT1_1057_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 160000, 640000, 1600000000, 1, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 2560000, 1, 4, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![1600000000, 160000, 640000, 1600000000, 1, 1] ![160000, 640000, 2560000, 1, 4, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1057 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1057_hc hx


theorem leafT1_1058_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 1600000000, 640000, 1600000000, 1, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 4, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 1600000000, 640000, 1600000000, 1, 1] ![640000, 640000, 2560000, 1, 4, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1058 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(3 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1058_hc hx


theorem leafT1_1081_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 1600000000, 640000, 1, 1, 4] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 4, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![1600000000, 1600000000, 640000, 1, 1, 4] ![640000, 640000, 2560000, 4, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1081 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1081_hc hx


theorem leafT1_1082_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 2560000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 6400000000, 2560000, 4, 4, 4] ![640000, 640000, 640000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1082 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1082_hc hx


theorem leafT1_1083_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 10240000, 16, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 25, 25, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 25600000000, 10240000, 16, 16, 4] ![640000, 640000, 16000000, 25, 25, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1083 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1083_hc hx


theorem leafT1_1084_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 10240000, 16, 25, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 25, 4, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 25600000000, 10240000, 16, 25, 4] ![640000, 640000, 16000000, 25, 4, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1084 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1084_hc hx


theorem leafT1_1086_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 160000, 10240000, 16, 25, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 16000000, 25, 4, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 160000, 10240000, 16, 25, 25] ![160000, 640000, 16000000, 25, 4, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1086 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1086_hc hx


theorem leafT1_1087_hc : corner64OK ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 25600000000, 10240000, 16, 25, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 25, 4, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 25600000000, 10240000, 16, 25, 25] ![640000, 640000, 16000000, 25, 4, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1087 : ∀ x, (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1087_hc hx


theorem leafT1_1092_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 10240000, 25, 25, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 4, 4, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 25600000000, 10240000, 25, 25, 4] ![640000, 640000, 16000000, 4, 4, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1092 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1092_hc hx


theorem leafT1_1094_hc : corner64OK ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 25600000000, 10240000, 25, 25, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 4, 4, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 25600000000, 10240000, 25, 25, 25] ![640000, 640000, 16000000, 4, 4, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1094 : ∀ x, (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1094_hc hx


theorem leafT1_1095_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 4000000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 1, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 6400000000, 4000000, 4, 4, 1] ![160000, 160000, 640000, 1, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_1095 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_1095_hc hx


#print axioms leafT1_908

end Kepler.Text.TaylorSecond.NLI6.Has1Family
