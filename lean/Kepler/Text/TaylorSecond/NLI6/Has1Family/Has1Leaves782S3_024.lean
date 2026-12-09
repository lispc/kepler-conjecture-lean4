/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Leaves782S3_024 — lane
`t11-782-s3-close-w1` (2026-12-09).  782 S3 cert shard 024 (T1 z-design): 64 leaves.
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

theorem leafT1_5655_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 640000, 4, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 40960000, 1, 16, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 25600000000, 640000, 4, 1, 4] ![640000, 640000, 40960000, 1, 16, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5655 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5655_hc hx


theorem leafT1_5657_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 640000, 1, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 40960000, 64, 1, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 25600000000, 640000, 1, 100, 4] ![640000, 640000, 40960000, 64, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5657 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5657_hc hx


theorem leafT1_5660_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 2560000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 640000, 2560000, 4, 100, 4] ![640000, 2560000, 640000, 1, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5660 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5660_hc hx


theorem leafT1_5661_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 2560000, 4, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 16, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 640000, 2560000, 4, 1, 4] ![640000, 2560000, 640000, 1, 16, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5661 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5661_hc hx


theorem leafT1_5663_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 2560000, 1, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 64, 1, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 640000, 2560000, 1, 100, 4] ![640000, 2560000, 640000, 64, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5663 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5663_hc hx


theorem leafT1_5666_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 16, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 160000, 160000, 1, 25, 1] ![160000, 640000, 10240000, 16, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5666 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5666_hc hx


theorem leafT1_5667_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 2560000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 25600000000, 2560000, 4, 100, 4] ![2560000, 640000, 640000, 1, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5667 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5667_hc hx


theorem leafT1_5668_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 2560000, 1, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 64, 1, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![640000, 25600000000, 2560000, 1, 100, 4] ![2560000, 640000, 640000, 64, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5668 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5668_hc hx


theorem leafT1_5670_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 2560000, 4, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 16, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] ![640000, 25600000000, 2560000, 4, 1, 4] ![2560000, 640000, 640000, 1, 16, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5670 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5670_hc hx


theorem leafT1_5673_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 160000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 10240000, 16, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 6400000000, 160000, 1, 25, 1] ![640000, 160000, 10240000, 16, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5673 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5673_hc hx


theorem leafT1_5674_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 16, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 640000, 1, 25, 1] ![640000, 640000, 10240000, 16, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5674 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5674_hc hx


theorem leafT1_5675_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 2560000, 4, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 640000, 2560000, 4, 16, 4] ![640000, 2560000, 640000, 1, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5675 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5675_hc hx


theorem leafT1_5676_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 2560000, 4, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 640000, 2560000, 4, 25, 4] ![640000, 2560000, 640000, 1, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5676 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5676_hc hx


theorem leafT1_5677_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 10240000, 16, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 25, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 10240000, 16, 100, 4] ![640000, 640000, 16000000, 25, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5677 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5677_hc hx


theorem leafT1_5678_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 10240000, 25, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 4, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 10240000, 25, 100, 4] ![640000, 640000, 16000000, 4, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5678 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5678_hc hx


theorem leafT1_5680_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 4000000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 640000, 4000000, 4, 25, 1] ![160000, 160000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5680 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5680_hc hx


theorem leafT1_5681_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 2560000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 160000, 2560000, 4, 25, 1] ![160000, 2560000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5681 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5681_hc hx


theorem leafT1_5682_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 2560000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 2560000, 4, 25, 1] ![640000, 2560000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5682 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5682_hc hx


theorem leafT1_5683_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 2560000, 1, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 16, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 640000, 2560000, 1, 16, 4] ![640000, 2560000, 640000, 16, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5683 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5683_hc hx


theorem leafT1_5684_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 10240000, 4, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 100, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 10240000, 4, 64, 4] ![640000, 640000, 16000000, 1, 100, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5684 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5684_hc hx


theorem leafT1_5685_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 10240000, 1, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 64, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 10240000, 1, 64, 4] ![640000, 640000, 16000000, 64, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5685 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5685_hc hx


theorem leafT1_5687_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 4000000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 16, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 640000, 4000000, 1, 16, 1] ![160000, 160000, 640000, 16, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5687 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5687_hc hx


theorem leafT1_5688_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 2560000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 16, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 160000, 2560000, 1, 16, 1] ![160000, 2560000, 640000, 16, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5688 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5688_hc hx


theorem leafT1_5689_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 2560000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 16, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 2560000, 1, 16, 1] ![640000, 2560000, 640000, 16, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5689 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5689_hc hx


theorem leafT1_5690_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 2560000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 16, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 640000, 2560000, 1, 25, 4] ![640000, 2560000, 640000, 16, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5690 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5690_hc hx


theorem leafT1_5692_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 16000000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 16000000, 4, 100, 4] ![640000, 640000, 2560000, 1, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5692 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5692_hc hx


theorem leafT1_5693_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 16000000, 1, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 64, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 16000000, 1, 100, 4] ![640000, 640000, 2560000, 64, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5693 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5693_hc hx


theorem leafT1_5695_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 2560000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 16, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 160000, 2560000, 1, 25, 1] ![160000, 2560000, 640000, 16, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5695 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5695_hc hx


theorem leafT1_5696_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 2560000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 16, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 2560000, 1, 25, 1] ![640000, 2560000, 640000, 16, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5696 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5696_hc hx


theorem leafT1_5697_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 160000, 160000, 1, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 2560000, 4, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![1600000000, 160000, 160000, 1, 4, 1] ![160000, 640000, 2560000, 4, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5697 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5697_hc hx


theorem leafT1_5698_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 2560000, 4, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 6400000000, 2560000, 4, 16, 4] ![2560000, 640000, 640000, 1, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5698 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5698_hc hx


theorem leafT1_5699_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 2560000, 1, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 6400000000, 2560000, 1, 16, 4] ![2560000, 640000, 640000, 16, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5699 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5699_hc hx


theorem leafT1_5700_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 25600000000, 10240000, 4, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 64, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 25600000000, 10240000, 4, 64, 4] ![640000, 640000, 16000000, 64, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5700 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5700_hc hx


theorem leafT1_5701_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 25600000000, 10240000, 4, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 100, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 25600000000, 10240000, 4, 1, 4] ![640000, 640000, 16000000, 1, 100, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5701 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5701_hc hx


theorem leafT1_5702_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 25600000000, 10240000, 1, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 64, 100, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![2560000, 25600000000, 10240000, 1, 1, 4] ![640000, 640000, 16000000, 64, 100, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5702 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5702_hc hx


theorem leafT1_5704_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 4000000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 16, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 6400000000, 4000000, 1, 16, 1] ![160000, 160000, 640000, 16, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5704 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5704_hc hx


theorem leafT1_5705_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 2560000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 640000, 16, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 6400000000, 2560000, 1, 16, 1] ![2560000, 160000, 640000, 16, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5705 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5705_hc hx


theorem leafT1_5706_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 2560000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 2560000, 1, 16, 1] ![2560000, 640000, 640000, 16, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5706 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5706_hc hx


theorem leafT1_5707_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 2560000, 4, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 6400000000, 2560000, 4, 25, 4] ![2560000, 640000, 640000, 1, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5707 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5707_hc hx


theorem leafT1_5708_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 25600000000, 10240000, 16, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 4, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 25600000000, 10240000, 16, 100, 4] ![640000, 640000, 16000000, 4, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5708 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5708_hc hx


theorem leafT1_5709_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 25600000000, 10240000, 16, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 25, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 25600000000, 10240000, 16, 1, 4] ![640000, 640000, 16000000, 25, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5709 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5709_hc hx


theorem leafT1_5710_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 25600000000, 10240000, 25, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 4, 16, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] ![2560000, 25600000000, 10240000, 25, 1, 4] ![640000, 640000, 16000000, 4, 16, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5710 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5710_hc hx


theorem leafT1_5712_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 4000000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 6400000000, 4000000, 4, 25, 1] ![160000, 160000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5712 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5712_hc hx


theorem leafT1_5713_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 2560000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 6400000000, 2560000, 4, 25, 1] ![2560000, 160000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5713 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5713_hc hx


theorem leafT1_5714_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 2560000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 2560000, 4, 25, 1] ![2560000, 640000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5714 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5714_hc hx


theorem leafT1_5715_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 2560000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 6400000000, 2560000, 1, 25, 4] ![2560000, 640000, 640000, 16, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5715 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5715_hc hx


theorem leafT1_5716_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 25600000000, 10240000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 1, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![2560000, 25600000000, 10240000, 4, 100, 4] ![640000, 640000, 16000000, 1, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5716 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5716_hc hx


theorem leafT1_5720_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 25600000000, 16000000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 64, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 25600000000, 16000000, 4, 100, 4] ![640000, 640000, 2560000, 64, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5720 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5720_hc hx


theorem leafT1_5721_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 25600000000, 16000000, 4, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 25600000000, 16000000, 4, 1, 4] ![640000, 640000, 2560000, 1, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5721 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5721_hc hx


theorem leafT1_5723_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 2560000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 640000, 16, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 6400000000, 2560000, 1, 25, 1] ![2560000, 160000, 640000, 16, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5723 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5723_hc hx


theorem leafT1_5724_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 2560000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 2560000, 1, 25, 1] ![2560000, 640000, 640000, 16, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5724 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5724_hc hx


theorem leafT1_5725_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 1600000000, 160000, 1, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 2560000, 4, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 1600000000, 160000, 1, 4, 1] ![640000, 160000, 2560000, 4, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5725 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5725_hc hx


theorem leafT1_5726_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 1, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 4, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 640000, 1, 4, 1] ![640000, 640000, 2560000, 4, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5726 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5726_hc hx


theorem leafT1_5727_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 2560000, 4, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 6400000000, 2560000, 4, 4, 16] ![640000, 640000, 640000, 1, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5727 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5727_hc hx


theorem leafT1_5728_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 10240000, 16, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 25, 1, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 25600000000, 10240000, 16, 16, 100] ![640000, 640000, 16000000, 25, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5728 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5728_hc hx


theorem leafT1_5731_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 4000000, 4, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 1, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 6400000000, 4000000, 4, 4, 25] ![160000, 160000, 640000, 1, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5731 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5731_hc hx


theorem leafT1_5732_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 2560000, 4, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 1, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 2560000, 4, 4, 25] ![160000, 640000, 640000, 1, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5732 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5732_hc hx


theorem leafT1_5733_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 2560000, 4, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 2560000, 4, 4, 25] ![640000, 640000, 640000, 1, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5733 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5733_hc hx


theorem leafT1_5734_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 10240000, 16, 4, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 25, 25, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 25600000000, 10240000, 16, 4, 64] ![640000, 640000, 16000000, 25, 25, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5734 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5734_hc hx


theorem leafT1_5737_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 4000000, 4, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 1, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 6400000000, 4000000, 4, 1, 16] ![160000, 160000, 640000, 1, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5737 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5737_hc hx


theorem leafT1_5738_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 2560000, 4, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 1, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 2560000, 4, 1, 16] ![160000, 640000, 640000, 1, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5738 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5738_hc hx


theorem leafT1_5739_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 2560000, 4, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 6400000000, 2560000, 4, 1, 16] ![640000, 640000, 640000, 1, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5739 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5739_hc hx


theorem leafT1_5741_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 16000000, 16, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 25, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 25600000000, 16000000, 16, 4, 100] ![640000, 640000, 2560000, 25, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5741 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5741_hc hx


theorem leafT1_5744_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 10240000, 16, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 16000000, 25, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 640000, 10240000, 16, 4, 100] ![640000, 2560000, 16000000, 25, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5744 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5744_hc hx


#print axioms leafT1_5655

end Kepler.Text.TaylorSecond.NLI6.Has1Family
