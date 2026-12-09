/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Leaves782S3_013 — lane
`t11-782-s3-close-w1` (2026-12-09).  782 S3 cert shard 013 (T1 z-design): 64 leaves.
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

theorem leafT1_3811_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 640000, 16, 1, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 2560000, 25, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 25600000000, 640000, 16, 1, 100] ![2560000, 640000, 2560000, 25, 100, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3811 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3811_hc hx


theorem leafT1_3813_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(580661 : Int), 159999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 25600000000, 16, 64, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 4, 100, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(580661 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(580661 : Int), 159999⟩] ![640000, 640000, 25600000000, 16, 64, 100] ![2560000, 2560000, 640000, 4, 100, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3813 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(580661 : Int), 159999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(580661 : Int), 159999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3813_hc hx


theorem leafT1_3814_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 25600000000, 16, 64, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 25, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 640000, 25600000000, 16, 64, 1] ![2560000, 2560000, 640000, 25, 100, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3814 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3814_hc hx


theorem leafT1_3816_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 4, 16, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 160000, 4, 16, 25] ![640000, 640000, 640000, 1, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3816 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3816_hc hx


theorem leafT1_3833_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 640000, 16, 100, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 2560000, 25, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 640000, 640000, 16, 100, 100] ![2560000, 2560000, 2560000, 25, 16, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3833 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3833_hc hx


theorem leafT1_3837_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 1, 16, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 16, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 160000, 1, 16, 16] ![160000, 640000, 640000, 16, 25, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3837 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3837_hc hx


theorem leafT1_3839_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 160000, 1, 16, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 16, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 6400000000, 160000, 1, 16, 16] ![640000, 160000, 640000, 16, 25, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3839 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3839_hc hx


theorem leafT1_3840_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 6400000000, 1, 16, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 160000, 6400000000, 1, 16, 16] ![640000, 640000, 640000, 16, 25, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3840 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3840_hc hx


theorem leafT1_3844_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 1, 16, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 160000, 1, 16, 25] ![640000, 640000, 640000, 16, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3844 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3844_hc hx


theorem leafT1_3850_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 640000, 4, 16, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 6400000000, 640000, 4, 16, 16] ![640000, 640000, 2560000, 1, 25, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3850 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3850_hc hx


theorem leafT1_3851_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 2560000, 16, 64, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 25, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 25600000000, 2560000, 16, 64, 100] ![640000, 640000, 640000, 25, 100, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3851 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3851_hc hx


theorem leafT1_3853_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 160000, 4, 16, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 2560000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 6400000000, 160000, 4, 16, 25] ![160000, 160000, 2560000, 1, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3853 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3853_hc hx


theorem leafT1_3854_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 640000, 4, 16, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 2560000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 640000, 4, 16, 25] ![160000, 640000, 2560000, 1, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3854 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3854_hc hx


theorem leafT1_3855_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 640000, 4, 16, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 640000, 4, 16, 25] ![640000, 640000, 2560000, 1, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3855 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3855_hc hx


theorem leafT1_3856_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 2560000, 16, 100, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 25, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 25600000000, 2560000, 16, 100, 64] ![640000, 640000, 640000, 25, 16, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3856 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3856_hc hx


theorem leafT1_3857_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 2560000, 25, 100, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 1, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 25600000000, 2560000, 25, 100, 64] ![640000, 640000, 640000, 4, 1, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3857 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3857_hc hx


theorem leafT1_3859_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 160000, 4, 25, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 2560000, 1, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 6400000000, 160000, 4, 25, 16] ![160000, 160000, 2560000, 1, 4, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3859 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3859_hc hx


theorem leafT1_3860_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 640000, 4, 25, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 2560000, 1, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 640000, 4, 25, 16] ![160000, 640000, 2560000, 1, 4, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3860 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3860_hc hx


theorem leafT1_3861_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 640000, 4, 25, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 6400000000, 640000, 4, 25, 16] ![640000, 640000, 2560000, 1, 4, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3861 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3861_hc hx


theorem leafT1_3863_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 640000, 16, 100, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 25, 1, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 25600000000, 640000, 16, 100, 100] ![640000, 640000, 10240000, 25, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3863 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3863_hc hx


theorem leafT1_3866_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 2560000, 16, 100, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 25, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 640000, 2560000, 16, 100, 100] ![640000, 2560000, 640000, 25, 16, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3866 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3866_hc hx


theorem leafT1_3868_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 4, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 2560000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 160000, 4, 25, 25] ![160000, 640000, 2560000, 1, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3868 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3868_hc hx


theorem leafT1_3869_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 2560000, 16, 100, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 4, 1, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 25600000000, 2560000, 16, 100, 100] ![2560000, 640000, 640000, 4, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3869 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3869_hc hx


theorem leafT1_3871_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 160000, 4, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 2560000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 160000, 4, 25, 25] ![640000, 160000, 2560000, 1, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3871 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3871_hc hx


theorem leafT1_3872_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 4, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 640000, 4, 25, 25] ![640000, 640000, 2560000, 1, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3872 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3872_hc hx


theorem leafT1_3873_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 640000, 1, 16, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 16, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 6400000000, 640000, 1, 16, 16] ![640000, 640000, 2560000, 16, 25, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3873 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3873_hc hx


theorem leafT1_3875_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 640000, 4, 64, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 1, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 25600000000, 640000, 4, 64, 100] ![640000, 640000, 10240000, 1, 100, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3875 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3875_hc hx


theorem leafT1_3877_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 2560000, 4, 64, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 640000, 2560000, 4, 64, 100] ![640000, 2560000, 640000, 1, 100, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3877 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3877_hc hx


theorem leafT1_3879_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 1, 16, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 2560000, 16, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 160000, 1, 16, 25] ![160000, 640000, 2560000, 16, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3879 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3879_hc hx


theorem leafT1_3880_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 2560000, 4, 64, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 64, 1, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 25600000000, 2560000, 4, 64, 100] ![2560000, 640000, 640000, 64, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3880 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3880_hc hx


theorem leafT1_3882_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 160000, 1, 16, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 2560000, 16, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 160000, 1, 16, 25] ![640000, 160000, 2560000, 16, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3882 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3882_hc hx


theorem leafT1_3883_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 1, 16, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 16, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 640000, 1, 16, 25] ![640000, 640000, 2560000, 16, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3883 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3883_hc hx


theorem leafT1_3885_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 640000, 4, 100, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 1, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 25600000000, 640000, 4, 100, 64] ![640000, 640000, 10240000, 1, 16, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3885 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3885_hc hx


theorem leafT1_3886_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 640000, 1, 100, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 64, 1, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 25600000000, 640000, 1, 100, 64] ![640000, 640000, 10240000, 64, 1, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3886 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3886_hc hx


theorem leafT1_3888_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 2560000, 4, 100, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 640000, 2560000, 4, 100, 64] ![640000, 2560000, 640000, 1, 16, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3888 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3888_hc hx


theorem leafT1_3890_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 1, 25, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 2560000, 16, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 160000, 1, 25, 16] ![160000, 640000, 2560000, 16, 4, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3890 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3890_hc hx


theorem leafT1_3891_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 640000, 1, 25, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 16, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 6400000000, 640000, 1, 25, 16] ![640000, 640000, 2560000, 16, 4, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3891 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3891_hc hx


theorem leafT1_3894_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 640000, 4, 100, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 10240000, 1, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 640000, 640000, 4, 100, 100] ![640000, 2560000, 10240000, 1, 16, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3894 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3894_hc hx


theorem leafT1_3897_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 640000, 4, 100, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 10240000, 64, 1, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 25600000000, 640000, 4, 100, 100] ![2560000, 640000, 10240000, 64, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3897 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3897_hc hx


theorem leafT1_3899_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 2560000, 4, 100, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 1, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 640000, 2560000, 4, 100, 100] ![2560000, 2560000, 640000, 1, 16, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3899 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3899_hc hx


theorem leafT1_3901_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 1, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 16, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 160000, 1, 25, 25] ![640000, 640000, 2560000, 16, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3901 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3901_hc hx


theorem leafT1_3954_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 640000, 4, 16, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 640000, 640000, 4, 16, 16] ![640000, 2560000, 2560000, 1, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3954 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3954_hc hx


theorem leafT1_3955_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 640000, 1, 16, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 16, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 640000, 640000, 1, 16, 16] ![640000, 2560000, 2560000, 16, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3955 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3955_hc hx


theorem leafT1_3956_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 640000, 1, 25, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 16, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 640000, 640000, 1, 25, 16] ![640000, 2560000, 2560000, 16, 4, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3956 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3956_hc hx


theorem leafT1_3957_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 2560000, 4, 100, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 2560000, 2560000, 4, 100, 100] ![640000, 640000, 640000, 1, 16, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3957 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3957_hc hx


theorem leafT1_3959_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 160000, 1, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 2560000, 16, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 640000, 160000, 1, 25, 25] ![160000, 160000, 2560000, 16, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3959 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3959_hc hx


theorem leafT1_3960_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 640000, 1, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 2560000, 16, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 640000, 1, 25, 25] ![160000, 2560000, 2560000, 16, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3960 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3960_hc hx


theorem leafT1_3961_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 640000, 1, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 16, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 640000, 640000, 1, 25, 25] ![640000, 2560000, 2560000, 16, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3961 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3961_hc hx


theorem leafT1_3962_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 6400000000, 4, 16, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![640000, 6400000000, 6400000000, 4, 16, 16] ![2560000, 640000, 640000, 16, 25, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3962 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3962_hc hx


theorem leafT1_3963_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 6400000000, 4, 16, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 6400000000, 6400000000, 4, 16, 25] ![2560000, 640000, 640000, 1, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3963 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3963_hc hx


theorem leafT1_3965_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 6400000000, 1, 16, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 160000, 16, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 6400000000, 1, 16, 25] ![2560000, 160000, 160000, 16, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3965 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3965_hc hx


theorem leafT1_3966_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 160000, 1, 16, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 640000, 16, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 6400000000, 160000, 1, 16, 25] ![2560000, 160000, 640000, 16, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3966 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3966_hc hx


theorem leafT1_3967_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 6400000000, 1, 16, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 160000, 6400000000, 1, 16, 25] ![2560000, 640000, 640000, 16, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3967 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3967_hc hx


theorem leafT1_3974_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 6400000000, 4, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 160000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 6400000000, 4, 25, 25] ![2560000, 160000, 160000, 1, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3974 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3974_hc hx


theorem leafT1_3975_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 160000, 4, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 640000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 6400000000, 160000, 4, 25, 25] ![2560000, 160000, 640000, 1, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3975 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3975_hc hx


theorem leafT1_3976_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 6400000000, 4, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 160000, 6400000000, 4, 25, 25] ![2560000, 640000, 640000, 1, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3976 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3976_hc hx


theorem leafT1_3979_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 160000, 1, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 640000, 16, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 160000, 1, 25, 25] ![2560000, 160000, 640000, 16, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3979 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3979_hc hx


theorem leafT1_3982_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 160000, 1, 25, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 160000, 160000, 1, 25, 25] ![2560000, 640000, 640000, 16, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3982 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3982_hc hx


theorem leafT1_3983_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 1600000000, 160000, 1, 4, 4] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 4, 1, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 1600000000, 160000, 1, 4, 4] ![640000, 160000, 640000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3983 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3983_hc hx


theorem leafT1_3984_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 1600000000, 1, 4, 4] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 1, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 1600000000, 1, 4, 4] ![640000, 640000, 640000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3984 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3984_hc hx


theorem leafT1_3988_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 640000, 16, 64, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 2560000, 25, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 640000, 640000, 16, 64, 16] ![2560000, 2560000, 2560000, 25, 100, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3988 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3988_hc hx


theorem leafT1_3994_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(562359 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 640000, 16, 64, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 25, 1, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(562359 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(562359 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩] ![25600000000, 25600000000, 640000, 16, 64, 16] ![640000, 640000, 10240000, 25, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3994 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(562359 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(105151 : Int), 31999⟩, ⟨(562359 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3994_hc hx


theorem leafT1_3998_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 2560000, 16, 64, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 25, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 640000, 2560000, 16, 64, 16] ![640000, 2560000, 640000, 25, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_3998 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_3998_hc hx


theorem leafT1_4001_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 4, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 2560000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 160000, 160000, 4, 16, 4] ![160000, 640000, 2560000, 1, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_4001 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_4001_hc hx


#print axioms leafT1_3811

end Kepler.Text.TaylorSecond.NLI6.Has1Family
