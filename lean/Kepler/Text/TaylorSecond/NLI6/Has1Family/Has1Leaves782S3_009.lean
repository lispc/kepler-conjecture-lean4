/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Leaves782S3_009 — lane
`t11-782-s3-close-w1` (2026-12-09).  782 S3 cert shard 009 (T1 z-design): 64 leaves.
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

theorem leafT1_2739_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 640000, 4, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 1, 1, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩] ![25600000000, 25600000000, 640000, 4, 100, 16] ![640000, 640000, 10240000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2739 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2739_hc hx


theorem leafT1_2743_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 2560000, 4, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 640000, 2560000, 4, 100, 16] ![640000, 2560000, 640000, 1, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2743 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2743_hc hx


theorem leafT1_2746_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 2560000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 160000, 160000, 1, 25, 4] ![160000, 640000, 2560000, 4, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2746 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2746_hc hx


theorem leafT1_2747_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 2560000, 4, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 25600000000, 2560000, 4, 100, 16] ![2560000, 640000, 640000, 1, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2747 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2747_hc hx


theorem leafT1_2750_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 160000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 2560000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 6400000000, 160000, 1, 25, 4] ![640000, 160000, 2560000, 4, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2750 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2750_hc hx


theorem leafT1_2751_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 640000, 1, 25, 4] ![640000, 640000, 2560000, 4, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2751 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2751_hc hx


theorem leafT1_2754_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 2560000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 1, 1, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![640000, 640000, 2560000, 4, 100, 4] ![2560000, 2560000, 640000, 1, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2754 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2754_hc hx


theorem leafT1_2758_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 640000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 10240000, 1, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 640000, 4, 100, 4] ![2560000, 2560000, 10240000, 1, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2758 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2758_hc hx


theorem leafT1_2759_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 640000, 1, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 10240000, 16, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 640000, 1, 100, 4] ![2560000, 2560000, 10240000, 16, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2759 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2759_hc hx


theorem leafT1_2761_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 6400000000, 6400000000, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 640000, 6400000000, 6400000000, 16, 4] ![640000, 2560000, 640000, 1, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2761 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2761_hc hx


theorem leafT1_2762_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 25600000000, 25600000000, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 16, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] ![25600000000, 2560000, 25600000000, 25600000000, 100, 16] ![640000, 640000, 640000, 1, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2762 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2762_hc hx


theorem leafT1_2765_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 6400000000, 6400000000, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 160000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 160000, 6400000000, 6400000000, 25, 4] ![160000, 2560000, 160000, 1, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2765 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2765_hc hx


theorem leafT1_2766_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 160000, 6400000000, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 640000, 160000, 6400000000, 25, 4] ![160000, 2560000, 640000, 1, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2766 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2766_hc hx


theorem leafT1_2767_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 6400000000, 6400000000, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 640000, 6400000000, 6400000000, 25, 4] ![640000, 2560000, 640000, 1, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2767 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2767_hc hx


theorem leafT1_2768_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 25600000000, 25600000000, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 1, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 2560000, 25600000000, 25600000000, 64, 4] ![640000, 640000, 640000, 1, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2768 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2768_hc hx


theorem leafT1_2772_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 25600000000, 25600000000, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 1, 100, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 640000, 25600000000, 25600000000, 64, 4] ![640000, 10240000, 640000, 1, 100, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2772 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2772_hc hx


theorem leafT1_2773_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 25600000000, 1, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 4, 100, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 640000, 25600000000, 1, 64, 4] ![640000, 10240000, 640000, 4, 100, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2773 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2773_hc hx


theorem leafT1_2774_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 25600000000, 1, 64, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 4, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 640000, 25600000000, 1, 64, 25] ![640000, 10240000, 640000, 4, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2774 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2774_hc hx


theorem leafT1_2776_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 640000, 25600000000, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 100, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 640000, 25600000000, 64, 4] ![640000, 640000, 2560000, 1, 100, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2776 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2776_hc hx


theorem leafT1_2777_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 640000, 1, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 4, 100, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 2560000, 640000, 1, 64, 4] ![640000, 640000, 2560000, 4, 100, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2777 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2777_hc hx


theorem leafT1_2778_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 640000, 1, 64, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 4, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 640000, 1, 64, 25] ![640000, 640000, 2560000, 4, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2778 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2778_hc hx


theorem leafT1_2780_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 6400000000, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 1, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 160000, 160000, 6400000000, 16, 1] ![160000, 2560000, 640000, 1, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2780 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2780_hc hx


theorem leafT1_2781_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 6400000000, 6400000000, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 6400000000, 6400000000, 16, 1] ![640000, 2560000, 640000, 1, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2781 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2781_hc hx


theorem leafT1_2783_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 25600000000, 25600000000, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 1, 1, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 640000, 25600000000, 25600000000, 100, 4] ![640000, 10240000, 640000, 1, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2783 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2783_hc hx


theorem leafT1_2788_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 640000, 25600000000, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 2560000, 1, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 640000, 640000, 25600000000, 100, 4] ![640000, 10240000, 2560000, 1, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2788 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2788_hc hx


theorem leafT1_2789_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 640000, 1, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 2560000, 4, 16, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 640000, 640000, 1, 100, 4] ![640000, 10240000, 2560000, 4, 16, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2789 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2789_hc hx


theorem leafT1_2791_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 25600000000, 25600000000, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 16, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] ![640000, 2560000, 25600000000, 25600000000, 100, 4] ![2560000, 640000, 640000, 1, 16, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2791 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2791_hc hx


theorem leafT1_2794_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 6400000000, 6400000000, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 160000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 6400000000, 6400000000, 25, 1] ![640000, 2560000, 160000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2794 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2794_hc hx


theorem leafT1_2795_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 640000, 25600000000, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 2560000, 1, 16, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 2560000, 640000, 25600000000, 100, 4] ![2560000, 640000, 2560000, 1, 16, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2795 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2795_hc hx


theorem leafT1_2796_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 640000, 1, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 2560000, 4, 16, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] ![640000, 2560000, 640000, 1, 100, 4] ![2560000, 640000, 2560000, 4, 16, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2796 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2796_hc hx


theorem leafT1_2797_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 640000, 1, 100, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 2560000, 4, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 2560000, 640000, 1, 100, 25] ![2560000, 640000, 2560000, 4, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2797 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2797_hc hx


theorem leafT1_2799_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 6400000000, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 160000, 6400000000, 25, 1] ![640000, 2560000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2799 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2799_hc hx


theorem leafT1_2800_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(598963 : Int), 159999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 25600000000, 4, 64, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 100, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(598963 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(598963 : Int), 159999⟩] ![25600000000, 2560000, 25600000000, 4, 64, 16] ![640000, 640000, 640000, 1, 100, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2800 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(598963 : Int), 159999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(598963 : Int), 159999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2800_hc hx


theorem leafT1_2803_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 6400000000, 1, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 160000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 160000, 6400000000, 1, 16, 4] ![160000, 2560000, 160000, 4, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2803 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2803_hc hx


theorem leafT1_2804_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 160000, 1, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 640000, 160000, 1, 16, 4] ![160000, 2560000, 640000, 4, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2804 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2804_hc hx


theorem leafT1_2805_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 6400000000, 1, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 640000, 6400000000, 1, 16, 4] ![640000, 2560000, 640000, 4, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2805 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2805_hc hx


theorem leafT1_2807_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 25600000000, 4, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 1, 16, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] ![25600000000, 640000, 25600000000, 4, 100, 16] ![640000, 10240000, 640000, 1, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2807 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2807_hc hx


theorem leafT1_2810_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 640000, 4, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 16, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] ![25600000000, 2560000, 640000, 4, 100, 16] ![640000, 640000, 2560000, 1, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2810 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2810_hc hx


theorem leafT1_2813_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 160000, 160000, 1, 25, 4] ![160000, 2560000, 640000, 4, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2813 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2813_hc hx


theorem leafT1_2814_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 25600000000, 4, 100, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 16, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] ![640000, 2560000, 25600000000, 4, 100, 16] ![2560000, 640000, 640000, 16, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2814 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2814_hc hx


theorem leafT1_2816_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 6400000000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 160000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 6400000000, 1, 25, 4] ![640000, 2560000, 160000, 4, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2816 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2816_hc hx


theorem leafT1_2817_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 160000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 640000, 160000, 1, 25, 4] ![640000, 2560000, 640000, 4, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2817 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2817_hc hx


theorem leafT1_2819_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 25600000000, 4, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 640000, 1, 100, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 640000, 25600000000, 4, 64, 4] ![640000, 10240000, 640000, 1, 100, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2819 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2819_hc hx


theorem leafT1_2822_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 640000, 4, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 100, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 2560000, 640000, 4, 64, 4] ![640000, 640000, 2560000, 1, 100, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2822 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2822_hc hx


theorem leafT1_2825_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 4, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 160000, 160000, 1, 16, 1] ![160000, 2560000, 640000, 4, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2825 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2825_hc hx


theorem leafT1_2826_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 25600000000, 4, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 100, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![640000, 2560000, 25600000000, 4, 64, 4] ![2560000, 640000, 640000, 16, 100, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2826 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2826_hc hx


theorem leafT1_2828_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 6400000000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 160000, 4, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 6400000000, 1, 16, 1] ![640000, 2560000, 160000, 4, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2828 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2828_hc hx


theorem leafT1_2829_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 160000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 4, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 160000, 1, 16, 1] ![640000, 2560000, 640000, 4, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2829 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2829_hc hx


theorem leafT1_2832_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 640000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 2560000, 1, 1, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 640000, 640000, 4, 100, 4] ![640000, 10240000, 2560000, 1, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2832 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2832_hc hx


theorem leafT1_2837_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 25600000000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 10240000, 640000, 1, 16, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] ![640000, 640000, 25600000000, 4, 100, 4] ![2560000, 10240000, 640000, 1, 16, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2837 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2837_hc hx


theorem leafT1_2840_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 640000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 2560000, 1, 16, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] ![640000, 2560000, 640000, 4, 100, 4] ![2560000, 640000, 2560000, 1, 16, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2840 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2840_hc hx


theorem leafT1_2843_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 4, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 160000, 1, 25, 1] ![640000, 2560000, 640000, 4, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2843 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2843_hc hx


theorem leafT1_2844_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 640000, 6400000000, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 1, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 640000, 640000, 6400000000, 16, 4] ![640000, 2560000, 2560000, 1, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2844 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2844_hc hx


theorem leafT1_2845_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 640000, 6400000000, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 640000, 640000, 6400000000, 25, 4] ![640000, 2560000, 2560000, 1, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2845 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2845_hc hx


theorem leafT1_2846_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 2560000, 25600000000, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 2560000, 25600000000, 100, 4] ![640000, 640000, 640000, 1, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2846 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2846_hc hx


theorem leafT1_2847_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 2560000, 25600000000, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 16, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 2560000, 2560000, 25600000000, 1, 4] ![640000, 640000, 640000, 1, 16, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2847 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(489151 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2847_hc hx


theorem leafT1_2849_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 2560000, 1, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 2560000, 1, 100, 4] ![640000, 640000, 640000, 4, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2849 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(489151 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2849_hc hx


theorem leafT1_2851_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 160000, 6400000000, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 2560000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 640000, 160000, 6400000000, 25, 1] ![160000, 160000, 2560000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2851 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2851_hc hx


theorem leafT1_2852_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 640000, 6400000000, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 2560000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 160000, 640000, 6400000000, 25, 1] ![160000, 2560000, 2560000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2852 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2852_hc hx


theorem leafT1_2853_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 640000, 6400000000, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 640000, 6400000000, 25, 1] ![640000, 2560000, 2560000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2853 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2853_hc hx


theorem leafT1_2854_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 640000, 1, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 640000, 640000, 1, 16, 4] ![640000, 2560000, 2560000, 4, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2854 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2854_hc hx


theorem leafT1_2855_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 2560000, 4, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 100, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 2560000, 4, 64, 4] ![640000, 640000, 640000, 1, 100, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2855 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(507453 : Int), 159999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2855_hc hx


theorem leafT1_2856_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 2560000, 1, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 2560000, 2560000, 1, 64, 4] ![640000, 640000, 640000, 16, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2856 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2856_hc hx


theorem leafT1_2857_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 2560000, 1, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 100, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![25600000000, 2560000, 2560000, 1, 1, 4] ![640000, 640000, 640000, 16, 100, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_2857 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(507453 : Int), 159999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_2857_hc hx


#print axioms leafT1_2739

end Kepler.Text.TaylorSecond.NLI6.Has1Family
