/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Leaves782S3_029 — lane
`t11-782-s3-close-w1` (2026-12-09).  782 S3 cert shard 029 (T1 z-design): 64 leaves.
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

theorem leafT1_7321_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 1600000000, 1600000000, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 1600000000, 1600000000, 4, 1] ![2560000, 640000, 640000, 1, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7321 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7321_hc hx


theorem leafT1_7322_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 6400000000, 4, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 6400000000, 6400000000, 4, 16, 4] ![640000, 640000, 640000, 16, 25, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7322 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7322_hc hx


theorem leafT1_7323_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 25600000000, 25600000000, 16, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 640000, 640000, 4, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![10240000, 25600000000, 25600000000, 16, 64, 4] ![16000000, 640000, 640000, 4, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7323 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7323_hc hx


theorem leafT1_7324_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 25600000000, 25600000000, 16, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 640000, 640000, 4, 100, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![10240000, 25600000000, 25600000000, 16, 1, 4] ![16000000, 640000, 640000, 4, 100, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7324 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7324_hc hx


theorem leafT1_7326_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 6400000000, 6400000000, 4, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 160000, 1, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 6400000000, 6400000000, 4, 16, 1] ![640000, 160000, 160000, 1, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7326 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7326_hc hx


theorem leafT1_7327_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 160000, 4, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 1, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 6400000000, 160000, 4, 16, 1] ![640000, 160000, 640000, 1, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7327 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7327_hc hx


theorem leafT1_7328_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 160000, 6400000000, 4, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 160000, 6400000000, 4, 16, 1] ![640000, 640000, 640000, 1, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7328 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7328_hc hx


theorem leafT1_7330_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![16000000, 25600000000, 25600000000, 4, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 64, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![16000000, 25600000000, 25600000000, 4, 64, 4] ![2560000, 640000, 640000, 64, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7330 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7330_hc hx


theorem leafT1_7332_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 25600000000, 640000, 4, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 640000, 2560000, 64, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![10240000, 25600000000, 640000, 4, 64, 4] ![16000000, 640000, 2560000, 64, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7332 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7332_hc hx


theorem leafT1_7334_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 6400000000, 160000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 16, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 6400000000, 160000, 1, 16, 1] ![640000, 160000, 640000, 16, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7334 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7334_hc hx


theorem leafT1_7335_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 640000, 25600000000, 4, 64, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 2560000, 640000, 64, 100, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] ![10240000, 640000, 25600000000, 4, 64, 4] ![16000000, 2560000, 640000, 64, 100, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7335 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7335_hc hx


theorem leafT1_7337_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 160000, 6400000000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 160000, 16, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 160000, 6400000000, 1, 16, 1] ![640000, 640000, 160000, 16, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7337 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7337_hc hx


theorem leafT1_7338_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 160000, 160000, 1, 16, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 160000, 160000, 1, 16, 1] ![640000, 640000, 640000, 16, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7338 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7338_hc hx


theorem leafT1_7339_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 6400000000, 4, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 6400000000, 6400000000, 4, 25, 4] ![640000, 640000, 640000, 1, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7339 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7339_hc hx


theorem leafT1_7341_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 6400000000, 6400000000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 160000, 16, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![4000000, 6400000000, 6400000000, 1, 25, 4] ![640000, 160000, 160000, 16, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7341 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7341_hc hx


theorem leafT1_7342_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 160000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 16, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 6400000000, 160000, 1, 25, 4] ![640000, 160000, 640000, 16, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7342 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7342_hc hx


theorem leafT1_7343_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 160000, 6400000000, 1, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 160000, 6400000000, 1, 25, 4] ![640000, 640000, 640000, 16, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7343 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7343_hc hx


theorem leafT1_7345_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 6400000000, 6400000000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 160000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 6400000000, 6400000000, 4, 25, 1] ![640000, 160000, 160000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7345 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7345_hc hx


theorem leafT1_7346_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 25600000000, 640000, 16, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 640000, 2560000, 4, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![10240000, 25600000000, 640000, 16, 100, 4] ![16000000, 640000, 2560000, 4, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7346 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7346_hc hx


theorem leafT1_7348_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 6400000000, 160000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 6400000000, 160000, 4, 25, 1] ![640000, 160000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7348 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7348_hc hx


theorem leafT1_7349_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 640000, 25600000000, 16, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 2560000, 640000, 4, 16, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] ![10240000, 640000, 25600000000, 16, 100, 4] ![16000000, 2560000, 640000, 4, 16, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7349 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7349_hc hx


theorem leafT1_7351_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 160000, 6400000000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 160000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 160000, 6400000000, 4, 25, 1] ![640000, 640000, 160000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7351 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7351_hc hx


theorem leafT1_7352_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 160000, 160000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 160000, 160000, 4, 25, 1] ![640000, 640000, 640000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7352 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7352_hc hx


theorem leafT1_7355_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![16000000, 25600000000, 640000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 2560000, 64, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![16000000, 25600000000, 640000, 4, 100, 4] ![2560000, 640000, 2560000, 64, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7355 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7355_hc hx


theorem leafT1_7358_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 160000, 6400000000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 160000, 16, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 160000, 6400000000, 1, 25, 1] ![640000, 640000, 160000, 16, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7358 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7358_hc hx


theorem leafT1_7359_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 640000, 640000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 2560000, 2560000, 64, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![10240000, 640000, 640000, 4, 100, 4] ![16000000, 2560000, 2560000, 64, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7359 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7359_hc hx


theorem leafT1_7361_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 160000, 160000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 160000, 160000, 1, 25, 1] ![640000, 640000, 640000, 16, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7361 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7361_hc hx


theorem leafT1_7362_hc : corner64OK ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 1600000000, 1600000000, 1, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 160000, 4, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 1600000000, 1600000000, 1, 4, 1] ![2560000, 160000, 160000, 4, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7362 : ∀ x, (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7362_hc hx


theorem leafT1_7363_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 640000, 4, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 16, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 6400000000, 640000, 4, 16, 4] ![640000, 640000, 2560000, 16, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7363 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7363_hc hx


theorem leafT1_7364_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 640000, 4, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 16, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 6400000000, 640000, 4, 25, 4] ![640000, 640000, 2560000, 16, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7364 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7364_hc hx


theorem leafT1_7365_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 640000, 4, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 6400000000, 640000, 4, 25, 1] ![640000, 640000, 2560000, 1, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7365 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7365_hc hx


theorem leafT1_7366_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 25600000000, 2560000, 4, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 640000, 640000, 64, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![10240000, 25600000000, 2560000, 4, 100, 4] ![16000000, 640000, 640000, 64, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7366 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7366_hc hx


theorem leafT1_7368_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 6400000000, 640000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 160000, 16, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 6400000000, 640000, 1, 25, 1] ![640000, 160000, 160000, 16, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7368 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7368_hc hx


theorem leafT1_7369_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 160000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 2560000, 16, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 6400000000, 160000, 1, 25, 1] ![640000, 160000, 2560000, 16, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7369 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7369_hc hx


theorem leafT1_7370_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 160000, 640000, 1, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 16, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 160000, 640000, 1, 25, 1] ![640000, 640000, 2560000, 16, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7370 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7370_hc hx


theorem leafT1_7371_hc : corner64OK ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 1600000000, 160000, 1, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 640000, 4, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 1600000000, 160000, 1, 4, 1] ![2560000, 160000, 640000, 4, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7371 : ∀ x, (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7371_hc hx


theorem leafT1_7372_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 1600000000, 1, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 4, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 1600000000, 1, 4, 1] ![2560000, 640000, 640000, 4, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7372 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(129151 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7372_hc hx


theorem leafT1_7436_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 6400000000, 6400000000, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 6400000000, 6400000000, 6400000000, 4, 4] ![640000, 640000, 640000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7436 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7436_hc hx


theorem leafT1_7437_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 25600000000, 25600000000, 4, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 640000, 640000, 16, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![10240000, 25600000000, 25600000000, 4, 16, 16] ![16000000, 640000, 640000, 16, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7437 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7437_hc hx


theorem leafT1_7438_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 25600000000, 25600000000, 4, 1, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 640000, 640000, 16, 4, 1] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩] ![10240000, 25600000000, 25600000000, 4, 1, 16] ![16000000, 640000, 640000, 16, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7438 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7438_hc hx


theorem leafT1_7440_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 6400000000, 6400000000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 160000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![4000000, 6400000000, 6400000000, 1, 4, 4] ![640000, 160000, 160000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7440 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7440_hc hx


theorem leafT1_7441_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 160000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 6400000000, 160000, 1, 4, 4] ![640000, 160000, 640000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7441 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7441_hc hx


theorem leafT1_7442_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 160000, 6400000000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 160000, 6400000000, 1, 4, 4] ![640000, 640000, 640000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7442 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7442_hc hx


theorem leafT1_7443_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 25600000000, 25600000000, 25600000000, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 640000, 640000, 4, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![10240000, 25600000000, 25600000000, 25600000000, 16, 4] ![16000000, 640000, 640000, 4, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7443 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7443_hc hx


theorem leafT1_7445_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 6400000000, 6400000000, 6400000000, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 160000, 1, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 6400000000, 6400000000, 6400000000, 4, 1] ![640000, 160000, 160000, 1, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7445 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7445_hc hx


theorem leafT1_7446_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 160000, 6400000000, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 1, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 6400000000, 160000, 6400000000, 4, 1] ![640000, 160000, 640000, 1, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7446 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7446_hc hx


theorem leafT1_7447_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 160000, 6400000000, 6400000000, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 160000, 6400000000, 6400000000, 4, 1] ![640000, 640000, 640000, 1, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7447 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7447_hc hx


theorem leafT1_7449_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![16000000, 25600000000, 25600000000, 4, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![16000000, 25600000000, 25600000000, 4, 16, 4] ![2560000, 640000, 640000, 16, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7449 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7449_hc hx


theorem leafT1_7450_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![16000000, 25600000000, 25600000000, 4, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 4, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![16000000, 25600000000, 25600000000, 4, 1, 4] ![2560000, 640000, 640000, 16, 4, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7450 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7450_hc hx


theorem leafT1_7452_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 25600000000, 640000, 4, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 640000, 2560000, 16, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![10240000, 25600000000, 640000, 4, 16, 4] ![16000000, 640000, 2560000, 16, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7452 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7452_hc hx


theorem leafT1_7454_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 6400000000, 160000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 6400000000, 160000, 1, 4, 1] ![640000, 160000, 640000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7454 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7454_hc hx


theorem leafT1_7455_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 640000, 25600000000, 4, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 2560000, 640000, 16, 4, 25] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] ![10240000, 640000, 25600000000, 4, 16, 4] ![16000000, 2560000, 640000, 16, 4, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7455 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7455_hc hx


theorem leafT1_7457_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 160000, 6400000000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 160000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 160000, 6400000000, 1, 4, 1] ![640000, 640000, 160000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7457 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7457_hc hx


theorem leafT1_7458_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 160000, 160000, 1, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 160000, 160000, 1, 4, 1] ![640000, 640000, 640000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7458 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7458_hc hx


theorem leafT1_7476_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![16000000, 25600000000, 25600000000, 25600000000, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 4, 25, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] ![16000000, 25600000000, 25600000000, 25600000000, 4, 4] ![2560000, 640000, 640000, 4, 25, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7476 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7476_hc hx


theorem leafT1_7478_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 25600000000, 640000, 25600000000, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 640000, 2560000, 4, 25, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] ![10240000, 25600000000, 640000, 25600000000, 4, 4] ![16000000, 640000, 2560000, 4, 25, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7478 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7478_hc hx


theorem leafT1_7480_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 6400000000, 160000, 6400000000, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 1, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 6400000000, 160000, 6400000000, 1, 1] ![640000, 160000, 640000, 1, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7480 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7480_hc hx


theorem leafT1_7484_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 160000, 160000, 6400000000, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 160000, 160000, 6400000000, 1, 1] ![640000, 640000, 640000, 1, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7484 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(249151 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7484_hc hx


theorem leafT1_7487_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![16000000, 25600000000, 640000, 4, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 2560000, 16, 25, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] ![16000000, 25600000000, 640000, 4, 4, 4] ![2560000, 640000, 2560000, 16, 25, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7487 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7487_hc hx


theorem leafT1_7492_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![10240000, 640000, 640000, 4, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![16000000, 2560000, 2560000, 16, 25, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] ![10240000, 640000, 640000, 4, 4, 4] ![16000000, 2560000, 2560000, 16, 25, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7492 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7492_hc hx


theorem leafT1_7494_hc : corner64OK ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![4000000, 160000, 160000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![4000000, 160000, 160000, 1, 1, 1] ![640000, 640000, 640000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7494 : ∀ x, (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(249151 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7494_hc hx


theorem leafT1_7495_hc : corner64OK ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 1600000000, 1600000000, 1600000000, 1, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 160000, 1, 16, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 1600000000, 1600000000, 1600000000, 1, 1] ![2560000, 160000, 160000, 1, 16, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7495 : ∀ x, (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7495_hc hx


theorem leafT1_7496_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 640000, 6400000000, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 6400000000, 640000, 6400000000, 4, 4] ![640000, 640000, 2560000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7496 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7496_hc hx


theorem leafT1_7497_hc : corner64OK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 6400000000, 640000, 6400000000, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 4, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 6400000000, 640000, 6400000000, 1, 4] ![640000, 640000, 2560000, 4, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_7497 : ∀ x, (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(3 : Int), 0⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_7497_hc hx


#print axioms leafT1_7321

end Kepler.Text.TaylorSecond.NLI6.Has1Family
