/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Leaves782S3_035 — lane
`t11-782-s3-close-w1` (2026-12-09).  782 S3 cert shard 035 (T1 z-design): 64 leaves.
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

theorem leafT1_21023_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 10240000, 64, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 16000000, 1, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 640000, 10240000, 64, 16, 100] ![2560000, 2560000, 16000000, 1, 4, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21023 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21023_hc hx


theorem leafT1_21025_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 4000000, 16, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 4000000, 16, 4, 25] ![640000, 640000, 640000, 25, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21025 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21025_hc hx


theorem leafT1_21028_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 16000000, 64, 4, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 1, 256, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 640000, 16000000, 64, 4, 64] ![640000, 2560000, 2560000, 1, 256, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21028 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21028_hc hx


theorem leafT1_21031_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 16000000, 64, 4, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 2560000, 100, 25, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] ![640000, 25600000000, 16000000, 64, 4, 64] ![2560000, 640000, 2560000, 100, 25, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21031 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21031_hc hx


theorem leafT1_21033_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 10240000, 64, 4, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 16000000, 1, 256, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![640000, 640000, 10240000, 64, 4, 64] ![2560000, 2560000, 16000000, 1, 256, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21033 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21033_hc hx


theorem leafT1_21035_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 4000000, 16, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 25, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 160000, 4000000, 16, 1, 16] ![640000, 640000, 640000, 25, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21035 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21035_hc hx


theorem leafT1_21039_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 16000000, 64, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 2560000, 1, 256, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 640000, 16000000, 64, 4, 100] ![2560000, 2560000, 2560000, 1, 256, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21039 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21039_hc hx


theorem leafT1_21043_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 4000000, 25, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 4, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 4000000, 25, 4, 16] ![160000, 640000, 640000, 4, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21043 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21043_hc hx


theorem leafT1_21045_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 4000000, 25, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 4, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 6400000000, 4000000, 25, 4, 16] ![640000, 160000, 640000, 4, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21045 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21045_hc hx


theorem leafT1_21046_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 2560000, 25, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 160000, 2560000, 25, 4, 16] ![640000, 640000, 640000, 4, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21046 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21046_hc hx


theorem leafT1_21050_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 16000000, 100, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 2560000, 1, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 640000, 16000000, 100, 16, 100] ![2560000, 2560000, 2560000, 1, 4, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21050 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21050_hc hx


theorem leafT1_21055_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 4000000, 25, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 160000, 4000000, 25, 1, 16] ![640000, 640000, 640000, 4, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21055 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21055_hc hx


theorem leafT1_21057_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 640000, 16, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 25, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 6400000000, 640000, 16, 4, 16] ![640000, 640000, 10240000, 25, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21057 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21057_hc hx


theorem leafT1_21058_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 2560000, 64, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 1, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 25600000000, 2560000, 64, 16, 100] ![640000, 640000, 640000, 1, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21058 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21058_hc hx


theorem leafT1_21061_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 160000, 16, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 10240000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 6400000000, 160000, 16, 4, 25] ![160000, 160000, 10240000, 25, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21061 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21061_hc hx


theorem leafT1_21062_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 640000, 16, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 640000, 16, 4, 25] ![160000, 640000, 10240000, 25, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21062 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21062_hc hx


theorem leafT1_21063_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 640000, 16, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 640000, 16, 4, 25] ![640000, 640000, 10240000, 25, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21063 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21063_hc hx


theorem leafT1_21064_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 2560000, 64, 4, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 256, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 25600000000, 2560000, 64, 4, 64] ![640000, 640000, 640000, 1, 256, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21064 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21064_hc hx


theorem leafT1_21066_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 160000, 16, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 10240000, 25, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 6400000000, 160000, 16, 1, 16] ![160000, 160000, 10240000, 25, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21066 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21066_hc hx


theorem leafT1_21067_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 640000, 16, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 25, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 640000, 16, 1, 16] ![160000, 640000, 10240000, 25, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21067 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21067_hc hx


theorem leafT1_21068_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 640000, 16, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 25, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 6400000000, 640000, 16, 1, 16] ![640000, 640000, 10240000, 25, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21068 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21068_hc hx


theorem leafT1_21070_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 640000, 64, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 40960000, 1, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 25600000000, 640000, 64, 4, 100] ![640000, 640000, 40960000, 1, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21070 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21070_hc hx


theorem leafT1_21073_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 2560000, 64, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 640000, 2560000, 64, 4, 100] ![640000, 2560000, 640000, 1, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21073 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21073_hc hx


theorem leafT1_21076_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 16, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 25, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 160000, 16, 1, 25] ![160000, 640000, 10240000, 25, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21076 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21076_hc hx


theorem leafT1_21077_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 2560000, 64, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 100, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 25600000000, 2560000, 64, 4, 100] ![2560000, 640000, 640000, 100, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21077 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21077_hc hx


theorem leafT1_21079_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 160000, 16, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 10240000, 25, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 160000, 16, 1, 25] ![640000, 160000, 10240000, 25, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21079 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21079_hc hx


theorem leafT1_21080_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 16, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 25, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 640000, 16, 1, 25] ![640000, 640000, 10240000, 25, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21080 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21080_hc hx


theorem leafT1_21081_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 2560000, 100, 16, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 25600000000, 2560000, 100, 16, 64] ![640000, 640000, 640000, 1, 4, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21081 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21081_hc hx


theorem leafT1_21083_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 160000, 25, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 10240000, 4, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 6400000000, 160000, 25, 4, 16] ![160000, 160000, 10240000, 4, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21083 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21083_hc hx


theorem leafT1_21084_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 640000, 25, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 4, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 640000, 25, 4, 16] ![160000, 640000, 10240000, 4, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21084 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21084_hc hx


theorem leafT1_21085_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 640000, 25, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 4, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 6400000000, 640000, 25, 4, 16] ![640000, 640000, 10240000, 4, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21085 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21085_hc hx


theorem leafT1_21087_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 640000, 100, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 40960000, 1, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 25600000000, 640000, 100, 16, 100] ![640000, 640000, 40960000, 1, 4, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21087 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21087_hc hx


theorem leafT1_21089_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 2560000, 100, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 640000, 2560000, 100, 16, 100] ![640000, 2560000, 640000, 1, 4, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21089 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21089_hc hx


theorem leafT1_21091_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 25, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 4, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 160000, 25, 4, 25] ![160000, 640000, 10240000, 4, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21091 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21091_hc hx


theorem leafT1_21092_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 2560000, 100, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 1, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 25600000000, 2560000, 100, 16, 100] ![2560000, 640000, 640000, 16, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21092 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21092_hc hx


theorem leafT1_21094_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 160000, 25, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 10240000, 4, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 160000, 25, 4, 25] ![640000, 160000, 10240000, 4, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21094 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21094_hc hx


theorem leafT1_21095_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 25, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 4, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 640000, 25, 4, 25] ![640000, 640000, 10240000, 4, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21095 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21095_hc hx


theorem leafT1_21097_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 640000, 100, 4, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 40960000, 1, 256, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 25600000000, 640000, 100, 4, 64] ![640000, 640000, 40960000, 1, 256, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21097 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21097_hc hx


theorem leafT1_21099_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 2560000, 100, 4, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 256, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 640000, 2560000, 100, 4, 64] ![640000, 2560000, 640000, 1, 256, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21099 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21099_hc hx


theorem leafT1_21101_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 25, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 4, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 160000, 25, 1, 16] ![160000, 640000, 10240000, 4, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21101 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21101_hc hx


theorem leafT1_21102_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 640000, 25, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 4, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 6400000000, 640000, 25, 1, 16] ![640000, 640000, 10240000, 4, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21102 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21102_hc hx


theorem leafT1_21105_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 640000, 100, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 40960000, 1, 256, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 640000, 640000, 100, 4, 100] ![640000, 2560000, 40960000, 1, 256, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21105 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21105_hc hx


theorem leafT1_21108_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 640000, 100, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 40960000, 16, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 25600000000, 640000, 100, 4, 100] ![2560000, 640000, 40960000, 16, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21108 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21108_hc hx


theorem leafT1_21110_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 2560000, 100, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 1, 256, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 640000, 2560000, 100, 4, 100] ![2560000, 2560000, 640000, 1, 256, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21110 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21110_hc hx


theorem leafT1_21112_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 25, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 4, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 160000, 25, 1, 25] ![640000, 640000, 10240000, 4, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21112 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21112_hc hx


theorem leafT1_21113_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 2560000, 16, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 25, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 640000, 2560000, 16, 4, 16] ![640000, 2560000, 640000, 25, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21113 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21113_hc hx


theorem leafT1_21114_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 10240000, 64, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 2560000, 10240000, 64, 16, 100] ![640000, 640000, 16000000, 1, 4, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21114 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21114_hc hx


theorem leafT1_21116_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 4000000, 16, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 640000, 4000000, 16, 4, 25] ![160000, 160000, 640000, 25, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21116 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21116_hc hx


theorem leafT1_21117_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 2560000, 16, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 2560000, 16, 4, 25] ![160000, 2560000, 640000, 25, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21117 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21117_hc hx


theorem leafT1_21118_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 2560000, 16, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 640000, 2560000, 16, 4, 25] ![640000, 2560000, 640000, 25, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21118 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21118_hc hx


theorem leafT1_21119_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 10240000, 64, 4, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 256, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 2560000, 10240000, 64, 4, 64] ![640000, 640000, 16000000, 1, 256, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21119 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21119_hc hx


theorem leafT1_21121_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 4000000, 16, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 25, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 640000, 4000000, 16, 1, 16] ![160000, 160000, 640000, 25, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21121 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21121_hc hx


theorem leafT1_21122_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 2560000, 16, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 25, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 2560000, 16, 1, 16] ![160000, 2560000, 640000, 25, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21122 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21122_hc hx


theorem leafT1_21123_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 2560000, 16, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 25, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 640000, 2560000, 16, 1, 16] ![640000, 2560000, 640000, 25, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21123 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21123_hc hx


theorem leafT1_21125_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 16000000, 64, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 2560000, 16000000, 64, 4, 100] ![640000, 640000, 2560000, 1, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21125 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21125_hc hx


theorem leafT1_21128_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 10240000, 64, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 16000000, 1, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 640000, 10240000, 64, 4, 100] ![640000, 10240000, 16000000, 1, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21128 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21128_hc hx


theorem leafT1_21131_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 4000000, 16, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 25, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 4000000, 16, 1, 25] ![160000, 2560000, 640000, 25, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21131 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21131_hc hx


theorem leafT1_21132_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 10240000, 64, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 16000000, 1, 256, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 2560000, 10240000, 64, 4, 100] ![2560000, 640000, 16000000, 1, 256, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21132 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21132_hc hx


theorem leafT1_21134_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 4000000, 16, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 25, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 640000, 4000000, 16, 1, 25] ![640000, 160000, 640000, 25, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21134 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21134_hc hx


theorem leafT1_21135_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 2560000, 16, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 25, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 2560000, 16, 1, 25] ![640000, 2560000, 640000, 25, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21135 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21135_hc hx


theorem leafT1_21136_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 10240000, 100, 16, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 2560000, 10240000, 100, 16, 64] ![640000, 640000, 16000000, 1, 4, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21136 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21136_hc hx


theorem leafT1_21138_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 4000000, 25, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 4, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 640000, 4000000, 25, 4, 16] ![160000, 160000, 640000, 4, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21138 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21138_hc hx


theorem leafT1_21139_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 2560000, 25, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 4, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 2560000, 25, 4, 16] ![160000, 2560000, 640000, 4, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21139 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21139_hc hx


theorem leafT1_21140_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 2560000, 25, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 4, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 640000, 2560000, 25, 4, 16] ![640000, 2560000, 640000, 4, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21140 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21140_hc hx


#print axioms leafT1_21023

end Kepler.Text.TaylorSecond.NLI6.Has1Family
