/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Leaves782S3_025 — lane
`t11-782-s3-close-w1` (2026-12-09).  782 S3 cert shard 025 (T1 z-design): 64 leaves.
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

theorem leafT1_5747_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 4000000, 4, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 1, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 4000000, 4, 1, 25] ![160000, 640000, 640000, 1, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5747 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5747_hc hx


theorem leafT1_5748_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 10240000, 16, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 16000000, 4, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 25600000000, 10240000, 16, 4, 100] ![2560000, 640000, 16000000, 4, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5748 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5748_hc hx


theorem leafT1_5750_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 4000000, 4, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 1, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 4000000, 4, 1, 25] ![640000, 160000, 640000, 1, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5750 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5750_hc hx


theorem leafT1_5751_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 2560000, 4, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 2560000, 4, 1, 25] ![640000, 640000, 640000, 1, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5751 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5751_hc hx


theorem leafT1_5752_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 10240000, 4, 16, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 25600000000, 10240000, 4, 16, 64] ![640000, 640000, 16000000, 1, 4, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5752 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5752_hc hx


theorem leafT1_5754_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 4000000, 1, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 16, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 6400000000, 4000000, 1, 4, 16] ![160000, 160000, 640000, 16, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5754 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5754_hc hx


theorem leafT1_5755_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 2560000, 1, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 16, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 2560000, 1, 4, 16] ![160000, 640000, 640000, 16, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5755 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5755_hc hx


theorem leafT1_5756_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 2560000, 1, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 6400000000, 2560000, 1, 4, 16] ![640000, 640000, 640000, 16, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5756 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5756_hc hx


theorem leafT1_5758_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 16000000, 4, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 1, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 25600000000, 16000000, 4, 16, 100] ![640000, 640000, 2560000, 1, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5758 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5758_hc hx


theorem leafT1_5761_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 10240000, 4, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 16000000, 1, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 640000, 10240000, 4, 16, 100] ![640000, 2560000, 16000000, 1, 4, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5761 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5761_hc hx


theorem leafT1_5763_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 4000000, 1, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 16, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 4000000, 1, 4, 25] ![160000, 640000, 640000, 16, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5763 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5763_hc hx


theorem leafT1_5764_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 10240000, 4, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 16000000, 64, 1, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 25600000000, 10240000, 4, 16, 100] ![2560000, 640000, 16000000, 64, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5764 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(598963 : Int), 159999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5764_hc hx


theorem leafT1_5766_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 4000000, 1, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 16, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 4000000, 1, 4, 25] ![640000, 160000, 640000, 16, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5766 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5766_hc hx


theorem leafT1_5767_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 2560000, 1, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 2560000, 1, 4, 25] ![640000, 640000, 640000, 16, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5767 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5767_hc hx


theorem leafT1_5769_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 16000000, 4, 4, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 256, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 25600000000, 16000000, 4, 4, 64] ![640000, 640000, 2560000, 1, 256, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5769 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5769_hc hx


theorem leafT1_5771_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 10240000, 4, 4, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 16000000, 1, 25, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] ![25600000000, 640000, 10240000, 4, 4, 64] ![640000, 2560000, 16000000, 1, 25, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5771 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5771_hc hx


theorem leafT1_5774_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 4000000, 1, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 16, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 4000000, 1, 1, 16] ![160000, 640000, 640000, 16, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5774 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5774_hc hx


theorem leafT1_5775_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 10240000, 4, 4, 64] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 16000000, 64, 25, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] ![640000, 25600000000, 10240000, 4, 4, 64] ![2560000, 640000, 16000000, 64, 25, 100] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5775 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5775_hc hx


theorem leafT1_5777_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 4000000, 1, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 16, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 6400000000, 4000000, 1, 1, 16] ![640000, 160000, 640000, 16, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5777 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5777_hc hx


theorem leafT1_5778_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 2560000, 1, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 160000, 2560000, 1, 1, 16] ![640000, 640000, 640000, 16, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5778 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5778_hc hx


theorem leafT1_5781_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 16000000, 4, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 1, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 640000, 16000000, 4, 4, 100] ![640000, 2560000, 2560000, 1, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5781 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5781_hc hx


theorem leafT1_5785_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 16000000, 4, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 2560000, 64, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 25600000000, 16000000, 4, 4, 100] ![2560000, 640000, 2560000, 64, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5785 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5785_hc hx


theorem leafT1_5787_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 10240000, 4, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 16000000, 1, 256, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 640000, 10240000, 4, 4, 100] ![2560000, 2560000, 16000000, 1, 256, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5787 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5787_hc hx


theorem leafT1_5789_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 4000000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 4000000, 1, 1, 25] ![640000, 640000, 640000, 16, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5789 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5789_hc hx


theorem leafT1_5790_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 640000, 4, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 1, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 6400000000, 640000, 4, 4, 16] ![640000, 640000, 10240000, 1, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5790 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5790_hc hx


theorem leafT1_5791_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 640000, 1, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 16, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 6400000000, 640000, 1, 4, 16] ![640000, 640000, 10240000, 16, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5791 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5791_hc hx


theorem leafT1_5792_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 640000, 1, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 16, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 6400000000, 640000, 1, 1, 16] ![640000, 640000, 10240000, 16, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5792 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5792_hc hx


theorem leafT1_5793_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 2560000, 4, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 25600000000, 2560000, 4, 4, 100] ![640000, 640000, 640000, 1, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5793 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5793_hc hx


theorem leafT1_5796_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 160000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 10240000, 16, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 6400000000, 160000, 1, 1, 25] ![160000, 160000, 10240000, 16, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5796 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5796_hc hx


theorem leafT1_5797_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 640000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 16, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 640000, 1, 1, 25] ![160000, 640000, 10240000, 16, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5797 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5797_hc hx


theorem leafT1_5798_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 640000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 16, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 640000, 1, 1, 25] ![640000, 640000, 10240000, 16, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5798 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5798_hc hx


theorem leafT1_5799_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 2560000, 4, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 1, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 640000, 2560000, 4, 4, 16] ![640000, 2560000, 640000, 1, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5799 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5799_hc hx


theorem leafT1_5800_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 2560000, 1, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 16, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 640000, 2560000, 1, 4, 16] ![640000, 2560000, 640000, 16, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5800 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5800_hc hx


theorem leafT1_5801_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 2560000, 1, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 16, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 640000, 2560000, 1, 1, 16] ![640000, 2560000, 640000, 16, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5801 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5801_hc hx


theorem leafT1_5802_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 2560000, 10240000, 4, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 2560000, 10240000, 4, 4, 100] ![640000, 640000, 16000000, 1, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5802 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5802_hc hx


theorem leafT1_5805_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 640000, 4000000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 16, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 640000, 4000000, 1, 1, 25] ![160000, 160000, 640000, 16, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5805 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5805_hc hx


theorem leafT1_5806_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 2560000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 16, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![6400000000, 160000, 2560000, 1, 1, 25] ![160000, 2560000, 640000, 16, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5806 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5806_hc hx


theorem leafT1_5807_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 2560000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 16, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 640000, 2560000, 1, 1, 25] ![640000, 2560000, 640000, 16, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5807 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5807_hc hx


theorem leafT1_5808_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 160000, 160000, 1, 1, 4] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 2560000, 4, 16, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![1600000000, 160000, 160000, 1, 1, 4] ![160000, 640000, 2560000, 4, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5808 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5808_hc hx


theorem leafT1_5809_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 2560000, 4, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 6400000000, 2560000, 4, 4, 16] ![2560000, 640000, 640000, 16, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5809 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5809_hc hx


theorem leafT1_5810_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 2560000, 4, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 1, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 6400000000, 2560000, 4, 1, 16] ![2560000, 640000, 640000, 1, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5810 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5810_hc hx


theorem leafT1_5811_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 2560000, 1, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![640000, 6400000000, 2560000, 1, 1, 16] ![2560000, 640000, 640000, 16, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5811 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5811_hc hx


theorem leafT1_5812_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 25600000000, 10240000, 4, 4, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 64, 25, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] ![2560000, 25600000000, 10240000, 4, 4, 100] ![640000, 640000, 16000000, 64, 25, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5812 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(123453 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5812_hc hx


theorem leafT1_5814_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 4000000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 16, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 6400000000, 4000000, 1, 1, 25] ![160000, 160000, 640000, 16, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5814 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5814_hc hx


theorem leafT1_5815_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 2560000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 640000, 16, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 6400000000, 2560000, 1, 1, 25] ![2560000, 160000, 640000, 16, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5815 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5815_hc hx


theorem leafT1_5816_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 2560000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 16, 64, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 160000, 2560000, 1, 1, 25] ![2560000, 640000, 640000, 16, 64, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5816 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5816_hc hx


theorem leafT1_5817_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 1600000000, 160000, 1, 1, 4] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 2560000, 4, 16, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 1600000000, 160000, 1, 1, 4] ![640000, 160000, 2560000, 4, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5817 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5817_hc hx


theorem leafT1_5818_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 1, 1, 4] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 4, 16, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 640000, 1, 1, 4] ![640000, 640000, 2560000, 4, 16, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5818 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(69151 : Int), 19999⟩, ⟨(39151 : Int), 9999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5818_hc hx


theorem leafT1_5821_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 16000000, 16, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 25, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 640000, 16000000, 16, 16, 16] ![640000, 2560000, 2560000, 25, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5821 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5821_hc hx


theorem leafT1_5822_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 16000000, 25, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 4, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 640000, 16000000, 25, 16, 16] ![640000, 2560000, 2560000, 4, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5822 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5822_hc hx


theorem leafT1_5824_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 10240000, 16, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 16000000, 25, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 25600000000, 10240000, 16, 16, 16] ![2560000, 640000, 16000000, 25, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5824 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5824_hc hx


theorem leafT1_5827_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 4000000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 640000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 6400000000, 4000000, 4, 4, 4] ![640000, 160000, 640000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5827 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5827_hc hx


theorem leafT1_5828_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 2560000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 2560000, 4, 4, 4] ![640000, 640000, 640000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5828 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5828_hc hx


theorem leafT1_5832_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 16000000, 16, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 2560000, 25, 4, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 16000000, 16, 16, 4] ![2560000, 2560000, 2560000, 25, 4, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5832 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5832_hc hx


theorem leafT1_5833_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 16000000, 25, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 2560000, 4, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 16000000, 25, 16, 4] ![2560000, 2560000, 2560000, 4, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5833 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5833_hc hx


theorem leafT1_5838_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 4000000, 4, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 4000000, 4, 1, 4] ![640000, 640000, 640000, 1, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5838 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(129151 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(267453 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5838_hc hx


theorem leafT1_5842_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 16000000, 4, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 2560000, 1, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 25600000000, 16000000, 4, 16, 16] ![2560000, 640000, 2560000, 1, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5842 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5842_hc hx


theorem leafT1_5845_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 10240000, 4, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 16000000, 1, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 640000, 10240000, 4, 16, 16] ![2560000, 2560000, 16000000, 1, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5845 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(544057 : Int), 159999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5845_hc hx


theorem leafT1_5848_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 4000000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 16, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 4000000, 1, 4, 4] ![640000, 640000, 640000, 16, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5848 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(267453 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5848_hc hx


theorem leafT1_5851_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 2560000, 16, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 25, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 25600000000, 2560000, 16, 16, 16] ![640000, 640000, 640000, 25, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5851 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(105151 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5851_hc hx


theorem leafT1_5852_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 25600000000, 2560000, 25, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 1, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 25600000000, 2560000, 25, 16, 16] ![640000, 640000, 640000, 4, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5852 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(105151 : Int), 31999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(267453 : Int), 79999⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5852_hc hx


theorem leafT1_5854_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 160000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 10240000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 6400000000, 160000, 4, 4, 4] ![160000, 160000, 10240000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5854 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5854_hc hx


theorem leafT1_5855_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 640000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 160000, 640000, 4, 4, 4] ![160000, 640000, 10240000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5855 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5855_hc hx


theorem leafT1_5856_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 640000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 6400000000, 640000, 4, 4, 4] ![640000, 640000, 10240000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_5856 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(129151 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(267453 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_5856_hc hx


#print axioms leafT1_5747

end Kepler.Text.TaylorSecond.NLI6.Has1Family
