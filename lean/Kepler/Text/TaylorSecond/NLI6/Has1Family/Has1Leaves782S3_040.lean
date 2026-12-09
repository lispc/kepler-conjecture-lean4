/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Leaves782S3_040 — lane
`t11-782-s3-close-w1` (2026-12-09).  782 S3 cert shard 040 (T1 z-design): 64 leaves.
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

theorem leafT1_22201_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 160000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 10240000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 640000, 160000, 4, 4, 4] ![640000, 160000, 10240000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22201 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22201_hc hx


theorem leafT1_22202_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 10240000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 640000, 4, 4, 4] ![640000, 2560000, 10240000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22202 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22202_hc hx


theorem leafT1_22206_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 10240000, 1, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 160000, 4, 4, 1] ![640000, 2560000, 10240000, 1, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22206 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22206_hc hx


theorem leafT1_22210_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 4, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 10240000, 1, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 160000, 4, 1, 4] ![640000, 2560000, 10240000, 1, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22210 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22210_hc hx


theorem leafT1_22214_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 640000, 4, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 40960000, 25, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 640000, 640000, 4, 16, 16] ![640000, 10240000, 40960000, 25, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22214 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22214_hc hx


theorem leafT1_22217_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 2560000, 4, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 10240000, 640000, 25, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 640000, 2560000, 4, 16, 16] ![2560000, 10240000, 640000, 25, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22217 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22217_hc hx


theorem leafT1_22219_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 1, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 10240000, 64, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 160000, 1, 4, 4] ![640000, 2560000, 10240000, 64, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22219 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22219_hc hx


theorem leafT1_22258_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 2560000, 16000000, 16, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 2560000, 16000000, 16, 16, 16] ![640000, 640000, 2560000, 1, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22258 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22258_hc hx


theorem leafT1_22260_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 2560000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 160000, 2560000, 4, 4, 4] ![160000, 2560000, 640000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22260 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22260_hc hx


theorem leafT1_22261_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 2560000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 640000, 2560000, 4, 4, 4] ![2560000, 2560000, 640000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22261 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22261_hc hx


theorem leafT1_22264_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 10240000, 16, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![10240000, 10240000, 16000000, 1, 4, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 10240000, 16, 16, 4] ![10240000, 10240000, 16000000, 1, 4, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22264 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22264_hc hx


theorem leafT1_22266_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 4000000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 1, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 4000000, 4, 4, 1] ![2560000, 2560000, 640000, 1, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22266 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22266_hc hx


theorem leafT1_22269_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 640000, 16000000, 16, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 2560000, 1, 256, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 640000, 16000000, 16, 4, 16] ![640000, 10240000, 2560000, 1, 256, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22269 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22269_hc hx


theorem leafT1_22272_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 16000000, 16, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![10240000, 640000, 2560000, 4, 25, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 2560000, 16000000, 16, 4, 16] ![10240000, 640000, 2560000, 4, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22272 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22272_hc hx


theorem leafT1_22274_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 10240000, 16, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![10240000, 10240000, 16000000, 1, 256, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 640000, 10240000, 16, 4, 16] ![10240000, 10240000, 16000000, 1, 256, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22274 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22274_hc hx


theorem leafT1_22276_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 4000000, 4, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 1, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 4000000, 4, 1, 4] ![2560000, 2560000, 640000, 1, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22276 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22276_hc hx


theorem leafT1_22290_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 640000, 4, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 10240000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 640000, 640000, 4, 4, 4] ![2560000, 2560000, 10240000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22290 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22290_hc hx


theorem leafT1_22292_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 160000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 10240000, 1, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 160000, 4, 4, 1] ![160000, 160000, 10240000, 1, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22292 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22292_hc hx


theorem leafT1_22293_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 640000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 10240000, 1, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 640000, 4, 4, 1] ![160000, 2560000, 10240000, 1, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22293 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22293_hc hx


theorem leafT1_22294_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 640000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 10240000, 1, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 640000, 4, 4, 1] ![2560000, 2560000, 10240000, 1, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22294 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22294_hc hx


theorem leafT1_22295_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 2560000, 2560000, 16, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 256, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 2560000, 2560000, 16, 4, 16] ![640000, 640000, 640000, 1, 256, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22295 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22295_hc hx


theorem leafT1_22297_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 160000, 4, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 10240000, 1, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 640000, 160000, 4, 1, 4] ![160000, 160000, 10240000, 1, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22297 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22297_hc hx


theorem leafT1_22298_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 640000, 4, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 10240000, 1, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 160000, 640000, 4, 1, 4] ![160000, 2560000, 10240000, 1, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22298 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22298_hc hx


theorem leafT1_22299_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 640000, 4, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 10240000, 1, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 640000, 640000, 4, 1, 4] ![2560000, 2560000, 10240000, 1, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22299 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22299_hc hx


theorem leafT1_22302_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 160000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 10240000, 1, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 160000, 4, 1, 1] ![160000, 2560000, 10240000, 1, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22302 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22302_hc hx


theorem leafT1_22304_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 160000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 10240000, 1, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 160000, 4, 1, 1] ![2560000, 160000, 10240000, 1, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22304 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22304_hc hx


theorem leafT1_22305_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 10240000, 1, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 640000, 4, 1, 1] ![2560000, 2560000, 10240000, 1, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22305 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22305_hc hx


theorem leafT1_22319_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 160000, 1, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 10240000, 64, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 160000, 160000, 1, 1, 4] ![160000, 2560000, 10240000, 64, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22319 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22319_hc hx


theorem leafT1_22322_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 1, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 10240000, 64, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 640000, 1, 1, 4] ![2560000, 2560000, 10240000, 64, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22322 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22322_hc hx


theorem leafT1_22326_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 1, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 10240000, 64, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 160000, 1, 1, 1] ![2560000, 2560000, 10240000, 64, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_22326 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_22326_hc hx


theorem leafT1_24031_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 640000, 640000, 4, 4, 4] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 1, 1, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![1600000000, 640000, 640000, 4, 4, 4] ![640000, 2560000, 2560000, 1, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24031 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24031_hc hx


theorem leafT1_24032_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 2560000, 16, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 25, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 2560000, 2560000, 16, 16, 4] ![640000, 640000, 640000, 25, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24032 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24032_hc hx


theorem leafT1_24033_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 2560000, 25, 16, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 25, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 2560000, 2560000, 25, 16, 4] ![640000, 640000, 640000, 4, 25, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24033 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24033_hc hx


theorem leafT1_24034_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 2560000, 25, 25, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 2560000, 2560000, 25, 25, 4] ![640000, 640000, 640000, 4, 4, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24034 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24034_hc hx


theorem leafT1_24035_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 10240000, 10240000, 100, 100, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 16000000, 16000000, 1, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![25600000000, 10240000, 10240000, 100, 100, 4] ![640000, 16000000, 16000000, 1, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24035 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24035_hc hx


theorem leafT1_24038_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 4000000, 25, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 4000000, 640000, 4, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 2560000, 4000000, 25, 25, 1] ![160000, 4000000, 640000, 4, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24038 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24038_hc hx


theorem leafT1_24039_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 2560000, 25, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 4, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 4000000, 2560000, 25, 25, 1] ![160000, 640000, 640000, 4, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24039 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24039_hc hx


theorem leafT1_24040_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 2560000, 25, 25, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 4, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 2560000, 2560000, 25, 25, 1] ![640000, 640000, 640000, 4, 4, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24040 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24040_hc hx


theorem leafT1_24041_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 640000, 160000, 4, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 2560000, 1, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![1600000000, 640000, 160000, 4, 4, 1] ![160000, 160000, 2560000, 1, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24041 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24041_hc hx


theorem leafT1_24042_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 160000, 640000, 4, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 2560000, 1, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![1600000000, 160000, 640000, 4, 4, 1] ![160000, 2560000, 2560000, 1, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24042 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24042_hc hx


theorem leafT1_24043_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 640000, 4, 4, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 2560000, 1, 1, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 640000, 4, 4, 1] ![640000, 2560000, 2560000, 1, 1, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24043 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24043_hc hx


theorem leafT1_24056_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 2560000, 16, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 2560000, 2560000, 16, 4, 4] ![640000, 640000, 640000, 25, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24056 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24056_hc hx


theorem leafT1_24058_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 4000000, 16, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 4000000, 640000, 25, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 2560000, 4000000, 16, 4, 1] ![160000, 4000000, 640000, 25, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24058 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24058_hc hx


theorem leafT1_24059_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 2560000, 16, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 25, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 4000000, 2560000, 16, 4, 1] ![160000, 640000, 640000, 25, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24059 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24059_hc hx


theorem leafT1_24060_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 2560000, 16, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 25, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 2560000, 2560000, 16, 4, 1] ![640000, 640000, 640000, 25, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24060 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24060_hc hx


theorem leafT1_24067_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 4000000, 16, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 25, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 4000000, 4000000, 16, 1, 1] ![160000, 640000, 640000, 25, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24067 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24067_hc hx


theorem leafT1_24069_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 4000000, 16, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 4000000, 640000, 25, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 2560000, 4000000, 16, 1, 1] ![640000, 4000000, 640000, 25, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24069 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24069_hc hx


theorem leafT1_24070_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 4000000, 2560000, 16, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 25, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 4000000, 2560000, 16, 1, 1] ![640000, 640000, 640000, 25, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24070 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24070_hc hx


theorem leafT1_24071_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 10240000, 10240000, 100, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 16000000, 16000000, 1, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![25600000000, 10240000, 10240000, 100, 16, 16] ![640000, 16000000, 16000000, 1, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24071 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24071_hc hx


theorem leafT1_24073_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 4000000, 25, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 4000000, 640000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 2560000, 4000000, 25, 4, 4] ![160000, 4000000, 640000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24073 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24073_hc hx


theorem leafT1_24074_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 2560000, 25, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 4000000, 2560000, 25, 4, 4] ![160000, 640000, 640000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24074 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24074_hc hx


theorem leafT1_24075_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 2560000, 25, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 2560000, 2560000, 25, 4, 4] ![640000, 640000, 640000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24075 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24075_hc hx


theorem leafT1_24078_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 4000000, 25, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 640000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 4000000, 4000000, 25, 4, 1] ![160000, 640000, 640000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24078 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24078_hc hx


theorem leafT1_24080_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 4000000, 25, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 4000000, 640000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 2560000, 4000000, 25, 4, 1] ![640000, 4000000, 640000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24080 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24080_hc hx


theorem leafT1_24081_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 4000000, 2560000, 25, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 4000000, 2560000, 25, 4, 1] ![640000, 640000, 640000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24081 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24081_hc hx


theorem leafT1_24091_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 4000000, 4000000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 4000000, 4000000, 25, 1, 1] ![640000, 640000, 640000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24091 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24091_hc hx


theorem leafT1_24092_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 640000, 16, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 25, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 2560000, 640000, 16, 4, 4] ![640000, 640000, 10240000, 25, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24092 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24092_hc hx


theorem leafT1_24093_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 640000, 25, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 2560000, 640000, 25, 4, 4] ![640000, 640000, 10240000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24093 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24093_hc hx


theorem leafT1_24094_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 640000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 4, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![6400000000, 2560000, 640000, 25, 1, 4] ![640000, 640000, 10240000, 4, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24094 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24094_hc hx


theorem leafT1_24096_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 2560000, 160000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 4000000, 10240000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 2560000, 160000, 25, 1, 1] ![160000, 4000000, 10240000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24096 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24096_hc hx


theorem leafT1_24097_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 4000000, 640000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![6400000000, 4000000, 640000, 25, 1, 1] ![160000, 640000, 10240000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24097 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24097_hc hx


theorem leafT1_24098_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 2560000, 640000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 2560000, 640000, 25, 1, 1] ![640000, 640000, 10240000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24098 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24098_hc hx


theorem leafT1_24106_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (1600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![1600000000, 160000, 160000, 4, 1, 1] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 2560000, 1, 16, 16] i : ℤ) : ℚ) = (1600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![1600000000, 160000, 160000, 4, 1, 1] ![160000, 2560000, 2560000, 1, 16, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24106 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24106_hc hx


theorem leafT1_24107_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 2560000, 16, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 640000, 25, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 2560000, 2560000, 16, 4, 4] ![2560000, 640000, 640000, 25, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_24107 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_24107_hc hx


#print axioms leafT1_22201

end Kepler.Text.TaylorSecond.NLI6.Has1Family
