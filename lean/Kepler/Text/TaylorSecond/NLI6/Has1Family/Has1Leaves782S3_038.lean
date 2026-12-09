/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Leaves782S3_038 — lane
`t11-782-s3-close-w1` (2026-12-09).  782 S3 cert shard 038 (T1 z-design): 64 leaves.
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

theorem leafT1_21389_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 640000, 25, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 10240000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 6400000000, 640000, 25, 4, 4] ![2560000, 160000, 10240000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21389 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21389_hc hx


theorem leafT1_21390_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 640000, 25, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 10240000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 160000, 640000, 25, 4, 4] ![2560000, 640000, 10240000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21390 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21390_hc hx


theorem leafT1_21393_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 160000, 25, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 10240000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 6400000000, 160000, 25, 4, 1] ![2560000, 160000, 10240000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21393 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21393_hc hx


theorem leafT1_21395_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 160000, 25, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 160000, 25, 4, 1] ![160000, 640000, 10240000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21395 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21395_hc hx


theorem leafT1_21396_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 25, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 10240000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 640000, 25, 4, 1] ![2560000, 640000, 10240000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21396 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21396_hc hx


theorem leafT1_21397_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 25600000000, 2560000, 64, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 100, 25, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 25600000000, 2560000, 64, 4, 16] ![640000, 640000, 640000, 100, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21397 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21397_hc hx


theorem leafT1_21399_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 6400000000, 160000, 16, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 10240000, 25, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 6400000000, 160000, 16, 1, 4] ![160000, 160000, 10240000, 25, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21399 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21399_hc hx


theorem leafT1_21400_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 640000, 16, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 10240000, 25, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 6400000000, 640000, 16, 1, 4] ![2560000, 160000, 10240000, 25, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21400 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21400_hc hx


theorem leafT1_21401_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 640000, 16, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 10240000, 25, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 160000, 640000, 16, 1, 4] ![2560000, 640000, 10240000, 25, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21401 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21401_hc hx


theorem leafT1_21404_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 160000, 16, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 10240000, 25, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 6400000000, 160000, 16, 1, 1] ![2560000, 160000, 10240000, 25, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21404 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21404_hc hx


theorem leafT1_21406_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 160000, 16, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 25, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 160000, 16, 1, 1] ![160000, 640000, 10240000, 25, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21406 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21406_hc hx


theorem leafT1_21407_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 16, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 10240000, 25, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 640000, 16, 1, 1] ![2560000, 640000, 10240000, 25, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21407 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21407_hc hx


theorem leafT1_21409_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 25600000000, 640000, 100, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 40960000, 16, 25, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 25600000000, 640000, 100, 4, 16] ![640000, 640000, 40960000, 16, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21409 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21409_hc hx


theorem leafT1_21411_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 25600000000, 2560000, 100, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![10240000, 640000, 640000, 16, 25, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 25600000000, 2560000, 100, 4, 16] ![10240000, 640000, 640000, 16, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21411 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21411_hc hx


theorem leafT1_21413_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 160000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 10240000, 4, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 6400000000, 160000, 25, 1, 4] ![2560000, 160000, 10240000, 4, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21413 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21413_hc hx


theorem leafT1_21414_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 640000, 2560000, 100, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 640000, 16, 25, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 640000, 2560000, 100, 4, 16] ![640000, 2560000, 640000, 16, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21414 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21414_hc hx


theorem leafT1_21416_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 160000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 4, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 160000, 160000, 25, 1, 4] ![160000, 640000, 10240000, 4, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21416 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21416_hc hx


theorem leafT1_21417_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 10240000, 4, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 640000, 25, 1, 4] ![2560000, 640000, 10240000, 4, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21417 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21417_hc hx


theorem leafT1_21421_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 640000, 10240000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 160000, 25, 1, 1] ![2560000, 640000, 10240000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21421 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21421_hc hx


theorem leafT1_21422_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 2560000, 16, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 640000, 2560000, 16, 4, 4] ![2560000, 2560000, 640000, 25, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21422 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21422_hc hx


theorem leafT1_21423_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 2560000, 10240000, 64, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 4, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 2560000, 10240000, 64, 16, 4] ![640000, 640000, 16000000, 1, 4, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21423 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21423_hc hx


theorem leafT1_21425_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 4000000, 16, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 25, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 4000000, 16, 4, 1] ![160000, 160000, 640000, 25, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21425 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21425_hc hx


theorem leafT1_21426_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 2560000, 16, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 25, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 2560000, 16, 4, 1] ![160000, 2560000, 640000, 25, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21426 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21426_hc hx


theorem leafT1_21427_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 2560000, 16, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 25, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 2560000, 16, 4, 1] ![2560000, 2560000, 640000, 25, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21427 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21427_hc hx


theorem leafT1_21428_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 2560000, 10240000, 64, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 256, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 2560000, 10240000, 64, 4, 16] ![640000, 640000, 16000000, 1, 256, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21428 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(562359 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21428_hc hx


theorem leafT1_21430_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 4000000, 16, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 25, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 640000, 4000000, 16, 1, 4] ![160000, 160000, 640000, 25, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21430 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21430_hc hx


theorem leafT1_21431_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 2560000, 16, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 25, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 160000, 2560000, 16, 1, 4] ![160000, 2560000, 640000, 25, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21431 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21431_hc hx


theorem leafT1_21432_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 2560000, 16, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 25, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 640000, 2560000, 16, 1, 4] ![2560000, 2560000, 640000, 25, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21432 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21432_hc hx


theorem leafT1_21435_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 4000000, 16, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 25, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 4000000, 16, 1, 1] ![160000, 2560000, 640000, 25, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21435 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21435_hc hx


theorem leafT1_21436_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 10240000, 64, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![10240000, 640000, 16000000, 100, 25, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 2560000, 10240000, 64, 4, 4] ![10240000, 640000, 16000000, 100, 25, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21436 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(123453 : Int), 31999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21436_hc hx


theorem leafT1_21438_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 4000000, 16, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 640000, 25, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 4000000, 16, 1, 1] ![2560000, 160000, 640000, 25, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21438 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21438_hc hx


theorem leafT1_21439_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 2560000, 16, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 25, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 2560000, 16, 1, 1] ![2560000, 2560000, 640000, 25, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21439 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(69151 : Int), 19999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21439_hc hx


theorem leafT1_21440_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 2560000, 10240000, 100, 16, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 16000000, 1, 4, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 2560000, 10240000, 100, 16, 16] ![640000, 640000, 16000000, 1, 4, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21440 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21440_hc hx


theorem leafT1_21442_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 4000000, 25, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 640000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 640000, 4000000, 25, 4, 4] ![160000, 160000, 640000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21442 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21442_hc hx


theorem leafT1_21443_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 2560000, 25, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 160000, 2560000, 25, 4, 4] ![160000, 2560000, 640000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21443 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21443_hc hx


theorem leafT1_21444_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 2560000, 25, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 4, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 640000, 2560000, 25, 4, 4] ![2560000, 2560000, 640000, 4, 1, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21444 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21444_hc hx


theorem leafT1_21446_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 640000, 10240000, 100, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 16000000, 1, 4, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![2560000, 640000, 10240000, 100, 16, 4] ![640000, 10240000, 16000000, 1, 4, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21446 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21446_hc hx


theorem leafT1_21448_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 4000000, 25, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 4000000, 25, 4, 1] ![160000, 2560000, 640000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21448 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21448_hc hx


theorem leafT1_21449_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 10240000, 100, 16, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![10240000, 640000, 16000000, 16, 1, 256] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 2560000, 10240000, 100, 16, 4] ![10240000, 640000, 16000000, 16, 1, 256] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21449 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(598963 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21449_hc hx


theorem leafT1_21451_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 4000000, 25, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 640000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 4000000, 25, 4, 1] ![2560000, 160000, 640000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21451 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21451_hc hx


theorem leafT1_21452_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 2560000, 25, 4, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 2560000, 25, 4, 1] ![2560000, 2560000, 640000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21452 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21452_hc hx


theorem leafT1_21454_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 2560000, 16000000, 100, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 2560000, 1, 256, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 2560000, 16000000, 100, 4, 16] ![640000, 640000, 2560000, 1, 256, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21454 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21454_hc hx


theorem leafT1_21456_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![2560000, 640000, 10240000, 100, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 10240000, 16000000, 1, 256, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![2560000, 640000, 10240000, 100, 4, 16] ![640000, 10240000, 16000000, 1, 256, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21456 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(580661 : Int), 159999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21456_hc hx


theorem leafT1_21458_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 4000000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 640000, 4, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 160000, 4000000, 25, 1, 4] ![160000, 2560000, 640000, 4, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21458 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21458_hc hx


theorem leafT1_21459_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 2560000, 10240000, 100, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![10240000, 640000, 16000000, 16, 25, 4] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 2560000, 10240000, 100, 4, 16] ![10240000, 640000, 16000000, 16, 25, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21459 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(123453 : Int), 31999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21459_hc hx


theorem leafT1_21461_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 4000000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 160000, 640000, 4, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 640000, 4000000, 25, 1, 4] ![2560000, 160000, 640000, 4, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21461 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21461_hc hx


theorem leafT1_21462_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 2560000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 4, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![160000, 160000, 2560000, 25, 1, 4] ![2560000, 2560000, 640000, 4, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21462 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21462_hc hx


theorem leafT1_21466_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 4000000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 160000, 4000000, 25, 1, 1] ![2560000, 2560000, 640000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21466 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21466_hc hx


theorem leafT1_21467_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 640000, 16, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 10240000, 25, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 640000, 16, 4, 4] ![2560000, 2560000, 10240000, 25, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21467 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(69151 : Int), 19999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(57151 : Int), 15999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21467_hc hx


theorem leafT1_21468_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 640000, 25, 4, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 10240000, 4, 1, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 640000, 25, 4, 4] ![2560000, 2560000, 10240000, 4, 1, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21468 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21468_hc hx


theorem leafT1_21469_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 640000, 25, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 10240000, 4, 64, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] ![640000, 640000, 640000, 25, 1, 4] ![2560000, 2560000, 10240000, 4, 64, 1] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21469 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(304057 : Int), 79999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21469_hc hx


theorem leafT1_21471_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 160000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 10240000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 640000, 160000, 25, 1, 1] ![160000, 160000, 10240000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21471 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21471_hc hx


theorem leafT1_21472_hc : corner64OK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 160000, 640000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 2560000, 10240000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![640000, 160000, 640000, 25, 1, 1] ![160000, 2560000, 10240000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21472 : ∀ x, (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21472_hc hx


theorem leafT1_21473_hc : corner64OK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 640000, 640000, 25, 1, 1] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 10240000, 4, 64, 64] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] ![160000, 640000, 640000, 25, 1, 1] ![2560000, 2560000, 10240000, 4, 64, 64] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21473 : ∀ x, (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(57151 : Int), 15999⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(147453 : Int), 39999⟩, ⟨(39151 : Int), 9999⟩, ⟨(39151 : Int), 9999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21473_hc hx


theorem leafT1_21942_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 4000000, 4, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 640000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 160000, 4000000, 4, 4, 16] ![640000, 640000, 640000, 1, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21942 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21942_hc hx


theorem leafT1_21947_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 6400000000, 160000, 4, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 160000, 10240000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 6400000000, 160000, 4, 4, 16] ![160000, 160000, 10240000, 1, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21947 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21947_hc hx


theorem leafT1_21948_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 640000, 4, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 640000, 4, 4, 16] ![160000, 640000, 10240000, 1, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21948 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21948_hc hx


theorem leafT1_21949_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 640000, 4, 4, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 1, 1, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 6400000000, 640000, 4, 4, 16] ![640000, 640000, 10240000, 1, 1, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21949 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21949_hc hx


theorem leafT1_21952_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![25600000000, 640000, 640000, 16, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 2560000, 40960000, 1, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![25600000000, 640000, 640000, 16, 16, 100] ![640000, 2560000, 40960000, 1, 4, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21952 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21952_hc hx


theorem leafT1_21957_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (25600000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![640000, 640000, 2560000, 16, 16, 100] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![2560000, 2560000, 640000, 1, 4, 16] i : ℤ) : ℚ) = (25600000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![640000, 640000, 2560000, 16, 16, 100] ![2560000, 2560000, 640000, 1, 4, 16] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21957 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(598963 : Int), 159999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21957_hc hx


theorem leafT1_21959_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 160000, 4, 4, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 1, 1, 4] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] ![160000, 160000, 160000, 4, 4, 25] ![640000, 640000, 10240000, 1, 1, 4] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21959 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(147453 : Int), 39999⟩, ⟨(57151 : Int), 15999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(304057 : Int), 79999⟩, ⟨(147453 : Int), 39999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21959_hc hx


theorem leafT1_21962_hc : corner64OK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![6400000000, 160000, 160000, 4, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![160000, 640000, 10240000, 1, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![6400000000, 160000, 160000, 4, 1, 16] ![160000, 640000, 10240000, 1, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21962 : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21962_hc hx


theorem leafT1_21964_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 6400000000, 160000, 4, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 160000, 10240000, 1, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 6400000000, 160000, 4, 1, 16] ![640000, 160000, 10240000, 1, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21964 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21964_hc hx


theorem leafT1_21965_hc : corner64OK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] := by
  have hD : (0 : ℚ) < (6400000000 : ℚ) := by norm_num
  have hKL : ∀ i, ((![160000, 160000, 640000, 4, 1, 16] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  have hKH : ∀ i, ((![640000, 640000, 10240000, 1, 64, 25] i : ℤ) : ℚ) = (6400000000 : ℚ) / ((((![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : Fin 6 → QR) i).d : ℚ) + 1) ^ 2 := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num
  refine corner64OK_of_ZK ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] ![160000, 160000, 640000, 4, 1, 16] ![640000, 640000, 10240000, 1, 64, 25] hD hKL hKH ?_
  intro s
  simp only [cornerZK]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;>
    simp only [cond_true, cond_false] <;> decide +kernel
theorem leafT1_21965 : ∀ x, (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] : BoxN 6).mem x → 0 < targetDX x :=
  fun x hx => targetDX_of_corners64 ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(147453 : Int), 39999⟩, ⟨(304057 : Int), 79999⟩, ⟨(69151 : Int), 19999⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(304057 : Int), 79999⟩, ⟨(39151 : Int), 9999⟩, ⟨(57151 : Int), 15999⟩] x (by intro i; fin_cases i <;> simp only [qrBoxOK, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num) leafT1_21965_hc hx


#print axioms leafT1_21389

end Kepler.Text.TaylorSecond.NLI6.Has1Family
