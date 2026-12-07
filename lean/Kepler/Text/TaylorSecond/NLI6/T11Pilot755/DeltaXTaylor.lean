/-
DeltaXTaylor — lane `t11-222-land-w1` (2026-12-06).

**Certified centered-Taylor lower bound for `deltaX`** (main-leaf
`deltaX > 0` support).  `deltaX` is homogeneous cubic; expanding
`deltaX (c + d)` and grouping by the `d`-exponent pattern gives
`deltaX (c+d) = sum_p coef_p(c) * prod d^de_p` (50 groups / 164 monomials).
On the displacement box `|d_i| <= w_i` each group is bounded exactly:
all-even patterns give `min 0 (q*W)`, mixed patterns give `-|q|*W`,
`W = prod w^de`.

All computable arithmetic is over `QR` (kernel decidable), so the per-leaf
check `(dZero.lt (taylorLB c w)) = true` is `decide +kernel`; the real-side
soundness is proved once (`taylorLB_le`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.SB755

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR dZero dOne toQ_add toQ_sub toQ_neg toQ_mul toQ_le toQ_lt)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-! ## Products of powers -/

theorem dOne_toQ : dOne.toQ = 1 := by norm_num [dOne, QR.toQ]

/-- `a ^ n` over `QR` (structural, kernel-reducible). -/
def powQR (a : QR) : ℕ → QR
  | 0 => dOne
  | n + 1 => (powQR a n).mul a

theorem powQR_toQ (a : QR) (n : ℕ) : (powQR a n).toQ = a.toQ ^ n := by
  induction n with
  | zero =>
    show dOne.toQ = a.toQ ^ 0
    rw [dOne_toQ, pow_zero]
  | succ n ih =>
    show ((powQR a n).mul a).toQ = a.toQ ^ (n + 1)
    rw [toQ_mul, ih, pow_succ]

def prodPowQR (v : Fin 6 → QR) (e : Fin 6 → ℕ) : QR :=
  (((((powQR (v 0) (e 0)).mul (powQR (v 1) (e 1))).mul (powQR (v 2) (e 2))).mul
    (powQR (v 3) (e 3))).mul (powQR (v 4) (e 4))).mul (powQR (v 5) (e 5))

def prodPowQ (v : Fin 6 → ℚ) (e : Fin 6 → ℕ) : ℚ :=
  v 0 ^ e 0 * v 1 ^ e 1 * v 2 ^ e 2 * v 3 ^ e 3 * v 4 ^ e 4 * v 5 ^ e 5

def prodPowR (v : Fin 6 → ℝ) (e : Fin 6 → ℕ) : ℝ :=
  v 0 ^ e 0 * v 1 ^ e 1 * v 2 ^ e 2 * v 3 ^ e 3 * v 4 ^ e 4 * v 5 ^ e 5

theorem prodPowQR_toQ (v : Fin 6 → QR) (e : Fin 6 → ℕ) :
    (prodPowQR v e).toQ = prodPowQ (fun i => (v i).toQ) e := by
  unfold prodPowQR prodPowQ
  rw [toQ_mul, toQ_mul, toQ_mul, toQ_mul, toQ_mul]
  rw [powQR_toQ, powQR_toQ, powQR_toQ, powQR_toQ, powQR_toQ, powQR_toQ]

theorem prodPowQ_nonneg (v : Fin 6 → ℚ) (e : Fin 6 → ℕ) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ prodPowQ v e := by
  unfold prodPowQ
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (pow_nonneg (hv 0) _) (pow_nonneg (hv 1) _)) (pow_nonneg (hv 2) _))
    (pow_nonneg (hv 3) _)) (pow_nonneg (hv 4) _)) (pow_nonneg (hv 5) _)

theorem prodPowR_cast (v : Fin 6 → ℚ) (e : Fin 6 → ℕ) :
    prodPowR (fun i => (v i : ℝ)) e = (prodPowQ v e : ℝ) := by
  unfold prodPowR prodPowQ
  push_cast
  ring

theorem even_pow_nonneg {v : ℝ} {n : ℕ} (h : n % 2 = 0) : 0 ≤ v ^ n := by
  have he : Even n := Nat.even_iff.mpr h
  obtain ⟨k, hk⟩ := he
  rw [hk, pow_add]
  nlinarith [sq_nonneg (v ^ k)]

theorem prodPowR_nonneg_of_even (v : Fin 6 → ℝ) (e : Fin 6 → ℕ)
    (he : ∀ i, e i % 2 = 0) : 0 ≤ prodPowR v e := by
  unfold prodPowR
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (even_pow_nonneg (he 0)) (even_pow_nonneg (he 1))) (even_pow_nonneg (he 2)))
    (even_pow_nonneg (he 3))) (even_pow_nonneg (he 4))) (even_pow_nonneg (he 5))

theorem prodPowR_abs_le (v : Fin 6 → ℝ) (w : Fin 6 → ℚ) (e : Fin 6 → ℕ)
    (hd : ∀ i, |v i| ≤ (w i : ℝ)) (hw : ∀ i, (0 : ℚ) ≤ w i) :
    |prodPowR v e| ≤ (prodPowQ w e : ℝ) := by
  unfold prodPowR prodPowQ
  push_cast
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
  repeat rw [abs_pow]
  have p0 : |v 0| ^ e 0 ≤ (w 0 : ℝ) ^ e 0 :=
    pow_le_pow_left₀ (abs_nonneg (v 0)) (hd 0) _
  have p1 : |v 1| ^ e 1 ≤ (w 1 : ℝ) ^ e 1 :=
    pow_le_pow_left₀ (abs_nonneg (v 1)) (hd 1) _
  have p2 : |v 2| ^ e 2 ≤ (w 2 : ℝ) ^ e 2 :=
    pow_le_pow_left₀ (abs_nonneg (v 2)) (hd 2) _
  have p3 : |v 3| ^ e 3 ≤ (w 3 : ℝ) ^ e 3 :=
    pow_le_pow_left₀ (abs_nonneg (v 3)) (hd 3) _
  have p4 : |v 4| ^ e 4 ≤ (w 4 : ℝ) ^ e 4 :=
    pow_le_pow_left₀ (abs_nonneg (v 4)) (hd 4) _
  have p5 : |v 5| ^ e 5 ≤ (w 5 : ℝ) ^ e 5 :=
    pow_le_pow_left₀ (abs_nonneg (v 5)) (hd 5) _
  have g0 : (0 : ℝ) ≤ (w 0 : ℝ) := by exact_mod_cast hw 0
  have g1 : (0 : ℝ) ≤ (w 1 : ℝ) := by exact_mod_cast hw 1
  have g2 : (0 : ℝ) ≤ (w 2 : ℝ) := by exact_mod_cast hw 2
  have g3 : (0 : ℝ) ≤ (w 3 : ℝ) := by exact_mod_cast hw 3
  have g4 : (0 : ℝ) ≤ (w 4 : ℝ) := by exact_mod_cast hw 4
  have g5 : (0 : ℝ) ≤ (w 5 : ℝ) := by exact_mod_cast hw 5
  have gp0 : (0 : ℝ) ≤ (w 0 : ℝ) ^ e 0 := pow_nonneg g0 _
  have gp1 : (0 : ℝ) ≤ (w 1 : ℝ) ^ e 1 := pow_nonneg g1 _
  have gp2 : (0 : ℝ) ≤ (w 2 : ℝ) ^ e 2 := pow_nonneg g2 _
  have gp3 : (0 : ℝ) ≤ (w 3 : ℝ) ^ e 3 := pow_nonneg g3 _
  have gp4 : (0 : ℝ) ≤ (w 4 : ℝ) ^ e 4 := pow_nonneg g4 _
  have gp5 : (0 : ℝ) ≤ (w 5 : ℝ) ^ e 5 := pow_nonneg g5 _
  have q01 : |v 0| ^ e 0 * |v 1| ^ e 1 ≤ (w 0 : ℝ) ^ e 0 * (w 1 : ℝ) ^ e 1 :=
    mul_le_mul p0 p1 (pow_nonneg (abs_nonneg _) _) gp0
  have q23 : |v 2| ^ e 2 * |v 3| ^ e 3 ≤ (w 2 : ℝ) ^ e 2 * (w 3 : ℝ) ^ e 3 :=
    mul_le_mul p2 p3 (pow_nonneg (abs_nonneg _) _) gp2
  have q45 : |v 4| ^ e 4 * |v 5| ^ e 5 ≤ (w 4 : ℝ) ^ e 4 * (w 5 : ℝ) ^ e 5 :=
    mul_le_mul p4 p5 (pow_nonneg (abs_nonneg _) _) gp4
  have q0123 : (|v 0| ^ e 0 * |v 1| ^ e 1) * (|v 2| ^ e 2 * |v 3| ^ e 3) ≤
      ((w 0 : ℝ) ^ e 0 * (w 1 : ℝ) ^ e 1) * ((w 2 : ℝ) ^ e 2 * (w 3 : ℝ) ^ e 3) :=
    mul_le_mul q01 q23
      (mul_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _))
      (mul_nonneg gp0 gp1)
  have qall : ((|v 0| ^ e 0 * |v 1| ^ e 1) * (|v 2| ^ e 2 * |v 3| ^ e 3)) *
      (|v 4| ^ e 4 * |v 5| ^ e 5) ≤
      (((w 0 : ℝ) ^ e 0 * (w 1 : ℝ) ^ e 1) * ((w 2 : ℝ) ^ e 2 * (w 3 : ℝ) ^ e 3)) *
      ((w 4 : ℝ) ^ e 4 * (w 5 : ℝ) ^ e 5) :=
    mul_le_mul q0123 q45
      (mul_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _))
      (mul_nonneg (mul_nonneg gp0 gp1) (mul_nonneg gp2 gp3))
  calc |v 0| ^ e 0 * |v 1| ^ e 1 * |v 2| ^ e 2 * |v 3| ^ e 3 * |v 4| ^ e 4 *
        |v 5| ^ e 5
      = (|v 0| ^ e 0 * |v 1| ^ e 1) * (|v 2| ^ e 2 * |v 3| ^ e 3) *
        (|v 4| ^ e 4 * |v 5| ^ e 5) := by ring
    _ ≤ (((w 0 : ℝ) ^ e 0 * (w 1 : ℝ) ^ e 1) * ((w 2 : ℝ) ^ e 2 * (w 3 : ℝ) ^ e 3)) *
        ((w 4 : ℝ) ^ e 4 * (w 5 : ℝ) ^ e 5) := qall
    _ = (w 0 : ℝ) ^ e 0 * (w 1 : ℝ) ^ e 1 * (w 2 : ℝ) ^ e 2 * (w 3 : ℝ) ^ e 3 *
        (w 4 : ℝ) ^ e 4 * (w 5 : ℝ) ^ e 5 := by ring

/-! ## The lower contribution of one d-pattern -/

def deEven (de : Fin 6 → ℕ) : Bool :=
  (List.finRange 6).all (fun i => de i % 2 == 0)

theorem deEven_spec {de : Fin 6 → ℕ} (h : deEven de = true) : ∀ i, de i % 2 = 0 := by
  intro i
  have := List.all_eq_true.mp h i (List.mem_finRange i)
  simpa using this

/-- The zero pattern (the constant term: product of `d^0` is exactly 1). -/
def deZero (de : Fin 6 → ℕ) : Bool :=
  (List.finRange 6).all (fun i => de i == 0)

theorem deZero_spec {de : Fin 6 → ℕ} (h : deZero de = true) : ∀ i, de i = 0 := by
  intro i
  have h2 := List.all_eq_true.mp h i (List.mem_finRange i)
  simpa using h2

theorem prodPowR_zero (d : Fin 6 → ℝ) : prodPowR d (fun _ => 0) = 1 := by
  unfold prodPowR
  simp

def wPowQR (w : Fin 6 → QR) (de : Fin 6 → ℕ) : QR := prodPowQR w de

/-- The monomial lower contribution (QR-valued, kernel computable). -/
def minContribQR (q : QR) (de : Fin 6 → ℕ) (w : Fin 6 → QR) : QR :=
  if deZero de = true then q
  else if deEven de = true then
    (if (q.lt dZero) = true then q.mul (wPowQR w de) else dZero)
  else
    (if (q.lt dZero) = true then q.mul (wPowQR w de) else q.neg.mul (wPowQR w de))

theorem toQ_intQR (k : Int) : (⟨k, 0⟩ : QR).toQ = (k : ℚ) := by
  unfold QR.toQ
  push_cast
  norm_num

theorem pattern_lower (q : QR) (de : Fin 6 → ℕ) (w : Fin 6 → QR)
    (d : Fin 6 → ℝ) (hd : ∀ i, |d i| ≤ ((w i).toQ : ℝ))
    (hw : ∀ i, (0 : ℚ) ≤ (w i).toQ) :
    ((minContribQR q de w).toQ : ℝ) ≤ (q.toQ : ℝ) * prodPowR d de := by
  have hWq : (0 : ℚ) ≤ (wPowQR w de).toQ := by
    rw [wPowQR, prodPowQR_toQ]
    exact prodPowQ_nonneg _ _ hw
  have hW : (0 : ℝ) ≤ ((wPowQR w de).toQ : ℝ) := by exact_mod_cast hWq
  have habs : |prodPowR d de| ≤ ((wPowQR w de).toQ : ℝ) := by
    rw [wPowQR, prodPowQR_toQ]
    exact prodPowR_abs_le d (fun i => (w i).toQ) de hd hw
  have hlt : (q.lt dZero = true) ↔ (q.toQ : ℝ) < 0 := by
    rw [toQ_lt]
    constructor
    · intro h
      rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_dZero] at h
      exact_mod_cast h
    · intro h
      rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_dZero]
      exact_mod_cast h
  unfold minContribQR
  by_cases hz : deZero de = true
  · rw [if_pos hz]
    have hde : de = fun _ => 0 := funext (fun i => deZero_spec hz i)
    rw [hde, prodPowR_zero]
    linarith
  · rw [if_neg hz]
    by_cases he : deEven de = true
    · rw [if_pos he]
      have hnn : 0 ≤ prodPowR d de := prodPowR_nonneg_of_even d de (deEven_spec he)
      have hle : prodPowR d de ≤ ((wPowQR w de).toQ : ℝ) := (abs_le.mp habs).2
      by_cases hq : (q.lt dZero) = true
      · rw [if_pos hq]
        have hqR : (q.toQ : ℝ) < 0 := hlt.mp hq
        have hm : ((q.mul (wPowQR w de)).toQ : ℝ) =
            (q.toQ : ℝ) * ((wPowQR w de).toQ : ℝ) := by
          rw [toQ_mul]; push_cast; ring
        rw [hm]
        exact mul_le_mul_of_nonpos_left hle (le_of_lt hqR)
      · rw [if_neg hq]
        have hqR : (0 : ℝ) ≤ (q.toQ : ℝ) := by
          have h : ¬ ((q.toQ : ℝ) < 0) := fun hlt2 => hq (hlt.mpr hlt2)
          linarith
        rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_dZero]
        push_cast
        exact mul_nonneg hqR hnn
    · rw [if_neg he]
      by_cases hq : (q.lt dZero) = true
      · rw [if_pos hq]
        have hqR : (q.toQ : ℝ) < 0 := hlt.mp hq
        have hle : prodPowR d de ≤ ((wPowQR w de).toQ : ℝ) := (abs_le.mp habs).2
        have hm : ((q.mul (wPowQR w de)).toQ : ℝ) =
            (q.toQ : ℝ) * ((wPowQR w de).toQ : ℝ) := by
          rw [toQ_mul]; push_cast; ring
        rw [hm]
        exact mul_le_mul_of_nonpos_left hle (le_of_lt hqR)
      · rw [if_neg hq]
        have hqR : (0 : ℝ) ≤ (q.toQ : ℝ) := by
          have h : ¬ ((q.toQ : ℝ) < 0) := fun hlt2 => hq (hlt.mpr hlt2)
          linarith
        have hge : -((wPowQR w de).toQ : ℝ) ≤ prodPowR d de := by
          have := (abs_le.mp habs).1; linarith
        have hm : ((q.neg.mul (wPowQR w de)).toQ : ℝ) =
            -((q.toQ : ℝ) * ((wPowQR w de).toQ : ℝ)) := by
          rw [toQ_mul, toQ_neg]; push_cast; ring
        rw [hm]
        have hmul := mul_le_mul_of_nonneg_left hge hqR
        linarith

/-! ## `taylorLB` (QR, checker side) / `taylorPolyR` (ℝ, soundness side) -/

def taylorLB (c w : Fin 6 → QR) : QR :=
  (minContribQR (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 1, 1])).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 2])).add ((prodPowQR c ![0, 0, 1, 0, 1, 1]).add ((prodPowQR c ![0, 0, 1, 1, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 2, 0, 0, 1])).add ((prodPowQR c ![0, 1, 0, 0, 1, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 2, 0])).add ((prodPowQR c ![0, 1, 0, 1, 1, 0]).add ((prodPowQR c ![0, 1, 1, 0, 0, 1]).add ((prodPowQR c ![0, 1, 1, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 1, 1, 0, 0])).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 2, 0, 0, 1, 0])).add ((prodPowQR c ![1, 0, 0, 1, 0, 1]).add ((prodPowQR c ![1, 0, 0, 1, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 2, 0, 0])).add ((prodPowQR c ![1, 0, 1, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 1, 0, 1, 0])).add ((prodPowQR c ![1, 0, 1, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 1, 0, 0, 0, 1])).add ((prodPowQR c ![1, 1, 0, 0, 1, 0]).add ((prodPowQR c ![1, 1, 0, 1, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![2, 0, 0, 1, 0, 0]))))))))))))))))))))))) ![0, 0, 0, 0, 0, 0] w).add ((minContribQR (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 1, 0])).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 1])).add ((prodPowQR c ![0, 0, 1, 0, 1, 0]).add ((prodPowQR c ![0, 0, 1, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 2, 0, 0, 0])).add ((prodPowQR c ![0, 1, 0, 0, 1, 0]).add ((prodPowQR c ![0, 1, 1, 0, 0, 0]).add ((prodPowQR c ![1, 0, 0, 1, 0, 0]).add ((prodPowQR c ![1, 0, 1, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 1, 0, 0, 0, 0]))))))))))) ![0, 0, 0, 0, 0, 1] w).add ((minContribQR (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 1])).add ((prodPowQR c ![0, 0, 1, 0, 0, 1]).add ((prodPowQR c ![0, 1, 0, 0, 0, 1]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 1, 0])).add ((prodPowQR c ![0, 1, 0, 1, 0, 0]).add ((prodPowQR c ![0, 1, 1, 0, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 2, 0, 0, 0, 0])).add ((prodPowQR c ![1, 0, 0, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 1, 0, 0, 0])).add (prodPowQR c ![1, 1, 0, 0, 0, 0])))))))))) ![0, 0, 0, 0, 1, 0] w).add ((minContribQR (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 1])).add ((prodPowQR c ![0, 0, 1, 0, 0, 1]).add ((prodPowQR c ![0, 1, 0, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 1, 0, 0, 0])).add ((prodPowQR c ![1, 0, 0, 0, 0, 1]).add ((prodPowQR c ![1, 0, 0, 0, 1, 0]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 1, 0, 0])).add ((prodPowQR c ![1, 0, 1, 0, 0, 0]).add ((prodPowQR c ![1, 1, 0, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![2, 0, 0, 0, 0, 0]))))))))))) ![0, 0, 0, 1, 0, 0] w).add ((minContribQR (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 2])).add ((prodPowQR c ![0, 0, 0, 0, 1, 1]).add ((prodPowQR c ![0, 0, 0, 1, 0, 1]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 1])).add ((prodPowQR c ![0, 1, 0, 0, 0, 1]).add ((prodPowQR c ![0, 1, 0, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 1, 0, 0])).add ((prodPowQR c ![1, 0, 0, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 1, 0])).add (prodPowQR c ![1, 0, 0, 1, 0, 0])))))))))) ![0, 0, 1, 0, 0, 0] w).add ((minContribQR ((prodPowQR c ![0, 0, 0, 0, 1, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 2, 0])).add ((prodPowQR c ![0, 0, 0, 1, 1, 0]).add ((prodPowQR c ![0, 0, 1, 0, 0, 1]).add ((prodPowQR c ![0, 0, 1, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 1, 0, 0])).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 1, 0])).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 1])).add ((prodPowQR c ![1, 0, 0, 0, 1, 0]).add (prodPowQR c ![1, 0, 0, 1, 0, 0])))))))))) ![0, 1, 0, 0, 0, 0] w).add ((minContribQR ((prodPowQR c ![0, 0, 0, 1, 0, 1]).add ((prodPowQR c ![0, 0, 0, 1, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 2, 0, 0])).add ((prodPowQR c ![0, 0, 1, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 1, 0])).add ((prodPowQR c ![0, 0, 1, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 1])).add ((prodPowQR c ![0, 1, 0, 0, 1, 0]).add ((prodPowQR c ![0, 1, 0, 1, 0, 0]).add ((⟨-2, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 1, 0, 0]))))))))))) ![1, 0, 0, 0, 0, 0] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 0])) ![0, 0, 0, 0, 0, 2] w).add ((minContribQR (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 0])).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add (prodPowQR c ![0, 1, 0, 0, 0, 0]))) ![0, 0, 0, 0, 1, 1] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 0])) ![0, 0, 0, 0, 2, 0] w).add ((minContribQR (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 0])).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add (prodPowQR c ![1, 0, 0, 0, 0, 0]))) ![0, 0, 0, 1, 0, 1] w).add ((minContribQR (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 1])).add ((prodPowQR c ![0, 1, 0, 0, 0, 0]).add (prodPowQR c ![1, 0, 0, 0, 0, 0]))) ![0, 0, 0, 1, 1, 0] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 0])) ![0, 0, 0, 2, 0, 0] w).add ((minContribQR (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 1])).add ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add ((prodPowQR c ![0, 0, 0, 1, 0, 0]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 0])).add ((prodPowQR c ![0, 1, 0, 0, 0, 0]).add (prodPowQR c ![1, 0, 0, 0, 0, 0])))))) ![0, 0, 1, 0, 0, 1] w).add ((minContribQR ((prodPowQR c ![0, 0, 0, 0, 0, 1]).add ((prodPowQR c ![0, 1, 0, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 0])))) ![0, 0, 1, 0, 1, 0] w).add ((minContribQR ((prodPowQR c ![0, 0, 0, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 0])).add (prodPowQR c ![1, 0, 0, 0, 0, 0]))) ![0, 0, 1, 1, 0, 0] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 1])) ![0, 0, 2, 0, 0, 0] w).add ((minContribQR ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 0])))) ![0, 1, 0, 0, 0, 1] w).add ((minContribQR ((prodPowQR c ![0, 0, 0, 0, 0, 1]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 0])).add ((prodPowQR c ![0, 0, 0, 1, 0, 0]).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 0])).add (prodPowQR c ![1, 0, 0, 0, 0, 0])))))) ![0, 1, 0, 0, 1, 0] w).add ((minContribQR ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 0])).add (prodPowQR c ![1, 0, 0, 0, 0, 0]))) ![0, 1, 0, 1, 0, 0] w).add ((minContribQR ((prodPowQR c ![0, 0, 0, 0, 0, 1]).add ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 0])))) ![0, 1, 1, 0, 0, 0] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 0])) ![0, 2, 0, 0, 0, 0] w).add ((minContribQR ((prodPowQR c ![0, 0, 0, 1, 0, 0]).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 0])))) ![1, 0, 0, 0, 0, 1] w).add ((minContribQR ((prodPowQR c ![0, 0, 0, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 0])).add (prodPowQR c ![0, 1, 0, 0, 0, 0]))) ![1, 0, 0, 0, 1, 0] w).add ((minContribQR ((prodPowQR c ![0, 0, 0, 0, 0, 1]).add ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 0])).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add ((prodPowQR c ![0, 1, 0, 0, 0, 0]).add ((⟨-2, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 0]))))))) ![1, 0, 0, 1, 0, 0] w).add ((minContribQR ((prodPowQR c ![0, 0, 0, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 0])).add (prodPowQR c ![0, 0, 0, 1, 0, 0]))) ![1, 0, 1, 0, 0, 0] w).add ((minContribQR (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 1])).add ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add (prodPowQR c ![0, 0, 0, 1, 0, 0]))) ![1, 1, 0, 0, 0, 0] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 0])) ![2, 0, 0, 0, 0, 0] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![0, 0, 0, 1, 1, 1] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![0, 0, 1, 0, 0, 2] w).add ((minContribQR (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![0, 0, 1, 0, 1, 1] w).add ((minContribQR (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![0, 0, 1, 1, 0, 1] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![0, 0, 2, 0, 0, 1] w).add ((minContribQR (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![0, 1, 0, 0, 1, 1] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![0, 1, 0, 0, 2, 0] w).add ((minContribQR (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![0, 1, 0, 1, 1, 0] w).add ((minContribQR (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![0, 1, 1, 0, 0, 1] w).add ((minContribQR (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![0, 1, 1, 0, 1, 0] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![0, 1, 1, 1, 0, 0] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![0, 2, 0, 0, 1, 0] w).add ((minContribQR (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![1, 0, 0, 1, 0, 1] w).add ((minContribQR (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![1, 0, 0, 1, 1, 0] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![1, 0, 0, 2, 0, 0] w).add ((minContribQR (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![1, 0, 1, 0, 0, 1] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![1, 0, 1, 0, 1, 0] w).add ((minContribQR (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![1, 0, 1, 1, 0, 0] w).add ((minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![1, 1, 0, 0, 0, 1] w).add ((minContribQR (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![1, 1, 0, 0, 1, 0] w).add ((minContribQR (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![1, 1, 0, 1, 0, 0] w).add (minContribQR ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![2, 0, 0, 1, 0, 0] w)))))))))))))))))))))))))))))))))))))))))))))))))

def taylorPolyR (c d : Fin 6 → ℝ) : ℝ :=
  (((-prodPowR c ![0, 0, 0, 1, 1, 1]) + ((-prodPowR c ![0, 0, 1, 0, 0, 2]) + ((prodPowR c ![0, 0, 1, 0, 1, 1]) + ((prodPowR c ![0, 0, 1, 1, 0, 1]) + ((-prodPowR c ![0, 0, 2, 0, 0, 1]) + ((prodPowR c ![0, 1, 0, 0, 1, 1]) + ((-prodPowR c ![0, 1, 0, 0, 2, 0]) + ((prodPowR c ![0, 1, 0, 1, 1, 0]) + ((prodPowR c ![0, 1, 1, 0, 0, 1]) + ((prodPowR c ![0, 1, 1, 0, 1, 0]) + ((-prodPowR c ![0, 1, 1, 1, 0, 0]) + ((-prodPowR c ![0, 2, 0, 0, 1, 0]) + ((prodPowR c ![1, 0, 0, 1, 0, 1]) + ((prodPowR c ![1, 0, 0, 1, 1, 0]) + ((-prodPowR c ![1, 0, 0, 2, 0, 0]) + ((prodPowR c ![1, 0, 1, 0, 0, 1]) + ((-prodPowR c ![1, 0, 1, 0, 1, 0]) + ((prodPowR c ![1, 0, 1, 1, 0, 0]) + ((-prodPowR c ![1, 1, 0, 0, 0, 1]) + ((prodPowR c ![1, 1, 0, 0, 1, 0]) + ((prodPowR c ![1, 1, 0, 1, 0, 0]) + (-prodPowR c ![2, 0, 0, 1, 0, 0])))))))))))))))))))))) * prodPowR d ![0, 0, 0, 0, 0, 0]) + ((((-prodPowR c ![0, 0, 0, 1, 1, 0]) + ((-((2 : ℝ) * prodPowR c ![0, 0, 1, 0, 0, 1])) + ((prodPowR c ![0, 0, 1, 0, 1, 0]) + ((prodPowR c ![0, 0, 1, 1, 0, 0]) + ((-prodPowR c ![0, 0, 2, 0, 0, 0]) + ((prodPowR c ![0, 1, 0, 0, 1, 0]) + ((prodPowR c ![0, 1, 1, 0, 0, 0]) + ((prodPowR c ![1, 0, 0, 1, 0, 0]) + ((prodPowR c ![1, 0, 1, 0, 0, 0]) + (-prodPowR c ![1, 1, 0, 0, 0, 0])))))))))) * prodPowR d ![0, 0, 0, 0, 0, 1]) + ((((-prodPowR c ![0, 0, 0, 1, 0, 1]) + ((prodPowR c ![0, 0, 1, 0, 0, 1]) + ((prodPowR c ![0, 1, 0, 0, 0, 1]) + ((-((2 : ℝ) * prodPowR c ![0, 1, 0, 0, 1, 0])) + ((prodPowR c ![0, 1, 0, 1, 0, 0]) + ((prodPowR c ![0, 1, 1, 0, 0, 0]) + ((-prodPowR c ![0, 2, 0, 0, 0, 0]) + ((prodPowR c ![1, 0, 0, 1, 0, 0]) + ((-prodPowR c ![1, 0, 1, 0, 0, 0]) + (prodPowR c ![1, 1, 0, 0, 0, 0])))))))))) * prodPowR d ![0, 0, 0, 0, 1, 0]) + ((((-prodPowR c ![0, 0, 0, 0, 1, 1]) + ((prodPowR c ![0, 0, 1, 0, 0, 1]) + ((prodPowR c ![0, 1, 0, 0, 1, 0]) + ((-prodPowR c ![0, 1, 1, 0, 0, 0]) + ((prodPowR c ![1, 0, 0, 0, 0, 1]) + ((prodPowR c ![1, 0, 0, 0, 1, 0]) + ((-((2 : ℝ) * prodPowR c ![1, 0, 0, 1, 0, 0])) + ((prodPowR c ![1, 0, 1, 0, 0, 0]) + ((prodPowR c ![1, 1, 0, 0, 0, 0]) + (-prodPowR c ![2, 0, 0, 0, 0, 0])))))))))) * prodPowR d ![0, 0, 0, 1, 0, 0]) + ((((-prodPowR c ![0, 0, 0, 0, 0, 2]) + ((prodPowR c ![0, 0, 0, 0, 1, 1]) + ((prodPowR c ![0, 0, 0, 1, 0, 1]) + ((-((2 : ℝ) * prodPowR c ![0, 0, 1, 0, 0, 1])) + ((prodPowR c ![0, 1, 0, 0, 0, 1]) + ((prodPowR c ![0, 1, 0, 0, 1, 0]) + ((-prodPowR c ![0, 1, 0, 1, 0, 0]) + ((prodPowR c ![1, 0, 0, 0, 0, 1]) + ((-prodPowR c ![1, 0, 0, 0, 1, 0]) + (prodPowR c ![1, 0, 0, 1, 0, 0])))))))))) * prodPowR d ![0, 0, 1, 0, 0, 0]) + ((((prodPowR c ![0, 0, 0, 0, 1, 1]) + ((-prodPowR c ![0, 0, 0, 0, 2, 0]) + ((prodPowR c ![0, 0, 0, 1, 1, 0]) + ((prodPowR c ![0, 0, 1, 0, 0, 1]) + ((prodPowR c ![0, 0, 1, 0, 1, 0]) + ((-prodPowR c ![0, 0, 1, 1, 0, 0]) + ((-((2 : ℝ) * prodPowR c ![0, 1, 0, 0, 1, 0])) + ((-prodPowR c ![1, 0, 0, 0, 0, 1]) + ((prodPowR c ![1, 0, 0, 0, 1, 0]) + (prodPowR c ![1, 0, 0, 1, 0, 0])))))))))) * prodPowR d ![0, 1, 0, 0, 0, 0]) + ((((prodPowR c ![0, 0, 0, 1, 0, 1]) + ((prodPowR c ![0, 0, 0, 1, 1, 0]) + ((-prodPowR c ![0, 0, 0, 2, 0, 0]) + ((prodPowR c ![0, 0, 1, 0, 0, 1]) + ((-prodPowR c ![0, 0, 1, 0, 1, 0]) + ((prodPowR c ![0, 0, 1, 1, 0, 0]) + ((-prodPowR c ![0, 1, 0, 0, 0, 1]) + ((prodPowR c ![0, 1, 0, 0, 1, 0]) + ((prodPowR c ![0, 1, 0, 1, 0, 0]) + (-((2 : ℝ) * prodPowR c ![1, 0, 0, 1, 0, 0]))))))))))) * prodPowR d ![1, 0, 0, 0, 0, 0]) + (((-prodPowR c ![0, 0, 1, 0, 0, 0]) * prodPowR d ![0, 0, 0, 0, 0, 2]) + ((((-prodPowR c ![0, 0, 0, 1, 0, 0]) + ((prodPowR c ![0, 0, 1, 0, 0, 0]) + (prodPowR c ![0, 1, 0, 0, 0, 0]))) * prodPowR d ![0, 0, 0, 0, 1, 1]) + (((-prodPowR c ![0, 1, 0, 0, 0, 0]) * prodPowR d ![0, 0, 0, 0, 2, 0]) + ((((-prodPowR c ![0, 0, 0, 0, 1, 0]) + ((prodPowR c ![0, 0, 1, 0, 0, 0]) + (prodPowR c ![1, 0, 0, 0, 0, 0]))) * prodPowR d ![0, 0, 0, 1, 0, 1]) + ((((-prodPowR c ![0, 0, 0, 0, 0, 1]) + ((prodPowR c ![0, 1, 0, 0, 0, 0]) + (prodPowR c ![1, 0, 0, 0, 0, 0]))) * prodPowR d ![0, 0, 0, 1, 1, 0]) + (((-prodPowR c ![1, 0, 0, 0, 0, 0]) * prodPowR d ![0, 0, 0, 2, 0, 0]) + ((((-((2 : ℝ) * prodPowR c ![0, 0, 0, 0, 0, 1])) + ((prodPowR c ![0, 0, 0, 0, 1, 0]) + ((prodPowR c ![0, 0, 0, 1, 0, 0]) + ((-((2 : ℝ) * prodPowR c ![0, 0, 1, 0, 0, 0])) + ((prodPowR c ![0, 1, 0, 0, 0, 0]) + (prodPowR c ![1, 0, 0, 0, 0, 0])))))) * prodPowR d ![0, 0, 1, 0, 0, 1]) + ((((prodPowR c ![0, 0, 0, 0, 0, 1]) + ((prodPowR c ![0, 1, 0, 0, 0, 0]) + (-prodPowR c ![1, 0, 0, 0, 0, 0]))) * prodPowR d ![0, 0, 1, 0, 1, 0]) + ((((prodPowR c ![0, 0, 0, 0, 0, 1]) + ((-prodPowR c ![0, 1, 0, 0, 0, 0]) + (prodPowR c ![1, 0, 0, 0, 0, 0]))) * prodPowR d ![0, 0, 1, 1, 0, 0]) + (((-prodPowR c ![0, 0, 0, 0, 0, 1]) * prodPowR d ![0, 0, 2, 0, 0, 0]) + ((((prodPowR c ![0, 0, 0, 0, 1, 0]) + ((prodPowR c ![0, 0, 1, 0, 0, 0]) + (-prodPowR c ![1, 0, 0, 0, 0, 0]))) * prodPowR d ![0, 1, 0, 0, 0, 1]) + ((((prodPowR c ![0, 0, 0, 0, 0, 1]) + ((-((2 : ℝ) * prodPowR c ![0, 0, 0, 0, 1, 0])) + ((prodPowR c ![0, 0, 0, 1, 0, 0]) + ((prodPowR c ![0, 0, 1, 0, 0, 0]) + ((-((2 : ℝ) * prodPowR c ![0, 1, 0, 0, 0, 0])) + (prodPowR c ![1, 0, 0, 0, 0, 0])))))) * prodPowR d ![0, 1, 0, 0, 1, 0]) + ((((prodPowR c ![0, 0, 0, 0, 1, 0]) + ((-prodPowR c ![0, 0, 1, 0, 0, 0]) + (prodPowR c ![1, 0, 0, 0, 0, 0]))) * prodPowR d ![0, 1, 0, 1, 0, 0]) + ((((prodPowR c ![0, 0, 0, 0, 0, 1]) + ((prodPowR c ![0, 0, 0, 0, 1, 0]) + (-prodPowR c ![0, 0, 0, 1, 0, 0]))) * prodPowR d ![0, 1, 1, 0, 0, 0]) + (((-prodPowR c ![0, 0, 0, 0, 1, 0]) * prodPowR d ![0, 2, 0, 0, 0, 0]) + ((((prodPowR c ![0, 0, 0, 1, 0, 0]) + ((prodPowR c ![0, 0, 1, 0, 0, 0]) + (-prodPowR c ![0, 1, 0, 0, 0, 0]))) * prodPowR d ![1, 0, 0, 0, 0, 1]) + ((((prodPowR c ![0, 0, 0, 1, 0, 0]) + ((-prodPowR c ![0, 0, 1, 0, 0, 0]) + (prodPowR c ![0, 1, 0, 0, 0, 0]))) * prodPowR d ![1, 0, 0, 0, 1, 0]) + ((((prodPowR c ![0, 0, 0, 0, 0, 1]) + ((prodPowR c ![0, 0, 0, 0, 1, 0]) + ((-((2 : ℝ) * prodPowR c ![0, 0, 0, 1, 0, 0])) + ((prodPowR c ![0, 0, 1, 0, 0, 0]) + ((prodPowR c ![0, 1, 0, 0, 0, 0]) + (-((2 : ℝ) * prodPowR c ![1, 0, 0, 0, 0, 0]))))))) * prodPowR d ![1, 0, 0, 1, 0, 0]) + ((((prodPowR c ![0, 0, 0, 0, 0, 1]) + ((-prodPowR c ![0, 0, 0, 0, 1, 0]) + (prodPowR c ![0, 0, 0, 1, 0, 0]))) * prodPowR d ![1, 0, 1, 0, 0, 0]) + ((((-prodPowR c ![0, 0, 0, 0, 0, 1]) + ((prodPowR c ![0, 0, 0, 0, 1, 0]) + (prodPowR c ![0, 0, 0, 1, 0, 0]))) * prodPowR d ![1, 1, 0, 0, 0, 0]) + (((-prodPowR c ![0, 0, 0, 1, 0, 0]) * prodPowR d ![2, 0, 0, 0, 0, 0]) + (((-prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![0, 0, 0, 1, 1, 1]) + (((-prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![0, 0, 1, 0, 0, 2]) + (((prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![0, 0, 1, 0, 1, 1]) + (((prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![0, 0, 1, 1, 0, 1]) + (((-prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![0, 0, 2, 0, 0, 1]) + (((prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![0, 1, 0, 0, 1, 1]) + (((-prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![0, 1, 0, 0, 2, 0]) + (((prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![0, 1, 0, 1, 1, 0]) + (((prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![0, 1, 1, 0, 0, 1]) + (((prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![0, 1, 1, 0, 1, 0]) + (((-prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![0, 1, 1, 1, 0, 0]) + (((-prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![0, 2, 0, 0, 1, 0]) + (((prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![1, 0, 0, 1, 0, 1]) + (((prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![1, 0, 0, 1, 1, 0]) + (((-prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![1, 0, 0, 2, 0, 0]) + (((prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![1, 0, 1, 0, 0, 1]) + (((-prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![1, 0, 1, 0, 1, 0]) + (((prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![1, 0, 1, 1, 0, 0]) + (((-prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![1, 1, 0, 0, 0, 1]) + (((prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![1, 1, 0, 0, 1, 0]) + (((prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![1, 1, 0, 1, 0, 0]) + ((-prodPowR c ![0, 0, 0, 0, 0, 0]) * prodPowR d ![2, 0, 0, 1, 0, 0])))))))))))))))))))))))))))))))))))))))))))))))))

/-! ## Effectivity: the ℝ coefficient equals the QR coefficient -/

theorem cR0_eq (c : Fin 6 → QR) :
    ((-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 1, 1]) + ((-prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 2]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 1, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 1, 0, 1]) + ((-prodPowR (fun i => (c i).toQ) ![0, 0, 2, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 1, 1]) + ((-prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 2, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 1, 1, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 1, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 1, 0, 1, 0]) + ((-prodPowR (fun i => (c i).toQ) ![0, 1, 1, 1, 0, 0]) + ((-prodPowR (fun i => (c i).toQ) ![0, 2, 0, 0, 1, 0]) + ((prodPowR (fun i => (c i).toQ) ![1, 0, 0, 1, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![1, 0, 0, 1, 1, 0]) + ((-prodPowR (fun i => (c i).toQ) ![1, 0, 0, 2, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![1, 0, 1, 0, 0, 1]) + ((-prodPowR (fun i => (c i).toQ) ![1, 0, 1, 0, 1, 0]) + ((prodPowR (fun i => (c i).toQ) ![1, 0, 1, 1, 0, 0]) + ((-prodPowR (fun i => (c i).toQ) ![1, 1, 0, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![1, 1, 0, 0, 1, 0]) + ((prodPowR (fun i => (c i).toQ) ![1, 1, 0, 1, 0, 0]) + (-prodPowR (fun i => (c i).toQ) ![2, 0, 0, 1, 0, 0])))))))))))))))))))))) =
      (((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 1, 1])).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 2])).add ((prodPowQR c ![0, 0, 1, 0, 1, 1]).add ((prodPowQR c ![0, 0, 1, 1, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 2, 0, 0, 1])).add ((prodPowQR c ![0, 1, 0, 0, 1, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 2, 0])).add ((prodPowQR c ![0, 1, 0, 1, 1, 0]).add ((prodPowQR c ![0, 1, 1, 0, 0, 1]).add ((prodPowQR c ![0, 1, 1, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 1, 1, 0, 0])).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 2, 0, 0, 1, 0])).add ((prodPowQR c ![1, 0, 0, 1, 0, 1]).add ((prodPowQR c ![1, 0, 0, 1, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 2, 0, 0])).add ((prodPowQR c ![1, 0, 1, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 1, 0, 1, 0])).add ((prodPowQR c ![1, 0, 1, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 1, 0, 0, 0, 1])).add ((prodPowQR c ![1, 1, 0, 0, 1, 0]).add ((prodPowQR c ![1, 1, 0, 1, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![2, 0, 0, 1, 0, 0]))))))))))))))))))))))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR1_eq (c : Fin 6 → QR) :
    ((-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 1, 0]) + ((-((2 : ℝ) * prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 1])) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 1, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 1, 0, 0]) + ((-prodPowR (fun i => (c i).toQ) ![0, 0, 2, 0, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 1, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 1, 0, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![1, 0, 0, 1, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![1, 0, 1, 0, 0, 0]) + (-prodPowR (fun i => (c i).toQ) ![1, 1, 0, 0, 0, 0])))))))))) =
      (((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 1, 0])).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 1])).add ((prodPowQR c ![0, 0, 1, 0, 1, 0]).add ((prodPowQR c ![0, 0, 1, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 2, 0, 0, 0])).add ((prodPowQR c ![0, 1, 0, 0, 1, 0]).add ((prodPowQR c ![0, 1, 1, 0, 0, 0]).add ((prodPowQR c ![1, 0, 0, 1, 0, 0]).add ((prodPowQR c ![1, 0, 1, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 1, 0, 0, 0, 0]))))))))))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR2_eq (c : Fin 6 → QR) :
    ((-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 1]) + ((-((2 : ℝ) * prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 1, 0])) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 1, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 1, 0, 0, 0]) + ((-prodPowR (fun i => (c i).toQ) ![0, 2, 0, 0, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![1, 0, 0, 1, 0, 0]) + ((-prodPowR (fun i => (c i).toQ) ![1, 0, 1, 0, 0, 0]) + (prodPowR (fun i => (c i).toQ) ![1, 1, 0, 0, 0, 0])))))))))) =
      (((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 1])).add ((prodPowQR c ![0, 0, 1, 0, 0, 1]).add ((prodPowQR c ![0, 1, 0, 0, 0, 1]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 1, 0])).add ((prodPowQR c ![0, 1, 0, 1, 0, 0]).add ((prodPowQR c ![0, 1, 1, 0, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 2, 0, 0, 0, 0])).add ((prodPowQR c ![1, 0, 0, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 1, 0, 0, 0])).add (prodPowQR c ![1, 1, 0, 0, 0, 0])))))))))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR3_eq (c : Fin 6 → QR) :
    ((-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 1, 0]) + ((-prodPowR (fun i => (c i).toQ) ![0, 1, 1, 0, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 1, 0]) + ((-((2 : ℝ) * prodPowR (fun i => (c i).toQ) ![1, 0, 0, 1, 0, 0])) + ((prodPowR (fun i => (c i).toQ) ![1, 0, 1, 0, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![1, 1, 0, 0, 0, 0]) + (-prodPowR (fun i => (c i).toQ) ![2, 0, 0, 0, 0, 0])))))))))) =
      (((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 1])).add ((prodPowQR c ![0, 0, 1, 0, 0, 1]).add ((prodPowQR c ![0, 1, 0, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 1, 0, 0, 0])).add ((prodPowQR c ![1, 0, 0, 0, 0, 1]).add ((prodPowQR c ![1, 0, 0, 0, 1, 0]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 1, 0, 0])).add ((prodPowQR c ![1, 0, 1, 0, 0, 0]).add ((prodPowQR c ![1, 1, 0, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![2, 0, 0, 0, 0, 0]))))))))))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR4_eq (c : Fin 6 → QR) :
    ((-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 2]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 1]) + ((-((2 : ℝ) * prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 1])) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 1, 0]) + ((-prodPowR (fun i => (c i).toQ) ![0, 1, 0, 1, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 1]) + ((-prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 1, 0]) + (prodPowR (fun i => (c i).toQ) ![1, 0, 0, 1, 0, 0])))))))))) =
      (((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 2])).add ((prodPowQR c ![0, 0, 0, 0, 1, 1]).add ((prodPowQR c ![0, 0, 0, 1, 0, 1]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 1])).add ((prodPowQR c ![0, 1, 0, 0, 0, 1]).add ((prodPowQR c ![0, 1, 0, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 1, 0, 0])).add ((prodPowQR c ![1, 0, 0, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 1, 0])).add (prodPowQR c ![1, 0, 0, 1, 0, 0])))))))))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR5_eq (c : Fin 6 → QR) :
    ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 1]) + ((-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 2, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 1, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 1, 0]) + ((-prodPowR (fun i => (c i).toQ) ![0, 0, 1, 1, 0, 0]) + ((-((2 : ℝ) * prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 1, 0])) + ((-prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 1, 0]) + (prodPowR (fun i => (c i).toQ) ![1, 0, 0, 1, 0, 0])))))))))) =
      ((((prodPowQR c ![0, 0, 0, 0, 1, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 2, 0])).add ((prodPowQR c ![0, 0, 0, 1, 1, 0]).add ((prodPowQR c ![0, 0, 1, 0, 0, 1]).add ((prodPowQR c ![0, 0, 1, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 1, 0, 0])).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 1, 0])).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 1])).add ((prodPowQR c ![1, 0, 0, 0, 1, 0]).add (prodPowQR c ![1, 0, 0, 1, 0, 0])))))))))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR6_eq (c : Fin 6 → QR) :
    ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 1, 0]) + ((-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 2, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 1]) + ((-prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 1, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 1, 0, 0]) + ((-prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 1, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 1, 0, 0]) + (-((2 : ℝ) * prodPowR (fun i => (c i).toQ) ![1, 0, 0, 1, 0, 0]))))))))))) =
      ((((prodPowQR c ![0, 0, 0, 1, 0, 1]).add ((prodPowQR c ![0, 0, 0, 1, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 2, 0, 0])).add ((prodPowQR c ![0, 0, 1, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 1, 0])).add ((prodPowQR c ![0, 0, 1, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 1])).add ((prodPowQR c ![0, 1, 0, 0, 1, 0]).add ((prodPowQR c ![0, 1, 0, 1, 0, 0]).add ((⟨-2, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 1, 0, 0]))))))))))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR7_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR8_eq (c : Fin 6 → QR) :
    ((-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 0]) + (prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 0]))) =
      (((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 0])).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add (prodPowQR c ![0, 1, 0, 0, 0, 0]))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR9_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR10_eq (c : Fin 6 → QR) :
    ((-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 0]) + (prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 0]))) =
      (((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 0])).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add (prodPowQR c ![1, 0, 0, 0, 0, 0]))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR11_eq (c : Fin 6 → QR) :
    ((-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 0]) + (prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 0]))) =
      (((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 1])).add ((prodPowQR c ![0, 1, 0, 0, 0, 0]).add (prodPowQR c ![1, 0, 0, 0, 0, 0]))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR12_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR13_eq (c : Fin 6 → QR) :
    ((-((2 : ℝ) * prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 1])) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 0]) + ((-((2 : ℝ) * prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 0])) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 0]) + (prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 0])))))) =
      (((((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 1])).add ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add ((prodPowQR c ![0, 0, 0, 1, 0, 0]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 0])).add ((prodPowQR c ![0, 1, 0, 0, 0, 0]).add (prodPowQR c ![1, 0, 0, 0, 0, 0])))))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR14_eq (c : Fin 6 → QR) :
    ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 0]) + (-prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 0]))) =
      ((((prodPowQR c ![0, 0, 0, 0, 0, 1]).add ((prodPowQR c ![0, 1, 0, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 0])))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR15_eq (c : Fin 6 → QR) :
    ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 1]) + ((-prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 0]) + (prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 0]))) =
      ((((prodPowQR c ![0, 0, 0, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 0])).add (prodPowQR c ![1, 0, 0, 0, 0, 0]))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR16_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 1]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 1])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR17_eq (c : Fin 6 → QR) :
    ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 0]) + (-prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 0]))) =
      ((((prodPowQR c ![0, 0, 0, 0, 1, 0]).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 0])))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR18_eq (c : Fin 6 → QR) :
    ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 1]) + ((-((2 : ℝ) * prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 0])) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 0]) + ((-((2 : ℝ) * prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 0])) + (prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 0])))))) =
      ((((prodPowQR c ![0, 0, 0, 0, 0, 1]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 0])).add ((prodPowQR c ![0, 0, 0, 1, 0, 0]).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 0])).add (prodPowQR c ![1, 0, 0, 0, 0, 0])))))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR19_eq (c : Fin 6 → QR) :
    ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 0]) + ((-prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 0]) + (prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 0]))) =
      ((((prodPowQR c ![0, 0, 0, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 0])).add (prodPowQR c ![1, 0, 0, 0, 0, 0]))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR20_eq (c : Fin 6 → QR) :
    ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 0]) + (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 0]))) =
      ((((prodPowQR c ![0, 0, 0, 0, 0, 1]).add ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 0])))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR21_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR22_eq (c : Fin 6 → QR) :
    ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 0]) + (-prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 0]))) =
      ((((prodPowQR c ![0, 0, 0, 1, 0, 0]).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 0])))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR23_eq (c : Fin 6 → QR) :
    ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 0]) + ((-prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 0]) + (prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 0]))) =
      ((((prodPowQR c ![0, 0, 0, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 0])).add (prodPowQR c ![0, 1, 0, 0, 0, 0]))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR24_eq (c : Fin 6 → QR) :
    ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 0]) + ((-((2 : ℝ) * prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 0])) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 1, 0, 0, 0]) + ((prodPowR (fun i => (c i).toQ) ![0, 1, 0, 0, 0, 0]) + (-((2 : ℝ) * prodPowR (fun i => (c i).toQ) ![1, 0, 0, 0, 0, 0]))))))) =
      ((((prodPowQR c ![0, 0, 0, 0, 0, 1]).add ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 0])).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add ((prodPowQR c ![0, 1, 0, 0, 0, 0]).add ((⟨-2, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 0]))))))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR25_eq (c : Fin 6 → QR) :
    ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 1]) + ((-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 0]) + (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 0]))) =
      ((((prodPowQR c ![0, 0, 0, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 0])).add (prodPowQR c ![0, 0, 0, 1, 0, 0]))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR26_eq (c : Fin 6 → QR) :
    ((-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 1]) + ((prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 1, 0]) + (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 0]))) =
      (((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 1])).add ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add (prodPowQR c ![0, 0, 0, 1, 0, 0]))).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR27_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 1, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR28_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR29_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR30_eq (c : Fin 6 → QR) :
    (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      (((prodPowQR c ![0, 0, 0, 0, 0, 0]).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR31_eq (c : Fin 6 → QR) :
    (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      (((prodPowQR c ![0, 0, 0, 0, 0, 0]).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR32_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR33_eq (c : Fin 6 → QR) :
    (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      (((prodPowQR c ![0, 0, 0, 0, 0, 0]).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR34_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR35_eq (c : Fin 6 → QR) :
    (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      (((prodPowQR c ![0, 0, 0, 0, 0, 0]).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR36_eq (c : Fin 6 → QR) :
    (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      (((prodPowQR c ![0, 0, 0, 0, 0, 0]).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR37_eq (c : Fin 6 → QR) :
    (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      (((prodPowQR c ![0, 0, 0, 0, 0, 0]).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR38_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR39_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR40_eq (c : Fin 6 → QR) :
    (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      (((prodPowQR c ![0, 0, 0, 0, 0, 0]).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR41_eq (c : Fin 6 → QR) :
    (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      (((prodPowQR c ![0, 0, 0, 0, 0, 0]).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR42_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR43_eq (c : Fin 6 → QR) :
    (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      (((prodPowQR c ![0, 0, 0, 0, 0, 0]).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR44_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR45_eq (c : Fin 6 → QR) :
    (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      (((prodPowQR c ![0, 0, 0, 0, 0, 0]).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR46_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR47_eq (c : Fin 6 → QR) :
    (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      (((prodPowQR c ![0, 0, 0, 0, 0, 0]).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR48_eq (c : Fin 6 → QR) :
    (prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      (((prodPowQR c ![0, 0, 0, 0, 0, 0]).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

theorem cR49_eq (c : Fin 6 → QR) :
    (-prodPowR (fun i => (c i).toQ) ![0, 0, 0, 0, 0, 0]) =
      ((((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])).toQ : ℚ) : ℝ) := by
  simp only [toQ_add, toQ_mul, toQ_neg, prodPowQR_toQ, prodPowR_cast, toQ_intQR]
  try push_cast
  try ring

/-! ## The certified lower bound -/

theorem taylorLB_le_poly (c w : Fin 6 → QR) (d : Fin 6 → ℝ)
    (hd : ∀ i, |d i| ≤ ((w i).toQ : ℝ)) (hw : ∀ i, (0 : ℚ) ≤ (w i).toQ) :
    ((taylorLB c w).toQ : ℝ) ≤ taylorPolyR (fun i => (c i).toQ) d := by
  have h0 := pattern_lower (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 1, 1])).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 2])).add ((prodPowQR c ![0, 0, 1, 0, 1, 1]).add ((prodPowQR c ![0, 0, 1, 1, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 2, 0, 0, 1])).add ((prodPowQR c ![0, 1, 0, 0, 1, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 2, 0])).add ((prodPowQR c ![0, 1, 0, 1, 1, 0]).add ((prodPowQR c ![0, 1, 1, 0, 0, 1]).add ((prodPowQR c ![0, 1, 1, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 1, 1, 0, 0])).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 2, 0, 0, 1, 0])).add ((prodPowQR c ![1, 0, 0, 1, 0, 1]).add ((prodPowQR c ![1, 0, 0, 1, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 2, 0, 0])).add ((prodPowQR c ![1, 0, 1, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 1, 0, 1, 0])).add ((prodPowQR c ![1, 0, 1, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 1, 0, 0, 0, 1])).add ((prodPowQR c ![1, 1, 0, 0, 1, 0]).add ((prodPowQR c ![1, 1, 0, 1, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![2, 0, 0, 1, 0, 0]))))))))))))))))))))))) ![0, 0, 0, 0, 0, 0] w d hd hw
  rw [← cR0_eq c] at h0
  have h1 := pattern_lower (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 1, 0])).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 1])).add ((prodPowQR c ![0, 0, 1, 0, 1, 0]).add ((prodPowQR c ![0, 0, 1, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 2, 0, 0, 0])).add ((prodPowQR c ![0, 1, 0, 0, 1, 0]).add ((prodPowQR c ![0, 1, 1, 0, 0, 0]).add ((prodPowQR c ![1, 0, 0, 1, 0, 0]).add ((prodPowQR c ![1, 0, 1, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 1, 0, 0, 0, 0]))))))))))) ![0, 0, 0, 0, 0, 1] w d hd hw
  rw [← cR1_eq c] at h1
  have h2 := pattern_lower (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 1])).add ((prodPowQR c ![0, 0, 1, 0, 0, 1]).add ((prodPowQR c ![0, 1, 0, 0, 0, 1]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 1, 0])).add ((prodPowQR c ![0, 1, 0, 1, 0, 0]).add ((prodPowQR c ![0, 1, 1, 0, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 2, 0, 0, 0, 0])).add ((prodPowQR c ![1, 0, 0, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 1, 0, 0, 0])).add (prodPowQR c ![1, 1, 0, 0, 0, 0])))))))))) ![0, 0, 0, 0, 1, 0] w d hd hw
  rw [← cR2_eq c] at h2
  have h3 := pattern_lower (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 1])).add ((prodPowQR c ![0, 0, 1, 0, 0, 1]).add ((prodPowQR c ![0, 1, 0, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 1, 0, 0, 0])).add ((prodPowQR c ![1, 0, 0, 0, 0, 1]).add ((prodPowQR c ![1, 0, 0, 0, 1, 0]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 1, 0, 0])).add ((prodPowQR c ![1, 0, 1, 0, 0, 0]).add ((prodPowQR c ![1, 1, 0, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![2, 0, 0, 0, 0, 0]))))))))))) ![0, 0, 0, 1, 0, 0] w d hd hw
  rw [← cR3_eq c] at h3
  have h4 := pattern_lower (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 2])).add ((prodPowQR c ![0, 0, 0, 0, 1, 1]).add ((prodPowQR c ![0, 0, 0, 1, 0, 1]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 1])).add ((prodPowQR c ![0, 1, 0, 0, 0, 1]).add ((prodPowQR c ![0, 1, 0, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 1, 0, 0])).add ((prodPowQR c ![1, 0, 0, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 1, 0])).add (prodPowQR c ![1, 0, 0, 1, 0, 0])))))))))) ![0, 0, 1, 0, 0, 0] w d hd hw
  rw [← cR4_eq c] at h4
  have h5 := pattern_lower ((prodPowQR c ![0, 0, 0, 0, 1, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 2, 0])).add ((prodPowQR c ![0, 0, 0, 1, 1, 0]).add ((prodPowQR c ![0, 0, 1, 0, 0, 1]).add ((prodPowQR c ![0, 0, 1, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 1, 0, 0])).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 1, 0])).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 1])).add ((prodPowQR c ![1, 0, 0, 0, 1, 0]).add (prodPowQR c ![1, 0, 0, 1, 0, 0])))))))))) ![0, 1, 0, 0, 0, 0] w d hd hw
  rw [← cR5_eq c] at h5
  have h6 := pattern_lower ((prodPowQR c ![0, 0, 0, 1, 0, 1]).add ((prodPowQR c ![0, 0, 0, 1, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 2, 0, 0])).add ((prodPowQR c ![0, 0, 1, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 1, 0])).add ((prodPowQR c ![0, 0, 1, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 1])).add ((prodPowQR c ![0, 1, 0, 0, 1, 0]).add ((prodPowQR c ![0, 1, 0, 1, 0, 0]).add ((⟨-2, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 1, 0, 0]))))))))))) ![1, 0, 0, 0, 0, 0] w d hd hw
  rw [← cR6_eq c] at h6
  have h7 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 0])) ![0, 0, 0, 0, 0, 2] w d hd hw
  rw [← cR7_eq c] at h7
  have h8 := pattern_lower (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 0])).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add (prodPowQR c ![0, 1, 0, 0, 0, 0]))) ![0, 0, 0, 0, 1, 1] w d hd hw
  rw [← cR8_eq c] at h8
  have h9 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 0])) ![0, 0, 0, 0, 2, 0] w d hd hw
  rw [← cR9_eq c] at h9
  have h10 := pattern_lower (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 0])).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add (prodPowQR c ![1, 0, 0, 0, 0, 0]))) ![0, 0, 0, 1, 0, 1] w d hd hw
  rw [← cR10_eq c] at h10
  have h11 := pattern_lower (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 1])).add ((prodPowQR c ![0, 1, 0, 0, 0, 0]).add (prodPowQR c ![1, 0, 0, 0, 0, 0]))) ![0, 0, 0, 1, 1, 0] w d hd hw
  rw [← cR11_eq c] at h11
  have h12 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 0])) ![0, 0, 0, 2, 0, 0] w d hd hw
  rw [← cR12_eq c] at h12
  have h13 := pattern_lower (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 1])).add ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add ((prodPowQR c ![0, 0, 0, 1, 0, 0]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 0])).add ((prodPowQR c ![0, 1, 0, 0, 0, 0]).add (prodPowQR c ![1, 0, 0, 0, 0, 0])))))) ![0, 0, 1, 0, 0, 1] w d hd hw
  rw [← cR13_eq c] at h13
  have h14 := pattern_lower ((prodPowQR c ![0, 0, 0, 0, 0, 1]).add ((prodPowQR c ![0, 1, 0, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 0])))) ![0, 0, 1, 0, 1, 0] w d hd hw
  rw [← cR14_eq c] at h14
  have h15 := pattern_lower ((prodPowQR c ![0, 0, 0, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 0])).add (prodPowQR c ![1, 0, 0, 0, 0, 0]))) ![0, 0, 1, 1, 0, 0] w d hd hw
  rw [← cR15_eq c] at h15
  have h16 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 1])) ![0, 0, 2, 0, 0, 0] w d hd hw
  rw [← cR16_eq c] at h16
  have h17 := pattern_lower ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 0])))) ![0, 1, 0, 0, 0, 1] w d hd hw
  rw [← cR17_eq c] at h17
  have h18 := pattern_lower ((prodPowQR c ![0, 0, 0, 0, 0, 1]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 0])).add ((prodPowQR c ![0, 0, 0, 1, 0, 0]).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 0])).add (prodPowQR c ![1, 0, 0, 0, 0, 0])))))) ![0, 1, 0, 0, 1, 0] w d hd hw
  rw [← cR18_eq c] at h18
  have h19 := pattern_lower ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 0])).add (prodPowQR c ![1, 0, 0, 0, 0, 0]))) ![0, 1, 0, 1, 0, 0] w d hd hw
  rw [← cR19_eq c] at h19
  have h20 := pattern_lower ((prodPowQR c ![0, 0, 0, 0, 0, 1]).add ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 0])))) ![0, 1, 1, 0, 0, 0] w d hd hw
  rw [← cR20_eq c] at h20
  have h21 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 0])) ![0, 2, 0, 0, 0, 0] w d hd hw
  rw [← cR21_eq c] at h21
  have h22 := pattern_lower ((prodPowQR c ![0, 0, 0, 1, 0, 0]).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 1, 0, 0, 0, 0])))) ![1, 0, 0, 0, 0, 1] w d hd hw
  rw [← cR22_eq c] at h22
  have h23 := pattern_lower ((prodPowQR c ![0, 0, 0, 1, 0, 0]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 1, 0, 0, 0])).add (prodPowQR c ![0, 1, 0, 0, 0, 0]))) ![1, 0, 0, 0, 1, 0] w d hd hw
  rw [← cR23_eq c] at h23
  have h24 := pattern_lower ((prodPowQR c ![0, 0, 0, 0, 0, 1]).add ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add (((⟨-2, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 0])).add ((prodPowQR c ![0, 0, 1, 0, 0, 0]).add ((prodPowQR c ![0, 1, 0, 0, 0, 0]).add ((⟨-2, 0⟩ : QR).mul (prodPowQR c ![1, 0, 0, 0, 0, 0]))))))) ![1, 0, 0, 1, 0, 0] w d hd hw
  rw [← cR24_eq c] at h24
  have h25 := pattern_lower ((prodPowQR c ![0, 0, 0, 0, 0, 1]).add (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 1, 0])).add (prodPowQR c ![0, 0, 0, 1, 0, 0]))) ![1, 0, 1, 0, 0, 0] w d hd hw
  rw [← cR25_eq c] at h25
  have h26 := pattern_lower (((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 1])).add ((prodPowQR c ![0, 0, 0, 0, 1, 0]).add (prodPowQR c ![0, 0, 0, 1, 0, 0]))) ![1, 1, 0, 0, 0, 0] w d hd hw
  rw [← cR26_eq c] at h26
  have h27 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 1, 0, 0])) ![2, 0, 0, 0, 0, 0] w d hd hw
  rw [← cR27_eq c] at h27
  have h28 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![0, 0, 0, 1, 1, 1] w d hd hw
  rw [← cR28_eq c] at h28
  have h29 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![0, 0, 1, 0, 0, 2] w d hd hw
  rw [← cR29_eq c] at h29
  have h30 := pattern_lower (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![0, 0, 1, 0, 1, 1] w d hd hw
  rw [← cR30_eq c] at h30
  have h31 := pattern_lower (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![0, 0, 1, 1, 0, 1] w d hd hw
  rw [← cR31_eq c] at h31
  have h32 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![0, 0, 2, 0, 0, 1] w d hd hw
  rw [← cR32_eq c] at h32
  have h33 := pattern_lower (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![0, 1, 0, 0, 1, 1] w d hd hw
  rw [← cR33_eq c] at h33
  have h34 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![0, 1, 0, 0, 2, 0] w d hd hw
  rw [← cR34_eq c] at h34
  have h35 := pattern_lower (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![0, 1, 0, 1, 1, 0] w d hd hw
  rw [← cR35_eq c] at h35
  have h36 := pattern_lower (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![0, 1, 1, 0, 0, 1] w d hd hw
  rw [← cR36_eq c] at h36
  have h37 := pattern_lower (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![0, 1, 1, 0, 1, 0] w d hd hw
  rw [← cR37_eq c] at h37
  have h38 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![0, 1, 1, 1, 0, 0] w d hd hw
  rw [← cR38_eq c] at h38
  have h39 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![0, 2, 0, 0, 1, 0] w d hd hw
  rw [← cR39_eq c] at h39
  have h40 := pattern_lower (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![1, 0, 0, 1, 0, 1] w d hd hw
  rw [← cR40_eq c] at h40
  have h41 := pattern_lower (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![1, 0, 0, 1, 1, 0] w d hd hw
  rw [← cR41_eq c] at h41
  have h42 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![1, 0, 0, 2, 0, 0] w d hd hw
  rw [← cR42_eq c] at h42
  have h43 := pattern_lower (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![1, 0, 1, 0, 0, 1] w d hd hw
  rw [← cR43_eq c] at h43
  have h44 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![1, 0, 1, 0, 1, 0] w d hd hw
  rw [← cR44_eq c] at h44
  have h45 := pattern_lower (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![1, 0, 1, 1, 0, 0] w d hd hw
  rw [← cR45_eq c] at h45
  have h46 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![1, 1, 0, 0, 0, 1] w d hd hw
  rw [← cR46_eq c] at h46
  have h47 := pattern_lower (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![1, 1, 0, 0, 1, 0] w d hd hw
  rw [← cR47_eq c] at h47
  have h48 := pattern_lower (prodPowQR c ![0, 0, 0, 0, 0, 0]) ![1, 1, 0, 1, 0, 0] w d hd hw
  rw [← cR48_eq c] at h48
  have h49 := pattern_lower ((⟨-1, 0⟩ : QR).mul (prodPowQR c ![0, 0, 0, 0, 0, 0])) ![2, 0, 0, 1, 0, 0] w d hd hw
  rw [← cR49_eq c] at h49
  unfold taylorLB taylorPolyR
  simp only [toQ_add]
  push_cast
  linarith

/-! ## The polynomial identity -/

theorem taylorPolyR_eq (c d : Fin 6 → ℝ) :
    taylorPolyR c d =
      deltaX (c 0 + d 0) (c 1 + d 1) (c 2 + d 2) (c 3 + d 3) (c 4 + d 4) (c 5 + d 5) := by
  unfold taylorPolyR prodPowR deltaX
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
  ring

/-! ## Main statements -/

theorem taylorLB_le (c w : Fin 6 → QR) (x : Fin 6 → ℝ)
    (hx : ∀ i, |x i - ((c i).toQ : ℝ)| ≤ ((w i).toQ : ℝ))
    (hw : ∀ i, (0 : ℚ) ≤ (w i).toQ) :
    ((taylorLB c w).toQ : ℝ) ≤ deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have h := taylorLB_le_poly c w (fun i => x i - ((c i).toQ : ℝ)) hx hw
  have hid := taylorPolyR_eq (fun i => ((c i).toQ : ℝ))
    (fun i => x i - ((c i).toQ : ℝ))
  rw [hid] at h
  have hsub : ∀ i : Fin 6, ((c i).toQ : ℝ) + (x i - ((c i).toQ : ℝ)) = x i :=
    fun i => by ring
  simp only [hsub] at h
  exact h

theorem deltaX_pos_of_taylor (c w : Fin 6 → QR) (x : Fin 6 → ℝ)
    (hnum : (dZero.lt (taylorLB c w)) = true)
    (hx : ∀ i, |x i - ((c i).toQ : ℝ)| ≤ ((w i).toQ : ℝ))
    (hw : ∀ i, (0 : ℚ) ≤ (w i).toQ) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have h := taylorLB_le c w x hx hw
  have hpos : (0 : ℚ) < (taylorLB c w).toQ := by
    have h2 := (toQ_lt dZero (taylorLB c w)).mp hnum
    rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_dZero] at h2
    exact h2
  have : (0 : ℝ) < ((taylorLB c w).toQ : ℝ) := by exact_mod_cast hpos
  linarith

/-! ## Generic center/width facts from box membership -/

/-- The half point `1/2` as a `QR`. -/
def qHalf : QR := ⟨1, 1⟩

theorem qHalf_toQ : qHalf.toQ = 1 / 2 := by norm_num [qHalf, QR.toQ]

/-- Center `(l+h)/2` as `QR`. -/
def midQ (l h : QR) : QR := (l.add h).mul qHalf

/-- Halfwidth `(h-l)/2` as `QR`. -/
def halfQ (l h : QR) : QR := (h.sub l).mul qHalf

theorem abs_center_of_mem {l h : QR} {x : ℝ}
    (h1 : ((l.toQ : ℚ) : ℝ) ≤ x) (h2 : x ≤ ((h.toQ : ℚ) : ℝ)) :
    |x - ((midQ l h).toQ : ℝ)| ≤ ((halfQ l h).toQ : ℝ) := by
  unfold midQ halfQ
  rw [toQ_mul, toQ_mul, toQ_add, toQ_sub, qHalf_toQ]
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem w_nonneg_of_mem {l h : QR} {x : ℝ}
    (h1 : ((l.toQ : ℚ) : ℝ) ≤ x) (h2 : x ≤ ((h.toQ : ℚ) : ℝ)) :
    (0 : ℚ) ≤ (halfQ l h).toQ := by
  unfold halfQ
  rw [toQ_mul, toQ_sub, qHalf_toQ]
  have h : (0 : ℚ) ≤ h.toQ - l.toQ := by
    have h3 : (0 : ℝ) ≤ (h.toQ : ℝ) - (l.toQ : ℝ) := by linarith
    exact_mod_cast h3
  nlinarith

end

#print axioms taylorLB_le
#print axioms deltaX_pos_of_taylor

end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
