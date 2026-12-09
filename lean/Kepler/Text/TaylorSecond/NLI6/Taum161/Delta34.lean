/-
Kepler.Text.TaylorSecond.NLI6.Taum161.Delta — lane `taum-kit-b-goref-w1` (2026-12-10).

Universal delta positivity on the 161 box via per-slot concavity + vertex norm_num
(deltaX has d2/du_i^2 = -2*(paired var) < 0, so the min over the box is at a vertex;
exact packed-mirror vertex min = 33.91703520408, threshold 30).
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.LP542Res.StmtBridge

namespace Kepler.Text.TaylorSecond.NLI6.Taum161.Delta34

open Kepler.Text
set_option autoImplicit false

/-- `deltaX` is concave in its designated argument (coefficient `u3`). -/
theorem dX_concave_arg0 (u0 u1 u2 u3 u4 u5 : ℝ) (h : 0 < u3)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX a u1 u2 u3 u4 u5) (deltaX b u1 u2 u3 u4 u5) ≤ deltaX t u1 u2 u3 u4 u5 := by
  set lam := (b - t) / (b - a) with hlam
  have hba : (0:ℝ) < b - a := by linarith
  have h0 : (0:ℝ) ≤ lam := by rw [hlam]; positivity
  have hl1 : lam ≤ 1 := by rw [hlam, div_le_one hba]; linarith
  have hkey : deltaX t u1 u2 u3 u4 u5 - (lam * (deltaX a u1 u2 u3 u4 u5) + (1 - lam) * (deltaX b u1 u2 u3 u4 u5))
      = u3 * (t - a) * (b - t) := by
    rw [hlam]; field_simp; unfold deltaX; ring
  have hmin : min (deltaX a u1 u2 u3 u4 u5) (deltaX b u1 u2 u3 u4 u5) ≤ lam * (deltaX a u1 u2 u3 u4 u5) + (1 - lam) * (deltaX b u1 u2 u3 u4 u5) := by
    have hll := min_le_left (deltaX a u1 u2 u3 u4 u5) (deltaX b u1 u2 u3 u4 u5)
    have hrr := min_le_right (deltaX a u1 u2 u3 u4 u5) (deltaX b u1 u2 u3 u4 u5)
    nlinarith
  have hnn : (0:ℝ) ≤ u3 * (t - a) * (b - t) := by
    have h1' : (0:ℝ) ≤ t - a := by linarith
    have h2' : (0:ℝ) ≤ b - t := by linarith
    exact mul_nonneg (mul_nonneg (le_of_lt h) h1') h2'
  linarith

/-- `deltaX` is concave in its designated argument (coefficient `u4`). -/
theorem dX_concave_arg1 (u0 u1 u2 u3 u4 u5 : ℝ) (h : 0 < u4)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX u0 a u2 u3 u4 u5) (deltaX u0 b u2 u3 u4 u5) ≤ deltaX u0 t u2 u3 u4 u5 := by
  set lam := (b - t) / (b - a) with hlam
  have hba : (0:ℝ) < b - a := by linarith
  have h0 : (0:ℝ) ≤ lam := by rw [hlam]; positivity
  have hl1 : lam ≤ 1 := by rw [hlam, div_le_one hba]; linarith
  have hkey : deltaX u0 t u2 u3 u4 u5 - (lam * (deltaX u0 a u2 u3 u4 u5) + (1 - lam) * (deltaX u0 b u2 u3 u4 u5))
      = u4 * (t - a) * (b - t) := by
    rw [hlam]; field_simp; unfold deltaX; ring
  have hmin : min (deltaX u0 a u2 u3 u4 u5) (deltaX u0 b u2 u3 u4 u5) ≤ lam * (deltaX u0 a u2 u3 u4 u5) + (1 - lam) * (deltaX u0 b u2 u3 u4 u5) := by
    have hll := min_le_left (deltaX u0 a u2 u3 u4 u5) (deltaX u0 b u2 u3 u4 u5)
    have hrr := min_le_right (deltaX u0 a u2 u3 u4 u5) (deltaX u0 b u2 u3 u4 u5)
    nlinarith
  have hnn : (0:ℝ) ≤ u4 * (t - a) * (b - t) := by
    have h1' : (0:ℝ) ≤ t - a := by linarith
    have h2' : (0:ℝ) ≤ b - t := by linarith
    exact mul_nonneg (mul_nonneg (le_of_lt h) h1') h2'
  linarith

/-- `deltaX` is concave in its designated argument (coefficient `u5`). -/
theorem dX_concave_arg2 (u0 u1 u2 u3 u4 u5 : ℝ) (h : 0 < u5)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX u0 u1 a u3 u4 u5) (deltaX u0 u1 b u3 u4 u5) ≤ deltaX u0 u1 t u3 u4 u5 := by
  set lam := (b - t) / (b - a) with hlam
  have hba : (0:ℝ) < b - a := by linarith
  have h0 : (0:ℝ) ≤ lam := by rw [hlam]; positivity
  have hl1 : lam ≤ 1 := by rw [hlam, div_le_one hba]; linarith
  have hkey : deltaX u0 u1 t u3 u4 u5 - (lam * (deltaX u0 u1 a u3 u4 u5) + (1 - lam) * (deltaX u0 u1 b u3 u4 u5))
      = u5 * (t - a) * (b - t) := by
    rw [hlam]; field_simp; unfold deltaX; ring
  have hmin : min (deltaX u0 u1 a u3 u4 u5) (deltaX u0 u1 b u3 u4 u5) ≤ lam * (deltaX u0 u1 a u3 u4 u5) + (1 - lam) * (deltaX u0 u1 b u3 u4 u5) := by
    have hll := min_le_left (deltaX u0 u1 a u3 u4 u5) (deltaX u0 u1 b u3 u4 u5)
    have hrr := min_le_right (deltaX u0 u1 a u3 u4 u5) (deltaX u0 u1 b u3 u4 u5)
    nlinarith
  have hnn : (0:ℝ) ≤ u5 * (t - a) * (b - t) := by
    have h1' : (0:ℝ) ≤ t - a := by linarith
    have h2' : (0:ℝ) ≤ b - t := by linarith
    exact mul_nonneg (mul_nonneg (le_of_lt h) h1') h2'
  linarith

private theorem v000000 : (100 : ℝ) < deltaX 4 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v000001 : (100 : ℝ) < deltaX 4 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v000010 : (100 : ℝ) < deltaX 4 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v000011 : (100 : ℝ) < deltaX 4 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v000100 : (100 : ℝ) < deltaX 4 4 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v000101 : (100 : ℝ) < deltaX 4 4 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v000110 : (100 : ℝ) < deltaX 4 4 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v000111 : (100 : ℝ) < deltaX 4 4 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v001000 : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v001001 : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v001010 : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v001011 : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v001100 : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v001101 : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v001110 : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v001111 : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v010000 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v010001 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v010010 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v010011 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v010100 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v010101 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v010110 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v010111 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v011000 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v011001 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v011010 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v011011 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v011100 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v011101 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v011110 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v011111 : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v100000 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v100001 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v100010 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v100011 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v100100 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v100101 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v100110 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v100111 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v101000 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v101001 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v101010 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v101011 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v101100 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v101101 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v101110 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v101111 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v110000 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v110001 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v110010 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v110011 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v110100 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v110101 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v110110 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v110111 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v111000 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v111001 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v111010 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v111011 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v111100 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) 4 := by norm_num [deltaX]
private theorem v111101 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) ((3969 : ℝ)/625) := by norm_num [deltaX]
private theorem v111110 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) 4 := by norm_num [deltaX]
private theorem v111111 : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) := by norm_num [deltaX]

/-- Universal `deltaX_161_34` on the 161 box. -/
theorem deltaX_161_34 (u0 u1 u2 u3 u4 u5 : ℝ)
    (h0l : (4:ℝ) ≤ u0) (h0h : u0 ≤ (3969:ℝ)/625)
    (h1l : (4:ℝ) ≤ u1) (h1h : u1 ≤ (3969:ℝ)/625)
    (h2l : (4:ℝ) ≤ u2) (h2h : u2 ≤ (3969:ℝ)/625)
    (h3l : ((3969:ℝ)/625) ≤ u3) (h3h : u3 ≤ (90601:ℝ)/10000)
    (h4l : ((3969:ℝ)/625) ≤ u4) (h4h : u4 ≤ (90601:ℝ)/10000)
    (h5l : (4:ℝ) ≤ u5) (h5h : u5 ≤ (3969:ℝ)/625) :
    (100 : ℝ) < deltaX u0 u1 u2 u3 u4 u5 := by
  have h00000x : (100 : ℝ) < deltaX 4 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v000000 v000001) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h00001x : (100 : ℝ) < deltaX 4 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v000010 v000011) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h00010x : (100 : ℝ) < deltaX 4 4 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v000100 v000101) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 4 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h00011x : (100 : ℝ) < deltaX 4 4 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v000110 v000111) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 4 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h00100x : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v001000 v001001) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h00101x : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v001010 v001011) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h00110x : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v001100 v001101) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h00111x : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v001110 v001111) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h01000x : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v010000 v010001) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h01001x : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v010010 v010011) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h01010x : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v010100 v010101) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h01011x : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v010110 v010111) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h01100x : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v011000 v011001) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h01101x : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v011010 v011011) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h01110x : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v011100 v011101) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h01111x : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v011110 v011111) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h10000x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v100000 v100001) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h10001x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v100010 v100011) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h10010x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v100100 v100101) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) 4 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h10011x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v100110 v100111) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) 4 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h10100x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v101000 v101001) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h10101x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v101010 v101011) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h10110x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v101100 v101101) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h10111x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v101110 v101111) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h11000x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v110000 v110001) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h11001x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v110010 v110011) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h11010x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v110100 v110101) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h11011x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v110110 v110111) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h11100x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v111000 v111001) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h11101x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v111010 v111011) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h11110x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) u5 := by
    refine lt_of_lt_of_le (lt_min v111100 v111101) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((3969 : ℝ)/625) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h11111x : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) u5 := by
    refine lt_of_lt_of_le (lt_min v111110 v111111) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot6 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) ((90601 : ℝ)/10000) (by norm_num) 4 ((3969 : ℝ)/625) u5 h5l h5h (by norm_num)
  have h0000xx : (100 : ℝ) < deltaX 4 4 4 ((3969 : ℝ)/625) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h00000x h00001x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 4 4 4 ((3969 : ℝ)/625) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h0001xx : (100 : ℝ) < deltaX 4 4 4 ((90601 : ℝ)/10000) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h00010x h00011x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 4 4 4 ((90601 : ℝ)/10000) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h0010xx : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h00100x h00101x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h0011xx : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h00110x h00111x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 4 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h0100xx : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h01000x h01001x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 4 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h0101xx : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h01010x h01011x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 4 ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h0110xx : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h01100x h01101x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h0111xx : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h01110x h01111x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h1000xx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((3969 : ℝ)/625) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h10000x h10001x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 ((3969 : ℝ)/625) 4 4 ((3969 : ℝ)/625) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h1001xx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 ((90601 : ℝ)/10000) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h10010x h10011x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 ((3969 : ℝ)/625) 4 4 ((90601 : ℝ)/10000) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h1010xx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h10100x h10101x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h1011xx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h10110x h10111x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h1100xx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h11000x h11001x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h1101xx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h11010x h11011x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 ((90601 : ℝ)/10000) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h1110xx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h11100x h11101x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h1111xx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 u5 := by
    refine lt_of_lt_of_le (lt_min h11110x h11111x) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot5 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u4 h4l h4h (by norm_num)
  have h000xxx : (100 : ℝ) < deltaX 4 4 4 u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h0000xx h0001xx) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot4 4 4 4 u4 u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u3 h3l h3h (by norm_num)
  have h001xxx : (100 : ℝ) < deltaX 4 4 ((3969 : ℝ)/625) u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h0010xx h0011xx) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot4 4 4 ((3969 : ℝ)/625) u4 u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u3 h3l h3h (by norm_num)
  have h010xxx : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) 4 u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h0100xx h0101xx) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot4 4 ((3969 : ℝ)/625) 4 u4 u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u3 h3l h3h (by norm_num)
  have h011xxx : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h0110xx h0111xx) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot4 4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) u4 u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u3 h3l h3h (by norm_num)
  have h100xxx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 4 u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h1000xx h1001xx) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot4 ((3969 : ℝ)/625) 4 4 u4 u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u3 h3l h3h (by norm_num)
  have h101xxx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h1010xx h1011xx) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot4 ((3969 : ℝ)/625) 4 ((3969 : ℝ)/625) u4 u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u3 h3l h3h (by norm_num)
  have h110xxx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h1100xx h1101xx) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) 4 u4 u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u3 h3l h3h (by norm_num)
  have h111xxx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h1110xx h1111xx) ?_
    exact Kepler.Text.TaylorSecond.NLI6.LP542Res.dX_concave_slot4 ((3969 : ℝ)/625) ((3969 : ℝ)/625) ((3969 : ℝ)/625) u4 u5 (by norm_num) ((3969 : ℝ)/625) ((90601 : ℝ)/10000) u3 h3l h3h (by norm_num)
  have h00xxxx : (100 : ℝ) < deltaX 4 4 u2 u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h000xxx h001xxx) ?_
    exact dX_concave_arg2 4 4 u2 u3 u4 u5 (by linarith [h5l]) 4 ((3969 : ℝ)/625) u2 h2l h2h (by norm_num)
  have h01xxxx : (100 : ℝ) < deltaX 4 ((3969 : ℝ)/625) u2 u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h010xxx h011xxx) ?_
    exact dX_concave_arg2 4 ((3969 : ℝ)/625) u2 u3 u4 u5 (by linarith [h5l]) 4 ((3969 : ℝ)/625) u2 h2l h2h (by norm_num)
  have h10xxxx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) 4 u2 u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h100xxx h101xxx) ?_
    exact dX_concave_arg2 ((3969 : ℝ)/625) 4 u2 u3 u4 u5 (by linarith [h5l]) 4 ((3969 : ℝ)/625) u2 h2l h2h (by norm_num)
  have h11xxxx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) ((3969 : ℝ)/625) u2 u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h110xxx h111xxx) ?_
    exact dX_concave_arg2 ((3969 : ℝ)/625) ((3969 : ℝ)/625) u2 u3 u4 u5 (by linarith [h5l]) 4 ((3969 : ℝ)/625) u2 h2l h2h (by norm_num)
  have h0xxxxx : (100 : ℝ) < deltaX 4 u1 u2 u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h00xxxx h01xxxx) ?_
    exact dX_concave_arg1 4 u1 u2 u3 u4 u5 (by linarith [h4l]) 4 ((3969 : ℝ)/625) u1 h1l h1h (by norm_num)
  have h1xxxxx : (100 : ℝ) < deltaX ((3969 : ℝ)/625) u1 u2 u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h10xxxx h11xxxx) ?_
    exact dX_concave_arg1 ((3969 : ℝ)/625) u1 u2 u3 u4 u5 (by linarith [h4l]) 4 ((3969 : ℝ)/625) u1 h1l h1h (by norm_num)
  have hxxxxxx : (100 : ℝ) < deltaX u0 u1 u2 u3 u4 u5 := by
    refine lt_of_lt_of_le (lt_min h0xxxxx h1xxxxx) ?_
    exact dX_concave_arg0 u0 u1 u2 u3 u4 u5 (by linarith [h3l]) 4 ((3969 : ℝ)/625) u0 h0l h0h (by norm_num)
  exact hxxxxxx

#print axioms deltaX_161_34

theorem lo4 {u : ℝ} (h : 2 ≤ u) : (4:ℝ) ≤ u ^ 2 := by nlinarith [sq_nonneg (u - 2), h]
theorem hi3969 {u : ℝ} (h1 : 2 ≤ u) (h2 : u ≤ (63:ℝ)/25) : u ^ 2 ≤ (3969:ℝ)/625 := by
  have hh : (0:ℝ) ≤ (63:ℝ)/25 - u := by linarith
  have h2' : (0:ℝ) ≤ (63:ℝ)/25 + u := by linarith
  nlinarith [mul_nonneg hh h2']
theorem lo3969 {u : ℝ} (h : (63:ℝ)/25 ≤ u) : (3969:ℝ)/625 ≤ u ^ 2 := by nlinarith [sq_nonneg (u - (63:ℝ)/25), h]
theorem hi90601 {u : ℝ} (h1 : (63:ℝ)/25 ≤ u) (h2 : u ≤ (301:ℝ)/100) : u ^ 2 ≤ (90601:ℝ)/10000 := by
  have hh : (0:ℝ) ≤ (301:ℝ)/100 - u := by linarith
  have h2' : (0:ℝ) ≤ (301:ℝ)/100 + u := by linarith
  nlinarith [mul_nonneg hh h2']

/-- `deltaY > 0` for A,B,C,E in [2,63/25] and Y4 (6th) / c (4th) in [63/25,301/100]. -/
theorem deltaY_161_y6 (A B C c Y4 E : ℝ)
    (hA : 2 ≤ A ∧ A ≤ (63:ℝ)/25) (hB : 2 ≤ B ∧ B ≤ (63:ℝ)/25)
    (hC : 2 ≤ C ∧ C ≤ (63:ℝ)/25) (hc : (63:ℝ)/25 ≤ c ∧ c ≤ (301:ℝ)/100)
    (hY4 : (63:ℝ)/25 ≤ Y4 ∧ Y4 ≤ (301:ℝ)/100) (hE : 2 ≤ E ∧ E ≤ (63:ℝ)/25) :
    0 < deltaY A B C c Y4 E := by
  rw [Kepler.Text.TaylorSecond.NLI6.LP542Res.deltaY_eq]
  have h := deltaX_161_34 (A ^ 2) (B ^ 2) (C ^ 2) (c ^ 2) (Y4 ^ 2) (E ^ 2)
    (lo4 hA.1) (hi3969 hA.1 hA.2) (lo4 hB.1) (hi3969 hB.1 hB.2)
    (lo4 hC.1) (hi3969 hC.1 hC.2) (lo3969 hc.1) (hi90601 hc.1 hc.2)
    (lo3969 hY4.1) (hi90601 hY4.1 hY4.2) (lo4 hE.1) (hi3969 hE.1 hE.2)
  linarith [h]

#print axioms deltaY_161_y6
end Kepler.Text.TaylorSecond.NLI6.Taum161.Delta34
