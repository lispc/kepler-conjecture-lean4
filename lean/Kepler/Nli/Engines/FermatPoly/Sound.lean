/-
Kepler.Nli.Engines.FermatPoly.Sound — Complete Soundness of `FermatPoly.Core`.

Proves `checkFermatTree_sound`: if `checkFermatTree slot cLin symPairs root tree = true`,
then for every `x` in `tBox root` satisfying `symPairs` and `0 < deltaY`,
`0 < uy2Target slot (qrToQ cLin : ℝ) x`!

Key ingredients:
1. Exact `2^-32` interval arithmetic (`iqMem`, `iqAdd`, `iqSub`, `iqMul`, `iqMulNN`, `iqMulInt`,
   `iqMid`/`iqRad`, `iqRhoSlope_mem`, `iqR0_mem`).
2. Exact integer `ZP6` ring evaluation (`evalZ6_zC1`, `zC2`, `zC3`, `zQ0`, `zQ1` via `zC1_eq..zQ1_eq`).
3. Coefficient-wise polynomial enclosure (`encl1..encl6`) and Horner shift soundness (`shift1..shift6`).
4. Order-0 even-power lower bound (`checkBound0P6_sound`) and Order-2 Gershgorin `QuadCert`
   lower bound (`checkQuadP6_sound`) on `z ∈ [-1, 1]^6`.
5. 10-line AM-GM + concave secant bridge to `uy2Core` and recursive `checkFermatTree_sound`.

Trust: True Standard Three `[propext, Classical.choice, Quot.sound]`,
zero `sorry` / `admit` / `axiom` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.FermatPoly.Core
public import Kepler.Nli.Engines.LpCompact.CoreSound
public import Kepler.Nli.Engines.LpCompact.Bridges
public import Kepler.Nli.Engines.LpCompact.BridgesL2PlusMath
public import Kepler.Nli.Engines.LpCompact.BridgesL2PlusBlocks
public import Kepler.Nli.Engines.LpCompact.BridgesL2PlusUnim

@[expose] public section

namespace Kepler.Nli.Engines.FermatPoly

open OxI
open Kepler.Text
open Kepler.Nli.Kc (rho_eq)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrVal_le qrVal_lt vec6 boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact (uy2Core uy2Target mPolyCore mpPolyCore
  mem_qConst1 qrToQ_eq_real)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## 1. `2^32` Fixed-Point Interval Soundness (`iqMem`) -/

private theorem pS32_pos : (0 : ℝ) < (pS32 : ℝ) := by norm_num [pS32]

def iqMem (I : IQ) (r : ℝ) : Prop :=
  (I.lo : ℝ) / (pS32 : ℝ) ≤ r ∧ r ≤ (I.hi : ℝ) / (pS32 : ℝ)

private theorem iFlDiv_le (a b : Int) (hb : (0 : Int) < b) :
    (iFlDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbr]
  have h : iFlDiv a b * b ≤ a := by
    change a / b * b ≤ a
    have h1 := Int.mul_ediv_add_emod a b
    have h2 : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
    linarith [mul_comm b (a / b)]
  exact_mod_cast h

private theorem le_iClDiv (a b : Int) (hb : (0 : Int) < b) :
    (a : ℝ) / (b : ℝ) ≤ (iClDiv a b : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hbr]
  have h : a ≤ iClDiv a b * b := by
    change a ≤ -((-a) / b) * b
    have h1 := Int.mul_ediv_add_emod (-a) b
    have h2 : 0 ≤ (-a) % b := Int.emod_nonneg (-a) (ne_of_gt hb)
    linarith [mul_comm b ((-a) / b)]
  exact_mod_cast h

private theorem pFl32_le (n : Int) : (pFl32 n : ℝ) / (pS32 : ℝ) ≤ (n : ℝ) / ((pS32 : ℝ) * (pS32 : ℝ)) := by
  have h := iFlDiv_le n pS32 (by decide)
  have hp := pS32_pos
  have h1 := div_le_div_of_nonneg_right h (le_of_lt hp)
  rw [div_div] at h1
  exact h1

private theorem le_pCl32 (n : Int) : (n : ℝ) / ((pS32 : ℝ) * (pS32 : ℝ)) ≤ (pCl32 n : ℝ) / (pS32 : ℝ) := by
  have h := le_iClDiv n pS32 (by decide)
  have hp := pS32_pos
  have h1 := div_le_div_of_nonneg_right h (le_of_lt hp)
  rw [div_div] at h1
  exact h1

private theorem iqMem_zero : iqMem iq0 0 := by
  unfold iqMem iq0; simp

private theorem iqMem_int (k : Int) : iqMem (iqInt k) (k : ℝ) := by
  unfold iqMem iqInt
  have hp : (pS32 : ℝ) ≠ 0 := ne_of_gt pS32_pos
  simp [Int.cast_mul, mul_div_cancel_right₀ _ hp]

private theorem iqMem_rat (num den : Int) (hden : (0 : Int) < den) :
    iqMem (iqRat num den) ((num : ℝ) / (den : ℝ)) := by
  unfold iqMem iqRat
  have hp := pS32_pos
  have hfl := iFlDiv_le (num * pS32) den hden
  have hcl := le_iClDiv (num * pS32) den hden
  push_cast at hfl hcl
  constructor
  · rw [div_le_iff₀ hp]
    calc (iFlDiv (num * pS32) den : ℝ) ≤ (num : ℝ) * (pS32 : ℝ) / (den : ℝ) := hfl
      _ = (num : ℝ) / (den : ℝ) * (pS32 : ℝ) := by ring
  · rw [le_div_iff₀ hp]
    calc (num : ℝ) / (den : ℝ) * (pS32 : ℝ) = (num : ℝ) * (pS32 : ℝ) / (den : ℝ) := by ring
      _ ≤ (iClDiv (num * pS32) den : ℝ) := hcl

private theorem iqMem_qr (q : QR) : iqMem (iqQR q) (qrToQ q : ℝ) := by
  rw [qrToQ_eq_real]
  have h := iqMem_rat q.n ((q.d : Int) + 1) (by omega)
  simpa [iqQR] using h

private theorem iqRhoSlope_mem : iqMem iqRhoSlope ((25 / 13 : ℝ) * const1) := by
  have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1
  have hm2 : const1 ≤ (((175479657 : ℚ) / ((999999999 : ℕ) + 1) : ℚ) : ℝ) := mem_qConst1.2
  push_cast at hm1 hm2
  exact ⟨by norm_num [iqRhoSlope, pS32]; linarith, by norm_num [iqRhoSlope, pS32]; linarith⟩

private theorem iqR0_mem : iqMem iqR0 (1 - 2 * ((25 / 13 : ℝ) * const1)) := by
  have hrs := iqRhoSlope_mem
  unfold iqMem at hrs ⊢; unfold iqR0
  have hp := pS32_pos
  push_cast
  constructor <;> (rw [sub_div, mul_div_assoc, div_self (ne_of_gt hp)]; linarith)

private theorem iqAdd_mem {a b : IQ} {x y : ℝ} (ha : iqMem a x) (hb : iqMem b y) :
    iqMem (iqAdd a b) (x + y) := by
  unfold iqAdd
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hx : x = 0 := by unfold iqMem at ha; rw [h1.1, h1.2] at ha; simp at ha; linarith
    simpa [hx] using hb
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    have hy : y = 0 := by unfold iqMem at hb; rw [h2.1, h2.2] at hb; simp at hb; linarith
    simpa [hy] using ha
  · unfold iqMem at ha hb ⊢; push_cast
    constructor <;> (rw [add_div]; linarith)

private theorem iqSub_mem {a b : IQ} {x y : ℝ} (ha : iqMem a x) (hb : iqMem b y) :
    iqMem (iqSub a b) (x - y) := by
  unfold iqMem at ha hb ⊢; unfold iqSub; push_cast
  constructor <;> (rw [sub_div]; linarith)

private theorem iqMulInt_mem (k : Int) {s : IQ} {y : ℝ} (hs : iqMem s y) :
    iqMem (iqMulInt k s) ((k : ℝ) * y) := by
  unfold iqMulInt
  split_ifs with h0 hk
  · simp only [beq_iff_eq] at h0; subst h0; simpa using iqMem_zero
  · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold iqMem at hs ⊢; push_cast
    constructor <;> (rw [mul_div_assoc]; nlinarith)
  · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    unfold iqMem at hs ⊢; push_cast
    constructor <;> (rw [mul_div_assoc]; nlinarith)

private theorem iqMul_core {a b : IQ} {x y : ℝ} (ha : iqMem a x) (hb : iqMem b y) :
    min (min ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
        (min ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) ≤ (x * y) * ((pS32 : ℝ) * (pS32 : ℝ)) ∧
    (x * y) * ((pS32 : ℝ) * (pS32 : ℝ)) ≤
    max (max ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
        (max ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) := by
  have hp := pS32_pos
  have ha' : (a.lo : ℝ) ≤ x * (pS32 : ℝ) ∧ x * (pS32 : ℝ) ≤ (a.hi : ℝ) := by
    unfold iqMem at ha; exact ⟨(div_le_iff₀ hp).mp ha.1, (le_div_iff₀ hp).mp ha.2⟩
  have hb' : (b.lo : ℝ) ≤ y * (pS32 : ℝ) ∧ y * (pS32 : ℝ) ≤ (b.hi : ℝ) := by
    unfold iqMem at hb; exact ⟨(div_le_iff₀ hp).mp hb.1, (le_div_iff₀ hp).mp hb.2⟩
  set X := x * (pS32 : ℝ); set Y := y * (pS32 : ℝ)
  have hXY : (x * y) * ((pS32 : ℝ) * (pS32 : ℝ)) = X * Y := by dsimp [X, Y]; ring
  rw [hXY]
  constructor
  · by_cases hY : 0 ≤ Y
    · have h1 : (a.lo : ℝ) * Y ≤ X * Y := mul_le_mul_of_nonneg_right ha'.1 hY
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (mul_le_mul_of_nonneg_left hb'.1 ha0) h1)
      · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (le_trans (mul_le_mul_of_nonpos_left hb'.2 (le_of_not_ge ha0)) h1)
    · have h1 : (a.hi : ℝ) * Y ≤ X * Y := mul_le_mul_of_nonpos_right ha'.2 (le_of_not_ge hY)
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans (mul_le_mul_of_nonneg_left hb'.1 ha0) h1)
      · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans (mul_le_mul_of_nonpos_left hb'.2 (le_of_not_ge ha0)) h1)
  · by_cases hY : 0 ≤ Y
    · have h1 : X * Y ≤ (a.hi : ℝ) * Y := mul_le_mul_of_nonneg_right ha'.2 hY
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hb'.2 ha0) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_left hb'.1 (le_of_not_ge ha0)) (le_trans (le_max_left _ _) (le_max_right _ _)))
    · have h1 : X * Y ≤ (a.lo : ℝ) * Y := mul_le_mul_of_nonpos_right ha'.1 (le_of_not_ge hY)
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hb'.2 ha0) (le_trans (le_max_right _ _) (le_max_left _ _)))
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_left hb'.1 (le_of_not_ge ha0)) (le_trans (le_max_left _ _) (le_max_left _ _)))

private theorem iqMul_mem {a b : IQ} {x y : ℝ} (ha : iqMem a x) (hb : iqMem b y) :
    iqMem (iqMul a b) (x * y) := by
  have hp := pS32_pos; have hp2 : (0 : ℝ) < (pS32 : ℝ) * (pS32 : ℝ) := mul_pos hp hp
  have ha' : (a.lo : ℝ) ≤ x * (pS32 : ℝ) ∧ x * (pS32 : ℝ) ≤ (a.hi : ℝ) := by
    unfold iqMem at ha; exact ⟨(div_le_iff₀ hp).mp ha.1, (le_div_iff₀ hp).mp ha.2⟩
  have hb' : (b.lo : ℝ) ≤ y * (pS32 : ℝ) ∧ y * (pS32 : ℝ) ≤ (b.hi : ℝ) := by
    unfold iqMem at hb; exact ⟨(div_le_iff₀ hp).mp hb.1, (le_div_iff₀ hp).mp hb.2⟩
  have hXY : x * y = ((x * (pS32 : ℝ)) * (y * (pS32 : ℝ))) / ((pS32 : ℝ) * (pS32 : ℝ)) := by field_simp
  unfold iqMul
  split_ifs with h0 hb0 ha0 ha1 hb1 ha2 ha3 ha4 ha5
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : x = 0 := by rw [h1, h2] at ha'; simp at ha'; nlinarith
      simpa [this] using iqMem_zero
    · have : y = 0 := by rw [h1, h2] at hb'; simp at hb'; nlinarith
      simpa [this] using iqMem_zero
  · have : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb0
    have : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha0
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb0
    have : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha1
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb0
    have : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha0)
    have : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast (le_of_not_ge ha1)
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have : (b.hi : ℝ) ≤ 0 := by exact_mod_cast hb1
    have : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha2
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have : (b.hi : ℝ) ≤ 0 := by exact_mod_cast hb1
    have : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha3
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have : (b.hi : ℝ) ≤ 0 := by exact_mod_cast hb1
    have : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha2)
    have : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast (le_of_not_ge ha3)
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have : (b.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb0)
    have : (0 : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast (le_of_not_ge hb1)
    have : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha4
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have : (b.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb0)
    have : (0 : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast (le_of_not_ge hb1)
    have : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha5
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have hcore := iqMul_core ha hb
    have hbl : (b.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb0)
    have hbh : (0 : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast (le_of_not_ge hb1)
    have hal : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha4)
    have hah : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast (le_of_not_ge ha5)
    constructor
    · refine le_trans (pFl32_le _) ?_
      rw [div_le_iff₀ hp2]; push_cast
      have hmin : min ((a.lo : ℝ) * (b.hi : ℝ)) ((a.hi : ℝ) * (b.lo : ℝ)) ≤ (x * y) * ((pS32 : ℝ) * (pS32 : ℝ)) := by
        refine le_trans ?_ hcore.1
        simp only [le_min_iff]
        exact ⟨⟨le_trans (min_le_left _ _) (by nlinarith), min_le_left _ _⟩,
               ⟨min_le_right _ _, le_trans (min_le_right _ _) (by nlinarith)⟩⟩
      exact hmin
    · refine le_trans ?_ (le_pCl32 _)
      rw [le_div_iff₀ hp2]; push_cast
      have hmax : (x * y) * ((pS32 : ℝ) * (pS32 : ℝ)) ≤ max ((a.lo : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ)) := by
        refine le_trans hcore.2 ?_
        simp only [max_le_iff]
        exact ⟨⟨le_max_left _ _, le_trans (by nlinarith) (le_max_left _ _)⟩,
               ⟨le_trans (by nlinarith) (le_max_right _ _), le_max_right _ _⟩⟩
      exact hmax

private theorem iqMulNN_mem {a s : IQ} {x y : ℝ} (ha : iqMem a x) (hs : iqMem s y) (hsnn : 0 ≤ s.lo) :
    iqMem (iqMulNN a s) (x * y) := by
  have heq : iqMulNN a s = iqMul a s := by
    unfold iqMulNN iqMul
    split_ifs with h0 <;> simp_all
  rw [heq]; exact iqMul_mem ha hs

private theorem iqAbs_mem {a : IQ} {x : ℝ} (ha : iqMem a x) :
    |x| ≤ (iqAbs a : ℝ) / (pS32 : ℝ) := by
  have hp := pS32_pos
  unfold iqMem at ha
  rw [abs_le]
  have h1i : -(iqAbs a) ≤ a.lo := by unfold iqAbs; split_ifs <;> omega
  have h2i : a.hi ≤ iqAbs a := by unfold iqAbs; split_ifs <;> omega
  have h1 : -(iqAbs a : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h1i
  have h2 : (a.hi : ℝ) ≤ (iqAbs a : ℝ) := by exact_mod_cast h2i
  constructor
  · calc -((iqAbs a : ℝ) / (pS32 : ℝ)) = (-(iqAbs a : ℝ)) / (pS32 : ℝ) := by ring
      _ ≤ (a.lo : ℝ) / (pS32 : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hp)
      _ ≤ x := ha.1
  · exact le_trans ha.2 (div_le_div_of_nonneg_right h2 (le_of_lt hp))

private theorem iqMid_rad_mem {a : IQ} {x : ℝ} (ha : iqMem a x) :
    |x - (iqMid a : ℝ) / (pS32 : ℝ)| ≤ (iqRad a : ℝ) / (pS32 : ℝ) := by
  have hp := pS32_pos
  unfold iqMem at ha
  have hlo : (iqMid a : ℝ) - (iqRad a : ℝ) ≤ (a.lo : ℝ) := by
    unfold iqRad; push_cast; linarith [le_max_left ((iqMid a : ℝ) - (a.lo : ℝ)) ((a.hi : ℝ) - (iqMid a : ℝ))]
  have hhi : (a.hi : ℝ) ≤ (iqMid a : ℝ) + (iqRad a : ℝ) := by
    unfold iqRad; push_cast; linarith [le_max_right ((iqMid a : ℝ) - (a.lo : ℝ)) ((a.hi : ℝ) - (iqMid a : ℝ))]
  rw [abs_le]
  constructor
  · have h1 := div_le_div_of_nonneg_right hlo (le_of_lt hp); rw [sub_div] at h1; linarith
  · have h2 := div_le_div_of_nonneg_right hhi (le_of_lt hp); rw [add_div] at h2; linarith

/-! ## 2. Exact `ZP6` Polynomial Ring Evaluation & Base Identities -/

def evalL {α} (ev : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: ps => ev a + x * evalL ev x ps

def evalZ1 (x6 : ℝ) : ZP1 → ℝ := evalL (fun k : Int => (k : ℝ)) x6
def evalZ2 (x5 x6 : ℝ) : ZP2 → ℝ := evalL (evalZ1 x6) x5
def evalZ3 (x4 x5 x6 : ℝ) : ZP3 → ℝ := evalL (evalZ2 x5 x6) x4
def evalZ4 (x3 x4 x5 x6 : ℝ) : ZP4 → ℝ := evalL (evalZ3 x4 x5 x6) x3
def evalZ5 (x2 x3 x4 x5 x6 : ℝ) : ZP5 → ℝ := evalL (evalZ4 x3 x4 x5 x6) x2
def evalZ6 (x1 x2 x3 x4 x5 x6 : ℝ) : ZP6 → ℝ := evalL (evalZ5 x2 x3 x4 x5 x6) x1

private theorem evalL_addLT {α} (ev : α → ℝ) (isZ : α → Bool) (add : α → α → α)
    (hisZ : ∀ a, isZ a = true → ev a = 0)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (x : ℝ) :
    ∀ xs ys : List α, evalL ev x (addLT isZ add xs ys) = evalL ev x xs + evalL ev x ys
  | [], ys => by simp [addLT, evalL]
  | a :: xs, [] => by simp [addLT, evalL]
  | a :: xs, b :: ys => by
      simp only [addLT]
      have ih := evalL_addLT ev isZ add hisZ hadd x xs ys
      cases hr : addLT isZ add xs ys with
      | nil =>
          rw [hr] at ih
          split_ifs with hz
          · have h0 := hisZ _ hz; rw [hadd] at h0
            simp only [evalL] at ih ⊢; linear_combination -h0 + x * ih
          · simp only [evalL, hadd] at ih ⊢; linear_combination x * ih
      | cons h t =>
          rw [hr] at ih
          simp only [evalL, hadd] at ih ⊢; linear_combination x * ih

private theorem evalL_scLT {α} (ev : α → ℝ) (isZ : α → Bool) (sc : α → α) (c : ℝ)
    (hisZ : ∀ a, isZ a = true → ev a = 0)
    (hsc : ∀ a, ev (sc a) = c * ev a) (x : ℝ) :
    ∀ xs : List α, evalL ev x (scLT isZ sc xs) = c * evalL ev x xs
  | [] => by simp [scLT, evalL]
  | a :: xs => by
      simp only [scLT]
      have ih := evalL_scLT ev isZ sc c hisZ hsc x xs
      cases hr : scLT isZ sc xs with
      | nil =>
          rw [hr] at ih
          split_ifs with hz
          · have h0 := hisZ _ hz; rw [hsc] at h0
            simp only [evalL] at ih ⊢; linear_combination -h0 + x * ih
          · simp only [evalL, hsc] at ih ⊢; linear_combination x * ih
      | cons h t =>
          rw [hr] at ih
          simp only [evalL, hsc] at ih ⊢; linear_combination x * ih

private theorem evalL_mulLT {α} (ev : α → ℝ) (zero : α) (isZ : α → Bool) (add mul : α → α → α)
    (hzero : ev zero = 0)
    (hisZ : ∀ a, isZ a = true → ev a = 0)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (x : ℝ) :
    ∀ xs ys : List α, evalL ev x (mulLT zero isZ add mul xs ys) = evalL ev x xs * evalL ev x ys
  | [], ys => by simp [mulLT, evalL]
  | a :: xs, [] => by simp [mulLT, evalL]
  | a :: xs, b :: ys => by
      simp only [mulLT]
      have ih := evalL_mulLT ev zero isZ add mul hzero hisZ hadd hmul x xs (b :: ys)
      have hhead : evalL ev x (if isZ a = true then [] else scLT isZ (mul a) (b :: ys)) = ev a * evalL ev x (b :: ys) := by
        split_ifs with hz
        · simp [evalL, hisZ _ hz]
        · exact evalL_scLT ev isZ (mul a) (ev a) hisZ (hmul a) x (b :: ys)
      cases ht : mulLT zero isZ add mul xs (b :: ys) with
      | nil =>
          rw [ht] at ih
          simp only [evalL] at ih ⊢
          rw [hhead]; simp only [evalL]; linear_combination x * ih
      | cons u us =>
          rw [ht] at ih
          rw [evalL_addLT ev isZ add hisZ hadd x, hhead]
          simp only [evalL, hzero, zero_add] at ih ⊢
          rw [ih]; ring

private theorem isZInt_ev (k : Int) (h : isZInt k = true) : (k : ℝ) = 0 := by
  simp [isZInt] at h; subst h; simp

private theorem isZL_ev {α} (ev : α → ℝ) (x : ℝ) (l : List α) (h : isZL l = true) : evalL ev x l = 0 := by
  cases l with | nil => rfl | cons _ _ => simp [isZL] at h

private theorem evalZ1_add (x6 : ℝ) (a b : ZP1) : evalZ1 x6 (addZ1 a b) = evalZ1 x6 a + evalZ1 x6 b :=
  evalL_addLT _ isZInt Int.add isZInt_ev (fun _ _ => Int.cast_add _ _) x6 a b
private theorem evalZ2_add (x5 x6 : ℝ) (a b : ZP2) : evalZ2 x5 x6 (addZ2 a b) = evalZ2 x5 x6 a + evalZ2 x5 x6 b :=
  evalL_addLT _ isZL addZ1 (isZL_ev _ _) (evalZ1_add x6) x5 a b
private theorem evalZ3_add (x4 x5 x6 : ℝ) (a b : ZP3) : evalZ3 x4 x5 x6 (addZ3 a b) = evalZ3 x4 x5 x6 a + evalZ3 x4 x5 x6 b :=
  evalL_addLT _ isZL addZ2 (isZL_ev _ _) (evalZ2_add x5 x6) x4 a b
private theorem evalZ4_add (x3 x4 x5 x6 : ℝ) (a b : ZP4) : evalZ4 x3 x4 x5 x6 (addZ4 a b) = evalZ4 x3 x4 x5 x6 a + evalZ4 x3 x4 x5 x6 b :=
  evalL_addLT _ isZL addZ3 (isZL_ev _ _) (evalZ3_add x4 x5 x6) x3 a b
private theorem evalZ5_add (x2 x3 x4 x5 x6 : ℝ) (a b : ZP5) : evalZ5 x2 x3 x4 x5 x6 (addZ5 a b) = evalZ5 x2 x3 x4 x5 x6 a + evalZ5 x2 x3 x4 x5 x6 b :=
  evalL_addLT _ isZL addZ4 (isZL_ev _ _) (evalZ4_add x3 x4 x5 x6) x2 a b
private theorem evalZ6_add (x1 x2 x3 x4 x5 x6 : ℝ) (a b : ZP6) : evalZ6 x1 x2 x3 x4 x5 x6 (addZ6 a b) = evalZ6 x1 x2 x3 x4 x5 x6 a + evalZ6 x1 x2 x3 x4 x5 x6 b :=
  evalL_addLT _ isZL addZ5 (isZL_ev _ _) (evalZ5_add x2 x3 x4 x5 x6) x1 a b

private theorem evalZ1_neg (x6 : ℝ) (a : ZP1) : evalZ1 x6 (negZ1 a) = -evalZ1 x6 a := by
  have h := evalL_scLT (fun k : Int => (k : ℝ)) isZInt Int.neg (-1) isZInt_ev
    (fun k => by change ((-k : Int) : ℝ) = (-1 : ℝ) * (k : ℝ); push_cast; ring) x6 a
  simpa [negZ1, evalZ1] using h
private theorem evalZ2_neg (x5 x6 : ℝ) (a : ZP2) : evalZ2 x5 x6 (negZ2 a) = -evalZ2 x5 x6 a := by
  have h := evalL_scLT (evalZ1 x6) isZL negZ1 (-1) (isZL_ev _ _) (fun p => by simp [evalZ1_neg]) x5 a
  simpa [negZ2, evalZ2] using h
private theorem evalZ3_neg (x4 x5 x6 : ℝ) (a : ZP3) : evalZ3 x4 x5 x6 (negZ3 a) = -evalZ3 x4 x5 x6 a := by
  have h := evalL_scLT (evalZ2 x5 x6) isZL negZ2 (-1) (isZL_ev _ _) (fun p => by simp [evalZ2_neg]) x4 a
  simpa [negZ3, evalZ3] using h
private theorem evalZ4_neg (x3 x4 x5 x6 : ℝ) (a : ZP4) : evalZ4 x3 x4 x5 x6 (negZ4 a) = -evalZ4 x3 x4 x5 x6 a := by
  have h := evalL_scLT (evalZ3 x4 x5 x6) isZL negZ3 (-1) (isZL_ev _ _) (fun p => by simp [evalZ3_neg]) x3 a
  simpa [negZ4, evalZ4] using h
private theorem evalZ5_neg (x2 x3 x4 x5 x6 : ℝ) (a : ZP5) : evalZ5 x2 x3 x4 x5 x6 (negZ5 a) = -evalZ5 x2 x3 x4 x5 x6 a := by
  have h := evalL_scLT (evalZ4 x3 x4 x5 x6) isZL negZ4 (-1) (isZL_ev _ _) (fun p => by simp [evalZ4_neg]) x2 a
  simpa [negZ5, evalZ5] using h
private theorem evalZ6_neg (x1 x2 x3 x4 x5 x6 : ℝ) (a : ZP6) : evalZ6 x1 x2 x3 x4 x5 x6 (negZ6 a) = -evalZ6 x1 x2 x3 x4 x5 x6 a := by
  have h := evalL_scLT (evalZ5 x2 x3 x4 x5 x6) isZL negZ5 (-1) (isZL_ev _ _) (fun p => by simp [evalZ5_neg]) x1 a
  simpa [negZ6, evalZ6] using h

private theorem evalZ6_sub (x1 x2 x3 x4 x5 x6 : ℝ) (a b : ZP6) :
    evalZ6 x1 x2 x3 x4 x5 x6 (subZ6 a b) = evalZ6 x1 x2 x3 x4 x5 x6 a - evalZ6 x1 x2 x3 x4 x5 x6 b := by
  unfold subZ6; rw [evalZ6_add, evalZ6_neg]; ring

private theorem evalZ1_mul (x6 : ℝ) (a b : ZP1) : evalZ1 x6 (mulZ1 a b) = evalZ1 x6 a * evalZ1 x6 b :=
  evalL_mulLT _ 0 isZInt Int.add Int.mul (by simp) isZInt_ev (fun _ _ => Int.cast_add _ _) (fun _ _ => Int.cast_mul _ _) x6 a b
private theorem evalZ2_mul (x5 x6 : ℝ) (a b : ZP2) : evalZ2 x5 x6 (mulZ2 a b) = evalZ2 x5 x6 a * evalZ2 x5 x6 b :=
  evalL_mulLT _ [] isZL addZ1 mulZ1 rfl (isZL_ev _ _) (evalZ1_add x6) (evalZ1_mul x6) x5 a b
private theorem evalZ3_mul (x4 x5 x6 : ℝ) (a b : ZP3) : evalZ3 x4 x5 x6 (mulZ3 a b) = evalZ3 x4 x5 x6 a * evalZ3 x4 x5 x6 b :=
  evalL_mulLT _ [] isZL addZ2 mulZ2 rfl (isZL_ev _ _) (evalZ2_add x5 x6) (evalZ2_mul x5 x6) x4 a b
private theorem evalZ4_mul (x3 x4 x5 x6 : ℝ) (a b : ZP4) : evalZ4 x3 x4 x5 x6 (mulZ4 a b) = evalZ4 x3 x4 x5 x6 a * evalZ4 x3 x4 x5 x6 b :=
  evalL_mulLT _ [] isZL addZ3 mulZ3 rfl (isZL_ev _ _) (evalZ3_add x4 x5 x6) (evalZ3_mul x4 x5 x6) x3 a b
private theorem evalZ5_mul (x2 x3 x4 x5 x6 : ℝ) (a b : ZP5) : evalZ5 x2 x3 x4 x5 x6 (mulZ5 a b) = evalZ5 x2 x3 x4 x5 x6 a * evalZ5 x2 x3 x4 x5 x6 b :=
  evalL_mulLT _ [] isZL addZ4 mulZ4 rfl (isZL_ev _ _) (evalZ4_add x3 x4 x5 x6) (evalZ4_mul x3 x4 x5 x6) x2 a b
private theorem evalZ6_mul (x1 x2 x3 x4 x5 x6 : ℝ) (a b : ZP6) : evalZ6 x1 x2 x3 x4 x5 x6 (mulZ6 a b) = evalZ6 x1 x2 x3 x4 x5 x6 a * evalZ6 x1 x2 x3 x4 x5 x6 b :=
  evalL_mulLT _ [] isZL addZ5 mulZ5 rfl (isZL_ev _ _) (evalZ5_add x2 x3 x4 x5 x6) (evalZ5_mul x2 x3 x4 x5 x6) x1 a b

private theorem evalZ6_zConst (k : Int) (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 (zConst k) = (k : ℝ) := by
  unfold zConst; split_ifs with h
  · simp at h; subst h; simp [evalZ6, evalL]
  · simp [evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]
private theorem evalZ6_zX1 (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zX1 = x1 := by
  simp [zX1, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]
private theorem evalZ6_zX2 (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zX2 = x2 := by
  simp [zX2, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]
private theorem evalZ6_zX3 (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zX3 = x3 := by
  simp [zX3, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]
private theorem evalZ6_zX4 (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zX4 = x4 := by
  simp [zX4, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]
private theorem evalZ6_zX5 (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zX5 = x5 := by
  simp [zX5, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]
private theorem evalZ6_zX6 (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zX6 = x6 := by
  simp [zX6, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]

/-- Real algebraic definitions of `C1, C2, C3, Q0, Q1` in `x1..x6`. -/
private noncomputable def rC1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let a1 := x2 + x3 - x4; let S := x1 + x2 + x3 + x4 + x5 + x6
  let Dp := (x5 - x3) * (x2 - x6) + x1 * (S - 2 * x1 - 3 * x4)
  let u := 4 * (x2 * x3) - a1 * a1
  let D := deltaX x1 x2 x3 x4 x5 x6
  u * (D + x4 * Dp) - 4 * (x4 * D) * a1

private noncomputable def rC2 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let a2 := x1 + x3 - x5; let S := x1 + x2 + x3 + x4 + x5 + x6
  let Dp := (x5 - x3) * (x2 - x6) + x1 * (S - 2 * x1 - 3 * x4)
  let D := deltaX x1 x2 x3 x4 x5 x6
  let K2 := x3 * (2 * x3 + 3 * x6 - S) + (x2 - x4) * (x1 - x5)
  K2 * (D + x4 * Dp) + 2 * (x4 * D) * a2

private noncomputable def rC3 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let a3 := x1 + x2 - x6; let S := x1 + x2 + x3 + x4 + x5 + x6
  let Dp := (x5 - x3) * (x2 - x6) + x1 * (S - 2 * x1 - 3 * x4)
  let D := deltaX x1 x2 x3 x4 x5 x6
  let K3 := x2 * (2 * x2 + 3 * x5 - S) + (x3 - x4) * (x1 - x6)
  K3 * (D + x4 * Dp) + 2 * (x4 * D) * a3

private theorem evalZ6_zC1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalZ6 x1 x2 x3 x4 x5 x6 zC1 = rC1 x1 x2 x3 x4 x5 x6 := by
  rw [← zC1_eq]; unfold buildBaseZP6 rC1 deltaX
  simp only [evalZ6_add, evalZ6_sub, evalZ6_mul, evalZ6_zConst,
    evalZ6_zX1, evalZ6_zX2, evalZ6_zX3, evalZ6_zX4, evalZ6_zX5, evalZ6_zX6]
  push_cast; ring

private theorem evalZ6_zC2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalZ6 x1 x2 x3 x4 x5 x6 zC2 = rC2 x1 x2 x3 x4 x5 x6 := by
  rw [← zC2_eq]; unfold buildBaseZP6 rC2 deltaX
  simp only [evalZ6_add, evalZ6_sub, evalZ6_mul, evalZ6_zConst,
    evalZ6_zX1, evalZ6_zX2, evalZ6_zX3, evalZ6_zX4, evalZ6_zX5, evalZ6_zX6]
  push_cast; ring

private theorem evalZ6_zC3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalZ6 x1 x2 x3 x4 x5 x6 zC3 = rC3 x1 x2 x3 x4 x5 x6 := by
  rw [← zC3_eq]; unfold buildBaseZP6 rC3 deltaX
  simp only [evalZ6_add, evalZ6_sub, evalZ6_mul, evalZ6_zConst,
    evalZ6_zX1, evalZ6_zX2, evalZ6_zX3, evalZ6_zX4, evalZ6_zX5, evalZ6_zX6]
  push_cast; ring

private theorem evalZ6_zQ0 (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalZ6 x1 x2 x3 x4 x5 x6 zQ0 = (x4 * x4 - (x2 - x3) * (x2 - x3)) * deltaX x1 x2 x3 x4 x5 x6 := by
  rw [← zQ0_eq]; unfold buildBaseZP6 deltaX
  simp only [evalZ6_add, evalZ6_sub, evalZ6_mul, evalZ6_zConst,
    evalZ6_zX1, evalZ6_zX2, evalZ6_zX3, evalZ6_zX4, evalZ6_zX5, evalZ6_zX6]
  push_cast; ring

private theorem evalZ6_zQ1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalZ6 x1 x2 x3 x4 x5 x6 zQ1 = (x4 * x4 - (x2 - x3) * (x2 - x3)) * deltaX x1 x2 x3 x4 x5 x6 * deltaX x1 x2 x3 x4 x5 x6 := by
  rw [← zQ1_eq]; unfold buildBaseZP6 deltaX
  simp only [evalZ6_add, evalZ6_sub, evalZ6_mul, evalZ6_zConst,
    evalZ6_zX1, evalZ6_zX2, evalZ6_zX3, evalZ6_zX4, evalZ6_zX5, evalZ6_zX6]
  push_cast; ring

/-! ## 3. Real Nested Polynomials `RP1..RP6`, Enclosure `encl1..encl6`, and Shift Soundness -/

abbrev RP0 := ℝ
abbrev RP1 := List RP0
abbrev RP2 := List RP1
abbrev RP3 := List RP2
abbrev RP4 := List RP3
abbrev RP5 := List RP4
abbrev RP6 := List RP5

def evalR1 (x6 : ℝ) : RP1 → ℝ := evalL id x6
def evalR2 (x5 x6 : ℝ) : RP2 → ℝ := evalL (evalR1 x6) x5
def evalR3 (x4 x5 x6 : ℝ) : RP3 → ℝ := evalL (evalR2 x5 x6) x4
def evalR4 (x3 x4 x5 x6 : ℝ) : RP4 → ℝ := evalL (evalR3 x4 x5 x6) x3
def evalR5 (x2 x3 x4 x5 x6 : ℝ) : RP5 → ℝ := evalL (evalR4 x3 x4 x5 x6) x2
def evalR6 (x1 x2 x3 x4 x5 x6 : ℝ) : RP6 → ℝ := evalL (evalR5 x2 x3 x4 x5 x6) x1

/-- Coefficient-wise interval enclosure `P` encloses `R` (ignoring trailing zeros via `getL`). -/
def enclL {α β} (e : α → β → Prop) (zA : α) (zB : β) (xs : List α) (ys : List β) : Prop :=
  ∀ i : Nat, e (getL zA i xs) (getL zB i ys)

def encl1 : P1 → RP1 → Prop := enclL iqMem iq0 0
def encl2 : P2 → RP2 → Prop := enclL encl1 [] []
def encl3 : P3 → RP3 → Prop := enclL encl2 [] []
def encl4 : P4 → RP4 → Prop := enclL encl3 [] []
def encl5 : P5 → RP5 → Prop := enclL encl4 [] []
def encl6 : P6 → RP6 → Prop := enclL encl5 [] []

private theorem enclL_nil {α β} {e : α → β → Prop} {zA : α} {zB : β} (hz : e zA zB) :
    enclL e zA zB [] [] := fun _ => by simp [getL, hz]

private theorem encl1_nil : encl1 [] [] := enclL_nil iqMem_zero
private theorem encl2_nil : encl2 [] [] := enclL_nil encl1_nil
private theorem encl3_nil : encl3 [] [] := enclL_nil encl2_nil
private theorem encl4_nil : encl4 [] [] := enclL_nil encl3_nil
private theorem encl5_nil : encl5 [] [] := enclL_nil encl4_nil
private theorem encl6_nil : encl6 [] [] := enclL_nil encl5_nil

private theorem enclL_cons {α β} {e : α → β → Prop} {zA : α} {zB : β}
    {a : α} {b : β} {xs : List α} {ys : List β}
    (h0 : e a b) (hs : enclL e zA zB xs ys) : enclL e zA zB (a :: xs) (b :: ys) := by
  intro i; cases i with | zero => exact h0 | succ k => exact hs k

private theorem enclL_nil_left {α β} {e : α → β → Prop} {zA : α} {zB : β}
    (hz : e zA zB) {xs : List α} (h : ∀ i, getL zA i xs = zA) : enclL e zA zB xs [] := by
  intro i; rw [h i]; simp [getL, hz]

private theorem iqIsZero_eq {a : IQ} (h : iqIsZero a = true) : a = iq0 := by
  cases a; simp [iqIsZero, iq0] at h ⊢; exact h

-- Real list add and scale mirroring `add1..add6` and `sc1NN..sc5NN`
private def addRL {α} (add : α → α → α) : List α → List α → List α
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => add x y :: addRL add xs ys

private def scRL {α} (sc : α → α) : List α → List α
  | [] => [] | x :: xs => sc x :: scRL sc xs

private theorem evalL_addRL {α} (ev : α → ℝ) (add : α → α → α)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (x : ℝ) :
    ∀ xs ys : List α, evalL ev x (addRL add xs ys) = evalL ev x xs + evalL ev x ys
  | [], ys => by simp [addRL, evalL]
  | a :: xs, [] => by simp [addRL, evalL]
  | a :: xs, b :: ys => by simp [addRL, evalL, hadd, evalL_addRL ev add hadd x xs ys]; ring

private theorem evalL_scRL {α} (ev : α → ℝ) (sc : α → α) (c : ℝ)
    (hsc : ∀ a, ev (sc a) = c * ev a) (x : ℝ) :
    ∀ xs : List α, evalL ev x (scRL sc xs) = c * evalL ev x xs
  | [] => by simp [scRL, evalL]
  | a :: xs => by simp [scRL, evalL, hsc, evalL_scRL ev sc c hsc x xs]; ring

private def addR1 : RP1 → RP1 → RP1 := addRL (· + ·)
private def addR2 : RP2 → RP2 → RP2 := addRL addR1
private def addR3 : RP3 → RP3 → RP3 := addRL addR2
private def addR4 : RP4 → RP4 → RP4 := addRL addR3
private def addR5 : RP5 → RP5 → RP5 := addRL addR4
private def addR6 : RP6 → RP6 → RP6 := addRL addR5

private def scR1 (s : ℝ) : RP1 → RP1 := scRL (· * s)
private def scR2 (s : ℝ) : RP2 → RP2 := scRL (scR1 s)
private def scR3 (s : ℝ) : RP3 → RP3 := scRL (scR2 s)
private def scR4 (s : ℝ) : RP4 → RP4 := scRL (scR3 s)
private def scR5 (s : ℝ) : RP5 → RP5 := scRL (scR4 s)
private def scR6 (s : ℝ) : RP6 → RP6 := scRL (scR5 s)

private theorem evalR1_add (x6 : ℝ) (a b : RP1) : evalR1 x6 (addR1 a b) = evalR1 x6 a + evalR1 x6 b :=
  evalL_addRL id _ (fun _ _ => rfl) x6 a b
private theorem evalR2_add (x5 x6 : ℝ) (a b : RP2) : evalR2 x5 x6 (addR2 a b) = evalR2 x5 x6 a + evalR2 x5 x6 b :=
  evalL_addRL _ _ (evalR1_add x6) x5 a b
private theorem evalR3_add (x4 x5 x6 : ℝ) (a b : RP3) : evalR3 x4 x5 x6 (addR3 a b) = evalR3 x4 x5 x6 a + evalR3 x4 x5 x6 b :=
  evalL_addRL _ _ (evalR2_add x5 x6) x4 a b
private theorem evalR4_add (x3 x4 x5 x6 : ℝ) (a b : RP4) : evalR4 x3 x4 x5 x6 (addR4 a b) = evalR4 x3 x4 x5 x6 a + evalR4 x3 x4 x5 x6 b :=
  evalL_addRL _ _ (evalR3_add x4 x5 x6) x3 a b
private theorem evalR5_add (x2 x3 x4 x5 x6 : ℝ) (a b : RP5) : evalR5 x2 x3 x4 x5 x6 (addR5 a b) = evalR5 x2 x3 x4 x5 x6 a + evalR5 x2 x3 x4 x5 x6 b :=
  evalL_addRL _ _ (evalR4_add x3 x4 x5 x6) x2 a b
private theorem evalR6_add (x1 x2 x3 x4 x5 x6 : ℝ) (a b : RP6) : evalR6 x1 x2 x3 x4 x5 x6 (addR6 a b) = evalR6 x1 x2 x3 x4 x5 x6 a + evalR6 x1 x2 x3 x4 x5 x6 b :=
  evalL_addRL _ _ (evalR5_add x2 x3 x4 x5 x6) x1 a b

private theorem evalR1_sc (s x6 : ℝ) (a : RP1) : evalR1 x6 (scR1 s a) = s * evalR1 x6 a :=
  evalL_scRL id _ s (fun r => by simp [mul_comm]) x6 a
private theorem evalR2_sc (s x5 x6 : ℝ) (a : RP2) : evalR2 x5 x6 (scR2 s a) = s * evalR2 x5 x6 a :=
  evalL_scRL _ _ s (evalR1_sc s x6) x5 a
private theorem evalR3_sc (s x4 x5 x6 : ℝ) (a : RP3) : evalR3 x4 x5 x6 (scR3 s a) = s * evalR3 x4 x5 x6 a :=
  evalL_scRL _ _ s (evalR2_sc s x5 x6) x4 a
private theorem evalR4_sc (s x3 x4 x5 x6 : ℝ) (a : RP4) : evalR4 x3 x4 x5 x6 (scR4 s a) = s * evalR4 x3 x4 x5 x6 a :=
  evalL_scRL _ _ s (evalR3_sc s x4 x5 x6) x3 a
private theorem evalR5_sc (s x2 x3 x4 x5 x6 : ℝ) (a : RP5) : evalR5 x2 x3 x4 x5 x6 (scR5 s a) = s * evalR5 x2 x3 x4 x5 x6 a :=
  evalL_scRL _ _ s (evalR4_sc s x3 x4 x5 x6) x2 a
private theorem evalR6_sc (s x1 x2 x3 x4 x5 x6 : ℝ) (a : RP6) : evalR6 x1 x2 x3 x4 x5 x6 (scR6 s a) = s * evalR6 x1 x2 x3 x4 x5 x6 a :=
  evalL_scRL _ _ s (evalR5_sc s x2 x3 x4 x5 x6) x1 a

-- Helper: `getL` through `add1..add6` and `addRL`
private theorem getL_addRL {α} (z : α) (add : α → α → α)
    (hzl : ∀ x, add z x = x) (hzr : ∀ x, add x z = x) :
    ∀ (xs ys : List α) (i : Nat), getL z i (addRL add xs ys) = add (getL z i xs) (getL z i ys)
  | [], ys, i => by simp [addRL, getL, hzl]
  | a :: xs, [], i => by simp [addRL, getL, hzr]
  | a :: xs, b :: ys, 0 => by simp [addRL, getL]
  | a :: xs, b :: ys, i + 1 => by simp [addRL, getL, getL_addRL z add hzl hzr xs ys i]

private theorem getL_scRL {α} (z : α) (sc : α → α) (hz : sc z = z) :
    ∀ (xs : List α) (i : Nat), getL z i (scRL sc xs) = sc (getL z i xs)
  | [], i => by simp [scRL, getL, hz]
  | a :: xs, 0 => by simp [scRL, getL]
  | a :: xs, i + 1 => by simp [scRL, getL, getL_scRL z sc hz xs i]

private theorem iqAdd_zero_r (a : IQ) : iqAdd a iq0 = a := by
  cases a; unfold iqAdd iq0; split_ifs with h <;> simp_all

private theorem getL_add1 : ∀ (xs ys : P1) (i : Nat), getL iq0 i (add1 xs ys) = iqAdd (getL iq0 i xs) (getL iq0 i ys)
  | [], ys, i => by simp [add1, getL, iqAdd, iq0]
  | a :: xs, [], i => by
      cases i <;> simp [add1, getL, iqAdd_zero_r]
  | a :: xs, b :: ys, i => by
      simp only [add1]
      have ih := getL_add1 xs ys
      cases hr : add1 xs ys with
      | nil =>
          rw [hr] at ih
          cases i with
          | zero =>
              split_ifs with hz
              · simp [getL, iqIsZero_eq hz]
              · simp [getL]
          | succ k =>
              have hk := ih k; simp only [getL] at hk ⊢
              split_ifs <;> simp only [getL] <;> exact hk
      | cons h t =>
          rw [hr] at ih
          cases i with
          | zero => simp [getL]
          | succ k => simpa [getL] using ih k

private theorem add1_nil_l (xs : P1) : add1 [] xs = xs := rfl
private theorem add1_nil_r : ∀ xs : P1, add1 xs [] = xs | [] => rfl | _ :: _ => rfl
private theorem add2_nil_l (xs : P2) : add2 [] xs = xs := rfl
private theorem add2_nil_r : ∀ xs : P2, add2 xs [] = xs | [] => rfl | _ :: _ => rfl
private theorem add3_nil_l (xs : P3) : add3 [] xs = xs := rfl
private theorem add3_nil_r : ∀ xs : P3, add3 xs [] = xs | [] => rfl | _ :: _ => rfl
private theorem add4_nil_l (xs : P4) : add4 [] xs = xs := rfl
private theorem add4_nil_r : ∀ xs : P4, add4 xs [] = xs | [] => rfl | _ :: _ => rfl
private theorem add5_nil_l (xs : P5) : add5 [] xs = xs := rfl
private theorem add5_nil_r : ∀ xs : P5, add5 xs [] = xs | [] => rfl | _ :: _ => rfl

private theorem getL_add2 : ∀ (xs ys : P2) (i : Nat), getL [] i (add2 xs ys) = add1 (getL [] i xs) (getL [] i ys)
  | [], ys, i => by simp [add2, getL, add1_nil_l]
  | a :: xs, [], i => by cases i <;> simp [add2, getL, add1_nil_r]
  | a :: xs, b :: ys, i => by
      simp only [add2]; have ih := getL_add2 xs ys
      cases hr : add2 xs ys with
      | nil =>
          rw [hr] at ih
          cases i with
          | zero =>
              split_ifs with hz
              · simp [getL, List.isEmpty_iff.mp hz]
              · simp [getL]
          | succ k =>
              have hk := ih k; simp only [getL] at hk ⊢
              split_ifs <;> simp only [getL] <;> exact hk
      | cons h t =>
          rw [hr] at ih; cases i with | zero => simp [getL] | succ k => simpa [getL] using ih k

private theorem getL_add3 : ∀ (xs ys : P3) (i : Nat), getL [] i (add3 xs ys) = add2 (getL [] i xs) (getL [] i ys)
  | [], ys, i => by simp [add3, getL, add2_nil_l]
  | a :: xs, [], i => by cases i <;> simp [add3, getL, add2_nil_r]
  | a :: xs, b :: ys, i => by
      simp only [add3]; have ih := getL_add3 xs ys
      cases hr : add3 xs ys with
      | nil =>
          rw [hr] at ih
          cases i with
          | zero =>
              split_ifs with hz
              · simp [getL, List.isEmpty_iff.mp hz]
              · simp [getL]
          | succ k =>
              have hk := ih k; simp only [getL] at hk ⊢
              split_ifs <;> simp only [getL] <;> exact hk
      | cons h t => rw [hr] at ih; cases i with | zero => simp [getL] | succ k => simpa [getL] using ih k

private theorem getL_add4 : ∀ (xs ys : P4) (i : Nat), getL [] i (add4 xs ys) = add3 (getL [] i xs) (getL [] i ys)
  | [], ys, i => by simp [add4, getL, add3_nil_l]
  | a :: xs, [], i => by cases i <;> simp [add4, getL, add3_nil_r]
  | a :: xs, b :: ys, i => by
      simp only [add4]; have ih := getL_add4 xs ys
      cases hr : add4 xs ys with
      | nil =>
          rw [hr] at ih
          cases i with
          | zero =>
              split_ifs with hz
              · simp [getL, List.isEmpty_iff.mp hz]
              · simp [getL]
          | succ k =>
              have hk := ih k; simp only [getL] at hk ⊢
              split_ifs <;> simp only [getL] <;> exact hk
      | cons h t => rw [hr] at ih; cases i with | zero => simp [getL] | succ k => simpa [getL] using ih k

private theorem getL_add5 : ∀ (xs ys : P5) (i : Nat), getL [] i (add5 xs ys) = add4 (getL [] i xs) (getL [] i ys)
  | [], ys, i => by simp [add5, getL, add4_nil_l]
  | a :: xs, [], i => by cases i <;> simp [add5, getL, add4_nil_r]
  | a :: xs, b :: ys, i => by
      simp only [add5]; have ih := getL_add5 xs ys
      cases hr : add5 xs ys with
      | nil =>
          rw [hr] at ih
          cases i with
          | zero =>
              split_ifs with hz
              · simp [getL, List.isEmpty_iff.mp hz]
              · simp [getL]
          | succ k =>
              have hk := ih k; simp only [getL] at hk ⊢
              split_ifs <;> simp only [getL] <;> exact hk
      | cons h t => rw [hr] at ih; cases i with | zero => simp [getL] | succ k => simpa [getL] using ih k

private theorem getL_add6 : ∀ (xs ys : P6) (i : Nat), getL [] i (add6 xs ys) = add5 (getL [] i xs) (getL [] i ys)
  | [], ys, i => by simp [add6, getL, add5_nil_l]
  | a :: xs, [], i => by cases i <;> simp [add6, getL, add5_nil_r]
  | a :: xs, b :: ys, i => by
      simp only [add6]; have ih := getL_add6 xs ys
      cases hr : add6 xs ys with
      | nil =>
          rw [hr] at ih
          cases i with
          | zero =>
              split_ifs with hz
              · simp [getL, List.isEmpty_iff.mp hz]
              · simp [getL]
          | succ k =>
              have hk := ih k; simp only [getL] at hk ⊢
              split_ifs <;> simp only [getL] <;> exact hk
      | cons h t => rw [hr] at ih; cases i with | zero => simp [getL] | succ k => simpa [getL] using ih k

private theorem encl1_add {P Q : P1} {R S : RP1} (hP : encl1 P R) (hQ : encl1 Q S) :
    encl1 (add1 P Q) (addR1 R S) := fun i => by
  unfold addR1; rw [getL_add1, getL_addRL 0 (· + ·) zero_add add_zero]; exact iqAdd_mem (hP i) (hQ i)

private theorem encl2_add {P Q : P2} {R S : RP2} (hP : encl2 P R) (hQ : encl2 Q S) :
    encl2 (add2 P Q) (addR2 R S) := fun i => by
  unfold addR2; rw [getL_add2, getL_addRL [] addR1 (fun _ => rfl) (fun x => by cases x <;> rfl)]
  exact encl1_add (hP i) (hQ i)

private theorem encl3_add {P Q : P3} {R S : RP3} (hP : encl3 P R) (hQ : encl3 Q S) :
    encl3 (add3 P Q) (addR3 R S) := fun i => by
  unfold addR3; rw [getL_add3, getL_addRL [] addR2 (fun _ => rfl) (fun x => by cases x <;> rfl)]
  exact encl2_add (hP i) (hQ i)

private theorem encl4_add {P Q : P4} {R S : RP4} (hP : encl4 P R) (hQ : encl4 Q S) :
    encl4 (add4 P Q) (addR4 R S) := fun i => by
  unfold addR4; rw [getL_add4, getL_addRL [] addR3 (fun _ => rfl) (fun x => by cases x <;> rfl)]
  exact encl3_add (hP i) (hQ i)

private theorem encl5_add {P Q : P5} {R S : RP5} (hP : encl5 P R) (hQ : encl5 Q S) :
    encl5 (add5 P Q) (addR5 R S) := fun i => by
  unfold addR5; rw [getL_add5, getL_addRL [] addR4 (fun _ => rfl) (fun x => by cases x <;> rfl)]
  exact encl4_add (hP i) (hQ i)

private theorem encl6_add {P Q : P6} {R S : RP6} (hP : encl6 P R) (hQ : encl6 Q S) :
    encl6 (add6 P Q) (addR6 R S) := fun i => by
  unfold addR6; rw [getL_add6, getL_addRL [] addR5 (fun _ => rfl) (fun x => by cases x <;> rfl)]
  exact encl5_add (hP i) (hQ i)

private theorem getL_sc1NN (s : IQ) : ∀ (xs : P1) (i : Nat), getL iq0 i (sc1NN s xs) = iqMulNN (getL iq0 i xs) s
  | [], i => by simp [sc1NN, getL, iqMulNN, iq0]
  | a :: xs, 0 => by simp [sc1NN, getL]
  | a :: xs, i + 1 => by simp [sc1NN, getL, getL_sc1NN s xs i]

private theorem getL_sc2NN (s : IQ) : ∀ (xs : P2) (i : Nat), getL [] i (sc2NN s xs) = sc1NN s (getL [] i xs)
  | [], i => by simp [sc2NN, sc1NN, getL]
  | a :: xs, 0 => by simp [sc2NN, getL]
  | a :: xs, i + 1 => by simp [sc2NN, getL, getL_sc2NN s xs i]

private theorem getL_sc3NN (s : IQ) : ∀ (xs : P3) (i : Nat), getL [] i (sc3NN s xs) = sc2NN s (getL [] i xs)
  | [], i => by simp [sc3NN, sc2NN, getL]
  | a :: xs, 0 => by simp [sc3NN, getL]
  | a :: xs, i + 1 => by simp [sc3NN, getL, getL_sc3NN s xs i]

private theorem getL_sc4NN (s : IQ) : ∀ (xs : P4) (i : Nat), getL [] i (sc4NN s xs) = sc3NN s (getL [] i xs)
  | [], i => by simp [sc4NN, sc3NN, getL]
  | a :: xs, 0 => by simp [sc4NN, getL]
  | a :: xs, i + 1 => by simp [sc4NN, getL, getL_sc4NN s xs i]

private theorem getL_sc5NN (s : IQ) : ∀ (xs : P5) (i : Nat), getL [] i (sc5NN s xs) = sc4NN s (getL [] i xs)
  | [], i => by simp [sc5NN, sc4NN, getL]
  | a :: xs, 0 => by simp [sc5NN, getL]
  | a :: xs, i + 1 => by simp [sc5NN, getL, getL_sc5NN s xs i]

private theorem encl1_scNN {s : IQ} {r : ℝ} (hs : iqMem s r) (hnn : 0 ≤ s.lo) {P : P1} {R : RP1} (hP : encl1 P R) :
    encl1 (sc1NN s P) (scR1 r R) := fun i => by
  unfold scR1; rw [getL_sc1NN, getL_scRL 0 (· * r) (zero_mul r)]; exact iqMulNN_mem (hP i) hs hnn

private theorem encl2_scNN {s : IQ} {r : ℝ} (hs : iqMem s r) (hnn : 0 ≤ s.lo) {P : P2} {R : RP2} (hP : encl2 P R) :
    encl2 (sc2NN s P) (scR2 r R) := fun i => by
  unfold scR2; rw [getL_sc2NN, getL_scRL [] (scR1 r) rfl]; exact encl1_scNN hs hnn (hP i)

private theorem encl3_scNN {s : IQ} {r : ℝ} (hs : iqMem s r) (hnn : 0 ≤ s.lo) {P : P3} {R : RP3} (hP : encl3 P R) :
    encl3 (sc3NN s P) (scR3 r R) := fun i => by
  unfold scR3; rw [getL_sc3NN, getL_scRL [] (scR2 r) rfl]; exact encl2_scNN hs hnn (hP i)

private theorem encl4_scNN {s : IQ} {r : ℝ} (hs : iqMem s r) (hnn : 0 ≤ s.lo) {P : P4} {R : RP4} (hP : encl4 P R) :
    encl4 (sc4NN s P) (scR4 r R) := fun i => by
  unfold scR4; rw [getL_sc4NN, getL_scRL [] (scR3 r) rfl]; exact encl3_scNN hs hnn (hP i)

private theorem encl5_scNN {s : IQ} {r : ℝ} (hs : iqMem s r) (hnn : 0 ≤ s.lo) {P : P5} {R : RP5} (hP : encl5 P R) :
    encl5 (sc5NN s P) (scR5 r R) := fun i => by
  unfold scR5; rw [getL_sc5NN, getL_scRL [] (scR4 r) rfl]; exact encl4_scNN hs hnn (hP i)

private theorem getL_map {α β} (zA : α) (zB : β) (f : α → β) (hf : f zA = zB) :
    ∀ (xs : List α) (i : Nat), getL zB i (xs.map f) = f (getL zA i xs)
  | [], i => by simp [getL, hf]
  | a :: xs, 0 => by simp [getL]
  | a :: xs, i + 1 => by simp [getL, getL_map zA zB f hf xs i]

private theorem getL_mapLT {α β} (zA : α) (zB : β) (isZ : β → Bool) (f : α → β)
    (hf : f zA = zB) (hisZ : ∀ b, isZ b = true → b = zB) :
    ∀ (xs : List α) (i : Nat), getL zB i (mapLT isZ f xs) = f (getL zA i xs)
  | [], i => by simp [mapLT, getL, hf]
  | a :: xs, i => by
      simp only [mapLT]
      have ih := getL_mapLT zA zB isZ f hf hisZ xs
      cases hr : mapLT isZ f xs with
      | nil =>
          rw [hr] at ih
          cases i with
          | zero =>
              split_ifs with hz
              · simp [getL, hisZ _ hz]
              · simp [getL]
          | succ k =>
              have hk := ih k; simp only [getL] at hk ⊢
              split_ifs <;> simp only [getL] <;> exact hk
      | cons h t => rw [hr] at ih; cases i with | zero => simp [getL] | succ k => simpa [getL] using ih k

private theorem getL_scLT {α} (z : α) (isZ : α → Bool) (f : α → α)
    (hf : f z = z) (hisZ : ∀ a, isZ a = true → a = z) :
    ∀ (xs : List α) (i : Nat), getL z i (scLT isZ f xs) = f (getL z i xs)
  | [], i => by simp [scLT, getL, hf]
  | a :: xs, i => by
      simp only [scLT]
      have ih := getL_scLT z isZ f hf hisZ xs
      cases hr : scLT isZ f xs with
      | nil =>
          rw [hr] at ih
          cases i with
          | zero =>
              split_ifs with hz
              · simp [getL, hisZ _ hz]
              · simp [getL]
          | succ k =>
              have hk := ih k; simp only [getL] at hk ⊢
              split_ifs <;> simp only [getL] <;> exact hk
      | cons h t => rw [hr] at ih; cases i with | zero => simp [getL] | succ k => simpa [getL] using ih k

-- Lift ZP1..ZP6 to RP1..RP6 scaled by a real `s`
private def liftZ1 (s : ℝ) : ZP1 → RP1 := List.map (fun k => (k : ℝ) * s)
private def liftZ2 (s : ℝ) : ZP2 → RP2 := List.map (liftZ1 s)
private def liftZ3 (s : ℝ) : ZP3 → RP3 := List.map (liftZ2 s)
private def liftZ4 (s : ℝ) : ZP4 → RP4 := List.map (liftZ3 s)
private def liftZ5 (s : ℝ) : ZP5 → RP5 := List.map (liftZ4 s)
private def liftZ6 (s : ℝ) : ZP6 → RP6 := List.map (liftZ5 s)

private theorem evalL_map {α β} (evA : α → ℝ) (evB : β → ℝ) (f : α → β) (s : ℝ)
    (hf : ∀ a, evB (f a) = s * evA a) (x : ℝ) :
    ∀ xs : List α, evalL evB x (xs.map f) = s * evalL evA x xs
  | [] => by simp [evalL]
  | a :: xs => by simp [evalL, hf, evalL_map evA evB f s hf x xs]; ring

private theorem evalR1_liftZ1 (s x6 : ℝ) (p : ZP1) : evalR1 x6 (liftZ1 s p) = s * evalZ1 x6 p :=
  evalL_map _ _ _ s (fun k => by simp [mul_comm]) x6 p
private theorem evalR2_liftZ2 (s x5 x6 : ℝ) (p : ZP2) : evalR2 x5 x6 (liftZ2 s p) = s * evalZ2 x5 x6 p :=
  evalL_map _ _ _ s (evalR1_liftZ1 s x6) x5 p
private theorem evalR3_liftZ3 (s x4 x5 x6 : ℝ) (p : ZP3) : evalR3 x4 x5 x6 (liftZ3 s p) = s * evalZ3 x4 x5 x6 p :=
  evalL_map _ _ _ s (evalR2_liftZ2 s x5 x6) x4 p
private theorem evalR4_liftZ4 (s x3 x4 x5 x6 : ℝ) (p : ZP4) : evalR4 x3 x4 x5 x6 (liftZ4 s p) = s * evalZ4 x3 x4 x5 x6 p :=
  evalL_map _ _ _ s (evalR3_liftZ3 s x4 x5 x6) x3 p
private theorem evalR5_liftZ5 (s x2 x3 x4 x5 x6 : ℝ) (p : ZP5) : evalR5 x2 x3 x4 x5 x6 (liftZ5 s p) = s * evalZ5 x2 x3 x4 x5 x6 p :=
  evalL_map _ _ _ s (evalR4_liftZ4 s x3 x4 x5 x6) x2 p
private theorem evalR6_liftZ6 (s x1 x2 x3 x4 x5 x6 : ℝ) (p : ZP6) : evalR6 x1 x2 x3 x4 x5 x6 (liftZ6 s p) = s * evalZ6 x1 x2 x3 x4 x5 x6 p :=
  evalL_map _ _ _ s (evalR5_liftZ5 s x2 x3 x4 x5 x6) x1 p

private theorem isZL_eq {α} (l : List α) (h : isZL l = true) : l = [] := by
  cases l with | nil => rfl | cons _ _ => simp [isZL] at h

private theorem encl6_scZ6 {s : IQ} {r : ℝ} (hs : iqMem s r) (p : ZP6) :
    encl6 (scZ6 s p) (liftZ6 r p) := by
  unfold scZ6
  split_ifs with hz
  · have hs0 := iqIsZero_eq hz; subst hs0
    have hr0 : r = 0 := by unfold iqMem iq0 at hs; simp at hs; linarith
    subst hr0
    intro i0 i1 i2 i3 i4 i5
    simp only [getL, liftZ6, liftZ5, liftZ4, liftZ3, liftZ2, liftZ1]
    rw [getL_map [] [] _ rfl, getL_map [] [] _ rfl, getL_map [] [] _ rfl,
        getL_map [] [] _ rfl, getL_map [] [] _ rfl, getL_map 0 0 _ (by simp)]
    simp [iqMem_zero]
  · intro i0 i1 i2 i3 i4 i5
    rw [getL_mapLT [] [] isZL _ rfl isZL_eq, getL_mapLT [] [] isZL _ rfl isZL_eq,
        getL_mapLT [] [] isZL _ rfl isZL_eq, getL_mapLT [] [] isZL _ rfl isZL_eq,
        getL_mapLT [] [] isZL _ rfl isZL_eq, getL_mapLT 0 iq0 iqIsZero _ (by simp [iqMulInt]) (fun _ => iqIsZero_eq)]
    simp only [liftZ6, liftZ5, liftZ4, liftZ3, liftZ2, liftZ1]
    rw [getL_map [] [] _ rfl, getL_map [] [] _ rfl, getL_map [] [] _ rfl,
        getL_map [] [] _ rfl, getL_map [] [] _ rfl, getL_map 0 0 _ (by simp)]
    exact iqMulInt_mem _ hs

private theorem encl6_mulLinZ0 {a b : IQ} {ra rb : ℝ} (ha : iqMem a ra) (hb : iqMem b rb) (p : ZP6) :
    ∃ R : RP6, encl6 (mulLinZ0 a b p) R ∧
      ∀ x1 x2 x3 x4 x5 x6, evalR6 x1 x2 x3 x4 x5 x6 R = (ra + rb * x1) * evalZ6 x1 x2 x3 x4 x5 x6 p := by
  refine ⟨addR6 (liftZ6 ra p) ([] :: liftZ6 rb p), ?_, ?_⟩
  · unfold mulLinZ0
    refine encl6_add (encl6_scZ6 ha p) ?_
    cases h : scZ6 b p with
    | nil =>
        have hb' := encl6_scZ6 hb p; rw [h] at hb'
        intro i; cases i with | zero => exact encl5_nil | succ k => simpa [getL] using hb' k
    | cons u us =>
        have hb' := encl6_scZ6 hb p; rw [h] at hb'
        exact enclL_cons encl5_nil hb'
  · intro x1 x2 x3 x4 x5 x6
    rw [evalR6_add, evalR6_liftZ6]
    simp only [evalR6, evalL, evalR5, zero_add]
    change ra * evalZ6 x1 x2 x3 x4 x5 x6 p + x1 * evalR6 x1 x2 x3 x4 x5 x6 (liftZ6 rb p) = _
    rw [evalR6_liftZ6]; ring

private def shiftZeroL {α} (z : α) : List α → List α
  | [] => []
  | xs => z :: xs

private theorem evalL_shiftZeroL {α} (ev : α → ℝ) (z : α) (hz : ev z = 0) (x : ℝ) (xs : List α) :
    evalL ev x (shiftZeroL z xs) = x * evalL ev x xs := by
  cases xs with
  | nil => simp [shiftZeroL, evalL]
  | cons a t => simp [shiftZeroL, evalL, hz]

private theorem enclL_shiftZeroL {α β} {e : α → β → Prop} {zA : α} {zB : β} (hz : e zA zB)
    {xs : List α} {ys : List β} (h : enclL e zA zB xs ys) :
    enclL e zA zB (shiftZeroL zA xs) (shiftZeroL zB ys) := by
  intro i
  cases xs with
  | nil =>
      cases ys with
      | nil => simp [shiftZeroL, getL, hz]
      | cons b bs =>
          cases i with
          | zero => simp [shiftZeroL, getL, hz]
          | succ k => simpa [shiftZeroL, getL] using h k
  | cons a as =>
      cases ys with
      | nil =>
          cases i with
          | zero => simp [shiftZeroL, getL, hz]
          | succ k => simpa [shiftZeroL, getL] using h k
      | cons b bs =>
          cases i with
          | zero => simp [shiftZeroL, getL, hz]
          | succ k => simpa [shiftZeroL, getL] using h k

private theorem encl6_mulLinZ1 {a b : IQ} {ra rb : ℝ} (ha : iqMem a ra) (hb : iqMem b rb) (p : ZP6) :
    ∃ R : RP6, encl6 (mulLinZ1 a b p) R ∧
      ∀ x1 x2 x3 x4 x5 x6, evalR6 x1 x2 x3 x4 x5 x6 R = (ra + rb * x2) * evalZ6 x1 x2 x3 x4 x5 x6 p := by
  refine ⟨addR6 (liftZ6 ra p) ((liftZ6 rb p).map (shiftZeroL [])), ?_, ?_⟩
  · unfold mulLinZ1
    refine encl6_add (encl6_scZ6 ha p) ?_
    have hb' := encl6_scZ6 hb p
    intro i0
    rw [getL_scLT [] isZL _ rfl isZL_eq,
        getL_map [] [] (shiftZeroL []) rfl]
    have hsz := enclL_shiftZeroL encl4_nil (hb' i0)
    revert hsz; cases getL [] i0 (scZ6 b p) <;> (intro hsz; exact hsz)
  · intro x1 x2 x3 x4 x5 x6
    rw [evalR6_add, evalR6_liftZ6]
    have hm : evalR6 x1 x2 x3 x4 x5 x6 ((liftZ6 rb p).map (shiftZeroL [])) = x2 * evalR6 x1 x2 x3 x4 x5 x6 (liftZ6 rb p) :=
      evalL_map _ _ _ x2 (fun p5 => evalL_shiftZeroL _ [] rfl x2 p5) x1 (liftZ6 rb p)
    rw [hm, evalR6_liftZ6]; ring

private theorem encl6_mulLinZ2 {a b : IQ} {ra rb : ℝ} (ha : iqMem a ra) (hb : iqMem b rb) (p : ZP6) :
    ∃ R : RP6, encl6 (mulLinZ2 a b p) R ∧
      ∀ x1 x2 x3 x4 x5 x6, evalR6 x1 x2 x3 x4 x5 x6 R = (ra + rb * x3) * evalZ6 x1 x2 x3 x4 x5 x6 p := by
  refine ⟨addR6 (liftZ6 ra p) ((liftZ6 rb p).map (List.map (shiftZeroL []))), ?_, ?_⟩
  · unfold mulLinZ2
    refine encl6_add (encl6_scZ6 ha p) ?_
    have hb' := encl6_scZ6 hb p
    intro i0 i1
    rw [getL_scLT [] isZL _ rfl isZL_eq,
        getL_scLT [] isZL _ rfl isZL_eq,
        getL_map [] [] _ rfl, getL_map [] [] (shiftZeroL []) rfl]
    have hsz := enclL_shiftZeroL encl3_nil (hb' i0 i1)
    revert hsz; cases getL [] i1 (getL [] i0 (scZ6 b p)) <;> (intro hsz; exact hsz)
  · intro x1 x2 x3 x4 x5 x6
    rw [evalR6_add, evalR6_liftZ6]
    have hm : evalR6 x1 x2 x3 x4 x5 x6 ((liftZ6 rb p).map (List.map (shiftZeroL []))) = x3 * evalR6 x1 x2 x3 x4 x5 x6 (liftZ6 rb p) :=
      evalL_map _ _ _ x3 (fun p5 => evalL_map _ _ _ x3 (fun p4 => evalL_shiftZeroL _ [] rfl x3 p4) x2 p5) x1 (liftZ6 rb p)
    rw [hm, evalR6_liftZ6]; ring

private theorem encl6_mulLinP3NN {a b : IQ} {ra rb : ℝ} (ha : iqMem a ra) (hb : iqMem b rb)
    (hann : 0 ≤ a.lo) (hbnn : 0 ≤ b.lo) {P : P6} {R : RP6} (hP : encl6 P R) :
    ∃ R' : RP6, encl6 (mulLinP3NN a b P) R' ∧
      ∀ x1 x2 x3 x4 x5 x6, evalR6 x1 x2 x3 x4 x5 x6 R' = (ra + rb * x4) * evalR6 x1 x2 x3 x4 x5 x6 R := by
  let fR : RP3 → RP3 := fun r3 => addR3 (scR3 ra r3) (shiftZeroL [] (scR3 rb r3))
  have hfR0 : fR [] = [] := rfl
  refine ⟨R.map (List.map (List.map fR)), ?_, ?_⟩
  · unfold mulLinP3NN
    intro i0 i1 i2
    rw [getL_scLT [] isZL _ rfl isZL_eq, getL_scLT [] isZL _ rfl isZL_eq,
        getL_scLT [] isZL _ (by simp [sc3NN, add3]) isZL_eq,
        getL_map [] [] _ rfl, getL_map [] [] _ rfl, getL_map [] [] fR hfR0]
    dsimp only [fR]
    refine encl3_add (encl3_scNN ha hann (hP i0 i1 i2)) ?_
    have hsz := enclL_shiftZeroL encl2_nil (encl3_scNN hb hbnn (hP i0 i1 i2))
    revert hsz; cases sc3NN b (getL [] i2 (getL [] i1 (getL [] i0 P))) <;> (intro hsz; exact hsz)
  · intro x1 x2 x3 x4 x5 x6
    refine evalL_map _ _ _ (ra + rb * x4) (fun r5 =>
      evalL_map _ _ _ (ra + rb * x4) (fun r4 =>
        evalL_map _ _ _ (ra + rb * x4) (fun r3 => by
          dsimp only [fR]
          rw [evalR3_add, evalR3_sc]
          change ra * evalR3 x4 x5 x6 r3 + evalL (evalR2 x5 x6) x4 (shiftZeroL [] (scR3 rb r3)) = _
          rw [evalL_shiftZeroL _ [] rfl x4]; change ra * evalR3 x4 x5 x6 r3 + x4 * evalR3 x4 x5 x6 (scR3 rb r3) = _
          rw [evalR3_sc]; ring) x3 r4) x2 r5) x1 R

-- Generic zero-tail evaluation lemma for any level `RP2..RP6`
private theorem evalL_zero_of_all_zero {α} (ev : α → ℝ) (z : α) (hz : ev z = 0) (x : ℝ) :
    ∀ (L : List α), (∀ i, ev (getL z i L) = 0) → evalL ev x L = 0
  | [], _ => rfl
  | a :: t, h => by
      simp only [evalL]
      have ha : ev a = 0 := by simpa [getL] using h 0
      have ht := evalL_zero_of_all_zero ev z hz x t (fun k => by simpa [getL] using h (k + 1))
      rw [ha, ht]; ring

private theorem encl1_zero_eval {R : RP1} (h : encl1 [] R) (x : ℝ) : evalR1 x R = 0 :=
  evalL_zero_of_all_zero id 0 rfl x R (fun i => by have hi := h i; simp [getL, iqMem, iq0] at hi; simp only [id_eq]; linarith)
private theorem encl2_zero_eval {R : RP2} (h : encl2 [] R) (x5 x6 : ℝ) : evalR2 x5 x6 R = 0 :=
  evalL_zero_of_all_zero (evalR1 x6) [] rfl x5 R (fun i => encl1_zero_eval (by simpa [getL] using h i) x6)
private theorem encl3_zero_eval {R : RP3} (h : encl3 [] R) (x4 x5 x6 : ℝ) : evalR3 x4 x5 x6 R = 0 :=
  evalL_zero_of_all_zero (evalR2 x5 x6) [] rfl x4 R (fun i => encl2_zero_eval (by simpa [getL] using h i) x5 x6)
private theorem encl4_zero_eval {R : RP4} (h : encl4 [] R) (x3 x4 x5 x6 : ℝ) : evalR4 x3 x4 x5 x6 R = 0 :=
  evalL_zero_of_all_zero (evalR3 x4 x5 x6) [] rfl x3 R (fun i => encl3_zero_eval (by simpa [getL] using h i) x4 x5 x6)
private theorem encl5_zero_eval {R : RP5} (h : encl5 [] R) (x2 x3 x4 x5 x6 : ℝ) : evalR5 x2 x3 x4 x5 x6 R = 0 :=
  evalL_zero_of_all_zero (evalR4 x3 x4 x5 x6) [] rfl x2 R (fun i => encl4_zero_eval (by simpa [getL] using h i) x3 x4 x5 x6)
private theorem encl6_zero_eval {R : RP6} (h : encl6 [] R) (x1 x2 x3 x4 x5 x6 : ℝ) : evalR6 x1 x2 x3 x4 x5 x6 R = 0 :=
  evalL_zero_of_all_zero (evalR5 x2 x3 x4 x5 x6) [] rfl x1 R (fun i => encl5_zero_eval (by simpa [getL] using h i) x2 x3 x4 x5 x6)

private def headAddL {α} (add : α → α → α) (a : α) : List α → List α
  | [] => [a]
  | h :: t => add a h :: t

private theorem enclL_headAddL {α β} (e : α → β → Prop) (zA : α) (zB : β)
    (addA : α → α → α) (addB : β → β → β)
    (hadd : ∀ a1 a2 b1 b2, e a1 b1 → e a2 b2 → e (addA a1 a2) (addB b1 b2))
    (hzl : ∀ b, addB zB b = b) (hzr : ∀ b, addB b zB = b)
    (he0 : ∀ a b1 b2, e a b1 → e zA b2 → e a (addB b1 b2))
    {a : α} {b : β} (hab : e a b) {M : List α} {Rprod : List β} (hprod : enclL e zA zB M Rprod) :
    enclL e zA zB (headAddL addA a M) (addRL addB [b] Rprod) := by
  intro i
  rw [getL_addRL zB addB hzl hzr]
  cases M with
  | nil =>
      cases i with
      | zero => simpa [headAddL, getL] using he0 a b (getL zB 0 Rprod) hab (by simpa [getL] using hprod 0)
      | succ k => simpa [headAddL, getL, hzl] using hprod (k + 1)
  | cons h t =>
      cases i with
      | zero => simpa [headAddL, getL] using hadd a h b (getL zB 0 Rprod) hab (by simpa [getL] using hprod 0)
      | succ k => simpa [headAddL, getL, hzl] using hprod (k + 1)

private theorem sh1M_cons2 (c w : IQ) (a b : IQ) (qs : List IQ) :
    sh1M c w (a :: b :: qs) = headAddL iqAdd a (add1 (sc1NN c (sh1M c w (b :: qs))) (iq0 :: sc1NN w (sh1M c w (b :: qs)))) := by
  rw [show sh1M c w (a :: b :: qs) = (match add1 (sc1NN c (sh1M c w (b :: qs))) (iq0 :: sc1NN w (sh1M c w (b :: qs))) with | [] => [a] | h :: t => iqAdd a h :: t) from rfl]
  generalize add1 (sc1NN c (sh1M c w (b :: qs))) (iq0 :: sc1NN w (sh1M c w (b :: qs))) = M; cases M <;> rfl
private theorem sh2M_cons2 (c w : IQ) (a b : P1) (qs : List P1) :
    sh2M c w (a :: b :: qs) = headAddL add1 a (add2 (sc2NN c (sh2M c w (b :: qs))) ([] :: sc2NN w (sh2M c w (b :: qs)))) := by
  rw [show sh2M c w (a :: b :: qs) = (match add2 (sc2NN c (sh2M c w (b :: qs))) ([] :: sc2NN w (sh2M c w (b :: qs))) with | [] => [a] | h :: t => add1 a h :: t) from rfl]
  generalize add2 (sc2NN c (sh2M c w (b :: qs))) ([] :: sc2NN w (sh2M c w (b :: qs))) = M; cases M <;> rfl
private theorem sh3M_cons2 (c w : IQ) (a b : P2) (qs : List P2) :
    sh3M c w (a :: b :: qs) = headAddL add2 a (add3 (sc3NN c (sh3M c w (b :: qs))) ([] :: sc3NN w (sh3M c w (b :: qs)))) := by
  rw [show sh3M c w (a :: b :: qs) = (match add3 (sc3NN c (sh3M c w (b :: qs))) ([] :: sc3NN w (sh3M c w (b :: qs))) with | [] => [a] | h :: t => add2 a h :: t) from rfl]
  generalize add3 (sc3NN c (sh3M c w (b :: qs))) ([] :: sc3NN w (sh3M c w (b :: qs))) = M; cases M <;> rfl
private theorem sh4M_cons2 (c w : IQ) (a b : P3) (qs : List P3) :
    sh4M c w (a :: b :: qs) = headAddL add3 a (add4 (sc4NN c (sh4M c w (b :: qs))) ([] :: sc4NN w (sh4M c w (b :: qs)))) := by
  rw [show sh4M c w (a :: b :: qs) = (match add4 (sc4NN c (sh4M c w (b :: qs))) ([] :: sc4NN w (sh4M c w (b :: qs))) with | [] => [a] | h :: t => add3 a h :: t) from rfl]
  generalize add4 (sc4NN c (sh4M c w (b :: qs))) ([] :: sc4NN w (sh4M c w (b :: qs))) = M; cases M <;> rfl
private theorem sh5M_cons2 (c w : IQ) (a b : P4) (qs : List P4) :
    sh5M c w (a :: b :: qs) = headAddL add4 a (add5 (sc5NN c (sh5M c w (b :: qs))) ([] :: sc5NN w (sh5M c w (b :: qs)))) := by
  rw [show sh5M c w (a :: b :: qs) = (match add5 (sc5NN c (sh5M c w (b :: qs))) ([] :: sc5NN w (sh5M c w (b :: qs))) with | [] => [a] | h :: t => add4 a h :: t) from rfl]
  generalize add5 (sc5NN c (sh5M c w (b :: qs))) ([] :: sc5NN w (sh5M c w (b :: qs))) = M; cases M <;> rfl
private theorem sh6M_cons2 (c w : IQ) (a b : P5) (qs : List P5) :
    sh6M c w (a :: b :: qs) = headAddL add5 a (add6 ((sh6M c w (b :: qs)).map (sc5NN c)) ([] :: ((sh6M c w (b :: qs)).map (sc5NN w)))) := by
  rw [show sh6M c w (a :: b :: qs) = (match add6 ((sh6M c w (b :: qs)).map (sc5NN c)) ([] :: ((sh6M c w (b :: qs)).map (sc5NN w))) with | [] => [a] | h :: t => add5 a h :: t) from rfl]
  generalize add6 ((sh6M c w (b :: qs)).map (sc5NN c)) ([] :: ((sh6M c w (b :: qs)).map (sc5NN w))) = M; cases M <;> rfl

private theorem iqMem_add_zero {a : IQ} {b1 b2 : ℝ} (h1 : iqMem a b1) (h2 : iqMem iq0 b2) : iqMem a (b1 + b2) := by
  have hb2 : b2 = 0 := by unfold iqMem iq0 at h2; simp at h2; linarith
  simpa [hb2] using h1

private theorem encl1_add_zero {a : P1} {b1 b2 : RP1} (h1 : encl1 a b1) (h2 : encl1 [] b2) : encl1 a (addR1 b1 b2) := fun i => by
  unfold addR1; rw [getL_addRL 0 (· + ·) zero_add add_zero]; exact iqMem_add_zero (h1 i) (by simpa [getL] using h2 i)

private theorem encl2_add_zero {a : P2} {b1 b2 : RP2} (h1 : encl2 a b1) (h2 : encl2 [] b2) : encl2 a (addR2 b1 b2) := fun i => by
  unfold addR2; rw [getL_addRL [] addR1 (fun _ => rfl) (fun x => by cases x <;> rfl)]; exact encl1_add_zero (h1 i) (by simpa [getL] using h2 i)

private theorem encl3_add_zero {a : P3} {b1 b2 : RP3} (h1 : encl3 a b1) (h2 : encl3 [] b2) : encl3 a (addR3 b1 b2) := fun i => by
  unfold addR3; rw [getL_addRL [] addR2 (fun _ => rfl) (fun x => by cases x <;> rfl)]; exact encl2_add_zero (h1 i) (by simpa [getL] using h2 i)

private theorem encl4_add_zero {a : P4} {b1 b2 : RP4} (h1 : encl4 a b1) (h2 : encl4 [] b2) : encl4 a (addR4 b1 b2) := fun i => by
  unfold addR4; rw [getL_addRL [] addR3 (fun _ => rfl) (fun x => by cases x <;> rfl)]; exact encl3_add_zero (h1 i) (by simpa [getL] using h2 i)

private theorem encl5_add_zero {a : P5} {b1 b2 : RP5} (h1 : encl5 a b1) (h2 : encl5 [] b2) : encl5 a (addR5 b1 b2) := fun i => by
  unfold addR5; rw [getL_addRL [] addR4 (fun _ => rfl) (fun x => by cases x <;> rfl)]; exact encl4_add_zero (h1 i) (by simpa [getL] using h2 i)

-- Shift soundness for `shift1..shift6`!
private theorem sh1M_sound {c w : IQ} {rc rw : ℝ} (hc : iqMem c rc) (hw : iqMem w rw)
    (hcnn : 0 ≤ c.lo) (hwnn : 0 ≤ w.lo) :
    ∀ (P : P1) (R : RP1), encl1 P R →
      ∃ R' : RP1, encl1 (sh1M c w P) R' ∧ ∀ z, evalR1 z R' = evalR1 (rc + rw * z) R
  | [], R, hPR => ⟨[], encl1_nil, fun _ => by rw [encl1_zero_eval hPR]; rfl⟩
  | [a], R, hPR => by
      refine ⟨[getL 0 0 R], fun i => by cases i with | zero => simpa [sh1M, getL] using hPR 0 | succ k => simp [sh1M, getL, iqMem_zero], fun z => ?_⟩
      cases R with
      | nil => simp [evalR1, evalL, getL]
      | cons r t =>
          have ht : encl1 [] t := fun k => by simpa [getL] using hPR (k + 1)
          simp only [evalR1, evalL, id_eq, getL]; rw [show evalL id (rc + rw * z) t = 0 from encl1_zero_eval ht _]; ring
  | a :: b :: qs, R, hPR => by
      have htail : encl1 (b :: qs) R.tail := fun i => by
        have := hPR (i + 1); cases R with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
      obtain ⟨Rq, hRq, hev⟩ := sh1M_sound hc hw hcnn hwnn (b :: qs) R.tail htail
      let Rprod := addR1 (scR1 rc Rq) (0 :: scR1 rw Rq)
      have hprod : encl1 (add1 (sc1NN c (sh1M c w (b :: qs))) (iq0 :: sc1NN w (sh1M c w (b :: qs)))) Rprod :=
        encl1_add (encl1_scNN hc hcnn hRq) (enclL_cons iqMem_zero (encl1_scNN hw hwnn hRq))
      refine ⟨addR1 [getL 0 0 R] Rprod, ?_, fun z => ?_⟩
      · rw [sh1M_cons2]; unfold encl1 addR1
        exact enclL_headAddL iqMem iq0 0 iqAdd (· + ·) (fun _ _ _ _ => iqAdd_mem) zero_add add_zero (fun _ _ _ => iqMem_add_zero)
          (by simpa [getL] using hPR 0) hprod
      · rw [evalR1_add]
        have h1 : evalR1 z [getL 0 0 R] = getL 0 0 R := by simp [evalR1, evalL]
        have h2 : evalR1 z Rprod = (rc + rw * z) * evalR1 z Rq := by
          dsimp only [Rprod]; rw [evalR1_add, evalR1_sc]
          change rc * evalR1 z Rq + (0 + z * evalR1 z (scR1 rw Rq)) = _; rw [evalR1_sc]; ring
        rw [h1, h2, hev]
        cases R with | nil => simp [getL, evalR1, evalL] | cons r t => simp [getL, evalR1, evalL]

private theorem shift1_sound {c w : IQ} {rc rw : ℝ} (hc : iqMem c rc) (hw : iqMem w rw)
    (hcnn : 0 ≤ c.lo) (hwnn : 0 ≤ w.lo) (P : P1) (R : RP1) (hPR : encl1 P R) :
    ∃ R' : RP1, encl1 (shift1 c w P) R' ∧ ∀ z, evalR1 z R' = evalR1 (rc + rw * z) R := by
  unfold shift1
  split_ifs with hzw
  · have hw0 := iqIsZero_eq hzw; subst hw0
    have hrw0 : rw = 0 := by unfold iqMem iq0 at hw; simp at hw; linarith
    subst hrw0
    have hfold : ∀ (Ps : P1) (Rs : RP1), encl1 Ps Rs →
        iqMem (Ps.foldr (fun a acc => iqAdd a (iqMulNN acc c)) iq0) (evalR1 rc Rs) := by
      intro Ps; induction Ps with
      | nil => intro Rs hRs; simp [encl1_zero_eval hRs rc, iqMem_zero]
      | cons a ts ih =>
          intro Rs hRs
          have htail : encl1 ts Rs.tail := fun i => by
            have := hRs (i + 1); cases Rs with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
          have hih := ih Rs.tail htail
          have hsum := iqAdd_mem (by simpa [getL] using hRs 0) (iqMulNN_mem hih hc hcnn)
          cases Rs with
          | nil =>
              have : evalR1 rc ([] : RP1) = 0 := rfl
              simpa [getL, evalR1, evalL, this] using hsum
          | cons r rt =>
              simpa [getL, evalR1, evalL, mul_comm] using hsum
    have hv := hfold P R hPR
    dsimp only
    split_ifs with hzv
    · have hv0 := iqIsZero_eq hzv
      have hev0 : evalR1 rc R = 0 := by rw [hv0] at hv; unfold iqMem iq0 at hv; simp at hv; linarith
      refine ⟨[], encl1_nil, fun z => by simp only [zero_mul, add_zero]; rw [hev0]; rfl⟩
    · refine ⟨[evalR1 rc R], ?_, fun z => by simp [evalR1, evalL]⟩
      intro i; cases i with | zero => simpa [getL] using hv | succ k => simp [getL, iqMem_zero]
  · exact sh1M_sound hc hw hcnn hwnn P R hPR

private theorem sh2M_sound {c w : IQ} {rc rw : ℝ} (hc : iqMem c rc) (hw : iqMem w rw)
    (hcnn : 0 ≤ c.lo) (hwnn : 0 ≤ w.lo) :
    ∀ (P : P2) (R : RP2), encl2 P R →
      ∃ R' : RP2, encl2 (sh2M c w P) R' ∧ ∀ z5 z6, evalR2 z5 z6 R' = evalR2 (rc + rw * z5) z6 R
  | [], R, hPR => ⟨[], encl2_nil, fun _ z6 => by rw [encl2_zero_eval hPR]; rfl⟩
  | [a], R, hPR => by
      refine ⟨[getL [] 0 R], fun i => by cases i with | zero => simpa [sh2M, getL] using hPR 0 | succ k => simp [sh2M, getL, encl1_nil], fun z5 z6 => ?_⟩
      cases R with
      | nil => simp [evalR2, evalR1, evalL, getL]
      | cons r t =>
          have ht : encl2 [] t := fun k => by simpa [getL] using hPR (k + 1)
          simp only [evalR2, evalL, getL]; rw [show evalL (evalR1 z6) (rc + rw * z5) t = 0 from encl2_zero_eval ht _ z6]; ring
  | a :: b :: qs, R, hPR => by
      have htail : encl2 (b :: qs) R.tail := fun i => by
        have := hPR (i + 1); cases R with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
      obtain ⟨Rq, hRq, hev⟩ := sh2M_sound hc hw hcnn hwnn (b :: qs) R.tail htail
      let Rprod := addR2 (scR2 rc Rq) ([] :: scR2 rw Rq)
      have hprod : encl2 (add2 (sc2NN c (sh2M c w (b :: qs))) ([] :: sc2NN w (sh2M c w (b :: qs)))) Rprod :=
        encl2_add (encl2_scNN hc hcnn hRq) (enclL_cons encl1_nil (encl2_scNN hw hwnn hRq))
      refine ⟨addR2 [getL [] 0 R] Rprod, ?_, fun z5 z6 => ?_⟩
      · rw [sh2M_cons2]; unfold encl2 addR2
        exact enclL_headAddL encl1 [] [] add1 addR1 (fun _ _ _ _ => encl1_add) (fun _ => rfl) (fun x => by cases x <;> rfl)
          (fun _ _ _ => encl1_add_zero) (by simpa [getL] using hPR 0) hprod
      · rw [evalR2_add]
        have h1 : evalR2 z5 z6 [getL [] 0 R] = evalR1 z6 (getL [] 0 R) := by simp [evalR2, evalL]
        have h2 : evalR2 z5 z6 Rprod = (rc + rw * z5) * evalR2 z5 z6 Rq := by
          dsimp only [Rprod]; rw [evalR2_add, evalR2_sc]
          change rc * evalR2 z5 z6 Rq + (evalR1 z6 [] + z5 * evalR2 z5 z6 (scR2 rw Rq)) = _
          rw [evalR2_sc]; simp only [evalR1, evalL]; ring
        rw [h1, h2, hev]
        cases R with | nil => simp [getL, evalR2, evalR1, evalL] | cons r t => simp [getL, evalR2, evalL]

private theorem shift2_sound {c1 w1 c2 w2 : IQ} {rc1 rw1 rc2 rw2 : ℝ}
    (hc1 : iqMem c1 rc1) (hw1 : iqMem w1 rw1) (hc2 : iqMem c2 rc2) (hw2 : iqMem w2 rw2)
    (hc1nn : 0 ≤ c1.lo) (hw1nn : 0 ≤ w1.lo) (hc2nn : 0 ≤ c2.lo) (hw2nn : 0 ≤ w2.lo)
    (P : P2) (R : RP2) (hPR : encl2 P R) :
    ∃ R' : RP2, encl2 (shift2 c1 w1 c2 w2 P) R' ∧
      ∀ z5 z6, evalR2 z5 z6 R' = evalR2 (rc1 + rw1 * z5) (rc2 + rw2 * z6) R := by
  have hmap : ∀ (Ps : P2) (Rs : RP2), encl2 Ps Rs →
      ∃ Rs' : RP2, encl2 (Ps.map (shift1 c2 w2)) Rs' ∧ ∀ x5 z6, evalR2 x5 z6 Rs' = evalR2 x5 (rc2 + rw2 * z6) Rs := by
    intro Ps; induction Ps with
    | nil => intro Rs hRs; exact ⟨[], encl2_nil, fun x5 z6 => by rw [encl2_zero_eval hRs]; rfl⟩
    | cons a ts ih =>
        intro Rs hRs
        obtain ⟨Ra, hRa, hea⟩ := shift1_sound hc2 hw2 hc2nn hw2nn a (getL [] 0 Rs) (by simpa [getL] using hRs 0)
        have htail : encl2 ts Rs.tail := fun i => by
          have := hRs (i + 1); cases Rs with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
        obtain ⟨Rt, hRt, het⟩ := ih Rs.tail htail
        refine ⟨Ra :: Rt, enclL_cons hRa hRt, fun x5 z6 => ?_⟩
        simp only [evalR2, evalL] at hea het ⊢
        rw [hea, het]; cases Rs with | nil => simp [getL, evalR1, evalL] | cons _ _ => rfl
  obtain ⟨Rm, hRm, hm⟩ := hmap P R hPR
  unfold shift2; dsimp only
  split_ifs with hzw
  · have hw0 := iqIsZero_eq hzw; subst hw0
    have hrw0 : rw1 = 0 := by unfold iqMem iq0 at hw1; simp at hw1; linarith
    subst hrw0
    have hfold : ∀ (Ps : P2) (Rs : RP2), encl2 Ps Rs →
        ∃ Rf : RP1, encl1 (Ps.foldr (fun a acc => add1 a (sc1NN c1 acc)) []) Rf ∧
          ∀ z6, evalR1 z6 Rf = evalR2 rc1 z6 Rs := by
      intro Ps; induction Ps with
      | nil => intro Rs hRs; exact ⟨[], encl1_nil, fun z6 => by rw [encl2_zero_eval hRs]; rfl⟩
      | cons a ts ih =>
          intro Rs hRs
          have htail : encl2 ts Rs.tail := fun i => by
            have := hRs (i + 1); cases Rs with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
          obtain ⟨Rf, hRf, hef⟩ := ih Rs.tail htail
          refine ⟨addR1 (getL [] 0 Rs) (scR1 rc1 Rf), encl1_add (by simpa [getL] using hRs 0) (encl1_scNN hc1 hc1nn hRf), fun z6 => ?_⟩
          rw [evalR1_add, evalR1_sc, hef]; cases Rs with | nil => simp [getL, evalR2, evalR1, evalL] | cons _ _ => simp [getL, evalR2, evalL]
    obtain ⟨Rf, hRf, hef⟩ := hfold (P.map (shift1 c2 w2)) Rm hRm
    cases hf : (P.map (shift1 c2 w2)).foldr (fun a acc => add1 a (sc1NN c1 acc)) [] with
    | nil =>
        rw [hf] at hRf
        refine ⟨[], encl2_nil, fun z5 z6 => ?_⟩
        have h0 := encl1_zero_eval hRf z6; rw [hef, hm] at h0; simpa [evalR2, evalL] using h0.symm
    | cons u us =>
        rw [hf] at hRf
        refine ⟨[Rf], fun i => by cases i with | zero => simpa [getL] using hRf | succ k => simp [getL, encl1_nil], fun z5 z6 => ?_⟩
        simp only [evalR2, evalL, mul_zero, add_zero, zero_mul]; rw [hef, hm]; rfl
  · obtain ⟨R', hR', hev⟩ := sh2M_sound hc1 hw1 hc1nn hw1nn _ Rm hRm
    exact ⟨R', hR', fun z5 z6 => by rw [hev, hm]⟩

private theorem sh3M_sound {c w : IQ} {rc rw : ℝ} (hc : iqMem c rc) (hw : iqMem w rw)
    (hcnn : 0 ≤ c.lo) (hwnn : 0 ≤ w.lo) :
    ∀ (P : P3) (R : RP3), encl3 P R →
      ∃ R' : RP3, encl3 (sh3M c w P) R' ∧ ∀ z4 z5 z6, evalR3 z4 z5 z6 R' = evalR3 (rc + rw * z4) z5 z6 R
  | [], R, hPR => ⟨[], encl3_nil, fun _ z5 z6 => by rw [encl3_zero_eval hPR]; rfl⟩
  | [a], R, hPR => by
      refine ⟨[getL [] 0 R], fun i => by cases i with | zero => simpa [sh3M, getL] using hPR 0 | succ k => simp [sh3M, getL, encl2_nil], fun z4 z5 z6 => ?_⟩
      cases R with
      | nil => simp [evalR3, evalR2, evalL, getL]
      | cons r t =>
          have ht : encl3 [] t := fun k => by simpa [getL] using hPR (k + 1)
          simp only [evalR3, evalL, getL]; rw [show evalL (evalR2 z5 z6) (rc + rw * z4) t = 0 from encl3_zero_eval ht _ z5 z6]; ring
  | a :: b :: qs, R, hPR => by
      have htail : encl3 (b :: qs) R.tail := fun i => by
        have := hPR (i + 1); cases R with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
      obtain ⟨Rq, hRq, hev⟩ := sh3M_sound hc hw hcnn hwnn (b :: qs) R.tail htail
      let Rprod := addR3 (scR3 rc Rq) ([] :: scR3 rw Rq)
      have hprod : encl3 (add3 (sc3NN c (sh3M c w (b :: qs))) ([] :: sc3NN w (sh3M c w (b :: qs)))) Rprod :=
        encl3_add (encl3_scNN hc hcnn hRq) (enclL_cons encl2_nil (encl3_scNN hw hwnn hRq))
      refine ⟨addR3 [getL [] 0 R] Rprod, ?_, fun z4 z5 z6 => ?_⟩
      · rw [sh3M_cons2]; unfold encl3 addR3
        exact enclL_headAddL encl2 [] [] add2 addR2 (fun _ _ _ _ => encl2_add) (fun _ => rfl) (fun x => by cases x <;> rfl)
          (fun _ _ _ => encl2_add_zero) (by simpa [getL] using hPR 0) hprod
      · rw [evalR3_add]
        have h1 : evalR3 z4 z5 z6 [getL [] 0 R] = evalR2 z5 z6 (getL [] 0 R) := by simp [evalR3, evalL]
        have h2 : evalR3 z4 z5 z6 Rprod = (rc + rw * z4) * evalR3 z4 z5 z6 Rq := by
          dsimp only [Rprod]; rw [evalR3_add, evalR3_sc]
          change rc * evalR3 z4 z5 z6 Rq + (evalR2 z5 z6 [] + z4 * evalR3 z4 z5 z6 (scR3 rw Rq)) = _
          rw [evalR3_sc]; simp only [evalR2, evalL]; ring
        rw [h1, h2, hev]
        cases R with | nil => simp [getL, evalR3, evalR2, evalL] | cons r t => simp [getL, evalR3, evalL]

private theorem shift3_sound {c1 w1 c2 w2 c3 w3 : IQ} {rc1 rw1 rc2 rw2 rc3 rw3 : ℝ}
    (hc1 : iqMem c1 rc1) (hw1 : iqMem w1 rw1) (hc2 : iqMem c2 rc2) (hw2 : iqMem w2 rw2) (hc3 : iqMem c3 rc3) (hw3 : iqMem w3 rw3)
    (hc1nn : 0 ≤ c1.lo) (hw1nn : 0 ≤ w1.lo) (hc2nn : 0 ≤ c2.lo) (hw2nn : 0 ≤ w2.lo) (hc3nn : 0 ≤ c3.lo) (hw3nn : 0 ≤ w3.lo)
    (P : P3) (R : RP3) (hPR : encl3 P R) :
    ∃ R' : RP3, encl3 (shift3 c1 w1 c2 w2 c3 w3 P) R' ∧
      ∀ z4 z5 z6, evalR3 z4 z5 z6 R' = evalR3 (rc1 + rw1 * z4) (rc2 + rw2 * z5) (rc3 + rw3 * z6) R := by
  have hmap : ∀ (Ps : P3) (Rs : RP3), encl3 Ps Rs →
      ∃ Rs' : RP3, encl3 (Ps.map (shift2 c2 w2 c3 w3)) Rs' ∧ ∀ x4 z5 z6, evalR3 x4 z5 z6 Rs' = evalR3 x4 (rc2 + rw2 * z5) (rc3 + rw3 * z6) Rs := by
    intro Ps; induction Ps with
    | nil => intro Rs hRs; exact ⟨[], encl3_nil, fun x4 z5 z6 => by rw [encl3_zero_eval hRs]; rfl⟩
    | cons a ts ih =>
        intro Rs hRs
        obtain ⟨Ra, hRa, hea⟩ := shift2_sound hc2 hw2 hc3 hw3 hc2nn hw2nn hc3nn hw3nn a (getL [] 0 Rs) (by simpa [getL] using hRs 0)
        have htail : encl3 ts Rs.tail := fun i => by
          have := hRs (i + 1); cases Rs with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
        obtain ⟨Rt, hRt, het⟩ := ih Rs.tail htail
        refine ⟨Ra :: Rt, enclL_cons hRa hRt, fun x4 z5 z6 => ?_⟩
        simp only [evalR3, evalL] at hea het ⊢; rw [hea, het]; cases Rs with | nil => simp [getL, evalR2, evalL] | cons _ _ => rfl
  obtain ⟨Rm, hRm, hm⟩ := hmap P R hPR
  unfold shift3; dsimp only
  split_ifs with hzw
  · have hw0 := iqIsZero_eq hzw; subst hw0
    have hrw0 : rw1 = 0 := by unfold iqMem iq0 at hw1; simp at hw1; linarith
    subst hrw0
    have hfold : ∀ (Ps : P3) (Rs : RP3), encl3 Ps Rs →
        ∃ Rf : RP2, encl2 (Ps.foldr (fun a acc => add2 a (sc2NN c1 acc)) []) Rf ∧
          ∀ z5 z6, evalR2 z5 z6 Rf = evalR3 rc1 z5 z6 Rs := by
      intro Ps; induction Ps with
      | nil => intro Rs hRs; exact ⟨[], encl2_nil, fun z5 z6 => by rw [encl3_zero_eval hRs]; rfl⟩
      | cons a ts ih =>
          intro Rs hRs
          have htail : encl3 ts Rs.tail := fun i => by
            have := hRs (i + 1); cases Rs with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
          obtain ⟨Rf, hRf, hef⟩ := ih Rs.tail htail
          refine ⟨addR2 (getL [] 0 Rs) (scR2 rc1 Rf), encl2_add (by simpa [getL] using hRs 0) (encl2_scNN hc1 hc1nn hRf), fun z5 z6 => ?_⟩
          rw [evalR2_add, evalR2_sc, hef]; cases Rs with | nil => simp [getL, evalR3, evalR2, evalL] | cons _ _ => simp [getL, evalR3, evalL]
    obtain ⟨Rf, hRf, hef⟩ := hfold (P.map (shift2 c2 w2 c3 w3)) Rm hRm
    cases hf : (P.map (shift2 c2 w2 c3 w3)).foldr (fun a acc => add2 a (sc2NN c1 acc)) [] with
    | nil =>
        rw [hf] at hRf; refine ⟨[], encl3_nil, fun z4 z5 z6 => ?_⟩
        have h0 := encl2_zero_eval hRf z5 z6; rw [hef, hm] at h0; simpa [evalR3, evalL] using h0.symm
    | cons u us =>
        rw [hf] at hRf
        refine ⟨[Rf], fun i => by cases i with | zero => simpa [getL] using hRf | succ k => simp [getL, encl2_nil], fun z4 z5 z6 => ?_⟩
        simp only [evalR3, evalL, mul_zero, add_zero, zero_mul]; rw [hef, hm]; rfl
  · obtain ⟨R', hR', hev⟩ := sh3M_sound hc1 hw1 hc1nn hw1nn _ Rm hRm
    exact ⟨R', hR', fun z4 z5 z6 => by rw [hev, hm]⟩

private theorem sh4M_sound {c w : IQ} {rc rw : ℝ} (hc : iqMem c rc) (hw : iqMem w rw)
    (hcnn : 0 ≤ c.lo) (hwnn : 0 ≤ w.lo) :
    ∀ (P : P4) (R : RP4), encl4 P R →
      ∃ R' : RP4, encl4 (sh4M c w P) R' ∧ ∀ z3 z4 z5 z6, evalR4 z3 z4 z5 z6 R' = evalR4 (rc + rw * z3) z4 z5 z6 R
  | [], R, hPR => ⟨[], encl4_nil, fun _ z4 z5 z6 => by rw [encl4_zero_eval hPR]; rfl⟩
  | [a], R, hPR => by
      refine ⟨[getL [] 0 R], fun i => by cases i with | zero => simpa [sh4M, getL] using hPR 0 | succ k => simp [sh4M, getL, encl3_nil], fun z3 z4 z5 z6 => ?_⟩
      cases R with
      | nil => simp [evalR4, evalR3, evalL, getL]
      | cons r t =>
          have ht : encl4 [] t := fun k => by simpa [getL] using hPR (k + 1)
          simp only [evalR4, evalL, getL]; rw [show evalL (evalR3 z4 z5 z6) (rc + rw * z3) t = 0 from encl4_zero_eval ht _ z4 z5 z6]; ring
  | a :: b :: qs, R, hPR => by
      have htail : encl4 (b :: qs) R.tail := fun i => by
        have := hPR (i + 1); cases R with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
      obtain ⟨Rq, hRq, hev⟩ := sh4M_sound hc hw hcnn hwnn (b :: qs) R.tail htail
      let Rprod := addR4 (scR4 rc Rq) ([] :: scR4 rw Rq)
      have hprod : encl4 (add4 (sc4NN c (sh4M c w (b :: qs))) ([] :: sc4NN w (sh4M c w (b :: qs)))) Rprod :=
        encl4_add (encl4_scNN hc hcnn hRq) (enclL_cons encl3_nil (encl4_scNN hw hwnn hRq))
      refine ⟨addR4 [getL [] 0 R] Rprod, ?_, fun z3 z4 z5 z6 => ?_⟩
      · rw [sh4M_cons2]; unfold encl4 addR4
        exact enclL_headAddL encl3 [] [] add3 addR3 (fun _ _ _ _ => encl3_add) (fun _ => rfl) (fun x => by cases x <;> rfl)
          (fun _ _ _ => encl3_add_zero) (by simpa [getL] using hPR 0) hprod
      · rw [evalR4_add]
        have h1 : evalR4 z3 z4 z5 z6 [getL [] 0 R] = evalR3 z4 z5 z6 (getL [] 0 R) := by simp [evalR4, evalL]
        have h2 : evalR4 z3 z4 z5 z6 Rprod = (rc + rw * z3) * evalR4 z3 z4 z5 z6 Rq := by
          dsimp only [Rprod]; rw [evalR4_add, evalR4_sc]
          change rc * evalR4 z3 z4 z5 z6 Rq + (evalR3 z4 z5 z6 [] + z3 * evalR4 z3 z4 z5 z6 (scR4 rw Rq)) = _
          rw [evalR4_sc]; simp only [evalR3, evalL]; ring
        rw [h1, h2, hev]
        cases R with | nil => simp [getL, evalR4, evalR3, evalL] | cons r t => simp [getL, evalR4, evalL]

private theorem shift4_sound {c1 w1 c2 w2 c3 w3 c4 w4 : IQ} {rc1 rw1 rc2 rw2 rc3 rw3 rc4 rw4 : ℝ}
    (hc1 : iqMem c1 rc1) (hw1 : iqMem w1 rw1) (hc2 : iqMem c2 rc2) (hw2 : iqMem w2 rw2)
    (hc3 : iqMem c3 rc3) (hw3 : iqMem w3 rw3) (hc4 : iqMem c4 rc4) (hw4 : iqMem w4 rw4)
    (hc1nn : 0 ≤ c1.lo) (hw1nn : 0 ≤ w1.lo) (hc2nn : 0 ≤ c2.lo) (hw2nn : 0 ≤ w2.lo)
    (hc3nn : 0 ≤ c3.lo) (hw3nn : 0 ≤ w3.lo) (hc4nn : 0 ≤ c4.lo) (hw4nn : 0 ≤ w4.lo)
    (P : P4) (R : RP4) (hPR : encl4 P R) :
    ∃ R' : RP4, encl4 (shift4 c1 w1 c2 w2 c3 w3 c4 w4 P) R' ∧
      ∀ z3 z4 z5 z6, evalR4 z3 z4 z5 z6 R' = evalR4 (rc1 + rw1 * z3) (rc2 + rw2 * z4) (rc3 + rw3 * z5) (rc4 + rw4 * z6) R := by
  have hmap : ∀ (Ps : P4) (Rs : RP4), encl4 Ps Rs →
      ∃ Rs' : RP4, encl4 (Ps.map (shift3 c2 w2 c3 w3 c4 w4)) Rs' ∧ ∀ x3 z4 z5 z6, evalR4 x3 z4 z5 z6 Rs' = evalR4 x3 (rc2 + rw2 * z4) (rc3 + rw3 * z5) (rc4 + rw4 * z6) Rs := by
    intro Ps; induction Ps with
    | nil => intro Rs hRs; exact ⟨[], encl4_nil, fun x3 z4 z5 z6 => by rw [encl4_zero_eval hRs]; rfl⟩
    | cons a ts ih =>
        intro Rs hRs
        obtain ⟨Ra, hRa, hea⟩ := shift3_sound hc2 hw2 hc3 hw3 hc4 hw4 hc2nn hw2nn hc3nn hw3nn hc4nn hw4nn a (getL [] 0 Rs) (by simpa [getL] using hRs 0)
        have htail : encl4 ts Rs.tail := fun i => by
          have := hRs (i + 1); cases Rs with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
        obtain ⟨Rt, hRt, het⟩ := ih Rs.tail htail
        refine ⟨Ra :: Rt, enclL_cons hRa hRt, fun x3 z4 z5 z6 => ?_⟩
        simp only [evalR4, evalL] at hea het ⊢; rw [hea, het]; cases Rs with | nil => simp [getL, evalR3, evalL] | cons _ _ => rfl
  obtain ⟨Rm, hRm, hm⟩ := hmap P R hPR
  unfold shift4; dsimp only
  split_ifs with hzw
  · have hw0 := iqIsZero_eq hzw; subst hw0
    have hrw0 : rw1 = 0 := by unfold iqMem iq0 at hw1; simp at hw1; linarith
    subst hrw0
    have hfold : ∀ (Ps : P4) (Rs : RP4), encl4 Ps Rs →
        ∃ Rf : RP3, encl3 (Ps.foldr (fun a acc => add3 a (sc3NN c1 acc)) []) Rf ∧
          ∀ z4 z5 z6, evalR3 z4 z5 z6 Rf = evalR4 rc1 z4 z5 z6 Rs := by
      intro Ps; induction Ps with
      | nil => intro Rs hRs; exact ⟨[], encl3_nil, fun z4 z5 z6 => by rw [encl4_zero_eval hRs]; rfl⟩
      | cons a ts ih =>
          intro Rs hRs
          have htail : encl4 ts Rs.tail := fun i => by
            have := hRs (i + 1); cases Rs with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
          obtain ⟨Rf, hRf, hef⟩ := ih Rs.tail htail
          refine ⟨addR3 (getL [] 0 Rs) (scR3 rc1 Rf), encl3_add (by simpa [getL] using hRs 0) (encl3_scNN hc1 hc1nn hRf), fun z4 z5 z6 => ?_⟩
          rw [evalR3_add, evalR3_sc, hef]; cases Rs with | nil => simp [getL, evalR4, evalR3, evalL] | cons _ _ => simp [getL, evalR4, evalL]
    obtain ⟨Rf, hRf, hef⟩ := hfold (P.map (shift3 c2 w2 c3 w3 c4 w4)) Rm hRm
    cases hf : (P.map (shift3 c2 w2 c3 w3 c4 w4)).foldr (fun a acc => add3 a (sc3NN c1 acc)) [] with
    | nil =>
        rw [hf] at hRf; refine ⟨[], encl4_nil, fun z3 z4 z5 z6 => ?_⟩
        have h0 := encl3_zero_eval hRf z4 z5 z6; rw [hef, hm] at h0; simpa [evalR4, evalL] using h0.symm
    | cons u us =>
        rw [hf] at hRf
        refine ⟨[Rf], fun i => by cases i with | zero => simpa [getL] using hRf | succ k => simp [getL, encl3_nil], fun z3 z4 z5 z6 => ?_⟩
        simp only [evalR4, evalL, mul_zero, add_zero, zero_mul]; rw [hef, hm]; rfl
  · obtain ⟨R', hR', hev⟩ := sh4M_sound hc1 hw1 hc1nn hw1nn _ Rm hRm
    exact ⟨R', hR', fun z3 z4 z5 z6 => by rw [hev, hm]⟩

private theorem sh5M_sound {c w : IQ} {rc rw : ℝ} (hc : iqMem c rc) (hw : iqMem w rw)
    (hcnn : 0 ≤ c.lo) (hwnn : 0 ≤ w.lo) :
    ∀ (P : P5) (R : RP5), encl5 P R →
      ∃ R' : RP5, encl5 (sh5M c w P) R' ∧ ∀ z2 z3 z4 z5 z6, evalR5 z2 z3 z4 z5 z6 R' = evalR5 (rc + rw * z2) z3 z4 z5 z6 R
  | [], R, hPR => ⟨[], encl5_nil, fun _ z3 z4 z5 z6 => by rw [encl5_zero_eval hPR]; rfl⟩
  | [a], R, hPR => by
      refine ⟨[getL [] 0 R], fun i => by cases i with | zero => simpa [sh5M, getL] using hPR 0 | succ k => simp [sh5M, getL, encl4_nil], fun z2 z3 z4 z5 z6 => ?_⟩
      cases R with
      | nil => simp [evalR5, evalR4, evalL, getL]
      | cons r t =>
          have ht : encl5 [] t := fun k => by simpa [getL] using hPR (k + 1)
          simp only [evalR5, evalL, getL]; rw [show evalL (evalR4 z3 z4 z5 z6) (rc + rw * z2) t = 0 from encl5_zero_eval ht _ z3 z4 z5 z6]; ring
  | a :: b :: qs, R, hPR => by
      have htail : encl5 (b :: qs) R.tail := fun i => by
        have := hPR (i + 1); cases R with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
      obtain ⟨Rq, hRq, hev⟩ := sh5M_sound hc hw hcnn hwnn (b :: qs) R.tail htail
      let Rprod := addR5 (scR5 rc Rq) ([] :: scR5 rw Rq)
      have hprod : encl5 (add5 (sc5NN c (sh5M c w (b :: qs))) ([] :: sc5NN w (sh5M c w (b :: qs)))) Rprod :=
        encl5_add (encl5_scNN hc hcnn hRq) (enclL_cons encl4_nil (encl5_scNN hw hwnn hRq))
      refine ⟨addR5 [getL [] 0 R] Rprod, ?_, fun z2 z3 z4 z5 z6 => ?_⟩
      · rw [sh5M_cons2]; unfold encl5 addR5
        exact enclL_headAddL encl4 [] [] add4 addR4 (fun _ _ _ _ => encl4_add) (fun _ => rfl) (fun x => by cases x <;> rfl)
          (fun _ _ _ => encl4_add_zero) (by simpa [getL] using hPR 0) hprod
      · rw [evalR5_add]
        have h1 : evalR5 z2 z3 z4 z5 z6 [getL [] 0 R] = evalR4 z3 z4 z5 z6 (getL [] 0 R) := by simp [evalR5, evalL]
        have h2 : evalR5 z2 z3 z4 z5 z6 Rprod = (rc + rw * z2) * evalR5 z2 z3 z4 z5 z6 Rq := by
          dsimp only [Rprod]; rw [evalR5_add, evalR5_sc]
          change rc * evalR5 z2 z3 z4 z5 z6 Rq + (evalR4 z3 z4 z5 z6 [] + z2 * evalR5 z2 z3 z4 z5 z6 (scR5 rw Rq)) = _
          rw [evalR5_sc]; simp only [evalR4, evalL]; ring
        rw [h1, h2, hev]
        cases R with | nil => simp [getL, evalR5, evalR4, evalL] | cons r t => simp [getL, evalR5, evalL]

private theorem shift5_sound {c1 w1 c2 w2 c3 w3 c4 w4 c5 w5 : IQ} {rc1 rw1 rc2 rw2 rc3 rw3 rc4 rw4 rc5 rw5 : ℝ}
    (hc1 : iqMem c1 rc1) (hw1 : iqMem w1 rw1) (hc2 : iqMem c2 rc2) (hw2 : iqMem w2 rw2)
    (hc3 : iqMem c3 rc3) (hw3 : iqMem w3 rw3) (hc4 : iqMem c4 rc4) (hw4 : iqMem w4 rw4) (hc5 : iqMem c5 rc5) (hw5 : iqMem w5 rw5)
    (hc1nn : 0 ≤ c1.lo) (hw1nn : 0 ≤ w1.lo) (hc2nn : 0 ≤ c2.lo) (hw2nn : 0 ≤ w2.lo)
    (hc3nn : 0 ≤ c3.lo) (hw3nn : 0 ≤ w3.lo) (hc4nn : 0 ≤ c4.lo) (hw4nn : 0 ≤ w4.lo) (hc5nn : 0 ≤ c5.lo) (hw5nn : 0 ≤ w5.lo)
    (P : P5) (R : RP5) (hPR : encl5 P R) :
    ∃ R' : RP5, encl5 (shift5 c1 w1 c2 w2 c3 w3 c4 w4 c5 w5 P) R' ∧
      ∀ z2 z3 z4 z5 z6, evalR5 z2 z3 z4 z5 z6 R' = evalR5 (rc1 + rw1 * z2) (rc2 + rw2 * z3) (rc3 + rw3 * z4) (rc4 + rw4 * z5) (rc5 + rw5 * z6) R := by
  have hmap : ∀ (Ps : P5) (Rs : RP5), encl5 Ps Rs →
      ∃ Rs' : RP5, encl5 (Ps.map (shift4 c2 w2 c3 w3 c4 w4 c5 w5)) Rs' ∧ ∀ x2 z3 z4 z5 z6, evalR5 x2 z3 z4 z5 z6 Rs' = evalR5 x2 (rc2 + rw2 * z3) (rc3 + rw3 * z4) (rc4 + rw4 * z5) (rc5 + rw5 * z6) Rs := by
    intro Ps; induction Ps with
    | nil => intro Rs hRs; exact ⟨[], encl5_nil, fun x2 z3 z4 z5 z6 => by rw [encl5_zero_eval hRs]; rfl⟩
    | cons a ts ih =>
        intro Rs hRs
        obtain ⟨Ra, hRa, hea⟩ := shift4_sound hc2 hw2 hc3 hw3 hc4 hw4 hc5 hw5 hc2nn hw2nn hc3nn hw3nn hc4nn hw4nn hc5nn hw5nn a (getL [] 0 Rs) (by simpa [getL] using hRs 0)
        have htail : encl5 ts Rs.tail := fun i => by
          have := hRs (i + 1); cases Rs with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
        obtain ⟨Rt, hRt, het⟩ := ih Rs.tail htail
        refine ⟨Ra :: Rt, enclL_cons hRa hRt, fun x2 z3 z4 z5 z6 => ?_⟩
        simp only [evalR5, evalL] at hea het ⊢; rw [hea, het]; cases Rs with | nil => simp [getL, evalR4, evalL] | cons _ _ => rfl
  obtain ⟨Rm, hRm, hm⟩ := hmap P R hPR
  unfold shift5; dsimp only
  split_ifs with hzw
  · have hw0 := iqIsZero_eq hzw; subst hw0
    have hrw0 : rw1 = 0 := by unfold iqMem iq0 at hw1; simp at hw1; linarith
    subst hrw0
    have hfold : ∀ (Ps : P5) (Rs : RP5), encl5 Ps Rs →
        ∃ Rf : RP4, encl4 (Ps.foldr (fun a acc => add4 a (sc4NN c1 acc)) []) Rf ∧
          ∀ z3 z4 z5 z6, evalR4 z3 z4 z5 z6 Rf = evalR5 rc1 z3 z4 z5 z6 Rs := by
      intro Ps; induction Ps with
      | nil => intro Rs hRs; exact ⟨[], encl4_nil, fun z3 z4 z5 z6 => by rw [encl5_zero_eval hRs]; rfl⟩
      | cons a ts ih =>
          intro Rs hRs
          have htail : encl5 ts Rs.tail := fun i => by
            have := hRs (i + 1); cases Rs with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
          obtain ⟨Rf, hRf, hef⟩ := ih Rs.tail htail
          refine ⟨addR4 (getL [] 0 Rs) (scR4 rc1 Rf), encl4_add (by simpa [getL] using hRs 0) (encl4_scNN hc1 hc1nn hRf), fun z3 z4 z5 z6 => ?_⟩
          rw [evalR4_add, evalR4_sc, hef]; cases Rs with | nil => simp [getL, evalR5, evalR4, evalL] | cons _ _ => simp [getL, evalR5, evalL]
    obtain ⟨Rf, hRf, hef⟩ := hfold (P.map (shift4 c2 w2 c3 w3 c4 w4 c5 w5)) Rm hRm
    cases hf : (P.map (shift4 c2 w2 c3 w3 c4 w4 c5 w5)).foldr (fun a acc => add4 a (sc4NN c1 acc)) [] with
    | nil =>
        rw [hf] at hRf; refine ⟨[], encl5_nil, fun z2 z3 z4 z5 z6 => ?_⟩
        have h0 := encl4_zero_eval hRf z3 z4 z5 z6; rw [hef, hm] at h0; simpa [evalR5, evalL] using h0.symm
    | cons u us =>
        rw [hf] at hRf
        refine ⟨[Rf], fun i => by cases i with | zero => simpa [getL] using hRf | succ k => simp [getL, encl4_nil], fun z2 z3 z4 z5 z6 => ?_⟩
        simp only [evalR5, evalL, mul_zero, add_zero, zero_mul]; rw [hef, hm]; rfl
  · obtain ⟨R', hR', hev⟩ := sh5M_sound hc1 hw1 hc1nn hw1nn _ Rm hRm
    exact ⟨R', hR', fun z2 z3 z4 z5 z6 => by rw [hev, hm]⟩

private theorem encl6_map_sc5NN {s : IQ} {r : ℝ} (hs : iqMem s r) (hnn : 0 ≤ s.lo) {P : P6} {R : RP6} (hP : encl6 P R) :
    encl6 (P.map (sc5NN s)) (scR6 r R) := fun i => by
  unfold scR6; rw [getL_map [] [] (sc5NN s) rfl, getL_scRL [] (scR5 r) rfl]; exact encl5_scNN hs hnn (hP i)

private theorem sh6M_sound {c w : IQ} {rc rw : ℝ} (hc : iqMem c rc) (hw : iqMem w rw)
    (hcnn : 0 ≤ c.lo) (hwnn : 0 ≤ w.lo) :
    ∀ (P : P6) (R : RP6), encl6 P R →
      ∃ R' : RP6, encl6 (sh6M c w P) R' ∧ ∀ z1 z2 z3 z4 z5 z6, evalR6 z1 z2 z3 z4 z5 z6 R' = evalR6 (rc + rw * z1) z2 z3 z4 z5 z6 R
  | [], R, hPR => ⟨[], encl6_nil, fun _ z2 z3 z4 z5 z6 => by rw [encl6_zero_eval hPR]; rfl⟩
  | [a], R, hPR => by
      refine ⟨[getL [] 0 R], fun i => by cases i with | zero => simpa [sh6M, getL] using hPR 0 | succ k => simp [sh6M, getL, encl5_nil], fun z1 z2 z3 z4 z5 z6 => ?_⟩
      cases R with
      | nil => simp [evalR6, evalR5, evalL, getL]
      | cons r t =>
          have ht : encl6 [] t := fun k => by simpa [getL] using hPR (k + 1)
          simp only [evalR6, evalL, getL]; rw [show evalL (evalR5 z2 z3 z4 z5 z6) (rc + rw * z1) t = 0 from encl6_zero_eval ht _ z2 z3 z4 z5 z6]; ring
  | a :: b :: qs, R, hPR => by
      have htail : encl6 (b :: qs) R.tail := fun i => by
        have := hPR (i + 1); cases R with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
      obtain ⟨Rq, hRq, hev⟩ := sh6M_sound hc hw hcnn hwnn (b :: qs) R.tail htail
      let Rprod := addR6 (scR6 rc Rq) ([] :: scR6 rw Rq)
      have hprod : encl6 (add6 ((sh6M c w (b :: qs)).map (sc5NN c)) ([] :: ((sh6M c w (b :: qs)).map (sc5NN w)))) Rprod :=
        encl6_add (encl6_map_sc5NN hc hcnn hRq) (enclL_cons encl5_nil (encl6_map_sc5NN hw hwnn hRq))
      refine ⟨addR6 [getL [] 0 R] Rprod, ?_, fun z1 z2 z3 z4 z5 z6 => ?_⟩
      · rw [sh6M_cons2]; unfold encl6 addR6
        exact enclL_headAddL encl5 [] [] add5 addR5 (fun _ _ _ _ => encl5_add) (fun _ => rfl) (fun x => by cases x <;> rfl)
          (fun _ _ _ => encl5_add_zero) (by simpa [getL] using hPR 0) hprod
      · rw [evalR6_add]
        have h1 : evalR6 z1 z2 z3 z4 z5 z6 [getL [] 0 R] = evalR5 z2 z3 z4 z5 z6 (getL [] 0 R) := by simp [evalR6, evalL]
        have h2 : evalR6 z1 z2 z3 z4 z5 z6 Rprod = (rc + rw * z1) * evalR6 z1 z2 z3 z4 z5 z6 Rq := by
          dsimp only [Rprod]; rw [evalR6_add, evalR6_sc]
          change rc * evalR6 z1 z2 z3 z4 z5 z6 Rq + (evalR5 z2 z3 z4 z5 z6 [] + z1 * evalR6 z1 z2 z3 z4 z5 z6 (scR6 rw Rq)) = _
          rw [evalR6_sc]; simp only [evalR5, evalL]; ring
        rw [h1, h2, hev]
        cases R with | nil => simp [getL, evalR6, evalR5, evalL] | cons r t => simp [getL, evalR6, evalL]

private theorem shift6_sound
    {c0 w0 c1 w1 c2 w2 c3 w3 c4 w4 c5 w5 : IQ}
    {rc0 rw0 rc1 rw1 rc2 rw2 rc3 rw3 rc4 rw4 rc5 rw5 : ℝ}
    (hc0 : iqMem c0 rc0) (hw0 : iqMem w0 rw0) (hc1 : iqMem c1 rc1) (hw1 : iqMem w1 rw1)
    (hc2 : iqMem c2 rc2) (hw2 : iqMem w2 rw2) (hc3 : iqMem c3 rc3) (hw3 : iqMem w3 rw3)
    (hc4 : iqMem c4 rc4) (hw4 : iqMem w4 rw4) (hc5 : iqMem c5 rc5) (hw5 : iqMem w5 rw5)
    (hc0nn : 0 ≤ c0.lo) (hw0nn : 0 ≤ w0.lo) (hc1nn : 0 ≤ c1.lo) (hw1nn : 0 ≤ w1.lo)
    (hc2nn : 0 ≤ c2.lo) (hw2nn : 0 ≤ w2.lo) (hc3nn : 0 ≤ c3.lo) (hw3nn : 0 ≤ w3.lo)
    (hc4nn : 0 ≤ c4.lo) (hw4nn : 0 ≤ w4.lo) (hc5nn : 0 ≤ c5.lo) (hw5nn : 0 ≤ w5.lo)
    (P : P6) (R : RP6) (hPR : encl6 P R) :
    ∃ R' : RP6, encl6 (shift6 c0 w0 c1 w1 c2 w2 c3 w3 c4 w4 c5 w5 P) R' ∧
      ∀ z0 z1 z2 z3 z4 z5, evalR6 z0 z1 z2 z3 z4 z5 R' =
        evalR6 (rc0 + rw0 * z0) (rc1 + rw1 * z1) (rc2 + rw2 * z2) (rc3 + rw3 * z3) (rc4 + rw4 * z4) (rc5 + rw5 * z5) R := by
  have hmap : ∀ (Ps : P6) (Rs : RP6), encl6 Ps Rs →
      ∃ Rs' : RP6, encl6 (Ps.map (shift5 c1 w1 c2 w2 c3 w3 c4 w4 c5 w5)) Rs' ∧
        ∀ x0 z1 z2 z3 z4 z5, evalR6 x0 z1 z2 z3 z4 z5 Rs' = evalR6 x0 (rc1 + rw1 * z1) (rc2 + rw2 * z2) (rc3 + rw3 * z3) (rc4 + rw4 * z4) (rc5 + rw5 * z5) Rs := by
    intro Ps; induction Ps with
    | nil => intro Rs hRs; exact ⟨[], encl6_nil, fun x0 z1 z2 z3 z4 z5 => by rw [encl6_zero_eval hRs]; rfl⟩
    | cons a ts ih =>
        intro Rs hRs
        obtain ⟨Ra, hRa, hea⟩ := shift5_sound hc1 hw1 hc2 hw2 hc3 hw3 hc4 hw4 hc5 hw5 hc1nn hw1nn hc2nn hw2nn hc3nn hw3nn hc4nn hw4nn hc5nn hw5nn a (getL [] 0 Rs) (by simpa [getL] using hRs 0)
        have htail : encl6 ts Rs.tail := fun i => by
          have := hRs (i + 1); cases Rs with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
        obtain ⟨Rt, hRt, het⟩ := ih Rs.tail htail
        refine ⟨Ra :: Rt, enclL_cons hRa hRt, fun x0 z1 z2 z3 z4 z5 => ?_⟩
        simp only [evalR6, evalL] at hea het ⊢; rw [hea, het]; cases Rs with | nil => simp [getL, evalR5, evalL] | cons _ _ => rfl
  obtain ⟨Rm, hRm, hm⟩ := hmap P R hPR
  unfold shift6; dsimp only
  split_ifs with hzw
  · have hw0' := iqIsZero_eq hzw; subst hw0'
    have hrw0 : rw0 = 0 := by unfold iqMem iq0 at hw0; simp at hw0; linarith
    subst hrw0
    have hfold : ∀ (Ps : P6) (Rs : RP6), encl6 Ps Rs →
        ∃ Rf : RP5, encl5 (Ps.foldr (fun a acc => add5 a (sc5NN c0 acc)) []) Rf ∧
          ∀ z1 z2 z3 z4 z5, evalR5 z1 z2 z3 z4 z5 Rf = evalR6 rc0 z1 z2 z3 z4 z5 Rs := by
      intro Ps; induction Ps with
      | nil => intro Rs hRs; exact ⟨[], encl5_nil, fun z1 z2 z3 z4 z5 => by rw [encl6_zero_eval hRs]; rfl⟩
      | cons a ts ih =>
          intro Rs hRs
          have htail : encl6 ts Rs.tail := fun i => by
            have := hRs (i + 1); cases Rs with | nil => simpa [getL] using this | cons _ _ => simpa [getL] using this
          obtain ⟨Rf, hRf, hef⟩ := ih Rs.tail htail
          refine ⟨addR5 (getL [] 0 Rs) (scR5 rc0 Rf), encl5_add (by simpa [getL] using hRs 0) (encl5_scNN hc0 hc0nn hRf), fun z1 z2 z3 z4 z5 => ?_⟩
          rw [evalR5_add, evalR5_sc, hef]; cases Rs with | nil => simp [getL, evalR6, evalR5, evalL] | cons _ _ => simp [getL, evalR6, evalL]
    obtain ⟨Rf, hRf, hef⟩ := hfold (P.map (shift5 c1 w1 c2 w2 c3 w3 c4 w4 c5 w5)) Rm hRm
    cases hf : (P.map (shift5 c1 w1 c2 w2 c3 w3 c4 w4 c5 w5)).foldr (fun a acc => add5 a (sc5NN c0 acc)) [] with
    | nil =>
        rw [hf] at hRf; refine ⟨[], encl6_nil, fun z0 z1 z2 z3 z4 z5 => ?_⟩
        have h0 := encl5_zero_eval hRf z1 z2 z3 z4 z5; rw [hef, hm] at h0; simpa [evalR6, evalL] using h0.symm
    | cons u us =>
        rw [hf] at hRf
        refine ⟨[Rf], fun i => by cases i with | zero => simpa [getL] using hRf | succ k => simp [getL, encl5_nil], fun z0 z1 z2 z3 z4 z5 => ?_⟩
        simp only [evalR6, evalL, mul_zero, add_zero, zero_mul]; rw [hef, hm]; rfl
  · obtain ⟨R', hR', hev⟩ := sh6M_sound hc0 hw0 hc0nn hw0nn _ Rm hRm
    exact ⟨R', hR', fun z0 z1 z2 z3 z4 z5 => by rw [hev, hm]⟩

/-! ## 4. Order-0 Even-Power & Order-2 Gershgorin `QuadCert` Soundness on `z ∈ [-1, 1]^6` -/

private theorem errTerm_nonneg (ev : Bool) (v : IQ) : (0 : Int) ≤ errTerm ev v := by
  unfold errTerm iqAbs; split_ifs <;> omega

private theorem errTerm_sound {v : IQ} {r m : ℝ} (hv : iqMem v r)
    (hm_abs : |m| ≤ 1) {ev : Bool} (hm_ev : ev = true → 0 ≤ m) :
    -(errTerm ev v : ℝ) / (pS32 : ℝ) ≤ r * m := by
  have hp := pS32_pos
  cases ev with
  | true =>
      have hm0 : 0 ≤ m := hm_ev rfl
      have hm1 : m ≤ 1 := (abs_le.mp hm_abs).2
      unfold errTerm; simp only [↓reduceIte]
      split_ifs with hlt
      · have hlo : (v.lo : ℝ) / (pS32 : ℝ) ≤ r := hv.1
        have hneg : (v.lo : ℝ) / (pS32 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt hlt) (le_of_lt hp)
        push_cast; rw [neg_neg]
        calc (v.lo : ℝ) / (pS32 : ℝ) ≤ ((v.lo : ℝ) / (pS32 : ℝ)) * m := by nlinarith
          _ ≤ r * m := mul_le_mul_of_nonneg_right hlo hm0
      · have hlo : 0 ≤ (v.lo : ℝ) / (pS32 : ℝ) := div_nonneg (by exact_mod_cast (le_of_not_gt hlt)) (le_of_lt hp)
        simp; exact mul_nonneg (le_trans hlo hv.1) hm0
  | false =>
      unfold errTerm; simp only [Bool.false_eq_true, ↓reduceIte]
      have ha := iqAbs_mem hv
      have hrm : |r * m| ≤ (iqAbs v : ℝ) / (pS32 : ℝ) := by
        rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left hm_abs (abs_nonneg r)) (by simpa using ha)
      have := (abs_le.mp hrm).1
      rw [neg_div]; linarith

-- Helper: `evalL` equals sum over `i < xs.length` of `ev (getL z i xs) * x^i`
private theorem evalL_eq_sum_range {α} (ev : α → ℝ) (z : α) (x : ℝ) :
    ∀ (xs : List α), evalL ev x xs = ∑ i ∈ Finset.range xs.length, ev (getL z i xs) * x ^ i
  | [] => by simp [evalL]
  | a :: xs => by
      simp only [evalL, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one, getL]
      rw [evalL_eq_sum_range ev z x xs, Finset.mul_sum, add_comm]
      congr 1; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring

-- Helper: `sumErrL` equals sum over `i < xs.length`
private theorem sumErrL_eq_sum_range {α} (go : Nat → Bool → α → Int) (z : α) (d : Nat) (ev : Bool) :
    ∀ (k : Nat) (xs : List α),
      sumErrL go d ev k xs = ∑ i ∈ Finset.range xs.length, go (d + (k + i)) (ev && (k + i) % 2 == 0) (getL z i xs)
  | _, [] => by simp [sumErrL]
  | k, a :: xs => by
      simp only [sumErrL, List.length_cons, Finset.sum_range_succ', Nat.add_zero, getL]
      rw [sumErrL_eq_sum_range go z d ev (k + 1) xs, add_comm]
      congr 1; refine Finset.sum_congr rfl fun i _ => by
        have h1 : k + 1 + i = k + (i + 1) := by omega
        rw [h1]

private theorem pow_abs_le_one {z : ℝ} (hz : |z| ≤ 1) (n : Nat) : |z ^ n| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg z) hz

private theorem pow_nonneg_of_even (z : ℝ) {n : Nat} (hn : (n % 2 == 0) = true) : 0 ≤ z ^ n := by
  simp only [beq_iff_eq] at hn
  have hev : Even n := Nat.even_iff.mpr hn
  rcases hev with ⟨k, rfl⟩
  rw [show k + k = 2 * k by omega, pow_mul]; positivity

-- Recursive degree-filtered evaluation `evalLMD` mirroring `sumErrL`
private noncomputable def evalLMD {α} (ev : Nat → α → ℝ) (d : Nat) (z : ℝ) : Nat → List α → ℝ
  | _, [] => 0
  | k, a :: xs => ev (d + k) a * z ^ k + evalLMD ev d z (k + 1) xs

private theorem evalLMD_zero {α} (ev : α → ℝ) (z : ℝ) :
    ∀ (k : Nat) (xs : List α), evalLMD (fun _ a => ev a) 0 z k xs = z ^ k * evalL ev z xs
  | k, [] => by simp [evalLMD, evalL]
  | k, a :: xs => by
      simp only [evalLMD, evalL, evalLMD_zero ev z (k + 1) xs, pow_succ]; ring

private theorem evalLMD_add {α} (ev1 ev2 : Nat → α → ℝ) (d : Nat) (z : ℝ) :
    ∀ (k : Nat) (xs : List α),
      evalLMD (fun n a => ev1 n a + ev2 n a) d z k xs =
        evalLMD ev1 d z k xs + evalLMD ev2 d z k xs
  | _, [] => by simp [evalLMD]
  | k, a :: xs => by simp only [evalLMD, evalLMD_add ev1 ev2 d z (k + 1) xs]; ring

private theorem evalLMD_of_zero {α} (ev : Nat → α → ℝ) (d : Nat) (z : ℝ) :
    ∀ (k : Nat) (xs : List α), (∀ n a, d + k ≤ n → ev n a = 0) → evalLMD ev d z k xs = 0
  | _, [], _ => rfl
  | k, a :: xs, h => by
      simp only [evalLMD, h (d + k) a (le_refl _), zero_mul, zero_add]
      exact evalLMD_of_zero ev d z (k + 1) xs (fun n b hn => h n b (by omega))

private theorem evalLMD_bound {α β} (e : α → β → Prop) (zA : α) (zB : β)
    (goE : Nat → Bool → α → Int) (goR : Nat → β → ℝ) (z : ℝ) (hz : |z| ≤ 1)
    (hstep : ∀ d (ev : Bool) a b (m : ℝ), e a b → |m| ≤ 1 → (ev = true → 0 ≤ m) →
      -(goE d ev a : ℝ) / (pS32 : ℝ) ≤ goR d b * m)
    (hstep0 : ∀ d b, e zA b → goR d b = 0)
    (hz0 : e zA zB) :
    ∀ (d : Nat) (ev : Bool) (k : Nat) (m : ℝ) (_hm : |m| ≤ 1) (_hme : ev = true → 0 ≤ m)
      (P : List α) (R : List β), (∀ i, e (getL zA i P) (getL zB i R)) →
      -(sumErrL goE d ev k P : ℝ) / (pS32 : ℝ) ≤ evalLMD goR d z k R * m := by
  intro d ev k m hm hme P
  induction P generalizing k m with
  | nil =>
      intro R hPR
      have hR0 : ∀ (k' : Nat) (L : List β), (∀ i, e zA (getL zB i L)) → evalLMD goR d z k' L = 0 := by
        intro k' L; induction L generalizing k' with
        | nil => intro _; rfl
        | cons b bs ih =>
            intro h; simp only [evalLMD]
            rw [hstep0 (d + k') b (by simpa [getL] using h 0), zero_mul, zero_add]
            exact ih (k' + 1) (fun i => by simpa [getL] using h (i + 1))
      simp only [sumErrL, Int.cast_zero, neg_zero, zero_div]
      rw [hR0 k R (fun i => by simpa [getL] using hPR i), zero_mul]
  | cons a Ps ih =>
      intro R hPR
      have hmz_abs : |m * z ^ k| ≤ 1 := by
        rw [abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_left (pow_abs_le_one hz k) (abs_nonneg m)) (by simpa using hm)
      have hmz_ev : (ev && k % 2 == 0) = true → 0 ≤ m * z ^ k := fun h => by
        simp only [Bool.and_eq_true] at h
        exact mul_nonneg (hme h.1) (pow_nonneg_of_even z h.2)
      cases R with
      | nil =>
          have h0 := hstep (d + k) (ev && k % 2 == 0) a zB (m * z ^ k)
            (by simpa [getL] using hPR 0) hmz_abs hmz_ev
          rw [hstep0 (d + k) zB hz0, zero_mul] at h0
          have htail := ih (k + 1) m hm hme [] (fun i => by simpa [getL] using hPR (i + 1))
          simp only [sumErrL, evalLMD, zero_mul] at htail ⊢
          push_cast; rw [neg_add, add_div]; linarith
      | cons b Rs =>
          have h0 := hstep (d + k) (ev && k % 2 == 0) a b (m * z ^ k)
            (by simpa [getL] using hPR 0) hmz_abs hmz_ev
          have htail := ih (k + 1) m hm hme Rs (fun i => by simpa [getL] using hPR (i + 1))
          simp only [sumErrL, evalLMD] at htail ⊢
          push_cast; rw [neg_add, add_div]
          have hmul : goR (d + k) b * (m * z ^ k) + evalLMD goR d z (k + 1) Rs * m =
              (goR (d + k) b * z ^ k + evalLMD goR d z (k + 1) Rs) * m := by ring
          linarith

-- Degree-filtered 6-variable evaluations: `evalMD6` (deg ≥ minDeg) and `evalLt6` (deg < minDeg)
private noncomputable def evalMD0 (minDeg : Nat) (d : Nat) (r : ℝ) : ℝ :=
  if d < minDeg then 0 else r
private noncomputable def evalMD1 (minDeg : Nat) (z5 : ℝ) (d : Nat) (R : RP1) : ℝ :=
  evalLMD (evalMD0 minDeg) d z5 0 R
private noncomputable def evalMD2 (minDeg : Nat) (z4 z5 : ℝ) (d : Nat) (R : RP2) : ℝ :=
  evalLMD (evalMD1 minDeg z5) d z4 0 R
private noncomputable def evalMD3 (minDeg : Nat) (z3 z4 z5 : ℝ) (d : Nat) (R : RP3) : ℝ :=
  evalLMD (evalMD2 minDeg z4 z5) d z3 0 R
private noncomputable def evalMD4 (minDeg : Nat) (z2 z3 z4 z5 : ℝ) (d : Nat) (R : RP4) : ℝ :=
  evalLMD (evalMD3 minDeg z3 z4 z5) d z2 0 R
private noncomputable def evalMD5 (minDeg : Nat) (z1 z2 z3 z4 z5 : ℝ) (d : Nat) (R : RP5) : ℝ :=
  evalLMD (evalMD4 minDeg z2 z3 z4 z5) d z1 0 R
private noncomputable def evalMD6 (minDeg : Nat) (z0 z1 z2 z3 z4 z5 : ℝ) (R : RP6) : ℝ :=
  evalLMD (evalMD5 minDeg z1 z2 z3 z4 z5) 0 z0 0 R

private noncomputable def evalLt0 (minDeg : Nat) (d : Nat) (r : ℝ) : ℝ :=
  if d < minDeg then r else 0
private noncomputable def evalLt1 (minDeg : Nat) (z5 : ℝ) (d : Nat) (R : RP1) : ℝ :=
  evalLMD (evalLt0 minDeg) d z5 0 R
private noncomputable def evalLt2 (minDeg : Nat) (z4 z5 : ℝ) (d : Nat) (R : RP2) : ℝ :=
  evalLMD (evalLt1 minDeg z5) d z4 0 R
private noncomputable def evalLt3 (minDeg : Nat) (z3 z4 z5 : ℝ) (d : Nat) (R : RP3) : ℝ :=
  evalLMD (evalLt2 minDeg z4 z5) d z3 0 R
private noncomputable def evalLt4 (minDeg : Nat) (z2 z3 z4 z5 : ℝ) (d : Nat) (R : RP4) : ℝ :=
  evalLMD (evalLt3 minDeg z3 z4 z5) d z2 0 R
private noncomputable def evalLt5 (minDeg : Nat) (z1 z2 z3 z4 z5 : ℝ) (d : Nat) (R : RP5) : ℝ :=
  evalLMD (evalLt4 minDeg z2 z3 z4 z5) d z1 0 R
private noncomputable def evalLt6 (minDeg : Nat) (z0 z1 z2 z3 z4 z5 : ℝ) (R : RP6) : ℝ :=
  evalLMD (evalLt5 minDeg z1 z2 z3 z4 z5) 0 z0 0 R

private theorem evalLMD_congr_ev {α} {ev1 ev2 : Nat → α → ℝ} (h : ∀ n a, ev1 n a = ev2 n a)
    (d : Nat) (z : ℝ) : ∀ (k : Nat) (xs : List α), evalLMD ev1 d z k xs = evalLMD ev2 d z k xs
  | _, [] => rfl
  | k, a :: xs => by simp only [evalLMD, h, evalLMD_congr_ev h d z (k + 1) xs]

private theorem evalLMD_const_ev {α} (ev : α → ℝ) (d : Nat) (z : ℝ) :
    ∀ (k : Nat) (xs : List α), evalLMD (fun _ a => ev a) d z k xs = z ^ k * evalL ev z xs
  | k, [] => by simp [evalLMD, evalL]
  | k, a :: xs => by simp only [evalLMD, evalL, evalLMD_const_ev ev d z (k + 1) xs, pow_succ]; ring

private theorem evalLt_add_MD1 (minDeg : Nat) (z5 : ℝ) (d : Nat) (R : RP1) :
    evalLt1 minDeg z5 d R + evalMD1 minDeg z5 d R = evalR1 z5 R := by
  unfold evalLt1 evalMD1
  rw [← evalLMD_add]
  have hc : ∀ n (a : ℝ), evalLt0 minDeg n a + evalMD0 minDeg n a = id a := fun n a => by
    unfold evalLt0 evalMD0; split_ifs <;> simp
  rw [evalLMD_congr_ev hc, evalLMD_const_ev, pow_zero, one_mul]; rfl

private theorem evalLt_add_MD2 (minDeg : Nat) (z4 z5 : ℝ) (d : Nat) (R : RP2) :
    evalLt2 minDeg z4 z5 d R + evalMD2 minDeg z4 z5 d R = evalR2 z4 z5 R := by
  unfold evalLt2 evalMD2
  rw [← evalLMD_add, evalLMD_congr_ev (fun n a => evalLt_add_MD1 minDeg z5 n a),
      evalLMD_const_ev, pow_zero, one_mul]; rfl

private theorem evalLt_add_MD3 (minDeg : Nat) (z3 z4 z5 : ℝ) (d : Nat) (R : RP3) :
    evalLt3 minDeg z3 z4 z5 d R + evalMD3 minDeg z3 z4 z5 d R = evalR3 z3 z4 z5 R := by
  unfold evalLt3 evalMD3
  rw [← evalLMD_add, evalLMD_congr_ev (fun n a => evalLt_add_MD2 minDeg z4 z5 n a),
      evalLMD_const_ev, pow_zero, one_mul]; rfl

private theorem evalLt_add_MD4 (minDeg : Nat) (z2 z3 z4 z5 : ℝ) (d : Nat) (R : RP4) :
    evalLt4 minDeg z2 z3 z4 z5 d R + evalMD4 minDeg z2 z3 z4 z5 d R = evalR4 z2 z3 z4 z5 R := by
  unfold evalLt4 evalMD4
  rw [← evalLMD_add, evalLMD_congr_ev (fun n a => evalLt_add_MD3 minDeg z3 z4 z5 n a),
      evalLMD_const_ev, pow_zero, one_mul]; rfl

private theorem evalLt_add_MD5 (minDeg : Nat) (z1 z2 z3 z4 z5 : ℝ) (d : Nat) (R : RP5) :
    evalLt5 minDeg z1 z2 z3 z4 z5 d R + evalMD5 minDeg z1 z2 z3 z4 z5 d R = evalR5 z1 z2 z3 z4 z5 R := by
  unfold evalLt5 evalMD5
  rw [← evalLMD_add, evalLMD_congr_ev (fun n a => evalLt_add_MD4 minDeg z2 z3 z4 z5 n a),
      evalLMD_const_ev, pow_zero, one_mul]; rfl

private theorem evalLt_add_MD6 (minDeg : Nat) (z0 z1 z2 z3 z4 z5 : ℝ) (R : RP6) :
    evalLt6 minDeg z0 z1 z2 z3 z4 z5 R + evalMD6 minDeg z0 z1 z2 z3 z4 z5 R = evalR6 z0 z1 z2 z3 z4 z5 R := by
  unfold evalLt6 evalMD6
  rw [← evalLMD_add, evalLMD_congr_ev (fun n a => evalLt_add_MD5 minDeg z1 z2 z3 z4 z5 n a),
      evalLMD_const_ev, pow_zero, one_mul]; rfl

private theorem evalMD0_zero (minDeg d : Nat) {r : ℝ} (h : iqMem iq0 r) : evalMD0 minDeg d r = 0 := by
  have hr : r = 0 := by unfold iqMem iq0 at h; simp at h; linarith
  subst hr; unfold evalMD0; split_ifs <;> rfl

private theorem evalMD1_zero (minDeg : Nat) (z5 : ℝ) (d : Nat) {R : RP1} (h : encl1 [] R) :
    evalMD1 minDeg z5 d R = 0 := by
  have hgo : ∀ (k : Nat) (L : RP1), encl1 [] L → evalLMD (evalMD0 minDeg) d z5 k L = 0 := by
    intro k L; induction L generalizing k with
    | nil => intro _; rfl
    | cons a t ih =>
        intro hL; simp only [evalLMD]
        rw [evalMD0_zero minDeg (d + k) (by simpa [getL] using hL 0), zero_mul, zero_add]
        exact ih (k + 1) (fun i => by simpa [getL] using hL (i + 1))
  exact hgo 0 R h

private theorem evalMD2_zero (minDeg : Nat) (z4 z5 : ℝ) (d : Nat) {R : RP2} (h : encl2 [] R) :
    evalMD2 minDeg z4 z5 d R = 0 := by
  have hgo : ∀ (k : Nat) (L : RP2), encl2 [] L → evalLMD (evalMD1 minDeg z5) d z4 k L = 0 := by
    intro k L; induction L generalizing k with
    | nil => intro _; rfl
    | cons a t ih =>
        intro hL; simp only [evalLMD]
        rw [evalMD1_zero minDeg z5 (d + k) (by simpa [getL] using hL 0), zero_mul, zero_add]
        exact ih (k + 1) (fun i => by simpa [getL] using hL (i + 1))
  exact hgo 0 R h

private theorem evalMD3_zero (minDeg : Nat) (z3 z4 z5 : ℝ) (d : Nat) {R : RP3} (h : encl3 [] R) :
    evalMD3 minDeg z3 z4 z5 d R = 0 := by
  have hgo : ∀ (k : Nat) (L : RP3), encl3 [] L → evalLMD (evalMD2 minDeg z4 z5) d z3 k L = 0 := by
    intro k L; induction L generalizing k with
    | nil => intro _; rfl
    | cons a t ih =>
        intro hL; simp only [evalLMD]
        rw [evalMD2_zero minDeg z4 z5 (d + k) (by simpa [getL] using hL 0), zero_mul, zero_add]
        exact ih (k + 1) (fun i => by simpa [getL] using hL (i + 1))
  exact hgo 0 R h

private theorem evalMD4_zero (minDeg : Nat) (z2 z3 z4 z5 : ℝ) (d : Nat) {R : RP4} (h : encl4 [] R) :
    evalMD4 minDeg z2 z3 z4 z5 d R = 0 := by
  have hgo : ∀ (k : Nat) (L : RP4), encl4 [] L → evalLMD (evalMD3 minDeg z3 z4 z5) d z2 k L = 0 := by
    intro k L; induction L generalizing k with
    | nil => intro _; rfl
    | cons a t ih =>
        intro hL; simp only [evalLMD]
        rw [evalMD3_zero minDeg z3 z4 z5 (d + k) (by simpa [getL] using hL 0), zero_mul, zero_add]
        exact ih (k + 1) (fun i => by simpa [getL] using hL (i + 1))
  exact hgo 0 R h

private theorem evalMD5_zero (minDeg : Nat) (z1 z2 z3 z4 z5 : ℝ) (d : Nat) {R : RP5} (h : encl5 [] R) :
    evalMD5 minDeg z1 z2 z3 z4 z5 d R = 0 := by
  have hgo : ∀ (k : Nat) (L : RP5), encl5 [] L → evalLMD (evalMD4 minDeg z2 z3 z4 z5) d z1 k L = 0 := by
    intro k L; induction L generalizing k with
    | nil => intro _; rfl
    | cons a t ih =>
        intro hL; simp only [evalLMD]
        rw [evalMD4_zero minDeg z2 z3 z4 z5 (d + k) (by simpa [getL] using hL 0), zero_mul, zero_add]
        exact ih (k + 1) (fun i => by simpa [getL] using hL (i + 1))
  exact hgo 0 R h

private theorem sumErrMinDeg_sound (minDeg : Nat) {P : P6} {R : RP6} (hPR : encl6 P R)
    {z0 z1 z2 z3 z4 z5 : ℝ} (hz0 : |z0| ≤ 1) (hz1 : |z1| ≤ 1) (hz2 : |z2| ≤ 1)
    (hz3 : |z3| ≤ 1) (hz4 : |z4| ≤ 1) (hz5 : |z5| ≤ 1) :
    -(sumErrMinDeg minDeg P : ℝ) / (pS32 : ℝ) ≤ evalMD6 minDeg z0 z1 z2 z3 z4 z5 R := by
  let e0 (deg : Nat) (ev : Bool) (v : IQ) : Int := if deg < minDeg then 0 else errTerm ev v
  let e1 (d : Nat) (ev : Bool) := sumErrL e0 d ev 0
  let e2 (d : Nat) (ev : Bool) := sumErrL e1 d ev 0
  let e3 (d : Nat) (ev : Bool) := sumErrL e2 d ev 0
  let e4 (d : Nat) (ev : Bool) := sumErrL e3 d ev 0
  let e5 (d : Nat) (ev : Bool) := sumErrL e4 d ev 0
  have h0 : ∀ d ev a b m, iqMem a b → |m| ≤ 1 → (ev = true → 0 ≤ m) →
      -(e0 d ev a : ℝ) / (pS32 : ℝ) ≤ evalMD0 minDeg d b * m := by
    intro d ev a b m hab hm hme
    dsimp only [e0, evalMD0]
    split_ifs with hlt
    · simp
    · exact errTerm_sound hab hm hme
  have h1 : ∀ d ev a b m, encl1 a b → |m| ≤ 1 → (ev = true → 0 ≤ m) →
      -(e1 d ev a : ℝ) / (pS32 : ℝ) ≤ evalMD1 minDeg z5 d b * m :=
    fun d ev a b m hab hm hme =>
      evalLMD_bound iqMem iq0 0 e0 (evalMD0 minDeg) z5 hz5 h0 (fun n _ hr => evalMD0_zero minDeg n hr) iqMem_zero d ev 0 m hm hme a b hab
  have h2 : ∀ d ev a b m, encl2 a b → |m| ≤ 1 → (ev = true → 0 ≤ m) →
      -(e2 d ev a : ℝ) / (pS32 : ℝ) ≤ evalMD2 minDeg z4 z5 d b * m :=
    fun d ev a b m hab hm hme =>
      evalLMD_bound encl1 [] [] e1 (evalMD1 minDeg z5) z4 hz4 h1 (fun n _ hr => evalMD1_zero minDeg z5 n hr) encl1_nil d ev 0 m hm hme a b hab
  have h3 : ∀ d ev a b m, encl3 a b → |m| ≤ 1 → (ev = true → 0 ≤ m) →
      -(e3 d ev a : ℝ) / (pS32 : ℝ) ≤ evalMD3 minDeg z3 z4 z5 d b * m :=
    fun d ev a b m hab hm hme =>
      evalLMD_bound encl2 [] [] e2 (evalMD2 minDeg z4 z5) z3 hz3 h2 (fun n _ hr => evalMD2_zero minDeg z4 z5 n hr) encl2_nil d ev 0 m hm hme a b hab
  have h4 : ∀ d ev a b m, encl4 a b → |m| ≤ 1 → (ev = true → 0 ≤ m) →
      -(e4 d ev a : ℝ) / (pS32 : ℝ) ≤ evalMD4 minDeg z2 z3 z4 z5 d b * m :=
    fun d ev a b m hab hm hme =>
      evalLMD_bound encl3 [] [] e3 (evalMD3 minDeg z3 z4 z5) z2 hz2 h3 (fun n _ hr => evalMD3_zero minDeg z3 z4 z5 n hr) encl3_nil d ev 0 m hm hme a b hab
  have h5 : ∀ d ev a b m, encl5 a b → |m| ≤ 1 → (ev = true → 0 ≤ m) →
      -(e5 d ev a : ℝ) / (pS32 : ℝ) ≤ evalMD5 minDeg z1 z2 z3 z4 z5 d b * m :=
    fun d ev a b m hab hm hme =>
      evalLMD_bound encl4 [] [] e4 (evalMD4 minDeg z2 z3 z4 z5) z1 hz1 h4 (fun n _ hr => evalMD4_zero minDeg z2 z3 z4 z5 n hr) encl4_nil d ev 0 m hm hme a b hab
  have h6 := evalLMD_bound encl5 [] [] e5 (evalMD5 minDeg z1 z2 z3 z4 z5) z0 hz0 h5
    (fun n _ hr => evalMD5_zero minDeg z1 z2 z3 z4 z5 n hr) encl5_nil 0 true 0 1 (by norm_num) (fun _ => by norm_num) P R hPR
  simpa [sumErrMinDeg, evalMD6, e5, e4, e3, e2, e1, e0] using h6

-- Helper: extract real coefficient at multi-index `(i0..i5)` from `RP6`
private def getCoefR6 (R : RP6) (i0 i1 i2 i3 i4 i5 : Nat) : ℝ :=
  getL 0 i5 (getL [] i4 (getL [] i3 (getL [] i2 (getL [] i1 (getL [] i0 R)))))

private theorem encl6_getCoef {P : P6} {R : RP6} (hPR : encl6 P R) (i0 i1 i2 i3 i4 i5 : Nat) :
    iqMem (getCoef6 P i0 i1 i2 i3 i4 i5) (getCoefR6 R i0 i1 i2 i3 i4 i5) :=
  hPR i0 i1 i2 i3 i4 i5

-- Unrolling `evalLMD` for small degree cutoffs `minDeg = 1` and `minDeg = 3`
private theorem evalLMD_eq_zero_of_ge {α} {ev : Nat → α → ℝ} {M d : Nat} (z : ℝ)
    (h0 : ∀ n a, M ≤ n → ev n a = 0) (hd : M ≤ d) (xs : List α) :
    evalLMD ev d z 0 xs = 0 :=
  evalLMD_of_zero ev d z 0 xs (fun n a hn => h0 n a (by omega))

private theorem evalLMD_deg1 {α} {ev : Nat → α → ℝ} {z0 : α} {M : Nat} (z : ℝ)
    (h0 : ∀ n a, M ≤ n → ev n a = 0) (h0z : ∀ n, ev n z0 = 0) (d : Nat) (hd : M = d + 1) (xs : List α) :
    evalLMD ev d z 0 xs = ev d (getL z0 0 xs) := by
  cases xs with
  | nil => simp [evalLMD, getL, h0z]
  | cons a t =>
      simp only [evalLMD, Nat.add_zero, pow_zero, mul_one, getL]
      rw [evalLMD_of_zero ev d z 1 t (fun n b hn => h0 n b (by omega)), add_zero]

private theorem evalLMD_deg2 {α} {ev : Nat → α → ℝ} {z0 : α} {M : Nat} (z : ℝ)
    (h0 : ∀ n a, M ≤ n → ev n a = 0) (h0z : ∀ n, ev n z0 = 0) (d : Nat) (hd : M = d + 2) (xs : List α) :
    evalLMD ev d z 0 xs = ev d (getL z0 0 xs) + ev (d + 1) (getL z0 1 xs) * z := by
  cases xs with
  | nil => simp [evalLMD, getL, h0z]
  | cons a t =>
      cases t with
      | nil => simp [evalLMD, getL, h0z]
      | cons b u =>
          simp only [evalLMD, Nat.add_zero, pow_zero, mul_one, getL]
          rw [evalLMD_of_zero ev d z 2 u (fun n c hn => h0 n c (by omega))]; ring

private theorem evalLMD_deg3 {α} {ev : Nat → α → ℝ} {z0 : α} {M : Nat} (z : ℝ)
    (h0 : ∀ n a, M ≤ n → ev n a = 0) (h0z : ∀ n, ev n z0 = 0) (d : Nat) (hd : M = d + 3) (xs : List α) :
    evalLMD ev d z 0 xs =
      ev d (getL z0 0 xs) + ev (d + 1) (getL z0 1 xs) * z + ev (d + 2) (getL z0 2 xs) * z ^ 2 := by
  cases xs with
  | nil => simp [evalLMD, getL, h0z]
  | cons a t =>
      cases t with
      | nil => simp [evalLMD, getL, h0z]
      | cons b u =>
          cases u with
          | nil => simp [evalLMD, getL, h0z]
          | cons c v =>
              simp only [evalLMD, Nat.add_zero, pow_zero, mul_one, getL]
              rw [evalLMD_of_zero ev d z 3 v (fun n w hn => h0 n w (by omega))]; ring

private theorem evalLt0_ge (M : Nat) (n : Nat) (a : ℝ) (hn : M ≤ n) : evalLt0 M n a = 0 := by
  unfold evalLt0
  split_ifs with h
  · omega
  · rfl
private theorem evalLt0_nil (M n : Nat) : evalLt0 M n 0 = 0 := by unfold evalLt0; split_ifs <;> rfl
private theorem evalLt1_ge (M : Nat) (z5 : ℝ) (n : Nat) (a : RP1) (hn : M ≤ n) : evalLt1 M z5 n a = 0 :=
  evalLMD_eq_zero_of_ge z5 (evalLt0_ge M) hn a
private theorem evalLt1_nil (M : Nat) (z5 : ℝ) (n : Nat) : evalLt1 M z5 n [] = 0 := rfl
private theorem evalLt2_ge (M : Nat) (z4 z5 : ℝ) (n : Nat) (a : RP2) (hn : M ≤ n) : evalLt2 M z4 z5 n a = 0 :=
  evalLMD_eq_zero_of_ge z4 (evalLt1_ge M z5) hn a
private theorem evalLt2_nil (M : Nat) (z4 z5 : ℝ) (n : Nat) : evalLt2 M z4 z5 n [] = 0 := rfl
private theorem evalLt3_ge (M : Nat) (z3 z4 z5 : ℝ) (n : Nat) (a : RP3) (hn : M ≤ n) : evalLt3 M z3 z4 z5 n a = 0 :=
  evalLMD_eq_zero_of_ge z3 (evalLt2_ge M z4 z5) hn a
private theorem evalLt3_nil (M : Nat) (z3 z4 z5 : ℝ) (n : Nat) : evalLt3 M z3 z4 z5 n [] = 0 := rfl
private theorem evalLt4_ge (M : Nat) (z2 z3 z4 z5 : ℝ) (n : Nat) (a : RP4) (hn : M ≤ n) : evalLt4 M z2 z3 z4 z5 n a = 0 :=
  evalLMD_eq_zero_of_ge z2 (evalLt3_ge M z3 z4 z5) hn a
private theorem evalLt4_nil (M : Nat) (z2 z3 z4 z5 : ℝ) (n : Nat) : evalLt4 M z2 z3 z4 z5 n [] = 0 := rfl
private theorem evalLt5_ge (M : Nat) (z1 z2 z3 z4 z5 : ℝ) (n : Nat) (a : RP5) (hn : M ≤ n) : evalLt5 M z1 z2 z3 z4 z5 n a = 0 :=
  evalLMD_eq_zero_of_ge z1 (evalLt4_ge M z2 z3 z4 z5) hn a
private theorem evalLt5_nil (M : Nat) (z1 z2 z3 z4 z5 : ℝ) (n : Nat) : evalLt5 M z1 z2 z3 z4 z5 n [] = 0 := rfl

private theorem evalLt6_one (z0 z1 z2 z3 z4 z5 : ℝ) (R : RP6) :
    evalLt6 1 z0 z1 z2 z3 z4 z5 R = getCoefR6 R 0 0 0 0 0 0 := by
  unfold evalLt6 getCoefR6
  rw [evalLMD_deg1 z0 (evalLt5_ge 1 z1 z2 z3 z4 z5) (evalLt5_nil 1 z1 z2 z3 z4 z5) 0 rfl]
  unfold evalLt5
  rw [evalLMD_deg1 z1 (evalLt4_ge 1 z2 z3 z4 z5) (evalLt4_nil 1 z2 z3 z4 z5) 0 rfl]
  unfold evalLt4
  rw [evalLMD_deg1 z2 (evalLt3_ge 1 z3 z4 z5) (evalLt3_nil 1 z3 z4 z5) 0 rfl]
  unfold evalLt3
  rw [evalLMD_deg1 z3 (evalLt2_ge 1 z4 z5) (evalLt2_nil 1 z4 z5) 0 rfl]
  unfold evalLt2
  rw [evalLMD_deg1 z4 (evalLt1_ge 1 z5) (evalLt1_nil 1 z5) 0 rfl]
  unfold evalLt1
  rw [evalLMD_deg1 z5 (evalLt0_ge 1) (evalLt0_nil 1) 0 rfl]
  simp [evalLt0]

private theorem checkBound0P6_sound {epsErr : Int} {P : P6} {R : RP6} (hPR : encl6 P R)
    (hchk : checkBound0P6 epsErr P = true)
    {z0 z1 z2 z3 z4 z5 : ℝ} (hz0 : |z0| ≤ 1) (hz1 : |z1| ≤ 1) (hz2 : |z2| ≤ 1)
    (hz3 : |z3| ≤ 1) (hz4 : |z4| ≤ 1) (hz5 : |z5| ≤ 1) :
    (epsErr : ℝ) / (pS32 : ℝ) < evalR6 z0 z1 z2 z3 z4 z5 R := by
  unfold checkBound0P6 at hchk
  simp only [decide_eq_true_eq] at hchk
  have hp := pS32_pos
  have ha0 : ((getCoef6 P 0 0 0 0 0 0).lo : ℝ) / (pS32 : ℝ) ≤ getCoefR6 R 0 0 0 0 0 0 :=
    (encl6_getCoef hPR 0 0 0 0 0 0).1
  have hrem := sumErrMinDeg_sound 1 hPR hz0 hz1 hz2 hz3 hz4 hz5
  rw [neg_div] at hrem
  have hsplit := evalLt_add_MD6 1 z0 z1 z2 z3 z4 z5 R
  rw [evalLt6_one] at hsplit
  have hlt : ((sumErrMinDeg 1 P : ℝ) + (epsErr : ℝ)) / (pS32 : ℝ) < ((getCoef6 P 0 0 0 0 0 0).lo : ℝ) / (pS32 : ℝ) := by
    have h1 : (sumErrMinDeg 1 P : ℝ) + (epsErr : ℝ) < ((getCoef6 P 0 0 0 0 0 0).lo : ℝ) := by exact_mod_cast hchk
    exact div_lt_div_of_pos_right h1 hp
  rw [add_div] at hlt
  linarith

-- Exact expansion of `evalLt6 3` into the 28-term degree ≤ 2 quadratic polynomial!
private theorem evalLt6_three (z0 z1 z2 z3 z4 z5 : ℝ) (R : RP6) :
    evalLt6 3 z0 z1 z2 z3 z4 z5 R =
      getCoefR6 R 0 0 0 0 0 0 +
      (getCoefR6 R 1 0 0 0 0 0 * z0 + getCoefR6 R 0 1 0 0 0 0 * z1 +
       getCoefR6 R 0 0 1 0 0 0 * z2 + getCoefR6 R 0 0 0 1 0 0 * z3 +
       getCoefR6 R 0 0 0 0 1 0 * z4 + getCoefR6 R 0 0 0 0 0 1 * z5) +
      (getCoefR6 R 2 0 0 0 0 0 * z0 ^ 2 + getCoefR6 R 0 2 0 0 0 0 * z1 ^ 2 +
       getCoefR6 R 0 0 2 0 0 0 * z2 ^ 2 + getCoefR6 R 0 0 0 2 0 0 * z3 ^ 2 +
       getCoefR6 R 0 0 0 0 2 0 * z4 ^ 2 + getCoefR6 R 0 0 0 0 0 2 * z5 ^ 2) +
      (getCoefR6 R 1 1 0 0 0 0 * (z0 * z1) + getCoefR6 R 1 0 1 0 0 0 * (z0 * z2) +
       getCoefR6 R 1 0 0 1 0 0 * (z0 * z3) + getCoefR6 R 1 0 0 0 1 0 * (z0 * z4) +
       getCoefR6 R 1 0 0 0 0 1 * (z0 * z5) +
       getCoefR6 R 0 1 1 0 0 0 * (z1 * z2) + getCoefR6 R 0 1 0 1 0 0 * (z1 * z3) +
       getCoefR6 R 0 1 0 0 1 0 * (z1 * z4) + getCoefR6 R 0 1 0 0 0 1 * (z1 * z5) +
       getCoefR6 R 0 0 1 1 0 0 * (z2 * z3) + getCoefR6 R 0 0 1 0 1 0 * (z2 * z4) +
       getCoefR6 R 0 0 1 0 0 1 * (z2 * z5) +
       getCoefR6 R 0 0 0 1 1 0 * (z3 * z4) + getCoefR6 R 0 0 0 1 0 1 * (z3 * z5) +
       getCoefR6 R 0 0 0 0 1 1 * (z4 * z5)) := by
  have h1_0 (r : RP1) : evalLt1 3 z5 0 r = getL 0 0 r + getL 0 1 r * z5 + getL 0 2 r * z5 ^ 2 := by
    unfold evalLt1; rw [evalLMD_deg3 z5 (evalLt0_ge 3) (evalLt0_nil 3) 0 rfl]; simp [evalLt0]
  have h1_1 (r : RP1) : evalLt1 3 z5 1 r = getL 0 0 r + getL 0 1 r * z5 := by
    unfold evalLt1; rw [evalLMD_deg2 z5 (evalLt0_ge 3) (evalLt0_nil 3) 1 rfl]; simp [evalLt0]
  have h1_2 (r : RP1) : evalLt1 3 z5 2 r = getL 0 0 r := by
    unfold evalLt1; rw [evalLMD_deg1 z5 (evalLt0_ge 3) (evalLt0_nil 3) 2 rfl]; simp [evalLt0]
  have h2_0 (r : RP2) : evalLt2 3 z4 z5 0 r = evalLt1 3 z5 0 (getL [] 0 r) + evalLt1 3 z5 1 (getL [] 1 r) * z4 + evalLt1 3 z5 2 (getL [] 2 r) * z4 ^ 2 :=
    evalLMD_deg3 z4 (evalLt1_ge 3 z5) (evalLt1_nil 3 z5) 0 rfl r
  have h2_1 (r : RP2) : evalLt2 3 z4 z5 1 r = evalLt1 3 z5 1 (getL [] 0 r) + evalLt1 3 z5 2 (getL [] 1 r) * z4 :=
    evalLMD_deg2 z4 (evalLt1_ge 3 z5) (evalLt1_nil 3 z5) 1 rfl r
  have h2_2 (r : RP2) : evalLt2 3 z4 z5 2 r = evalLt1 3 z5 2 (getL [] 0 r) :=
    evalLMD_deg1 z4 (evalLt1_ge 3 z5) (evalLt1_nil 3 z5) 2 rfl r
  have h3_0 (r : RP3) : evalLt3 3 z3 z4 z5 0 r = evalLt2 3 z4 z5 0 (getL [] 0 r) + evalLt2 3 z4 z5 1 (getL [] 1 r) * z3 + evalLt2 3 z4 z5 2 (getL [] 2 r) * z3 ^ 2 :=
    evalLMD_deg3 z3 (evalLt2_ge 3 z4 z5) (evalLt2_nil 3 z4 z5) 0 rfl r
  have h3_1 (r : RP3) : evalLt3 3 z3 z4 z5 1 r = evalLt2 3 z4 z5 1 (getL [] 0 r) + evalLt2 3 z4 z5 2 (getL [] 1 r) * z3 :=
    evalLMD_deg2 z3 (evalLt2_ge 3 z4 z5) (evalLt2_nil 3 z4 z5) 1 rfl r
  have h3_2 (r : RP3) : evalLt3 3 z3 z4 z5 2 r = evalLt2 3 z4 z5 2 (getL [] 0 r) :=
    evalLMD_deg1 z3 (evalLt2_ge 3 z4 z5) (evalLt2_nil 3 z4 z5) 2 rfl r
  have h4_0 (r : RP4) : evalLt4 3 z2 z3 z4 z5 0 r = evalLt3 3 z3 z4 z5 0 (getL [] 0 r) + evalLt3 3 z3 z4 z5 1 (getL [] 1 r) * z2 + evalLt3 3 z3 z4 z5 2 (getL [] 2 r) * z2 ^ 2 :=
    evalLMD_deg3 z2 (evalLt3_ge 3 z3 z4 z5) (evalLt3_nil 3 z3 z4 z5) 0 rfl r
  have h4_1 (r : RP4) : evalLt4 3 z2 z3 z4 z5 1 r = evalLt3 3 z3 z4 z5 1 (getL [] 0 r) + evalLt3 3 z3 z4 z5 2 (getL [] 1 r) * z2 :=
    evalLMD_deg2 z2 (evalLt3_ge 3 z3 z4 z5) (evalLt3_nil 3 z3 z4 z5) 1 rfl r
  have h4_2 (r : RP4) : evalLt4 3 z2 z3 z4 z5 2 r = evalLt3 3 z3 z4 z5 2 (getL [] 0 r) :=
    evalLMD_deg1 z2 (evalLt3_ge 3 z3 z4 z5) (evalLt3_nil 3 z3 z4 z5) 2 rfl r
  have h5_0 (r : RP5) : evalLt5 3 z1 z2 z3 z4 z5 0 r = evalLt4 3 z2 z3 z4 z5 0 (getL [] 0 r) + evalLt4 3 z2 z3 z4 z5 1 (getL [] 1 r) * z1 + evalLt4 3 z2 z3 z4 z5 2 (getL [] 2 r) * z1 ^ 2 :=
    evalLMD_deg3 z1 (evalLt4_ge 3 z2 z3 z4 z5) (evalLt4_nil 3 z2 z3 z4 z5) 0 rfl r
  have h5_1 (r : RP5) : evalLt5 3 z1 z2 z3 z4 z5 1 r = evalLt4 3 z2 z3 z4 z5 1 (getL [] 0 r) + evalLt4 3 z2 z3 z4 z5 2 (getL [] 1 r) * z1 :=
    evalLMD_deg2 z1 (evalLt4_ge 3 z2 z3 z4 z5) (evalLt4_nil 3 z2 z3 z4 z5) 1 rfl r
  have h5_2 (r : RP5) : evalLt5 3 z1 z2 z3 z4 z5 2 r = evalLt4 3 z2 z3 z4 z5 2 (getL [] 0 r) :=
    evalLMD_deg1 z1 (evalLt4_ge 3 z2 z3 z4 z5) (evalLt4_nil 3 z2 z3 z4 z5) 2 rfl r
  unfold evalLt6
  rw [evalLMD_deg3 z0 (evalLt5_ge 3 z1 z2 z3 z4 z5) (evalLt5_nil 3 z1 z2 z3 z4 z5) 0 rfl]
  simp only [h5_0, h5_1, h5_2, h4_0, h4_1, h4_2, h3_0, h3_1, h3_2, h2_0, h2_1, h2_2, h1_0, h1_1, h1_2, getCoefR6]
  ring

private theorem quadCostCoord_bound {gi di : Int} {g z : ℝ}
    (hgi : |g| ≤ (gi : ℝ) / (pS32 : ℝ)) (hz : |z| ≤ 1) :
    -((if 0 < di && gi ≤ di then iClDiv (gi * gi) (2 * di) else gi - iFlDiv di 2 : Int) : ℝ) / (pS32 : ℝ) ≤
      g * z + ((di : ℝ) / (pS32 : ℝ)) / 2 * z ^ 2 := by
  have hp := pS32_pos
  have hgi_nn : (0 : ℝ) ≤ (gi : ℝ) := by
    have : (0 : ℝ) ≤ (gi : ℝ) / (pS32 : ℝ) := le_trans (abs_nonneg g) hgi
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
  have hgz : -((gi : ℝ) / (pS32 : ℝ)) * |z| ≤ g * z := by
    have h1 : |g * z| ≤ (gi : ℝ) / (pS32 : ℝ) * |z| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgi (abs_nonneg z)
    linarith [(abs_le.mp h1).1]
  have hz2 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  set t := |z|
  have ht0 : 0 ≤ t := abs_nonneg z
  have ht1 : t ≤ 1 := hz
  rw [hz2]
  split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hdi_pos : (0 : Int) < 2 * di := by omega
    have hcl := le_iClDiv (gi * gi) (2 * di) hdi_pos
    push_cast at hcl
    have hdi_r : (0 : ℝ) < (di : ℝ) := Int.cast_pos.mpr hc.1
    have hsq : 0 ≤ ((di : ℝ) * t - (gi : ℝ)) ^ 2 := sq_nonneg _
    have hmain : -((gi : ℝ) * (gi : ℝ) / (2 * (di : ℝ))) ≤ -(gi : ℝ) * t + (di : ℝ) / 2 * t ^ 2 := by
      rw [← neg_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (di : ℝ))]; nlinarith
    have hdiv := div_le_div_of_nonneg_right (le_trans (neg_le_neg hcl) hmain) (le_of_lt hp)
    have hrew : (-(gi : ℝ) * t + (di : ℝ) / 2 * t ^ 2) / (pS32 : ℝ) =
        -((gi : ℝ) / (pS32 : ℝ)) * t + ((di : ℝ) / (pS32 : ℝ)) / 2 * t ^ 2 := by ring
    have hneg : -((iClDiv (gi * gi) (2 * di) : Int) : ℝ) / (pS32 : ℝ) =
        (-(iClDiv (gi * gi) (2 * di) : ℝ)) / (pS32 : ℝ) := by ring
    linarith
  · have hfl := iFlDiv_le di 2 (by decide)
    push_cast at hfl
    have hcase : (di : ℝ) ≤ 0 ∨ (di : ℝ) < (gi : ℝ) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_lt, not_le] at hc
      rcases hc with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    have hmain : -((gi : ℝ) - (di : ℝ) / 2) ≤ -(gi : ℝ) * t + (di : ℝ) / 2 * t ^ 2 := by
      have hfac : (-(gi : ℝ) * t + (di : ℝ) / 2 * t ^ 2) - (-((gi : ℝ) - (di : ℝ) / 2)) =
          (1 - t) * ((gi : ℝ) - (di : ℝ) / 2 * (1 + t)) := by ring
      rcases hcase with hle | hlt
      · have h1 : 0 ≤ (1 - t) * ((gi : ℝ) - (di : ℝ) / 2 * (1 + t)) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
      · have h1 : 0 ≤ (1 - t) * ((gi : ℝ) - (di : ℝ) / 2 * (1 + t)) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
    have h1 : -((gi - iFlDiv di 2 : Int) : ℝ) ≤ -((gi : ℝ) - (di : ℝ) / 2) := by push_cast; linarith
    have hdiv := div_le_div_of_nonneg_right (le_trans h1 hmain) (le_of_lt hp)
    have hrew : (-(gi : ℝ) * t + (di : ℝ) / 2 * t ^ 2) / (pS32 : ℝ) =
        -((gi : ℝ) / (pS32 : ℝ)) * t + ((di : ℝ) / (pS32 : ℝ)) / 2 * t ^ 2 := by ring
    linarith

private theorem off_pair_bound {hIQ : IQ} {h za zb : ℝ} (hh : iqMem hIQ h) :
    -((iqAbs hIQ : ℝ) / (pS32 : ℝ)) / 2 * za ^ 2 - ((iqAbs hIQ : ℝ) / (pS32 : ℝ)) / 2 * zb ^ 2 ≤
      h * (za * zb) := by
  have habs := iqAbs_mem hh
  have ha0 : 0 ≤ (iqAbs hIQ : ℝ) / (pS32 : ℝ) := le_trans (abs_nonneg h) habs
  have h1 : |h * (za * zb)| ≤ ((iqAbs hIQ : ℝ) / (pS32 : ℝ)) * |za * zb| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have h2 : 2 * |za * zb| ≤ za ^ 2 + zb ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|za| - |zb|), sq_abs za, sq_abs zb]
  have h3 : -((iqAbs hIQ : ℝ) / (pS32 : ℝ)) * |za * zb| ≤ h * (za * zb) := by linarith [(abs_le.mp h1).1]
  nlinarith

private theorem checkQuadP6_sound {epsErr : Int} {P : P6} {R : RP6} (hPR : encl6 P R)
    (hchk : checkQuadP6 epsErr P = true)
    {z0 z1 z2 z3 z4 z5 : ℝ} (hz0 : |z0| ≤ 1) (hz1 : |z1| ≤ 1) (hz2 : |z2| ≤ 1)
    (hz3 : |z3| ≤ 1) (hz4 : |z4| ≤ 1) (hz5 : |z5| ≤ 1) :
    (epsErr : ℝ) / (pS32 : ℝ) < evalR6 z0 z1 z2 z3 z4 z5 R := by
  unfold checkQuadP6 at hchk
  simp only [decide_eq_true_eq] at hchk
  have hp := pS32_pos
  have ha0 : ((getCoef6 P 0 0 0 0 0 0).lo : ℝ) / (pS32 : ℝ) ≤ getCoefR6 R 0 0 0 0 0 0 :=
    (encl6_getCoef hPR 0 0 0 0 0 0).1
  have hrem := sumErrMinDeg_sound 3 hPR hz0 hz1 hz2 hz3 hz4 hz5
  have hsplit := evalLt_add_MD6 3 z0 z1 z2 z3 z4 z5 R
  rw [evalLt6_three] at hsplit
  -- Unroll the fold over `List.finRange 6` explicitly
  have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  have hqfold : (List.finRange 6).foldl (fun acc i => acc + quadCostCoord P i) 0 =
      quadCostCoord P 0 + quadCostCoord P 1 + quadCostCoord P 2 +
      quadCostCoord P 3 + quadCostCoord P 4 + quadCostCoord P 5 := by
    rw [hfr]; simp only [List.foldl, zero_add]
  rw [hqfold] at hchk
  -- Unroll each `quadCostCoord P i` and apply `quadCostCoord_bound`
  set g0 := iqAbs (getCoef6 P 1 0 0 0 0 0)
  set d0 := 2 * (getCoef6 P 2 0 0 0 0 0).lo -
      (iqAbs (getCoef6 P 1 1 0 0 0 0) + iqAbs (getCoef6 P 1 0 1 0 0 0) +
       iqAbs (getCoef6 P 1 0 0 1 0 0) + iqAbs (getCoef6 P 1 0 0 0 1 0) +
       iqAbs (getCoef6 P 1 0 0 0 0 1))
  set g1 := iqAbs (getCoef6 P 0 1 0 0 0 0)
  set d1 := 2 * (getCoef6 P 0 2 0 0 0 0).lo -
      (iqAbs (getCoef6 P 1 1 0 0 0 0) + iqAbs (getCoef6 P 0 1 1 0 0 0) +
       iqAbs (getCoef6 P 0 1 0 1 0 0) + iqAbs (getCoef6 P 0 1 0 0 1 0) +
       iqAbs (getCoef6 P 0 1 0 0 0 1))
  set g2 := iqAbs (getCoef6 P 0 0 1 0 0 0)
  set d2 := 2 * (getCoef6 P 0 0 2 0 0 0).lo -
      (iqAbs (getCoef6 P 1 0 1 0 0 0) + iqAbs (getCoef6 P 0 1 1 0 0 0) +
       iqAbs (getCoef6 P 0 0 1 1 0 0) + iqAbs (getCoef6 P 0 0 1 0 1 0) +
       iqAbs (getCoef6 P 0 0 1 0 0 1))
  set g3 := iqAbs (getCoef6 P 0 0 0 1 0 0)
  set d3 := 2 * (getCoef6 P 0 0 0 2 0 0).lo -
      (iqAbs (getCoef6 P 1 0 0 1 0 0) + iqAbs (getCoef6 P 0 1 0 1 0 0) +
       iqAbs (getCoef6 P 0 0 1 1 0 0) + iqAbs (getCoef6 P 0 0 0 1 1 0) +
       iqAbs (getCoef6 P 0 0 0 1 0 1))
  set g4 := iqAbs (getCoef6 P 0 0 0 0 1 0)
  set d4 := 2 * (getCoef6 P 0 0 0 0 2 0).lo -
      (iqAbs (getCoef6 P 1 0 0 0 1 0) + iqAbs (getCoef6 P 0 1 0 0 1 0) +
       iqAbs (getCoef6 P 0 0 1 0 1 0) + iqAbs (getCoef6 P 0 0 0 1 1 0) +
       iqAbs (getCoef6 P 0 0 0 0 1 1))
  set g5 := iqAbs (getCoef6 P 0 0 0 0 0 1)
  set d5 := 2 * (getCoef6 P 0 0 0 0 0 2).lo -
      (iqAbs (getCoef6 P 1 0 0 0 0 1) + iqAbs (getCoef6 P 0 1 0 0 0 1) +
       iqAbs (getCoef6 P 0 0 1 0 0 1) + iqAbs (getCoef6 P 0 0 0 1 0 1) +
       iqAbs (getCoef6 P 0 0 0 0 1 1))
  have hq0 := quadCostCoord_bound (gi := g0) (di := d0) (iqAbs_mem (encl6_getCoef hPR 1 0 0 0 0 0)) hz0
  have hq1 := quadCostCoord_bound (gi := g1) (di := d1) (iqAbs_mem (encl6_getCoef hPR 0 1 0 0 0 0)) hz1
  have hq2 := quadCostCoord_bound (gi := g2) (di := d2) (iqAbs_mem (encl6_getCoef hPR 0 0 1 0 0 0)) hz2
  have hq3 := quadCostCoord_bound (gi := g3) (di := d3) (iqAbs_mem (encl6_getCoef hPR 0 0 0 1 0 0)) hz3
  have hq4 := quadCostCoord_bound (gi := g4) (di := d4) (iqAbs_mem (encl6_getCoef hPR 0 0 0 0 1 0)) hz4
  have hq5 := quadCostCoord_bound (gi := g5) (di := d5) (iqAbs_mem (encl6_getCoef hPR 0 0 0 0 0 1)) hz5
  -- Match each `quadCostCoord P i` to its unrolled expression
  have hc0 : quadCostCoord P 0 = if 0 < d0 && g0 ≤ d0 then iClDiv (g0 * g0) (2 * d0) else g0 - iFlDiv d0 2 := by
    dsimp only [quadCostCoord, d0, g0]; rw [hfr]; dsimp [getG, getQDiag, getHOff, List.foldl]; simp only [zero_add]
  have hc1 : quadCostCoord P 1 = if 0 < d1 && g1 ≤ d1 then iClDiv (g1 * g1) (2 * d1) else g1 - iFlDiv d1 2 := by
    dsimp only [quadCostCoord, d1, g1]; rw [hfr]; dsimp [getG, getQDiag, getHOff, List.foldl]; simp only [zero_add]
  have hc2 : quadCostCoord P 2 = if 0 < d2 && g2 ≤ d2 then iClDiv (g2 * g2) (2 * d2) else g2 - iFlDiv d2 2 := by
    dsimp only [quadCostCoord, d2, g2]; rw [hfr]; dsimp [getG, getQDiag, getHOff, List.foldl]; simp only [zero_add]
  have hc3 : quadCostCoord P 3 = if 0 < d3 && g3 ≤ d3 then iClDiv (g3 * g3) (2 * d3) else g3 - iFlDiv d3 2 := by
    dsimp only [quadCostCoord, d3, g3]; rw [hfr]; dsimp [getG, getQDiag, getHOff, List.foldl]; simp only [zero_add]
  have hc4 : quadCostCoord P 4 = if 0 < d4 && g4 ≤ d4 then iClDiv (g4 * g4) (2 * d4) else g4 - iFlDiv d4 2 := by
    dsimp only [quadCostCoord, d4, g4]; rw [hfr]; dsimp [getG, getQDiag, getHOff, List.foldl]; simp only [zero_add]
  have hc5 : quadCostCoord P 5 = if 0 < d5 && g5 ≤ d5 then iClDiv (g5 * g5) (2 * d5) else g5 - iFlDiv d5 2 := by
    dsimp only [quadCostCoord, d5, g5]; rw [hfr]; dsimp [getG, getQDiag, getHOff, List.foldl]; simp only [zero_add]
  rw [← hc0] at hq0; rw [← hc1] at hq1; rw [← hc2] at hq2
  rw [← hc3] at hq3; rw [← hc4] at hq4; rw [← hc5] at hq5
  dsimp only [d0] at hq0; dsimp only [d1] at hq1; dsimp only [d2] at hq2
  dsimp only [d3] at hq3; dsimp only [d4] at hq4; dsimp only [d5] at hq5
  push_cast at hq0 hq1 hq2 hq3 hq4 hq5
  -- Diagonal lower bounds
  have hd0 : ((getCoef6 P 2 0 0 0 0 0).lo : ℝ) / (pS32 : ℝ) * z0 ^ 2 ≤ getCoefR6 R 2 0 0 0 0 0 * z0 ^ 2 :=
    mul_le_mul_of_nonneg_right (encl6_getCoef hPR 2 0 0 0 0 0).1 (sq_nonneg z0)
  have hd1 : ((getCoef6 P 0 2 0 0 0 0).lo : ℝ) / (pS32 : ℝ) * z1 ^ 2 ≤ getCoefR6 R 0 2 0 0 0 0 * z1 ^ 2 :=
    mul_le_mul_of_nonneg_right (encl6_getCoef hPR 0 2 0 0 0 0).1 (sq_nonneg z1)
  have hd2 : ((getCoef6 P 0 0 2 0 0 0).lo : ℝ) / (pS32 : ℝ) * z2 ^ 2 ≤ getCoefR6 R 0 0 2 0 0 0 * z2 ^ 2 :=
    mul_le_mul_of_nonneg_right (encl6_getCoef hPR 0 0 2 0 0 0).1 (sq_nonneg z2)
  have hd3 : ((getCoef6 P 0 0 0 2 0 0).lo : ℝ) / (pS32 : ℝ) * z3 ^ 2 ≤ getCoefR6 R 0 0 0 2 0 0 * z3 ^ 2 :=
    mul_le_mul_of_nonneg_right (encl6_getCoef hPR 0 0 0 2 0 0).1 (sq_nonneg z3)
  have hd4 : ((getCoef6 P 0 0 0 0 2 0).lo : ℝ) / (pS32 : ℝ) * z4 ^ 2 ≤ getCoefR6 R 0 0 0 0 2 0 * z4 ^ 2 :=
    mul_le_mul_of_nonneg_right (encl6_getCoef hPR 0 0 0 0 2 0).1 (sq_nonneg z4)
  have hd5 : ((getCoef6 P 0 0 0 0 0 2).lo : ℝ) / (pS32 : ℝ) * z5 ^ 2 ≤ getCoefR6 R 0 0 0 0 0 2 * z5 ^ 2 :=
    mul_le_mul_of_nonneg_right (encl6_getCoef hPR 0 0 0 0 0 2).1 (sq_nonneg z5)
  -- 15 off-diagonal AM-GM bounds
  have ho01 := off_pair_bound (za := z0) (zb := z1) (encl6_getCoef hPR 1 1 0 0 0 0)
  have ho02 := off_pair_bound (za := z0) (zb := z2) (encl6_getCoef hPR 1 0 1 0 0 0)
  have ho03 := off_pair_bound (za := z0) (zb := z3) (encl6_getCoef hPR 1 0 0 1 0 0)
  have ho04 := off_pair_bound (za := z0) (zb := z4) (encl6_getCoef hPR 1 0 0 0 1 0)
  have ho05 := off_pair_bound (za := z0) (zb := z5) (encl6_getCoef hPR 1 0 0 0 0 1)
  have ho12 := off_pair_bound (za := z1) (zb := z2) (encl6_getCoef hPR 0 1 1 0 0 0)
  have ho13 := off_pair_bound (za := z1) (zb := z3) (encl6_getCoef hPR 0 1 0 1 0 0)
  have ho14 := off_pair_bound (za := z1) (zb := z4) (encl6_getCoef hPR 0 1 0 0 1 0)
  have ho15 := off_pair_bound (za := z1) (zb := z5) (encl6_getCoef hPR 0 1 0 0 0 1)
  have ho23 := off_pair_bound (za := z2) (zb := z3) (encl6_getCoef hPR 0 0 1 1 0 0)
  have ho24 := off_pair_bound (za := z2) (zb := z4) (encl6_getCoef hPR 0 0 1 0 1 0)
  have ho25 := off_pair_bound (za := z2) (zb := z5) (encl6_getCoef hPR 0 0 1 0 0 1)
  have ho34 := off_pair_bound (za := z3) (zb := z4) (encl6_getCoef hPR 0 0 0 1 1 0)
  have ho35 := off_pair_bound (za := z3) (zb := z5) (encl6_getCoef hPR 0 0 0 1 0 1)
  have ho45 := off_pair_bound (za := z4) (zb := z5) (encl6_getCoef hPR 0 0 0 0 1 1)
  -- Cast `hchk` to `ℝ` and divide by `pS32 > 0`
  have hlt : ((sumErrMinDeg 3 P : ℝ) +
      ((quadCostCoord P 0 : ℝ) + (quadCostCoord P 1 : ℝ) + (quadCostCoord P 2 : ℝ) +
       (quadCostCoord P 3 : ℝ) + (quadCostCoord P 4 : ℝ) + (quadCostCoord P 5 : ℝ)) +
      (epsErr : ℝ)) / (pS32 : ℝ) <
      ((getCoef6 P 0 0 0 0 0 0).lo : ℝ) / (pS32 : ℝ) := by
    have h1 : (sumErrMinDeg 3 P : ℝ) +
        ((quadCostCoord P 0 : ℝ) + (quadCostCoord P 1 : ℝ) + (quadCostCoord P 2 : ℝ) +
         (quadCostCoord P 3 : ℝ) + (quadCostCoord P 4 : ℝ) + (quadCostCoord P 5 : ℝ)) +
        (epsErr : ℝ) < ((getCoef6 P 0 0 0 0 0 0).lo : ℝ) := by exact_mod_cast hchk
    exact div_lt_div_of_pos_right h1 hp
  -- Push casts in `hq0..hq5` and close with `linarith`
  push_cast at hq0 hq1 hq2 hq3 hq4 hq5
  have hsum_q :
      -((quadCostCoord P 0 : ℝ) + (quadCostCoord P 1 : ℝ) + (quadCostCoord P 2 : ℝ) +
        (quadCostCoord P 3 : ℝ) + (quadCostCoord P 4 : ℝ) + (quadCostCoord P 5 : ℝ)) / (pS32 : ℝ) ≤
      (getCoefR6 R 1 0 0 0 0 0 * z0 + getCoefR6 R 0 1 0 0 0 0 * z1 +
       getCoefR6 R 0 0 1 0 0 0 * z2 + getCoefR6 R 0 0 0 1 0 0 * z3 +
       getCoefR6 R 0 0 0 0 1 0 * z4 + getCoefR6 R 0 0 0 0 0 1 * z5) +
      (getCoefR6 R 2 0 0 0 0 0 * z0 ^ 2 + getCoefR6 R 0 2 0 0 0 0 * z1 ^ 2 +
       getCoefR6 R 0 0 2 0 0 0 * z2 ^ 2 + getCoefR6 R 0 0 0 2 0 0 * z3 ^ 2 +
       getCoefR6 R 0 0 0 0 2 0 * z4 ^ 2 + getCoefR6 R 0 0 0 0 0 2 * z5 ^ 2) +
      (getCoefR6 R 1 1 0 0 0 0 * (z0 * z1) + getCoefR6 R 1 0 1 0 0 0 * (z0 * z2) +
       getCoefR6 R 1 0 0 1 0 0 * (z0 * z3) + getCoefR6 R 1 0 0 0 1 0 * (z0 * z4) +
       getCoefR6 R 1 0 0 0 0 1 * (z0 * z5) +
       getCoefR6 R 0 1 1 0 0 0 * (z1 * z2) + getCoefR6 R 0 1 0 1 0 0 * (z1 * z3) +
       getCoefR6 R 0 1 0 0 1 0 * (z1 * z4) + getCoefR6 R 0 1 0 0 0 1 * (z1 * z5) +
       getCoefR6 R 0 0 1 1 0 0 * (z2 * z3) + getCoefR6 R 0 0 1 0 1 0 * (z2 * z4) +
       getCoefR6 R 0 0 1 0 0 1 * (z2 * z5) +
       getCoefR6 R 0 0 0 1 1 0 * (z3 * z4) + getCoefR6 R 0 0 0 1 0 1 * (z3 * z5) +
       getCoefR6 R 0 0 0 0 1 1 * (z4 * z5)) := by
    have heq :
        ((2 * ((getCoef6 P 2 0 0 0 0 0).lo : ℝ) -
          ((iqAbs (getCoef6 P 1 1 0 0 0 0) : ℝ) + (iqAbs (getCoef6 P 1 0 1 0 0 0) : ℝ) +
           (iqAbs (getCoef6 P 1 0 0 1 0 0) : ℝ) + (iqAbs (getCoef6 P 1 0 0 0 1 0) : ℝ) +
           (iqAbs (getCoef6 P 1 0 0 0 0 1) : ℝ))) / (pS32 : ℝ)) / 2 * z0 ^ 2 +
        ((2 * ((getCoef6 P 0 2 0 0 0 0).lo : ℝ) -
          ((iqAbs (getCoef6 P 1 1 0 0 0 0) : ℝ) + (iqAbs (getCoef6 P 0 1 1 0 0 0) : ℝ) +
           (iqAbs (getCoef6 P 0 1 0 1 0 0) : ℝ) + (iqAbs (getCoef6 P 0 1 0 0 1 0) : ℝ) +
           (iqAbs (getCoef6 P 0 1 0 0 0 1) : ℝ))) / (pS32 : ℝ)) / 2 * z1 ^ 2 +
        ((2 * ((getCoef6 P 0 0 2 0 0 0).lo : ℝ) -
          ((iqAbs (getCoef6 P 1 0 1 0 0 0) : ℝ) + (iqAbs (getCoef6 P 0 1 1 0 0 0) : ℝ) +
           (iqAbs (getCoef6 P 0 0 1 1 0 0) : ℝ) + (iqAbs (getCoef6 P 0 0 1 0 1 0) : ℝ) +
           (iqAbs (getCoef6 P 0 0 1 0 0 1) : ℝ))) / (pS32 : ℝ)) / 2 * z2 ^ 2 +
        ((2 * ((getCoef6 P 0 0 0 2 0 0).lo : ℝ) -
          ((iqAbs (getCoef6 P 1 0 0 1 0 0) : ℝ) + (iqAbs (getCoef6 P 0 1 0 1 0 0) : ℝ) +
           (iqAbs (getCoef6 P 0 0 1 1 0 0) : ℝ) + (iqAbs (getCoef6 P 0 0 0 1 1 0) : ℝ) +
           (iqAbs (getCoef6 P 0 0 0 1 0 1) : ℝ))) / (pS32 : ℝ)) / 2 * z3 ^ 2 +
        ((2 * ((getCoef6 P 0 0 0 0 2 0).lo : ℝ) -
          ((iqAbs (getCoef6 P 1 0 0 0 1 0) : ℝ) + (iqAbs (getCoef6 P 0 1 0 0 1 0) : ℝ) +
           (iqAbs (getCoef6 P 0 0 1 0 1 0) : ℝ) + (iqAbs (getCoef6 P 0 0 0 1 1 0) : ℝ) +
           (iqAbs (getCoef6 P 0 0 0 0 1 1) : ℝ))) / (pS32 : ℝ)) / 2 * z4 ^ 2 +
        ((2 * ((getCoef6 P 0 0 0 0 0 2).lo : ℝ) -
          ((iqAbs (getCoef6 P 1 0 0 0 0 1) : ℝ) + (iqAbs (getCoef6 P 0 1 0 0 0 1) : ℝ) +
           (iqAbs (getCoef6 P 0 0 1 0 0 1) : ℝ) + (iqAbs (getCoef6 P 0 0 0 1 0 1) : ℝ) +
           (iqAbs (getCoef6 P 0 0 0 0 1 1) : ℝ))) / (pS32 : ℝ)) / 2 * z5 ^ 2 =
        (((getCoef6 P 2 0 0 0 0 0).lo : ℝ) / (pS32 : ℝ) * z0 ^ 2 +
         ((getCoef6 P 0 2 0 0 0 0).lo : ℝ) / (pS32 : ℝ) * z1 ^ 2 +
         ((getCoef6 P 0 0 2 0 0 0).lo : ℝ) / (pS32 : ℝ) * z2 ^ 2 +
         ((getCoef6 P 0 0 0 2 0 0).lo : ℝ) / (pS32 : ℝ) * z3 ^ 2 +
         ((getCoef6 P 0 0 0 0 2 0).lo : ℝ) / (pS32 : ℝ) * z4 ^ 2 +
         ((getCoef6 P 0 0 0 0 0 2).lo : ℝ) / (pS32 : ℝ) * z5 ^ 2) +
        ((-(iqAbs (getCoef6 P 1 1 0 0 0 0) : ℝ) / (pS32 : ℝ) / 2 * z0 ^ 2 - (iqAbs (getCoef6 P 1 1 0 0 0 0) : ℝ) / (pS32 : ℝ) / 2 * z1 ^ 2) +
         (-(iqAbs (getCoef6 P 1 0 1 0 0 0) : ℝ) / (pS32 : ℝ) / 2 * z0 ^ 2 - (iqAbs (getCoef6 P 1 0 1 0 0 0) : ℝ) / (pS32 : ℝ) / 2 * z2 ^ 2) +
         (-(iqAbs (getCoef6 P 1 0 0 1 0 0) : ℝ) / (pS32 : ℝ) / 2 * z0 ^ 2 - (iqAbs (getCoef6 P 1 0 0 1 0 0) : ℝ) / (pS32 : ℝ) / 2 * z3 ^ 2) +
         (-(iqAbs (getCoef6 P 1 0 0 0 1 0) : ℝ) / (pS32 : ℝ) / 2 * z0 ^ 2 - (iqAbs (getCoef6 P 1 0 0 0 1 0) : ℝ) / (pS32 : ℝ) / 2 * z4 ^ 2) +
         (-(iqAbs (getCoef6 P 1 0 0 0 0 1) : ℝ) / (pS32 : ℝ) / 2 * z0 ^ 2 - (iqAbs (getCoef6 P 1 0 0 0 0 1) : ℝ) / (pS32 : ℝ) / 2 * z5 ^ 2) +
         (-(iqAbs (getCoef6 P 0 1 1 0 0 0) : ℝ) / (pS32 : ℝ) / 2 * z1 ^ 2 - (iqAbs (getCoef6 P 0 1 1 0 0 0) : ℝ) / (pS32 : ℝ) / 2 * z2 ^ 2) +
         (-(iqAbs (getCoef6 P 0 1 0 1 0 0) : ℝ) / (pS32 : ℝ) / 2 * z1 ^ 2 - (iqAbs (getCoef6 P 0 1 0 1 0 0) : ℝ) / (pS32 : ℝ) / 2 * z3 ^ 2) +
         (-(iqAbs (getCoef6 P 0 1 0 0 1 0) : ℝ) / (pS32 : ℝ) / 2 * z1 ^ 2 - (iqAbs (getCoef6 P 0 1 0 0 1 0) : ℝ) / (pS32 : ℝ) / 2 * z4 ^ 2) +
         (-(iqAbs (getCoef6 P 0 1 0 0 0 1) : ℝ) / (pS32 : ℝ) / 2 * z1 ^ 2 - (iqAbs (getCoef6 P 0 1 0 0 0 1) : ℝ) / (pS32 : ℝ) / 2 * z5 ^ 2) +
         (-(iqAbs (getCoef6 P 0 0 1 1 0 0) : ℝ) / (pS32 : ℝ) / 2 * z2 ^ 2 - (iqAbs (getCoef6 P 0 0 1 1 0 0) : ℝ) / (pS32 : ℝ) / 2 * z3 ^ 2) +
         (-(iqAbs (getCoef6 P 0 0 1 0 1 0) : ℝ) / (pS32 : ℝ) / 2 * z2 ^ 2 - (iqAbs (getCoef6 P 0 0 1 0 1 0) : ℝ) / (pS32 : ℝ) / 2 * z4 ^ 2) +
         (-(iqAbs (getCoef6 P 0 0 1 0 0 1) : ℝ) / (pS32 : ℝ) / 2 * z2 ^ 2 - (iqAbs (getCoef6 P 0 0 1 0 0 1) : ℝ) / (pS32 : ℝ) / 2 * z5 ^ 2) +
         (-(iqAbs (getCoef6 P 0 0 0 1 1 0) : ℝ) / (pS32 : ℝ) / 2 * z3 ^ 2 - (iqAbs (getCoef6 P 0 0 0 1 1 0) : ℝ) / (pS32 : ℝ) / 2 * z4 ^ 2) +
         (-(iqAbs (getCoef6 P 0 0 0 1 0 1) : ℝ) / (pS32 : ℝ) / 2 * z3 ^ 2 - (iqAbs (getCoef6 P 0 0 0 1 0 1) : ℝ) / (pS32 : ℝ) / 2 * z5 ^ 2) +
         (-(iqAbs (getCoef6 P 0 0 0 0 1 1) : ℝ) / (pS32 : ℝ) / 2 * z4 ^ 2 - (iqAbs (getCoef6 P 0 0 0 0 1 1) : ℝ) / (pS32 : ℝ) / 2 * z5 ^ 2)) := by
      ring
    have hlhs :
        -((quadCostCoord P 0 : ℝ) + (quadCostCoord P 1 : ℝ) + (quadCostCoord P 2 : ℝ) +
          (quadCostCoord P 3 : ℝ) + (quadCostCoord P 4 : ℝ) + (quadCostCoord P 5 : ℝ)) / (pS32 : ℝ) =
        -(quadCostCoord P 0 : ℝ) / (pS32 : ℝ) + -(quadCostCoord P 1 : ℝ) / (pS32 : ℝ) +
        -(quadCostCoord P 2 : ℝ) / (pS32 : ℝ) + -(quadCostCoord P 3 : ℝ) / (pS32 : ℝ) +
        -(quadCostCoord P 4 : ℝ) / (pS32 : ℝ) + -(quadCostCoord P 5 : ℝ) / (pS32 : ℝ) := by ring
    simp only [neg_div] at ho01 ho02 ho03 ho04 ho05 ho12 ho13 ho14 ho15 ho23 ho24 ho25 ho34 ho35 ho45 heq hlhs hq0 hq1 hq2 hq3 hq4 hq5 ⊢
    linarith
  have hlt' : (sumErrMinDeg 3 P : ℝ) / (pS32 : ℝ) +
      ((quadCostCoord P 0 : ℝ) + (quadCostCoord P 1 : ℝ) + (quadCostCoord P 2 : ℝ) +
       (quadCostCoord P 3 : ℝ) + (quadCostCoord P 4 : ℝ) + (quadCostCoord P 5 : ℝ)) / (pS32 : ℝ) +
      (epsErr : ℝ) / (pS32 : ℝ) < ((getCoef6 P 0 0 0 0 0 0).lo : ℝ) / (pS32 : ℝ) := by
    have : ((sumErrMinDeg 3 P : ℝ) +
      ((quadCostCoord P 0 : ℝ) + (quadCostCoord P 1 : ℝ) + (quadCostCoord P 2 : ℝ) +
       (quadCostCoord P 3 : ℝ) + (quadCostCoord P 4 : ℝ) + (quadCostCoord P 5 : ℝ)) +
      (epsErr : ℝ)) / (pS32 : ℝ) =
      (sumErrMinDeg 3 P : ℝ) / (pS32 : ℝ) +
      ((quadCostCoord P 0 : ℝ) + (quadCostCoord P 1 : ℝ) + (quadCostCoord P 2 : ℝ) +
       (quadCostCoord P 3 : ℝ) + (quadCostCoord P 4 : ℝ) + (quadCostCoord P 5 : ℝ)) / (pS32 : ℝ) +
      (epsErr : ℝ) / (pS32 : ℝ) := by ring
    linarith
  rw [neg_div] at hsum_q hrem
  linarith

/-! ## 5. Algebraic Bridge to `uy2Core` & Recursive `checkFermatTree_sound` -/

private theorem qrDen_pos (q : QR) : (0 : Int) < qrDen q := by unfold qrDen; omega

private theorem qrToQ_eq_div (q : QR) : (qrToQ q : ℝ) = (q.n : ℝ) / (qrDen q : ℝ) := by
  rw [qrToQ_eq_real]; unfold qrDen; push_cast; rfl

private theorem qrPosIccB_sound {a b : QR} (h : qrPosIccB a b = true) :
    (0 : Int) < a.n ∧ (0 : ℝ) < (qrToQ a : ℝ) ∧ (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  unfold qrPosIccB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hda : (0 : ℝ) < (qrDen a : ℝ) := Int.cast_pos.mpr (qrDen_pos a)
  have ha_pos : (0 : ℝ) < (qrToQ a : ℝ) := by
    rw [qrToQ_eq_div]; exact div_pos (Int.cast_pos.mpr h.1) hda
  have hab : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
    exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (h.2)
  exact ⟨h.1, ha_pos, hab⟩

private theorem qr_le_real {a b : QR} (h : a.le b = true) : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (h)

private theorem qr_lt_real {a b : QR} (h : a.lt b = true) : (qrToQ a : ℝ) < (qrToQ b : ℝ) := by
  exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_lt _ _).mp (h)

private theorem diffSqNonnegB_sound {a2 b2 a3 b3 a4 : QR}
    (h : diffSqNonnegB a2 b2 a3 b3 a4 = true)
    {y2 y3 y4 : ℝ} (hy2l : (qrToQ a2 : ℝ) ≤ y2) (hy2h : y2 ≤ (qrToQ b2 : ℝ))
    (hy3l : (qrToQ a3 : ℝ) ≤ y3) (hy3h : y3 ≤ (qrToQ b3 : ℝ))
    (hy4l : (qrToQ a4 : ℝ) ≤ y4)
    (ha2 : 0 < (qrToQ a2 : ℝ)) (ha3 : 0 < (qrToQ a3 : ℝ)) (ha4 : 0 < (qrToQ a4 : ℝ)) :
    0 ≤ (y4 * y4) * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3) := by
  unfold diffSqNonnegB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hd2 : (0 : ℝ) < (qrDen b2 : ℝ) := Int.cast_pos.mpr (qrDen_pos b2)
  have hd3 : (0 : ℝ) < (qrDen a3 : ℝ) := Int.cast_pos.mpr (qrDen_pos a3)
  have hd4 : (0 : ℝ) < (qrDen a4 : ℝ) := Int.cast_pos.mpr (qrDen_pos a4)
  have hd2' : (0 : ℝ) < (qrDen a2 : ℝ) := Int.cast_pos.mpr (qrDen_pos a2)
  have hd3' : (0 : ℝ) < (qrDen b3 : ℝ) := Int.cast_pos.mpr (qrDen_pos b3)
  have h1r : ((b2.n : ℝ) * (b2.n : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a3 : ℝ) * (qrDen a3 : ℝ)) ≤
      ((a4.n : ℝ) * (a4.n : ℝ) * (qrDen a3 : ℝ) * (qrDen a3 : ℝ) +
       (a3.n : ℝ) * (a3.n : ℝ) * (qrDen a4 : ℝ) * (qrDen a4 : ℝ)) * ((qrDen b2 : ℝ) * (qrDen b2 : ℝ)) := by
    exact_mod_cast h.1
  have h2r : ((b3.n : ℝ) * (b3.n : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a2 : ℝ) * (qrDen a2 : ℝ)) ≤
      ((a4.n : ℝ) * (a4.n : ℝ) * (qrDen a2 : ℝ) * (qrDen a2 : ℝ) +
       (a2.n : ℝ) * (a2.n : ℝ) * (qrDen a4 : ℝ) * (qrDen a4 : ℝ)) * ((qrDen b3 : ℝ) * (qrDen b3 : ℝ)) := by
    exact_mod_cast h.2
  have hc1 : (qrToQ b2 : ℝ) * (qrToQ b2 : ℝ) ≤ (qrToQ a4 : ℝ) * (qrToQ a4 : ℝ) + (qrToQ a3 : ℝ) * (qrToQ a3 : ℝ) := by
    rw [qrToQ_eq_div, qrToQ_eq_div, qrToQ_eq_div]
    have hpos : (0 : ℝ) < ((qrDen b2 : ℝ) * (qrDen b2 : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a3 : ℝ) * (qrDen a3 : ℝ)) := by positivity
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    have hdiv := div_le_div_of_nonneg_right h1r (le_of_lt hpos)
    have hl : ((b2.n : ℝ) * (b2.n : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a3 : ℝ) * (qrDen a3 : ℝ)) /
        (((qrDen b2 : ℝ) * (qrDen b2 : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a3 : ℝ) * (qrDen a3 : ℝ))) =
        (b2.n : ℝ) * (b2.n : ℝ) / ((qrDen b2 : ℝ) * (qrDen b2 : ℝ)) := by field_simp
    have hr : ((a4.n : ℝ) * (a4.n : ℝ) * (qrDen a3 : ℝ) * (qrDen a3 : ℝ) +
         (a3.n : ℝ) * (a3.n : ℝ) * (qrDen a4 : ℝ) * (qrDen a4 : ℝ)) * ((qrDen b2 : ℝ) * (qrDen b2 : ℝ)) /
        (((qrDen b2 : ℝ) * (qrDen b2 : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a3 : ℝ) * (qrDen a3 : ℝ))) =
        (a4.n : ℝ) * (a4.n : ℝ) / ((qrDen a4 : ℝ) * (qrDen a4 : ℝ)) +
        (a3.n : ℝ) * (a3.n : ℝ) / ((qrDen a3 : ℝ) * (qrDen a3 : ℝ)) := by field_simp
    linarith
  have hc2 : (qrToQ b3 : ℝ) * (qrToQ b3 : ℝ) ≤ (qrToQ a4 : ℝ) * (qrToQ a4 : ℝ) + (qrToQ a2 : ℝ) * (qrToQ a2 : ℝ) := by
    rw [qrToQ_eq_div, qrToQ_eq_div, qrToQ_eq_div]
    have hpos : (0 : ℝ) < ((qrDen b3 : ℝ) * (qrDen b3 : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a2 : ℝ) * (qrDen a2 : ℝ)) := by positivity
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    have hdiv := div_le_div_of_nonneg_right h2r (le_of_lt hpos)
    have hl : ((b3.n : ℝ) * (b3.n : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a2 : ℝ) * (qrDen a2 : ℝ)) /
        (((qrDen b3 : ℝ) * (qrDen b3 : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a2 : ℝ) * (qrDen a2 : ℝ))) =
        (b3.n : ℝ) * (b3.n : ℝ) / ((qrDen b3 : ℝ) * (qrDen b3 : ℝ)) := by field_simp
    have hr : ((a4.n : ℝ) * (a4.n : ℝ) * (qrDen a2 : ℝ) * (qrDen a2 : ℝ) +
         (a2.n : ℝ) * (a2.n : ℝ) * (qrDen a4 : ℝ) * (qrDen a4 : ℝ)) * ((qrDen b3 : ℝ) * (qrDen b3 : ℝ)) /
        (((qrDen b3 : ℝ) * (qrDen b3 : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a2 : ℝ) * (qrDen a2 : ℝ))) =
        (a4.n : ℝ) * (a4.n : ℝ) / ((qrDen a4 : ℝ) * (qrDen a4 : ℝ)) +
        (a2.n : ℝ) * (a2.n : ℝ) / ((qrDen a2 : ℝ) * (qrDen a2 : ℝ)) := by field_simp
    linarith
  have hs1 : y2 * y2 - y3 * y3 ≤ y4 * y4 := by nlinarith
  have hs2 : y3 * y3 - y2 * y2 ≤ y4 * y4 := by nlinarith
  nlinarith

private theorem boxXIQ_sound {a b : QR} (hab : qrPosIccB a b = true) {y : ℝ}
    (hyl : (qrToQ a : ℝ) ≤ y) (hyh : y ≤ (qrToQ b : ℝ)) :
    iqMem (boxXIQ a b) (y * y) ∧ 0 ≤ (boxXIQ a b).hi := by
  obtain ⟨han, ha_pos, hab_le⟩ := qrPosIccB_sound hab
  have hda : (0 : Int) < qrDen a := qrDen_pos a
  have hdb : (0 : Int) < qrDen b := qrDen_pos b
  have hfl := iFlDiv_le (a.n * a.n * pS32) (qrDen a * qrDen a) (mul_pos hda hda)
  have hcl := le_iClDiv (b.n * b.n * pS32) (qrDen b * qrDen b) (mul_pos hdb hdb)
  have hp := pS32_pos
  have ha_sq : (qrToQ a : ℝ) * (qrToQ a : ℝ) ≤ y * y := by nlinarith
  have hb_sq : y * y ≤ (qrToQ b : ℝ) * (qrToQ b : ℝ) := by nlinarith
  have hmem : iqMem (boxXIQ a b) (y * y) := by
    unfold iqMem boxXIQ
    constructor
    · refine le_trans ?_ ha_sq
      rw [qrToQ_eq_div, div_le_iff₀ hp]
      push_cast at hfl
      calc (iFlDiv (a.n * a.n * pS32) (qrDen a * qrDen a) : ℝ)
          ≤ (a.n : ℝ) * (a.n : ℝ) * (pS32 : ℝ) / ((qrDen a : ℝ) * (qrDen a : ℝ)) := hfl
        _ = (a.n : ℝ) / (qrDen a : ℝ) * ((a.n : ℝ) / (qrDen a : ℝ)) * (pS32 : ℝ) := by ring
    · refine le_trans hb_sq ?_
      rw [qrToQ_eq_div, le_div_iff₀ hp]
      push_cast at hcl
      calc (b.n : ℝ) / (qrDen b : ℝ) * ((b.n : ℝ) / (qrDen b : ℝ)) * (pS32 : ℝ)
          = (b.n : ℝ) * (b.n : ℝ) * (pS32 : ℝ) / ((qrDen b : ℝ) * (qrDen b : ℝ)) := by ring
        _ ≤ (iClDiv (b.n * b.n * pS32) (qrDen b * qrDen b) : ℝ) := hcl
  have hhi_nn : 0 ≤ (boxXIQ a b).hi := by
    have h1 : (0 : ℝ) ≤ ((boxXIQ a b).hi : ℝ) / (pS32 : ℝ) := le_trans (mul_self_nonneg y) hmem.2
    have h2 : (0 : ℝ) ≤ ((boxXIQ a b).hi : ℝ) := (div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => by linarith)
    exact_mod_cast h2
  exact ⟨hmem, hhi_nn⟩

private theorem boxCW_sound {a b : QR} (hab : qrPosIccB a b = true) {y : ℝ}
    (hyl : (qrToQ a : ℝ) ≤ y) (hyh : y ≤ (qrToQ b : ℝ)) :
    let cw := boxCW a b
    let rc := ((qrToQ a : ℝ) * (qrToQ a : ℝ) + (qrToQ b : ℝ) * (qrToQ b : ℝ)) / 2
    let rw := ((qrToQ b : ℝ) * (qrToQ b : ℝ) - (qrToQ a : ℝ) * (qrToQ a : ℝ)) / 2
    iqMem cw.1 rc ∧ iqMem cw.2 rw ∧ 0 ≤ cw.1.lo ∧ 0 ≤ cw.2.lo ∧
      ∃ z : ℝ, |z| ≤ 1 ∧ y * y = rc + rw * z := by
  obtain ⟨han, ha_pos, hab_le⟩ := qrPosIccB_sound hab
  have hda : (0 : Int) < qrDen a := qrDen_pos a
  have hdb : (0 : Int) < qrDen b := qrDen_pos b
  have hda_r : (0 : ℝ) < (qrDen a : ℝ) := Int.cast_pos.mpr hda
  have hdb_r : (0 : ℝ) < (qrDen b : ℝ) := Int.cast_pos.mpr hdb
  have hden_pos : (0 : Int) < 2 * qrDen a * qrDen a * qrDen b * qrDen b := by positivity
  set xloN := a.n * a.n * qrDen b * qrDen b
  set xhiN := b.n * b.n * qrDen a * qrDen a
  set den := 2 * qrDen a * qrDen a * qrDen b * qrDen b
  have hrc_eq : ((xloN + xhiN : Int) : ℝ) / (den : ℝ) =
      ((qrToQ a : ℝ) * (qrToQ a : ℝ) + (qrToQ b : ℝ) * (qrToQ b : ℝ)) / 2 := by
    rw [qrToQ_eq_div, qrToQ_eq_div]; dsimp [xloN, xhiN, den]; push_cast; field_simp
  have hrw_eq : ((xhiN - xloN : Int) : ℝ) / (den : ℝ) =
      ((qrToQ b : ℝ) * (qrToQ b : ℝ) - (qrToQ a : ℝ) * (qrToQ a : ℝ)) / 2 := by
    rw [qrToQ_eq_div, qrToQ_eq_div]; dsimp [xloN, xhiN, den]; push_cast; field_simp
  have h1 : iqMem (boxCW a b).1 (((qrToQ a : ℝ) * (qrToQ a : ℝ) + (qrToQ b : ℝ) * (qrToQ b : ℝ)) / 2) := by
    rw [← hrc_eq]; exact iqMem_rat (xloN + xhiN) den hden_pos
  have h2 : iqMem (boxCW a b).2 (((qrToQ b : ℝ) * (qrToQ b : ℝ) - (qrToQ a : ℝ) * (qrToQ a : ℝ)) / 2) := by
    rw [← hrw_eq]; exact iqMem_rat (xhiN - xloN) den hden_pos
  have hxlo_le : xloN ≤ xhiN := by
    have hdiff : (0 : ℝ) ≤ ((xhiN - xloN : Int) : ℝ) / (den : ℝ) := by
      rw [hrw_eq]; nlinarith
    have hden_r : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden_pos
    have hnn : (0 : ℝ) ≤ ((xhiN - xloN : Int) : ℝ) := (div_nonneg_iff.mp hdiff).elim (fun h => h.1) (fun h => by linarith)
    have : (0 : Int) ≤ xhiN - xloN := by exact_mod_cast hnn
    omega
  have hc_nn : 0 ≤ (boxCW a b).1.lo := by
    dsimp only [boxCW, iqRat, iFlDiv]
    have hxlo_nn : 0 ≤ xloN := by dsimp [xloN]; positivity
    have hxhi_nn : 0 ≤ xhiN := le_trans hxlo_nn hxlo_le
    exact Int.ediv_nonneg (mul_nonneg (by omega) (by decide)) (le_of_lt hden_pos)
  have hw_nn : 0 ≤ (boxCW a b).2.lo := by
    dsimp only [boxCW, iqRat, iFlDiv]
    exact Int.ediv_nonneg (mul_nonneg (by omega) (by decide)) (le_of_lt hden_pos)
  refine ⟨h1, h2, hc_nn, hw_nn, ?_⟩
  by_cases heq : (qrToQ a : ℝ) = (qrToQ b : ℝ)
  · refine ⟨0, by norm_num, ?_⟩
    have hy : y = (qrToQ a : ℝ) := by linarith
    rw [hy, heq]; ring
  · have hlt : (qrToQ a : ℝ) < (qrToQ b : ℝ) := lt_of_le_of_ne hab_le heq
    set rc := ((qrToQ a : ℝ) * (qrToQ a : ℝ) + (qrToQ b : ℝ) * (qrToQ b : ℝ)) / 2
    set rw_ := ((qrToQ b : ℝ) * (qrToQ b : ℝ) - (qrToQ a : ℝ) * (qrToQ a : ℝ)) / 2
    have hrw_pos : 0 < rw_ := by dsimp [rw_]; nlinarith
    refine ⟨(y * y - rc) / rw_, ?_, by field_simp [ne_of_gt hrw_pos]; ring⟩
    rw [abs_le, le_div_iff₀ hrw_pos, div_le_iff₀ hrw_pos]
    constructor <;> (dsimp [rc, rw_]; nlinarith)

private theorem boxL4_sound {a b : QR} (hab : qrPosIccB a b = true) :
    let l4 := boxL4 a b
    let ra := (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ))
    let rb := 1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))
    iqMem l4.1 ra ∧ iqMem l4.2 rb ∧ 0 ≤ l4.1.lo ∧ 0 ≤ l4.2.lo ∧
      ∀ y : ℝ, (qrToQ a : ℝ) ≤ y → y ≤ (qrToQ b : ℝ) →
        0 < ra + rb * (y * y) ∧ ra + rb * (y * y) ≤ y := by
  obtain ⟨han, ha_pos, hab_le⟩ := qrPosIccB_sound hab
  have hda : (0 : Int) < qrDen a := qrDen_pos a
  have hdb : (0 : Int) < qrDen b := qrDen_pos b
  have hda_r : (0 : ℝ) < (qrDen a : ℝ) := Int.cast_pos.mpr hda
  have hdb_r : (0 : ℝ) < (qrDen b : ℝ) := Int.cast_pos.mpr hdb
  have hb_pos : (0 : ℝ) < (qrToQ b : ℝ) := lt_of_lt_of_le ha_pos hab_le
  have hbn : (0 : Int) < b.n := by
    have hpos : (0 : ℝ) < (b.n : ℝ) / (qrDen b : ℝ) := by rwa [← qrToQ_eq_div]
    have : (0 : ℝ) < (b.n : ℝ) := (div_pos_iff.mp hpos).elim (fun h => h.1) (fun h => by linarith)
    exact_mod_cast this
  set sumN := a.n * qrDen b + b.n * qrDen a
  have hsum_pos : (0 : Int) < sumN := by dsimp [sumN]; nlinarith
  have hsum_r : (0 : ℝ) < (qrToQ a : ℝ) + (qrToQ b : ℝ) := by linarith
  have hra_eq : ((a.n * b.n : Int) : ℝ) / (sumN : ℝ) =
      (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) := by
    rw [qrToQ_eq_div, qrToQ_eq_div]; dsimp [sumN]; push_cast; field_simp
  have hrb_eq : ((qrDen a * qrDen b : Int) : ℝ) / (sumN : ℝ) =
      1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) := by
    rw [qrToQ_eq_div, qrToQ_eq_div]; dsimp [sumN]; push_cast; field_simp
  have h1 := iqMem_rat (a.n * b.n) sumN hsum_pos
  have h2 := iqMem_rat (qrDen a * qrDen b) sumN hsum_pos
  rw [hra_eq] at h1; rw [hrb_eq] at h2
  have h1nn : 0 ≤ (boxL4 a b).1.lo := by
    dsimp only [boxL4, iqRat, iFlDiv]
    exact Int.ediv_nonneg (mul_nonneg (mul_nonneg (le_of_lt han) (le_of_lt hbn)) (by decide)) (le_of_lt hsum_pos)
  have h2nn : 0 ≤ (boxL4 a b).2.lo := by
    dsimp only [boxL4, iqRat, iFlDiv]
    exact Int.ediv_nonneg (mul_nonneg (mul_nonneg (le_of_lt hda) (le_of_lt hdb)) (by decide)) (le_of_lt hsum_pos)
  refine ⟨h1, h2, h1nn, h2nn, fun y hyl hyh => ?_⟩
  have hpos : 0 < (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) +
      1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) * (y * y) := by
    have h1p : 0 < (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) :=
      div_pos (mul_pos ha_pos hb_pos) hsum_r
    have h2p : 0 ≤ 1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) * (y * y) :=
      mul_nonneg (div_nonneg zero_le_one (le_of_lt hsum_r)) (mul_self_nonneg y)
    linarith
  have hle : (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) +
      1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) * (y * y) ≤ y := by
    have hdiff : y - ((qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) +
        1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) * (y * y)) =
        ((qrToQ b : ℝ) - y) * (y - (qrToQ a : ℝ)) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) := by
      field_simp [ne_of_gt hsum_r]; ring
    have hnn : 0 ≤ ((qrToQ b : ℝ) - y) * (y - (qrToQ a : ℝ)) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) :=
      div_nonneg (by nlinarith) (le_of_lt hsum_r)
    linarith
  exact ⟨hpos, hle⟩

private theorem boxEY_sound {a b : QR} (hab : qrPosIccB a b = true) {y : ℝ}
    (hyl : (qrToQ a : ℝ) ≤ y) (hyh : y ≤ (qrToQ b : ℝ)) :
    let ey := boxEY a b
    let mA := (iqMid ey.1 : ℝ) / (pS32 : ℝ)
    let mB := (iqMid ey.2 : ℝ) / (pS32 : ℝ)
    let d := iqRad ey.1 + pCl32 (iqRad ey.2 * (boxXIQ a b).hi)
    |rho y * y - (mA + mB * (y * y))| ≤ (d : ℝ) / (pS32 : ℝ) := by
  obtain ⟨han, ha_pos, hab_le⟩ := qrPosIccB_sound hab
  have hda : (0 : Int) < qrDen a := qrDen_pos a
  have hdb : (0 : Int) < qrDen b := qrDen_pos b
  have hda_r : (0 : ℝ) < (qrDen a : ℝ) := Int.cast_pos.mpr hda
  have hdb_r : (0 : ℝ) < (qrDen b : ℝ) := Int.cast_pos.mpr hdb
  have hb_pos : (0 : ℝ) < (qrToQ b : ℝ) := lt_of_lt_of_le ha_pos hab_le
  have hbn : (0 : Int) < b.n := by
    have hpos : (0 : ℝ) < (b.n : ℝ) / (qrDen b : ℝ) := by rwa [← qrToQ_eq_div]
    have : (0 : ℝ) < (b.n : ℝ) := (div_pos_iff.mp hpos).elim (fun h => h.1) (fun h => by linarith)
    exact_mod_cast this
  set sumN := a.n * qrDen b + b.n * qrDen a
  have hsum_pos : (0 : Int) < sumN := by dsimp [sumN]; nlinarith
  have hsum_r : (0 : ℝ) < (qrToQ a : ℝ) + (qrToQ b : ℝ) := by linarith
  have hp := pS32_pos
  -- Secant decomposition `y = cy + (1 / (a + b)) * y^2` with `cy ∈ [a*b/(a+b), (a+b)/4]`
  set cy : ℝ := y - (y * y) / ((qrToQ a : ℝ) + (qrToQ b : ℝ))
  have hcy_lo : (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) ≤ cy := by
    have hdiff : cy - (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) =
        ((qrToQ b : ℝ) - y) * (y - (qrToQ a : ℝ)) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) := by
      dsimp [cy]; field_simp [ne_of_gt hsum_r]; ring
    have hnn : 0 ≤ ((qrToQ b : ℝ) - y) * (y - (qrToQ a : ℝ)) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) :=
      div_nonneg (by nlinarith) (le_of_lt hsum_r)
    linarith
  have hcy_hi : cy ≤ ((qrToQ a : ℝ) + (qrToQ b : ℝ)) / 4 := by
    have hdiff : ((qrToQ a : ℝ) + (qrToQ b : ℝ)) / 4 - cy =
        (2 * y - ((qrToQ a : ℝ) + (qrToQ b : ℝ))) ^ 2 / (4 * ((qrToQ a : ℝ) + (qrToQ b : ℝ))) := by
      dsimp [cy]; field_simp [ne_of_gt hsum_r]; ring
    have hnn : 0 ≤ (2 * y - ((qrToQ a : ℝ) + (qrToQ b : ℝ))) ^ 2 / (4 * ((qrToQ a : ℝ) + (qrToQ b : ℝ))) :=
      div_nonneg (sq_nonneg _) (by linarith)
    linarith
  -- Show `abIv` encloses `cy` and `invSum` encloses `1 / (a + b)`
  let abIv : IQ := ⟨iFlDiv (a.n * b.n * pS32) sumN, iClDiv (sumN * pS32) (4 * qrDen a * qrDen b)⟩
  let invSum : IQ := iqRat (qrDen a * qrDen b) sumN
  have habIv_mem : iqMem abIv cy := by
    unfold iqMem; dsimp only [abIv]
    have hfl := iFlDiv_le (a.n * b.n * pS32) sumN hsum_pos
    have hcl := le_iClDiv (sumN * pS32) (4 * qrDen a * qrDen b) (by positivity)
    push_cast at hfl hcl
    constructor
    · refine le_trans ?_ hcy_lo
      rw [div_le_iff₀ hp, qrToQ_eq_div, qrToQ_eq_div]
      calc (iFlDiv (a.n * b.n * pS32) sumN : ℝ) ≤ (a.n : ℝ) * (b.n : ℝ) * (pS32 : ℝ) / (sumN : ℝ) := hfl
        _ = (a.n : ℝ) / (qrDen a : ℝ) * ((b.n : ℝ) / (qrDen b : ℝ)) /
            ((a.n : ℝ) / (qrDen a : ℝ) + (b.n : ℝ) / (qrDen b : ℝ)) * (pS32 : ℝ) := by
          dsimp [sumN]; push_cast; field_simp
    · refine le_trans hcy_hi ?_
      rw [le_div_iff₀ hp, qrToQ_eq_div, qrToQ_eq_div]
      calc ((a.n : ℝ) / (qrDen a : ℝ) + (b.n : ℝ) / (qrDen b : ℝ)) / 4 * (pS32 : ℝ)
          = (sumN : ℝ) * (pS32 : ℝ) / (4 * (qrDen a : ℝ) * (qrDen b : ℝ)) := by
            dsimp [sumN]; push_cast; field_simp
        _ ≤ (iClDiv (sumN * pS32) (4 * qrDen a * qrDen b) : ℝ) := hcl
  have hinv_mem : iqMem invSum (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) := by
    have h := iqMem_rat (qrDen a * qrDen b) sumN hsum_pos
    have heq : ((qrDen a * qrDen b : Int) : ℝ) / (sumN : ℝ) = 1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) := by
      rw [qrToQ_eq_div, qrToQ_eq_div]; dsimp [sumN]; push_cast; field_simp
    rwa [heq] at h
  have habIv_nn : 0 ≤ abIv.lo := by
    dsimp only [abIv, iFlDiv]
    exact Int.ediv_nonneg (mul_nonneg (mul_nonneg (le_of_lt han) (le_of_lt hbn)) (by decide)) (le_of_lt hsum_pos)
  have hinv_nn : 0 ≤ invSum.lo := by
    dsimp only [invSum, iqRat, iFlDiv]
    exact Int.ediv_nonneg (mul_nonneg (mul_nonneg (le_of_lt hda) (le_of_lt hdb)) (by decide)) (le_of_lt hsum_pos)
  set rs : ℝ := (25 / 13 : ℝ) * const1
  have heyA_mem : iqMem (boxEY a b).1 ((1 - 2 * rs) * cy) := by
    simpa [boxEY, abIv] using iqMulNN_mem iqR0_mem habIv_mem habIv_nn
  have heyB_mem : iqMem (boxEY a b).2 ((1 - 2 * rs) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs) := by
    simpa [boxEY, invSum] using iqAdd_mem (iqMulNN_mem iqR0_mem hinv_mem hinv_nn) iqRhoSlope_mem
  have hrho_eq : rho y * y =
      ((1 - 2 * rs) * cy) + ((1 - 2 * rs) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs) * (y * y) := by
    rw [rho_eq]; dsimp [cy, rs]; field_simp [ne_of_gt hsum_r]; ring
  have hradA := iqMid_rad_mem heyA_mem
  have hradB := iqMid_rad_mem heyB_mem
  obtain ⟨hx_mem, hx_nn⟩ := boxXIQ_sound hab hyl hyh
  have hclB := le_pCl32 (iqRad (boxEY a b).2 * (boxXIQ a b).hi)
  push_cast at hclB
  have hradB_nn : 0 ≤ (iqRad (boxEY a b).2 : ℝ) / (pS32 : ℝ) := le_trans (abs_nonneg _) hradB
  have hxy_bound : |((1 - 2 * rs) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs -
        (iqMid (boxEY a b).2 : ℝ) / (pS32 : ℝ)) * (y * y)| ≤
      (pCl32 (iqRad (boxEY a b).2 * (boxXIQ a b).hi) : ℝ) / (pS32 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (mul_self_nonneg y)]
    have h1 := mul_le_mul hradB hx_mem.2 (mul_self_nonneg y) hradB_nn
    have h2 : (iqRad (boxEY a b).2 : ℝ) / (pS32 : ℝ) * (((boxXIQ a b).hi : ℝ) / (pS32 : ℝ)) =
        (iqRad (boxEY a b).2 : ℝ) * ((boxXIQ a b).hi : ℝ) / ((pS32 : ℝ) * (pS32 : ℝ)) := by ring
    linarith
  have hdiff_eq : rho y * y - ((iqMid (boxEY a b).1 : ℝ) / (pS32 : ℝ) +
        (iqMid (boxEY a b).2 : ℝ) / (pS32 : ℝ) * (y * y)) =
      ((1 - 2 * rs) * cy - (iqMid (boxEY a b).1 : ℝ) / (pS32 : ℝ)) +
      ((1 - 2 * rs) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs -
        (iqMid (boxEY a b).2 : ℝ) / (pS32 : ℝ)) * (y * y) := by
    rw [hrho_eq]; ring
  dsimp only
  rw [hdiff_eq]
  have htri := abs_add_le
    ((1 - 2 * rs) * cy - (iqMid (boxEY a b).1 : ℝ) / (pS32 : ℝ))
    (((1 - 2 * rs) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs -
      (iqMid (boxEY a b).2 : ℝ) / (pS32 : ℝ)) * (y * y))
  rw [Int.cast_add, add_div]
  linarith

private theorem coarseAbsC123_sound {i1 i2 i3 i4 i5 i6 : IQ} {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : iqMem i1 x1) (h2 : iqMem i2 x2) (h3 : iqMem i3 x3)
    (h4 : iqMem i4 x4) (h5 : iqMem i5 x5) (h6 : iqMem i6 x6) :
    let ac := coarseAbsC123 i1 i2 i3 i4 i5 i6
    |rC1 x1 x2 x3 x4 x5 x6| ≤ (ac.1 : ℝ) / (pS32 : ℝ) ∧
    |rC2 x1 x2 x3 x4 x5 x6| ≤ (ac.2.1 : ℝ) / (pS32 : ℝ) ∧
    |rC3 x1 x2 x3 x4 x5 x6| ≤ (ac.2.2 : ℝ) / (pS32 : ℝ) := by
  have ha1 := iqSub_mem (iqAdd_mem h2 h3) h4
  have ha2 := iqSub_mem (iqAdd_mem h1 h3) h5
  have ha3 := iqSub_mem (iqAdd_mem h1 h2) h6
  have hS := iqAdd_mem (iqAdd_mem (iqAdd_mem h1 h2) h3) (iqAdd_mem (iqAdd_mem h4 h5) h6)
  have hDp := iqAdd_mem (iqMul_mem (iqSub_mem h5 h3) (iqSub_mem h2 h6))
    (iqMul_mem h1 (iqSub_mem (iqSub_mem hS (iqMulInt_mem 2 h1)) (iqMulInt_mem 3 h4)))
  have hx23 := iqMul_mem h2 h3
  have ha1s := iqMul_mem ha1 ha1
  have hu := iqSub_mem (iqMulInt_mem 4 hx23) ha1s
  have hD := iqAdd_mem (iqSub_mem (iqSub_mem (iqSub_mem (iqMulInt_mem 4 (iqMul_mem h1 hx23))
    (iqMul_mem h1 ha1s)) (iqMul_mem h2 (iqMul_mem ha2 ha2))) (iqMul_mem h3 (iqMul_mem ha3 ha3)))
    (iqMul_mem (iqMul_mem ha1 ha2) ha3)
  have hK2 := iqAdd_mem (iqMul_mem h3 (iqSub_mem (iqAdd_mem (iqMulInt_mem 2 h3) (iqMulInt_mem 3 h6)) hS))
    (iqMul_mem (iqSub_mem h2 h4) (iqSub_mem h1 h5))
  have hK3 := iqAdd_mem (iqMul_mem h2 (iqSub_mem (iqAdd_mem (iqMulInt_mem 2 h2) (iqMulInt_mem 3 h5)) hS))
    (iqMul_mem (iqSub_mem h3 h4) (iqSub_mem h1 h6))
  have hDpx := iqAdd_mem hD (iqMul_mem h4 hDp)
  have hx4D := iqMul_mem h4 hD
  have hC1 := iqSub_mem (iqMul_mem hu hDpx) (iqMul_mem (iqMulInt_mem 4 hx4D) ha1)
  have hC2 := iqAdd_mem (iqMul_mem hK2 hDpx) (iqMul_mem (iqMulInt_mem 2 hx4D) ha2)
  have hC3 := iqAdd_mem (iqMul_mem hK3 hDpx) (iqMul_mem (iqMulInt_mem 2 hx4D) ha3)
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (iqAbs_mem hC1); congr 1; unfold rC1 deltaX; push_cast; ring
  · refine le_trans (le_of_eq ?_) (iqAbs_mem hC2); congr 1; unfold rC2 deltaX; push_cast; ring
  · refine le_trans (le_of_eq ?_) (iqAbs_mem hC3); congr 1; unfold rC3 deltaX; push_cast; ring

-- Exact algebraic identity connecting `uy2Core` to `(rC1, rC2, rC3)`!
private theorem uy2Core_algebra (cLin y1 y2 y3 y4 y5 y6 : ℝ)
    (hy4 : y4 ≠ 0) (hd : deltaY y1 y2 y3 y4 y5 y6 ≠ 0) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
    y4 * deltaY y1 y2 y3 y4 y5 y6 * uy2Core cLin y1 y2 y3 y4 y5 y6 =
      2 * y2 * y3 *
        (y4 * (rho y1 * y1 * rC1 x1 x2 x3 x4 x5 x6 +
               rho y2 * y2 * rC2 x1 x2 x3 x4 x5 x6 +
               rho y3 * y3 * rC3 x1 x2 x3 x4 x5 x6) +
         cLin * (x4 * x4 - (x2 - x3) * (x2 - x3)) * deltaY y1 y2 y3 y4 y5 y6 *
           Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) := by
  dsimp only
  have hD_eq : deltaY y1 y2 y3 y4 y5 y6 = deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
  have hM : mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 *
        (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) +
         (y4*y4) * deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) -
      2 * (y4*y4) * deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) *
        mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 =
      2 * y2 * y3 *
        (rho y1 * y1 * rC1 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) +
         rho y2 * y2 * rC2 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) +
         rho y3 * y3 * rC3 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) := by
    unfold mPolyCore mpPolyCore rC1 rC2 rC3 deltaX deltaX4; ring
  unfold uy2Core
  by_cases hc : cLin = 0
  · subst hc; simp only [↓reduceIte, zero_mul, add_zero, hD_eq] at hd ⊢
    set DX := deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    set DP := deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    set MM := mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
    set MP := mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
    calc y4 * DX * (MM * (1 + y4 * y4 * (DP * DX⁻¹)) - 2 * (y4 * y4) * MP)
        = y4 * (MM * (DX + y4 * y4 * DP) - 2 * (y4 * y4) * DX * MP) := by field_simp [hd]
      _ = _ := by rw [hM]; ring
  · simp only [hc, ↓reduceIte, hD_eq] at hd ⊢
    set DX := deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    set DP := deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    set MM := mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
    set MP := mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
    calc y4 * DX * (MM * (1 + y4 * y4 * (DP * DX⁻¹)) - 2 * (y4 * y4) * MP +
          2 * cLin * (y2 * y3 * ((y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) * y4⁻¹) *
            Real.sqrt DX))
        = y4 * (MM * (DX + y4 * y4 * DP) - 2 * (y4 * y4) * DX * MP) +
          2 * y2 * y3 * (cLin * (y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) *
            DX * Real.sqrt DX) := by field_simp [hy4, hd]
      _ = _ := by rw [hM]; ring

private theorem deltaY_perm_eq (slot : Fin 3) (x : Fin 6 → ℝ) :
    deltaY (x (fCycPerm slot).1) (x (fCycPerm slot).2.1) (x (fCycPerm slot).2.2.1)
      (x (fCycPerm slot).2.2.2.1) (x (fCycPerm slot).2.2.2.2.1) (x (fCycPerm slot).2.2.2.2.2) =
      deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  fin_cases slot <;> (simp [fCycPerm, deltaY, deltaX]; try ring)

private theorem uy2Target_eq_perm (slot : Fin 3) (cLin : ℝ) (x : Fin 6 → ℝ) :
    uy2Target slot cLin x =
      uy2Core cLin (x (fCycPerm slot).1) (x (fCycPerm slot).2.1) (x (fCycPerm slot).2.2.1)
        (x (fCycPerm slot).2.2.2.1) (x (fCycPerm slot).2.2.2.2.1) (x (fCycPerm slot).2.2.2.2.2) := by
  fin_cases slot <;> rfl

private theorem sqrt_le_amgm {D s0 : ℝ} (hD : 0 < D) (hs0 : 0 < s0) :
    Real.sqrt D ≤ (s0 + D / s0) / 2 := by
  have hsq : 0 ≤ (Real.sqrt D - s0) ^ 2 := sq_nonneg _
  have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hD)
  have h2s : 2 * s0 * Real.sqrt D ≤ s0 * s0 + D := by nlinarith
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hmul := (le_div_iff₀ hs0).mpr (show (2 * Real.sqrt D - s0) * s0 ≤ D by linarith)
  linarith

private theorem pos_of_L4_and_amgm {L4 y4 Ptrue Qamgm Qtrue : ℝ}
    (hL4_pos : 0 < L4) (hL4_le_y4 : L4 ≤ y4) (hL4P_pos : 0 < L4 * Ptrue + Qamgm)
    (hQamgm_le_Qtrue : Qamgm ≤ Qtrue) (hQamgm_nonpos : Qamgm ≤ 0) :
    0 < y4 * Ptrue + Qtrue := by
  have hPtrue_pos : 0 < Ptrue := by nlinarith
  nlinarith

/-- **Main leaf soundness**: `checkUy2Leaf = true` implies `0 < uy2Target` on `tBox b` whenever `0 < deltaY`. -/
theorem checkUy2Leaf_sound (slot : Fin 3) (cLin s0 : QR) (useQuad : Bool) (b : CBox6)
    (hchk : checkUy2Leaf slot cLin s0 useQuad b = true)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x)
    (hd : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    0 < uy2Target slot (qrToQ cLin : ℝ) x := by
  rw [uy2Target_eq_perm]
  have hd_perm : 0 < deltaY (x (fCycPerm slot).1) (x (fCycPerm slot).2.1) (x (fCycPerm slot).2.2.1)
      (x (fCycPerm slot).2.2.2.1) (x (fCycPerm slot).2.2.2.2.1) (x (fCycPerm slot).2.2.2.2.2) := by
    rwa [deltaY_perm_eq slot x]
  unfold checkUy2Leaf at hchk
  have hcs : (decide (cLin.n ≤ 0) && decide (0 < s0.n)) = true := by
    by_contra hc; simp only [Bool.not_eq_true] at hc; simp [hc] at hchk
  simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  set i1 := (fCycPerm slot).1
  set i2 := (fCycPerm slot).2.1
  set i3 := (fCycPerm slot).2.2.1
  set i4 := (fCycPerm slot).2.2.2.1
  set i5 := (fCycPerm slot).2.2.2.2.1
  set i6 := (fCycPerm slot).2.2.2.2.2
  set a1 := b.lo i1; set b1 := b.hi i1
  set a2 := b.lo i2; set b2 := b.hi i2
  set a3 := b.lo i3; set b3 := b.hi i3
  set a4 := b.lo i4; set b4 := b.hi i4
  set a5 := b.lo i5; set b5 := b.hi i5
  set a6 := b.lo i6; set b6 := b.hi i6
  have hbox : (qrPosIccB a1 b1 && qrPosIccB a2 b2 && qrPosIccB a3 b3 &&
      qrPosIccB a4 b4 && qrPosIccB a5 b5 && qrPosIccB a6 b6 &&
      diffSqNonnegB a2 b2 a3 b3 a4) = true := by
    by_contra hb; simp only [Bool.not_eq_true] at hb
    simp only [hb, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
  simp only [hbox, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
  simp only [Bool.and_eq_true] at hbox
  obtain ⟨hc_le0, hs0_pos⟩ := hcs
  obtain ⟨⟨⟨⟨⟨⟨h1p, h2p⟩, h3p⟩, h4p⟩, h5p⟩, h6p⟩, hdsq⟩ := hbox
  · set y1 := x i1; set y2 := x i2; set y3 := x i3
    set y4 := x i4; set y5 := x i5; set y6 := x i6
    have hy1m := hx i1; have hy2m := hx i2; have hy3m := hx i3
    have hy4m := hx i4; have hy5m := hx i5; have hy6m := hx i6
    dsimp only [tBox] at hy1m hy2m hy3m hy4m hy5m hy6m
    obtain ⟨_, ha1_pos, _⟩ := qrPosIccB_sound h1p
    obtain ⟨_, ha2_pos, _⟩ := qrPosIccB_sound h2p
    obtain ⟨_, ha3_pos, _⟩ := qrPosIccB_sound h3p
    obtain ⟨_, ha4_pos, _⟩ := qrPosIccB_sound h4p
    obtain ⟨_, ha5_pos, _⟩ := qrPosIccB_sound h5p
    obtain ⟨_, ha6_pos, _⟩ := qrPosIccB_sound h6p
    have hy2_pos : 0 < y2 := lt_of_lt_of_le ha2_pos hy2m.1
    have hy3_pos : 0 < y3 := lt_of_lt_of_le ha3_pos hy3m.1
    have hy4_pos : 0 < y4 := lt_of_lt_of_le ha4_pos hy4m.1
    have hdiff_nn := diffSqNonnegB_sound hdsq hy2m.1 hy2m.2 hy3m.1 hy3m.2 hy4m.1 ha2_pos ha3_pos ha4_pos
    -- Rational parameters `cLin ≤ 0`, `s0 > 0`
    have hc_r : (qrToQ cLin : ℝ) ≤ 0 := by
      rw [qrToQ_eq_div]
      exact div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hc_le0) (le_of_lt (Int.cast_pos.mpr (qrDen_pos cLin)))
    have hs0_r : 0 < (qrToQ s0 : ℝ) := by
      rw [qrToQ_eq_div]
      exact div_pos (Int.cast_pos.mpr hs0_pos) (Int.cast_pos.mpr (qrDen_pos s0))
    have hq0s_mem : iqMem (iqRat (cLin.n * s0.n) (2 * qrDen cLin * qrDen s0))
        ((qrToQ cLin : ℝ) * (qrToQ s0 : ℝ) / 2) := by
      have hden : (0 : Int) < 2 * qrDen cLin * qrDen s0 := by
        have := qrDen_pos cLin; have := qrDen_pos s0; positivity
      have h := iqMem_rat (cLin.n * s0.n) (2 * qrDen cLin * qrDen s0) hden
      have heq : ((cLin.n * s0.n : Int) : ℝ) / ((2 * qrDen cLin * qrDen s0 : Int) : ℝ) =
          (qrToQ cLin : ℝ) * (qrToQ s0 : ℝ) / 2 := by
        rw [qrToQ_eq_div, qrToQ_eq_div]; push_cast; ring
      rwa [heq] at h
    have hq1s_mem : iqMem (iqRat (cLin.n * qrDen s0) (2 * qrDen cLin * s0.n))
        ((qrToQ cLin : ℝ) / (2 * (qrToQ s0 : ℝ))) := by
      have hden : (0 : Int) < 2 * qrDen cLin * s0.n := by
        have := qrDen_pos cLin; positivity
      have h := iqMem_rat (cLin.n * qrDen s0) (2 * qrDen cLin * s0.n) hden
      have hds_ne : (qrDen s0 : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr (qrDen_pos s0))
      have hs0n_ne : (s0.n : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hs0_pos)
      have heq : ((cLin.n * qrDen s0 : Int) : ℝ) / ((2 * qrDen cLin * s0.n : Int) : ℝ) =
          (qrToQ cLin : ℝ) / (2 * (qrToQ s0 : ℝ)) := by
        rw [qrToQ_eq_div, qrToQ_eq_div]; push_cast; field_simp [hds_ne, hs0n_ne]
      rwa [heq] at h
    -- Build the real polynomial `R_tot` enclosed by `tot`
    set ey1 := boxEY a1 b1; set ey2 := boxEY a2 b2; set ey3 := boxEY a3 b3
    set m1A := iqMid ey1.1; set m1B := iqMid ey1.2
    set m2A := iqMid ey2.1; set m2B := iqMid ey2.2
    set m3A := iqMid ey3.1; set m3B := iqMid ey3.2
    have hm_self : ∀ k : Int, iqMem ⟨k, k⟩ ((k : ℝ) / (pS32 : ℝ)) := fun k => ⟨le_refl _, le_refl _⟩
    obtain ⟨R1, hR1, hev1⟩ := encl6_mulLinZ0 (hm_self m1A) (hm_self m1B) zC1
    obtain ⟨R2, hR2, hev2⟩ := encl6_mulLinZ1 (hm_self m2A) (hm_self m2B) zC2
    obtain ⟨R3, hR3, hev3⟩ := encl6_mulLinZ2 (hm_self m3A) (hm_self m3B) zC3
    obtain ⟨hl4A_mem, hl4B_mem, hl4A_nn, hl4B_nn, hl4_prop⟩ := boxL4_sound h4p
    obtain ⟨R_p, hRp, hevp⟩ := encl6_mulLinP3NN hl4A_mem hl4B_mem hl4A_nn hl4B_nn
      (encl6_add (encl6_add hR1 hR2) hR3)
    have hRq := encl6_add (encl6_scZ6 hq0s_mem zQ0) (encl6_scZ6 hq1s_mem zQ1)
    have hRtot := encl6_add hRp hRq
    -- Apply `shift6_sound` using `boxCW_sound`
    obtain ⟨hc1, hw1, hc1n, hw1n, z1, hz1, hx1_eq⟩ := boxCW_sound h1p hy1m.1 hy1m.2
    obtain ⟨hc2, hw2, hc2n, hw2n, z2, hz2, hx2_eq⟩ := boxCW_sound h2p hy2m.1 hy2m.2
    obtain ⟨hc3, hw3, hc3n, hw3n, z3, hz3, hx3_eq⟩ := boxCW_sound h3p hy3m.1 hy3m.2
    obtain ⟨hc4, hw4, hc4n, hw4n, z4, hz4, hx4_eq⟩ := boxCW_sound h4p hy4m.1 hy4m.2
    obtain ⟨hc5, hw5, hc5n, hw5n, z5, hz5, hx5_eq⟩ := boxCW_sound h5p hy5m.1 hy5m.2
    obtain ⟨hc6, hw6, hc6n, hw6n, z6, hz6, hx6_eq⟩ := boxCW_sound h6p hy6m.1 hy6m.2
    obtain ⟨Rsh, hRsh, hevsh⟩ := shift6_sound
      hc1 hw1 hc2 hw2 hc3 hw3 hc4 hw4 hc5 hw5 hc6 hw6
      hc1n hw1n hc2n hw2n hc3n hw3n hc4n hw4n hc5n hw5n hc6n hw6n _ _ hRtot
    -- Bound from `checkBound0P6` or `checkQuadP6`
    set xi1 := boxXIQ a1 b1; set xi2 := boxXIQ a2 b2; set xi3 := boxXIQ a3 b3
    set xi4 := boxXIQ a4 b4; set xi5 := boxXIQ a5 b5; set xi6 := boxXIQ a6 b6
    set ac := coarseAbsC123 xi1 xi2 xi3 xi4 xi5 xi6
    set d1 := iqRad ey1.1 + pCl32 (iqRad ey1.2 * xi1.hi)
    set d2 := iqRad ey2.1 + pCl32 (iqRad ey2.2 * xi2.hi)
    set d3 := iqRad ey3.1 + pCl32 (iqRad ey3.2 * xi3.hi)
    set l4Hi := (iqQR b4).hi
    set epsErr := pCl32 (l4Hi * (pCl32 (d1 * ac.1) + pCl32 (d2 * ac.2.1) + pCl32 (d3 * ac.2.2)))
    have hgt : (epsErr : ℝ) / (pS32 : ℝ) < evalR6 z1 z2 z3 z4 z5 z6 Rsh := by
      cases useQuad with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hchk
          exact checkBound0P6_sound hRsh hchk hz1 hz2 hz3 hz4 hz5 hz6
      | true =>
          simp only [↓reduceIte] at hchk
          exact checkQuadP6_sound hRsh hchk hz1 hz2 hz3 hz4 hz5 hz6
    -- Evaluate `Rsh` at `(z1..z6)` = `L4(x4) * P_mid + Q_amgm`
    set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
    set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
    set L4 : ℝ := (qrToQ a4 : ℝ) * (qrToQ b4 : ℝ) / ((qrToQ a4 : ℝ) + (qrToQ b4 : ℝ)) +
      1 / ((qrToQ a4 : ℝ) + (qrToQ b4 : ℝ)) * x4
    set Pmid : ℝ := ((m1A : ℝ) / (pS32 : ℝ) + (m1B : ℝ) / (pS32 : ℝ) * x1) * rC1 x1 x2 x3 x4 x5 x6 +
                    ((m2A : ℝ) / (pS32 : ℝ) + (m2B : ℝ) / (pS32 : ℝ) * x2) * rC2 x1 x2 x3 x4 x5 x6 +
                    ((m3A : ℝ) / (pS32 : ℝ) + (m3B : ℝ) / (pS32 : ℝ) * x3) * rC3 x1 x2 x3 x4 x5 x6
    set Qamgm : ℝ := ((qrToQ cLin : ℝ) * (qrToQ s0 : ℝ) / 2) * ((x4 * x4 - (x2 - x3) * (x2 - x3)) * deltaX x1 x2 x3 x4 x5 x6) +
                     ((qrToQ cLin : ℝ) / (2 * (qrToQ s0 : ℝ))) * ((x4 * x4 - (x2 - x3) * (x2 - x3)) * deltaX x1 x2 x3 x4 x5 x6 * deltaX x1 x2 x3 x4 x5 x6)
    have hRsh_val : evalR6 z1 z2 z3 z4 z5 z6 Rsh = L4 * Pmid + Qamgm := by
      rw [hevsh, ← hx1_eq, ← hx2_eq, ← hx3_eq, ← hx4_eq, ← hx5_eq, ← hx6_eq,
          evalR6_add, hevp, evalR6_add, evalR6_add, hev1, hev2, hev3,
          evalR6_add, evalR6_liftZ6, evalR6_liftZ6,
          evalZ6_zC1, evalZ6_zC2, evalZ6_zC3, evalZ6_zQ0, evalZ6_zQ1]
    rw [hRsh_val] at hgt
    -- Linearization residual bound: `|L4 * (Ptrue - Pmid)| ≤ epsErr / pS32`
    set Ptrue : ℝ := rho y1 * y1 * rC1 x1 x2 x3 x4 x5 x6 +
                     rho y2 * y2 * rC2 x1 x2 x3 x4 x5 x6 +
                     rho y3 * y3 * rC3 x1 x2 x3 x4 x5 x6
    obtain ⟨hL4_pos, hL4_le_y4⟩ := hl4_prop y4 hy4m.1 hy4m.2
    have hL4_hi : L4 ≤ (l4Hi : ℝ) / (pS32 : ℝ) :=
      le_trans hL4_le_y4 (le_trans hy4m.2 (iqMem_qr b4).2)
    have hl4Hi_nn : (0 : ℝ) ≤ (l4Hi : ℝ) / (pS32 : ℝ) := le_trans (le_of_lt hL4_pos) hL4_hi
    have hey1_err := boxEY_sound h1p hy1m.1 hy1m.2
    have hey2_err := boxEY_sound h2p hy2m.1 hy2m.2
    have hey3_err := boxEY_sound h3p hy3m.1 hy3m.2
    obtain ⟨hx1m, _⟩ := boxXIQ_sound h1p hy1m.1 hy1m.2
    obtain ⟨hx2m, _⟩ := boxXIQ_sound h2p hy2m.1 hy2m.2
    obtain ⟨hx3m, _⟩ := boxXIQ_sound h3p hy3m.1 hy3m.2
    obtain ⟨hx4m, _⟩ := boxXIQ_sound h4p hy4m.1 hy4m.2
    obtain ⟨hx5m, _⟩ := boxXIQ_sound h5p hy5m.1 hy5m.2
    obtain ⟨hx6m, _⟩ := boxXIQ_sound h6p hy6m.1 hy6m.2
    obtain ⟨hac1, hac2, hac3⟩ := coarseAbsC123_sound hx1m hx2m hx3m hx4m hx5m hx6m
    have hterm_err : ∀ (err c : ℝ) (dI acI : Int),
        |err| ≤ (dI : ℝ) / (pS32 : ℝ) → |c| ≤ (acI : ℝ) / (pS32 : ℝ) →
        |err * c| ≤ (pCl32 (dI * acI) : ℝ) / (pS32 : ℝ) := by
      intro err c dI acI hdI hacI
      have h1 := mul_le_mul hdI hacI (abs_nonneg c) (le_trans (abs_nonneg err) hdI)
      have h2 := le_pCl32 (dI * acI); push_cast at h2
      rw [abs_mul]
      have h3 : (dI : ℝ) / (pS32 : ℝ) * ((acI : ℝ) / (pS32 : ℝ)) =
          (dI : ℝ) * (acI : ℝ) / ((pS32 : ℝ) * (pS32 : ℝ)) := by ring
      linarith
    have he1 := hterm_err _ _ d1 ac.1 hey1_err hac1
    have he2 := hterm_err _ _ d2 ac.2.1 hey2_err hac2
    have he3 := hterm_err _ _ d3 ac.2.2 hey3_err hac3
    have hPdiff : |Ptrue - Pmid| ≤
        ((pCl32 (d1 * ac.1) : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) + (pCl32 (d3 * ac.2.2) : ℝ)) / (pS32 : ℝ) := by
      have hsub : Ptrue - Pmid =
          (rho y1 * y1 - ((m1A : ℝ) / (pS32 : ℝ) + (m1B : ℝ) / (pS32 : ℝ) * x1)) * rC1 x1 x2 x3 x4 x5 x6 +
          (rho y2 * y2 - ((m2A : ℝ) / (pS32 : ℝ) + (m2B : ℝ) / (pS32 : ℝ) * x2)) * rC2 x1 x2 x3 x4 x5 x6 +
          (rho y3 * y3 - ((m3A : ℝ) / (pS32 : ℝ) + (m3B : ℝ) / (pS32 : ℝ) * x3)) * rC3 x1 x2 x3 x4 x5 x6 := by
        dsimp [Ptrue, Pmid]; ring
      rw [hsub]
      have htri1 := abs_add_le
        ((rho y1 * y1 - ((m1A : ℝ) / (pS32 : ℝ) + (m1B : ℝ) / (pS32 : ℝ) * x1)) * rC1 x1 x2 x3 x4 x5 x6 +
         (rho y2 * y2 - ((m2A : ℝ) / (pS32 : ℝ) + (m2B : ℝ) / (pS32 : ℝ) * x2)) * rC2 x1 x2 x3 x4 x5 x6)
        ((rho y3 * y3 - ((m3A : ℝ) / (pS32 : ℝ) + (m3B : ℝ) / (pS32 : ℝ) * x3)) * rC3 x1 x2 x3 x4 x5 x6)
      have htri2 := abs_add_le
        ((rho y1 * y1 - ((m1A : ℝ) / (pS32 : ℝ) + (m1B : ℝ) / (pS32 : ℝ) * x1)) * rC1 x1 x2 x3 x4 x5 x6)
        ((rho y2 * y2 - ((m2A : ℝ) / (pS32 : ℝ) + (m2B : ℝ) / (pS32 : ℝ) * x2)) * rC2 x1 x2 x3 x4 x5 x6)
      have hadd_div : ((pCl32 (d1 * ac.1) : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) + (pCl32 (d3 * ac.2.2) : ℝ)) / (pS32 : ℝ) =
          (pCl32 (d1 * ac.1) : ℝ) / (pS32 : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) / (pS32 : ℝ) +
          (pCl32 (d3 * ac.2.2) : ℝ) / (pS32 : ℝ) := by ring
      linarith
    have hLPdiff : |L4 * (Ptrue - Pmid)| ≤ (epsErr : ℝ) / (pS32 : ℝ) := by
      rw [abs_mul, abs_of_pos hL4_pos]
      have hmul := mul_le_mul hL4_hi hPdiff (abs_nonneg _) hl4Hi_nn
      have hcl_e := le_pCl32 (l4Hi * (pCl32 (d1 * ac.1) + pCl32 (d2 * ac.2.1) + pCl32 (d3 * ac.2.2)))
      push_cast at hcl_e
      have hrew : (l4Hi : ℝ) / (pS32 : ℝ) *
          (((pCl32 (d1 * ac.1) : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) + (pCl32 (d3 * ac.2.2) : ℝ)) / (pS32 : ℝ)) =
          (l4Hi : ℝ) * ((pCl32 (d1 * ac.1) : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) + (pCl32 (d3 * ac.2.2) : ℝ)) /
          ((pS32 : ℝ) * (pS32 : ℝ)) := by ring
      dsimp only [epsErr]; linarith
    have hL4P_pos : 0 < L4 * Ptrue + Qamgm := by
      have hlow := (abs_le.mp hLPdiff).1
      linarith
    -- AM-GM on `sqrt(D)` + `Qamgm ≤ 0` -> `Ptrue > 0` -> `y4 * Ptrue + Qtrue > 0`!
    set D : ℝ := deltaX x1 x2 x3 x4 x5 x6
    have hD_pos : 0 < D := hd_perm
    have hamgm : Real.sqrt D ≤ ((qrToQ s0 : ℝ) + D / (qrToQ s0 : ℝ)) / 2 :=
      sqrt_le_amgm hD_pos hs0_r
    set Qtrue : ℝ := (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D * Real.sqrt D
    have hQfac : Qamgm = (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D *
        (((qrToQ s0 : ℝ) + D / (qrToQ s0 : ℝ)) / 2) := by
      dsimp only [Qamgm]; field_simp [ne_of_gt hs0_r]; ring
    have hcoef : (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc_r hdiff_nn) (le_of_lt hD_pos)
    have hQamgm_le_Qtrue : Qamgm ≤ Qtrue := by
      rw [hQfac]; exact mul_le_mul_of_nonpos_left hamgm hcoef
    have hQamgm_nonpos : Qamgm ≤ 0 := by
      rw [hQfac]
      exact mul_nonpos_of_nonpos_of_nonneg hcoef (div_nonneg (add_nonneg (le_of_lt hs0_r) (div_nonneg (le_of_lt hD_pos) (le_of_lt hs0_r))) (by norm_num))
    have hnum_pos : 0 < y4 * Ptrue + Qtrue :=
      pos_of_L4_and_amgm hL4_pos hL4_le_y4 hL4P_pos hQamgm_le_Qtrue hQamgm_nonpos
    have halg := uy2Core_algebra (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6 (ne_of_gt hy4_pos) (ne_of_gt hd_perm)
    have hprod_pos : 0 < y4 * deltaY y1 y2 y3 y4 y5 y6 * uy2Core (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6 := by
      rw [halg]; exact mul_pos (mul_pos (mul_pos (by norm_num) hy2_pos) hy3_pos) hnum_pos
    have hden_pos : 0 < y4 * deltaY y1 y2 y3 y4 y5 y6 := mul_pos hy4_pos hd_perm
    exact (mul_pos_iff_of_pos_left hden_pos).mp hprod_pos

/-- **Full recursive tree soundness**: `checkFermatTree slot cLin symPairs root tree = true`
implies `0 < uy2Target slot (qrToQ cLin : ℝ) x` on `tBox root` for every symmetry-ordered point
with `0 < deltaY`! -/
theorem checkFermatTree_sound (slot : Fin 3) (cLin : QR) (symPairs : List (Fin 6 × Fin 6))
    (root : CBox6) (tree : FermatTree)
    (hchk : checkFermatTree slot cLin symPairs root tree = true) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x →
      (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
      0 < uy2Target slot (qrToQ cLin : ℝ) x := by
  induction tree generalizing root with
  | leaf s0 useQuad =>
      intro x hx _ hd
      exact checkUy2Leaf_sound slot cLin s0 useQuad root hchk x hx hd
  | bisect dim cut l r ihl ihr =>
      intro x hx hsym hd
      simp only [checkFermatTree, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨_, _⟩, hL⟩, hR⟩ := hchk
      by_cases hle : x dim ≤ (qrToQ cut : ℝ)
      · refine ihl (boxSplitLeft root dim cut) hL x (fun i => ?_) hsym hd
        unfold tBox boxSplitLeft
        by_cases hi : i = dim
        · subst hi; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [if_neg hi]; exact hx i
      · refine ihr (boxSplitRight root dim cut) hR x (fun i => ?_) hsym hd
        unfold tBox boxSplitRight
        by_cases hi : i = dim
        · subst hi; simp only [↓reduceIte]; exact ⟨le_of_not_ge hle, (hx i).2⟩
        · simp only [if_neg hi]; exact hx i
  | symPrune a b =>
      intro x hx hsym _
      simp only [checkFermatTree, Bool.and_eq_true] at hchk
      have hmem : (a, b) ∈ symPairs := by
        unfold memSymPair at hchk
        obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp hchk.1
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rcases p with ⟨p1, p2⟩; dsimp only at heq; obtain ⟨he1, he2⟩ := heq; subst he1; subst he2; exact hp
      have hle : x a ≤ x b := hsym (a, b) hmem
      have hlt : (qrToQ (root.hi b) : ℝ) < (qrToQ (root.lo a) : ℝ) := qr_lt_real hchk.2
      have hxa : (qrToQ (root.lo a) : ℝ) ≤ x a := (hx a).1
      have hxb : x b ≤ (qrToQ (root.hi b) : ℝ) := (hx b).2
      linarith

/-- Simultaneous `(y2, y5) ↔ (y3, y6)` symmetry of `uy2Core` (for symmetric boxes with `symPairs = [(1, 2)]`). -/
theorem uy2Core_swap2356 (cLin y1 y2 y3 y4 y5 y6 : ℝ) :
    uy2Core cLin y1 y3 y2 y4 y6 y5 = uy2Core cLin y1 y2 y3 y4 y5 y6 := by
  have hd : deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
  have hdp : deltaX4 (y1*y1) (y3*y3) (y2*y2) (y4*y4) (y6*y6) (y5*y5) =
      deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold deltaX4; ring
  have hm : mPolyCore (rho y1) (rho y3) (rho y2) y1 y3 y2 y4 y6 y5 =
      mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 := by unfold mPolyCore deltaX4; ring
  have hmp : mpPolyCore (rho y1) (rho y3) (rho y2) y1 y3 y2 y4 y6 y5 =
      mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 := by unfold mpPolyCore deltaX4; ring
  unfold uy2Core; dsimp only; rw [hd, hdp, hm, hmp]; split_ifs <;> ring

/-! ## 6. 1-Parameter `aDih ≥ 0` Extension Soundness (`checkFermatTreeADih_sound`) -/

/-- General weighted `u/y4^2` derivative target with arbitrary vertex weights `(e1, e2, e3)`. -/
noncomputable def uy2CoreE (e1 e2 e3 cLin y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let D := deltaY y1 y2 y3 y4 y5 y6
  let Dp := deltaX4 x1 x2 x3 x4 x5 x6
  let M := mPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6
  let Mp := mpPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6
  let base := M * (1 + x4 * (Dp * D⁻¹)) - (2 * x4) * Mp
  if cLin = 0 then base
  else base + (2 * cLin) * ((y2 * y3 * ((x4 * x4 - (x2 - x3) * (x2 - x3)) * y4⁻¹)) * Real.sqrt D)

/-- Slot-dispatched `uy2CoreE` target for `taum + aDih * dih1` along cyclic slot `slot`. -/
noncomputable def uy2TargetADih (slot : Fin 3) (aDih cLin : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  match slot.val with
  | 0 => uy2CoreE (rho (x 0) + aDih) (rho (x 1)) (rho (x 2)) cLin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  | 1 => uy2CoreE (rho (x 1)) (rho (x 2)) (rho (x 0) + aDih) cLin (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)
  | _ => uy2CoreE (rho (x 2)) (rho (x 0) + aDih) (rho (x 1)) cLin (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)

private theorem boxEYAdd_sound {aAdd a b : QR} (hab : qrPosIccB a b = true) {y : ℝ}
    (hyl : (qrToQ a : ℝ) ≤ y) (hyh : y ≤ (qrToQ b : ℝ)) :
    let ey := boxEYAdd aAdd a b
    let mA := (iqMid ey.1 : ℝ) / (pS32 : ℝ)
    let mB := (iqMid ey.2 : ℝ) / (pS32 : ℝ)
    let d := iqRad ey.1 + pCl32 (iqRad ey.2 * (boxXIQ a b).hi)
    |(rho y + (qrToQ aAdd : ℝ)) * y - (mA + mB * (y * y))| ≤ (d : ℝ) / (pS32 : ℝ) := by
  obtain ⟨han, ha_pos, hab_le⟩ := qrPosIccB_sound hab
  have hda : (0 : Int) < qrDen a := qrDen_pos a
  have hdb : (0 : Int) < qrDen b := qrDen_pos b
  have hda_r : (0 : ℝ) < (qrDen a : ℝ) := Int.cast_pos.mpr hda
  have hdb_r : (0 : ℝ) < (qrDen b : ℝ) := Int.cast_pos.mpr hdb
  have hb_pos : (0 : ℝ) < (qrToQ b : ℝ) := lt_of_lt_of_le ha_pos hab_le
  have hbn : (0 : Int) < b.n := by
    have hpos : (0 : ℝ) < (b.n : ℝ) / (qrDen b : ℝ) := by rwa [← qrToQ_eq_div]
    have : (0 : ℝ) < (b.n : ℝ) := (div_pos_iff.mp hpos).elim (fun h => h.1) (fun h => by linarith)
    exact_mod_cast this
  set sumN := a.n * qrDen b + b.n * qrDen a
  have hsum_pos : (0 : Int) < sumN := by dsimp [sumN]; nlinarith
  have hsum_r : (0 : ℝ) < (qrToQ a : ℝ) + (qrToQ b : ℝ) := by linarith
  have hp := pS32_pos
  set cy : ℝ := y - (y * y) / ((qrToQ a : ℝ) + (qrToQ b : ℝ))
  have hcy_lo : (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) ≤ cy := by
    have hdiff : cy - (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) =
        ((qrToQ b : ℝ) - y) * (y - (qrToQ a : ℝ)) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) := by
      dsimp [cy]; field_simp [ne_of_gt hsum_r]; ring
    have hnn : 0 ≤ ((qrToQ b : ℝ) - y) * (y - (qrToQ a : ℝ)) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) :=
      div_nonneg (by nlinarith) (le_of_lt hsum_r)
    linarith
  have hcy_hi : cy ≤ ((qrToQ a : ℝ) + (qrToQ b : ℝ)) / 4 := by
    have hdiff : ((qrToQ a : ℝ) + (qrToQ b : ℝ)) / 4 - cy =
        (2 * y - ((qrToQ a : ℝ) + (qrToQ b : ℝ))) ^ 2 / (4 * ((qrToQ a : ℝ) + (qrToQ b : ℝ))) := by
      dsimp [cy]; field_simp [ne_of_gt hsum_r]; ring
    have hnn : 0 ≤ (2 * y - ((qrToQ a : ℝ) + (qrToQ b : ℝ))) ^ 2 / (4 * ((qrToQ a : ℝ) + (qrToQ b : ℝ))) :=
      div_nonneg (sq_nonneg _) (by linarith)
    linarith
  let abIv : IQ := ⟨iFlDiv (a.n * b.n * pS32) sumN, iClDiv (sumN * pS32) (4 * qrDen a * qrDen b)⟩
  let invSum : IQ := iqRat (qrDen a * qrDen b) sumN
  have habIv_mem : iqMem abIv cy := by
    unfold iqMem; dsimp only [abIv]
    have hfl := iFlDiv_le (a.n * b.n * pS32) sumN hsum_pos
    have hcl := le_iClDiv (sumN * pS32) (4 * qrDen a * qrDen b) (by positivity)
    push_cast at hfl hcl
    constructor
    · refine le_trans ?_ hcy_lo
      rw [div_le_iff₀ hp, qrToQ_eq_div, qrToQ_eq_div]
      calc (iFlDiv (a.n * b.n * pS32) sumN : ℝ) ≤ (a.n : ℝ) * (b.n : ℝ) * (pS32 : ℝ) / (sumN : ℝ) := hfl
        _ = (a.n : ℝ) / (qrDen a : ℝ) * ((b.n : ℝ) / (qrDen b : ℝ)) /
            ((a.n : ℝ) / (qrDen a : ℝ) + (b.n : ℝ) / (qrDen b : ℝ)) * (pS32 : ℝ) := by
          dsimp [sumN]; push_cast; field_simp
    · refine le_trans hcy_hi ?_
      rw [le_div_iff₀ hp, qrToQ_eq_div, qrToQ_eq_div]
      calc ((a.n : ℝ) / (qrDen a : ℝ) + (b.n : ℝ) / (qrDen b : ℝ)) / 4 * (pS32 : ℝ)
          = (sumN : ℝ) * (pS32 : ℝ) / (4 * (qrDen a : ℝ) * (qrDen b : ℝ)) := by
            dsimp [sumN]; push_cast; field_simp
        _ ≤ (iClDiv (sumN * pS32) (4 * qrDen a * qrDen b) : ℝ) := hcl
  have hinv_mem : iqMem invSum (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) := by
    have h := iqMem_rat (qrDen a * qrDen b) sumN hsum_pos
    have heq : ((qrDen a * qrDen b : Int) : ℝ) / (sumN : ℝ) = 1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) := by
      rw [qrToQ_eq_div, qrToQ_eq_div]; dsimp [sumN]; push_cast; field_simp
    rwa [heq] at h
  have habIv_nn : 0 ≤ abIv.lo := by
    dsimp only [abIv, iFlDiv]
    exact Int.ediv_nonneg (mul_nonneg (mul_nonneg (le_of_lt han) (le_of_lt hbn)) (by decide)) (le_of_lt hsum_pos)
  have hinv_nn : 0 ≤ invSum.lo := by
    dsimp only [invSum, iqRat, iFlDiv]
    exact Int.ediv_nonneg (mul_nonneg (mul_nonneg (le_of_lt hda) (le_of_lt hdb)) (by decide)) (le_of_lt hsum_pos)
  set rs : ℝ := (25 / 13 : ℝ) * const1
  have hr0Add_mem : iqMem (iqAdd iqR0 (iqQR aAdd)) ((1 - 2 * rs) + (qrToQ aAdd : ℝ)) :=
    iqAdd_mem iqR0_mem (iqMem_qr aAdd)
  have heyA_mem : iqMem (boxEYAdd aAdd a b).1 (((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * cy) := by
    simpa [boxEYAdd, abIv] using iqMulNN_mem hr0Add_mem habIv_mem habIv_nn
  have heyB_mem : iqMem (boxEYAdd aAdd a b).2 (((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs) := by
    simpa [boxEYAdd, invSum] using iqAdd_mem (iqMulNN_mem hr0Add_mem hinv_mem hinv_nn) iqRhoSlope_mem
  have hrho_eq : (rho y + (qrToQ aAdd : ℝ)) * y =
      (((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * cy) +
      (((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs) * (y * y) := by
    rw [rho_eq]; dsimp [cy, rs]; field_simp [ne_of_gt hsum_r]; ring
  have hradA := iqMid_rad_mem heyA_mem
  have hradB := iqMid_rad_mem heyB_mem
  obtain ⟨hx_mem, _⟩ := boxXIQ_sound hab hyl hyh
  have hclB := le_pCl32 (iqRad (boxEYAdd aAdd a b).2 * (boxXIQ a b).hi)
  push_cast at hclB
  have hradB_nn : 0 ≤ (iqRad (boxEYAdd aAdd a b).2 : ℝ) / (pS32 : ℝ) := le_trans (abs_nonneg _) hradB
  have hxy_bound : |((((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs) -
        (iqMid (boxEYAdd aAdd a b).2 : ℝ) / (pS32 : ℝ)) * (y * y)| ≤
      (pCl32 (iqRad (boxEYAdd aAdd a b).2 * (boxXIQ a b).hi) : ℝ) / (pS32 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (mul_self_nonneg y)]
    have h1 := mul_le_mul hradB hx_mem.2 (mul_self_nonneg y) hradB_nn
    have h2 : (iqRad (boxEYAdd aAdd a b).2 : ℝ) / (pS32 : ℝ) * (((boxXIQ a b).hi : ℝ) / (pS32 : ℝ)) =
        (iqRad (boxEYAdd aAdd a b).2 : ℝ) * ((boxXIQ a b).hi : ℝ) / ((pS32 : ℝ) * (pS32 : ℝ)) := by ring
    linarith
  have hdiff_eq : (rho y + (qrToQ aAdd : ℝ)) * y - ((iqMid (boxEYAdd aAdd a b).1 : ℝ) / (pS32 : ℝ) +
        (iqMid (boxEYAdd aAdd a b).2 : ℝ) / (pS32 : ℝ) * (y * y)) =
      ((((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * cy) - (iqMid (boxEYAdd aAdd a b).1 : ℝ) / (pS32 : ℝ)) +
      ((((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs) -
        (iqMid (boxEYAdd aAdd a b).2 : ℝ) / (pS32 : ℝ)) * (y * y) := by
    rw [hrho_eq]; ring
  dsimp only
  rw [hdiff_eq]
  have htri := abs_add_le
    ((((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * cy) - (iqMid (boxEYAdd aAdd a b).1 : ℝ) / (pS32 : ℝ))
    (((((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs) -
      (iqMid (boxEYAdd aAdd a b).2 : ℝ) / (pS32 : ℝ)) * (y * y))
  rw [Int.cast_add, add_div]
  linarith

private theorem uy2CoreE_algebra (e1 e2 e3 cLin y1 y2 y3 y4 y5 y6 : ℝ)
    (hy4 : y4 ≠ 0) (hd : deltaY y1 y2 y3 y4 y5 y6 ≠ 0) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
    y4 * deltaY y1 y2 y3 y4 y5 y6 * uy2CoreE e1 e2 e3 cLin y1 y2 y3 y4 y5 y6 =
      2 * y2 * y3 *
        (y4 * (e1 * y1 * rC1 x1 x2 x3 x4 x5 x6 +
               e2 * y2 * rC2 x1 x2 x3 x4 x5 x6 +
               e3 * y3 * rC3 x1 x2 x3 x4 x5 x6) +
         cLin * (x4 * x4 - (x2 - x3) * (x2 - x3)) * deltaY y1 y2 y3 y4 y5 y6 *
           Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) := by
  dsimp only
  have hD_eq : deltaY y1 y2 y3 y4 y5 y6 = deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
  have hM : mPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6 *
        (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) +
         (y4*y4) * deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) -
      2 * (y4*y4) * deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) *
        mpPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6 =
      2 * y2 * y3 *
        (e1 * y1 * rC1 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) +
         e2 * y2 * rC2 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) +
         e3 * y3 * rC3 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) := by
    unfold mPolyCore mpPolyCore rC1 rC2 rC3 deltaX deltaX4; ring
  unfold uy2CoreE
  by_cases hc : cLin = 0
  · subst hc; simp only [↓reduceIte, zero_mul, add_zero, hD_eq] at hd ⊢
    set DX := deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    set DP := deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    set MM := mPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6
    set MP := mpPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6
    calc y4 * DX * (MM * (1 + y4 * y4 * (DP * DX⁻¹)) - 2 * (y4 * y4) * MP)
        = y4 * (MM * (DX + y4 * y4 * DP) - 2 * (y4 * y4) * DX * MP) := by field_simp [hd]
      _ = _ := by rw [hM]; ring
  · simp only [hc, ↓reduceIte, hD_eq] at hd ⊢
    set DX := deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    set DP := deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    set MM := mPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6
    set MP := mpPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6
    calc y4 * DX * (MM * (1 + y4 * y4 * (DP * DX⁻¹)) - 2 * (y4 * y4) * MP +
          2 * cLin * (y2 * y3 * ((y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) * y4⁻¹) *
            Real.sqrt DX))
        = y4 * (MM * (DX + y4 * y4 * DP) - 2 * (y4 * y4) * DX * MP) +
          2 * y2 * y3 * (cLin * (y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) *
            DX * Real.sqrt DX) := by field_simp [hy4, hd]
      _ = _ := by rw [hM]; ring

private theorem qrToQ_zero_eq : (qrToQ (⟨0, 0⟩ : QR) : ℝ) = 0 := by
  rw [qrToQ_eq_div]; simp [qrDen]

private theorem uy2TargetADih_eq_perm (slot : Fin 3) (aDih cLin : QR) (x : Fin 6 → ℝ) :
    let p := fCycPerm slot
    let z0 : QR := ⟨0, 0⟩
    let aT := match slot.val with | 0 => (aDih, z0, z0) | 1 => (z0, z0, aDih) | _ => (z0, aDih, z0)
    uy2TargetADih slot (qrToQ aDih : ℝ) (qrToQ cLin : ℝ) x =
      uy2CoreE (rho (x p.1) + (qrToQ aT.1 : ℝ)) (rho (x p.2.1) + (qrToQ aT.2.1 : ℝ))
        (rho (x p.2.2.1) + (qrToQ aT.2.2 : ℝ)) (qrToQ cLin : ℝ)
        (x p.1) (x p.2.1) (x p.2.2.1) (x p.2.2.2.1) (x p.2.2.2.2.1) (x p.2.2.2.2.2) := by
  fin_cases slot <;> simp [uy2TargetADih, fCycPerm, qrToQ_zero_eq]

set_option maxHeartbeats 4000000 in
/-- **1-Parameter `aDih` leaf soundness**: `checkUy2LeafADih = true` implies
`0 < uy2TargetADih slot aDih cLin x` on `tBox b` whenever `0 < deltaY`. -/
theorem checkUy2LeafADih_sound (slot : Fin 3) (aDih cLin s0 : QR) (useQuad : Bool) (b : CBox6)
    (hchk : checkUy2LeafADih slot aDih cLin s0 useQuad b = true)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x)
    (hd : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    0 < uy2TargetADih slot (qrToQ aDih : ℝ) (qrToQ cLin : ℝ) x := by
  rw [uy2TargetADih_eq_perm]
  have hd_perm : 0 < deltaY (x (fCycPerm slot).1) (x (fCycPerm slot).2.1) (x (fCycPerm slot).2.2.1)
      (x (fCycPerm slot).2.2.2.1) (x (fCycPerm slot).2.2.2.2.1) (x (fCycPerm slot).2.2.2.2.2) := by
    rwa [deltaY_perm_eq slot x]
  unfold checkUy2LeafADih at hchk
  have hcs : (decide (0 ≤ aDih.n) && decide (cLin.n ≤ 0) && decide (0 < s0.n)) = true := by
    by_contra hc; simp only [Bool.not_eq_true] at hc; simp [hc] at hchk
  simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  set i1 := (fCycPerm slot).1
  set i2 := (fCycPerm slot).2.1
  set i3 := (fCycPerm slot).2.2.1
  set i4 := (fCycPerm slot).2.2.2.1
  set i5 := (fCycPerm slot).2.2.2.2.1
  set i6 := (fCycPerm slot).2.2.2.2.2
  set a1 := b.lo i1; set b1 := b.hi i1
  set a2 := b.lo i2; set b2 := b.hi i2
  set a3 := b.lo i3; set b3 := b.hi i3
  set a4 := b.lo i4; set b4 := b.hi i4
  set a5 := b.lo i5; set b5 := b.hi i5
  set a6 := b.lo i6; set b6 := b.hi i6
  let z0 : QR := ⟨0, 0⟩
  set addT := match slot.val with | 0 => (aDih, z0, z0) | 1 => (z0, z0, aDih) | _ => (z0, aDih, z0)
  set add1 := addT.1; set add2 := addT.2.1; set add3 := addT.2.2
  have hbox : (qrPosIccB a1 b1 && qrPosIccB a2 b2 && qrPosIccB a3 b3 &&
      qrPosIccB a4 b4 && qrPosIccB a5 b5 && qrPosIccB a6 b6 &&
      (decide (cLin.n == 0) || diffSqNonnegB a2 b2 a3 b3 a4)) = true := by
    by_contra hb; simp only [Bool.not_eq_true] at hb
    simp only [hb, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
  simp only [hbox, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
  simp only [Bool.and_eq_true] at hbox
  obtain ⟨⟨_ha_nn, hc_le0⟩, hs0_pos⟩ := hcs
  obtain ⟨⟨⟨⟨⟨⟨h1p, h2p⟩, h3p⟩, h4p⟩, h5p⟩, h6p⟩, hdsqOr0⟩ := hbox
  set y1 := x i1; set y2 := x i2; set y3 := x i3
  set y4 := x i4; set y5 := x i5; set y6 := x i6
  have hy1m := hx i1; have hy2m := hx i2; have hy3m := hx i3
  have hy4m := hx i4; have hy5m := hx i5; have hy6m := hx i6
  dsimp only [tBox] at hy1m hy2m hy3m hy4m hy5m hy6m
  obtain ⟨_, ha1_pos, _⟩ := qrPosIccB_sound h1p
  obtain ⟨_, ha2_pos, _⟩ := qrPosIccB_sound h2p
  obtain ⟨_, ha3_pos, _⟩ := qrPosIccB_sound h3p
  obtain ⟨_, ha4_pos, _⟩ := qrPosIccB_sound h4p
  obtain ⟨_, ha5_pos, _⟩ := qrPosIccB_sound h5p
  obtain ⟨_, ha6_pos, _⟩ := qrPosIccB_sound h6p
  have hy2_pos : 0 < y2 := lt_of_lt_of_le ha2_pos hy2m.1
  have hy3_pos : 0 < y3 := lt_of_lt_of_le ha3_pos hy3m.1
  have hy4_pos : 0 < y4 := lt_of_lt_of_le ha4_pos hy4m.1
  have hc_r : (qrToQ cLin : ℝ) ≤ 0 := by
    rw [qrToQ_eq_div]
    exact div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hc_le0) (le_of_lt (Int.cast_pos.mpr (qrDen_pos cLin)))
  have hs0_r : 0 < (qrToQ s0 : ℝ) := by
    rw [qrToQ_eq_div]
    exact div_pos (Int.cast_pos.mpr hs0_pos) (Int.cast_pos.mpr (qrDen_pos s0))
  set ey1 := boxEYAdd add1 a1 b1; set ey2 := boxEYAdd add2 a2 b2; set ey3 := boxEYAdd add3 a3 b3
  set m1A := iqMid ey1.1; set m1B := iqMid ey1.2
  set m2A := iqMid ey2.1; set m2B := iqMid ey2.2
  set m3A := iqMid ey3.1; set m3B := iqMid ey3.2
  have hm_self : ∀ k : Int, iqMem ⟨k, k⟩ ((k : ℝ) / (pS32 : ℝ)) := fun k => ⟨le_refl _, le_refl _⟩
  obtain ⟨R1, hR1, hev1⟩ := encl6_mulLinZ0 (hm_self m1A) (hm_self m1B) zC1
  obtain ⟨R2, hR2, hev2⟩ := encl6_mulLinZ1 (hm_self m2A) (hm_self m2B) zC2
  obtain ⟨R3, hR3, hev3⟩ := encl6_mulLinZ2 (hm_self m3A) (hm_self m3B) zC3
  obtain ⟨hl4A_mem, hl4B_mem, hl4A_nn, hl4B_nn, hl4_prop⟩ := boxL4_sound h4p
  obtain ⟨R_p, hRp, hevp⟩ := encl6_mulLinP3NN hl4A_mem hl4B_mem hl4A_nn hl4B_nn
    (encl6_add (encl6_add hR1 hR2) hR3)
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  set D : ℝ := deltaX x1 x2 x3 x4 x5 x6
  set L4 : ℝ := (qrToQ a4 : ℝ) * (qrToQ b4 : ℝ) / ((qrToQ a4 : ℝ) + (qrToQ b4 : ℝ)) +
    1 / ((qrToQ a4 : ℝ) + (qrToQ b4 : ℝ)) * x4
  set Pmid : ℝ := ((m1A : ℝ) / (pS32 : ℝ) + (m1B : ℝ) / (pS32 : ℝ) * x1) * rC1 x1 x2 x3 x4 x5 x6 +
                  ((m2A : ℝ) / (pS32 : ℝ) + (m2B : ℝ) / (pS32 : ℝ) * x2) * rC2 x1 x2 x3 x4 x5 x6 +
                  ((m3A : ℝ) / (pS32 : ℝ) + (m3B : ℝ) / (pS32 : ℝ) * x3) * rC3 x1 x2 x3 x4 x5 x6
  set Qamgm : ℝ := ((qrToQ cLin : ℝ) * (qrToQ s0 : ℝ) / 2) * ((x4 * x4 - (x2 - x3) * (x2 - x3)) * D) +
                   ((qrToQ cLin : ℝ) / (2 * (qrToQ s0 : ℝ))) * ((x4 * x4 - (x2 - x3) * (x2 - x3)) * D * D)
  set Ptrue : ℝ := (rho y1 + (qrToQ add1 : ℝ)) * y1 * rC1 x1 x2 x3 x4 x5 x6 +
                   (rho y2 + (qrToQ add2 : ℝ)) * y2 * rC2 x1 x2 x3 x4 x5 x6 +
                   (rho y3 + (qrToQ add3 : ℝ)) * y3 * rC3 x1 x2 x3 x4 x5 x6
  obtain ⟨hc1, hw1, hc1n, hw1n, z1, hz1, hx1_eq⟩ := boxCW_sound h1p hy1m.1 hy1m.2
  obtain ⟨hc2, hw2, hc2n, hw2n, z2, hz2, hx2_eq⟩ := boxCW_sound h2p hy2m.1 hy2m.2
  obtain ⟨hc3, hw3, hc3n, hw3n, z3, hz3, hx3_eq⟩ := boxCW_sound h3p hy3m.1 hy3m.2
  obtain ⟨hc4, hw4, hc4n, hw4n, z4, hz4, hx4_eq⟩ := boxCW_sound h4p hy4m.1 hy4m.2
  obtain ⟨hc5, hw5, hc5n, hw5n, z5, hz5, hx5_eq⟩ := boxCW_sound h5p hy5m.1 hy5m.2
  obtain ⟨hc6, hw6, hc6n, hw6n, z6, hz6, hx6_eq⟩ := boxCW_sound h6p hy6m.1 hy6m.2
  set xi1 := boxXIQ a1 b1; set xi2 := boxXIQ a2 b2; set xi3 := boxXIQ a3 b3
  set xi4 := boxXIQ a4 b4; set xi5 := boxXIQ a5 b5; set xi6 := boxXIQ a6 b6
  set ac := coarseAbsC123 xi1 xi2 xi3 xi4 xi5 xi6
  set d1 := iqRad ey1.1 + pCl32 (iqRad ey1.2 * xi1.hi)
  set d2 := iqRad ey2.1 + pCl32 (iqRad ey2.2 * xi2.hi)
  set d3 := iqRad ey3.1 + pCl32 (iqRad ey3.2 * xi3.hi)
  set l4Hi := (iqQR b4).hi
  set epsErr := pCl32 (l4Hi * (pCl32 (d1 * ac.1) + pCl32 (d2 * ac.2.1) + pCl32 (d3 * ac.2.2)))
  obtain ⟨hL4_pos, hL4_le_y4⟩ := hl4_prop y4 hy4m.1 hy4m.2
  have hL4_hi : L4 ≤ (l4Hi : ℝ) / (pS32 : ℝ) :=
    le_trans hL4_le_y4 (le_trans hy4m.2 (iqMem_qr b4).2)
  have hl4Hi_nn : (0 : ℝ) ≤ (l4Hi : ℝ) / (pS32 : ℝ) := le_trans (le_of_lt hL4_pos) hL4_hi
  have hey1_err := boxEYAdd_sound (aAdd := add1) h1p hy1m.1 hy1m.2
  have hey2_err := boxEYAdd_sound (aAdd := add2) h2p hy2m.1 hy2m.2
  have hey3_err := boxEYAdd_sound (aAdd := add3) h3p hy3m.1 hy3m.2
  obtain ⟨hx1m, _⟩ := boxXIQ_sound h1p hy1m.1 hy1m.2
  obtain ⟨hx2m, _⟩ := boxXIQ_sound h2p hy2m.1 hy2m.2
  obtain ⟨hx3m, _⟩ := boxXIQ_sound h3p hy3m.1 hy3m.2
  obtain ⟨hx4m, _⟩ := boxXIQ_sound h4p hy4m.1 hy4m.2
  obtain ⟨hx5m, _⟩ := boxXIQ_sound h5p hy5m.1 hy5m.2
  obtain ⟨hx6m, _⟩ := boxXIQ_sound h6p hy6m.1 hy6m.2
  obtain ⟨hac1, hac2, hac3⟩ := coarseAbsC123_sound hx1m hx2m hx3m hx4m hx5m hx6m
  have hterm_err : ∀ (err c : ℝ) (dI acI : Int),
      |err| ≤ (dI : ℝ) / (pS32 : ℝ) → |c| ≤ (acI : ℝ) / (pS32 : ℝ) →
      |err * c| ≤ (pCl32 (dI * acI) : ℝ) / (pS32 : ℝ) := by
    intro err c dI acI hdI hacI
    have h1 := mul_le_mul hdI hacI (abs_nonneg c) (le_trans (abs_nonneg err) hdI)
    have h2 := le_pCl32 (dI * acI); push_cast at h2
    rw [abs_mul]
    have h3 : (dI : ℝ) / (pS32 : ℝ) * ((acI : ℝ) / (pS32 : ℝ)) =
        (dI : ℝ) * (acI : ℝ) / ((pS32 : ℝ) * (pS32 : ℝ)) := by ring
    linarith
  have he1 := hterm_err _ _ d1 ac.1 hey1_err hac1
  have he2 := hterm_err _ _ d2 ac.2.1 hey2_err hac2
  have he3 := hterm_err _ _ d3 ac.2.2 hey3_err hac3
  have hPdiff : |Ptrue - Pmid| ≤
      ((pCl32 (d1 * ac.1) : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) + (pCl32 (d3 * ac.2.2) : ℝ)) / (pS32 : ℝ) := by
    have hsub : Ptrue - Pmid =
        ((rho y1 + (qrToQ add1 : ℝ)) * y1 - ((m1A : ℝ) / (pS32 : ℝ) + (m1B : ℝ) / (pS32 : ℝ) * x1)) * rC1 x1 x2 x3 x4 x5 x6 +
        ((rho y2 + (qrToQ add2 : ℝ)) * y2 - ((m2A : ℝ) / (pS32 : ℝ) + (m2B : ℝ) / (pS32 : ℝ) * x2)) * rC2 x1 x2 x3 x4 x5 x6 +
        ((rho y3 + (qrToQ add3 : ℝ)) * y3 - ((m3A : ℝ) / (pS32 : ℝ) + (m3B : ℝ) / (pS32 : ℝ) * x3)) * rC3 x1 x2 x3 x4 x5 x6 := by
      dsimp [Ptrue, Pmid]; ring
    rw [hsub]
    have htri1 := abs_add_le
      (((rho y1 + (qrToQ add1 : ℝ)) * y1 - ((m1A : ℝ) / (pS32 : ℝ) + (m1B : ℝ) / (pS32 : ℝ) * x1)) * rC1 x1 x2 x3 x4 x5 x6 +
       ((rho y2 + (qrToQ add2 : ℝ)) * y2 - ((m2A : ℝ) / (pS32 : ℝ) + (m2B : ℝ) / (pS32 : ℝ) * x2)) * rC2 x1 x2 x3 x4 x5 x6)
      (((rho y3 + (qrToQ add3 : ℝ)) * y3 - ((m3A : ℝ) / (pS32 : ℝ) + (m3B : ℝ) / (pS32 : ℝ) * x3)) * rC3 x1 x2 x3 x4 x5 x6)
    have htri2 := abs_add_le
      (((rho y1 + (qrToQ add1 : ℝ)) * y1 - ((m1A : ℝ) / (pS32 : ℝ) + (m1B : ℝ) / (pS32 : ℝ) * x1)) * rC1 x1 x2 x3 x4 x5 x6)
      (((rho y2 + (qrToQ add2 : ℝ)) * y2 - ((m2A : ℝ) / (pS32 : ℝ) + (m2B : ℝ) / (pS32 : ℝ) * x2)) * rC2 x1 x2 x3 x4 x5 x6)
    have hadd_div : ((pCl32 (d1 * ac.1) : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) + (pCl32 (d3 * ac.2.2) : ℝ)) / (pS32 : ℝ) =
        (pCl32 (d1 * ac.1) : ℝ) / (pS32 : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) / (pS32 : ℝ) +
        (pCl32 (d3 * ac.2.2) : ℝ) / (pS32 : ℝ) := by ring
    linarith
  have hLPdiff : |L4 * (Ptrue - Pmid)| ≤ (epsErr : ℝ) / (pS32 : ℝ) := by
    rw [abs_mul, abs_of_pos hL4_pos]
    have hmul := mul_le_mul hL4_hi hPdiff (abs_nonneg _) hl4Hi_nn
    have hcl_e := le_pCl32 (l4Hi * (pCl32 (d1 * ac.1) + pCl32 (d2 * ac.2.1) + pCl32 (d3 * ac.2.2)))
    push_cast at hcl_e
    have hrew : (l4Hi : ℝ) / (pS32 : ℝ) *
        (((pCl32 (d1 * ac.1) : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) + (pCl32 (d3 * ac.2.2) : ℝ)) / (pS32 : ℝ)) =
        (l4Hi : ℝ) * ((pCl32 (d1 * ac.1) : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) + (pCl32 (d3 * ac.2.2) : ℝ)) /
        ((pS32 : ℝ) * (pS32 : ℝ)) := by ring
    dsimp only [epsErr]; linarith
  set Qtrue : ℝ := (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D * Real.sqrt D
  have hnum_pos : 0 < y4 * Ptrue + Qtrue := by
    by_cases hc0 : cLin.n == 0
    · simp only [hc0, ↓reduceIte] at hchk
      have hcn0 : cLin.n = 0 := beq_iff_eq.mp hc0
      have hcr0 : (qrToQ cLin : ℝ) = 0 := by rw [qrToQ_eq_div, hcn0]; simp
      obtain ⟨Rsh, hRsh, hevsh⟩ := shift6_sound
        hc1 hw1 hc2 hw2 hc3 hw3 hc4 hw4 hc5 hw5 hc6 hw6
        hc1n hw1n hc2n hw2n hc3n hw3n hc4n hw4n hc5n hw5n hc6n hw6n _ _ hRp
      have hgt : (epsErr : ℝ) / (pS32 : ℝ) < evalR6 z1 z2 z3 z4 z5 z6 Rsh := by
        cases useQuad with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            exact checkBound0P6_sound hRsh hchk hz1 hz2 hz3 hz4 hz5 hz6
        | true =>
            simp only [↓reduceIte] at hchk
            exact checkQuadP6_sound hRsh hchk hz1 hz2 hz3 hz4 hz5 hz6
      have hRsh_val : evalR6 z1 z2 z3 z4 z5 z6 Rsh = L4 * Pmid := by
        rw [hevsh, ← hx1_eq, ← hx2_eq, ← hx3_eq, ← hx4_eq, ← hx5_eq, ← hx6_eq,
            hevp, evalR6_add, evalR6_add, hev1, hev2, hev3,
            evalZ6_zC1, evalZ6_zC2, evalZ6_zC3]
      rw [hRsh_val] at hgt
      have hL4P_pos : 0 < L4 * Ptrue := by
        have hlow := (abs_le.mp hLPdiff).1
        linarith
      have hPtrue_pos : 0 < Ptrue := by nlinarith
      have hQ0 : Qtrue = 0 := by dsimp [Qtrue]; rw [hcr0]; ring
      rw [hQ0, add_zero]; exact mul_pos hy4_pos hPtrue_pos
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hchk
      have hdsq : diffSqNonnegB a2 b2 a3 b3 a4 = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hdsqOr0
        exact hdsqOr0.resolve_left hc0
      have hdiff_nn := diffSqNonnegB_sound hdsq hy2m.1 hy2m.2 hy3m.1 hy3m.2 hy4m.1 ha2_pos ha3_pos ha4_pos
      have hq0s_mem : iqMem (iqRat (cLin.n * s0.n) (2 * qrDen cLin * qrDen s0))
          ((qrToQ cLin : ℝ) * (qrToQ s0 : ℝ) / 2) := by
        have hden : (0 : Int) < 2 * qrDen cLin * qrDen s0 := by
          have := qrDen_pos cLin; have := qrDen_pos s0; positivity
        have h := iqMem_rat (cLin.n * s0.n) (2 * qrDen cLin * qrDen s0) hden
        have heq : ((cLin.n * s0.n : Int) : ℝ) / ((2 * qrDen cLin * qrDen s0 : Int) : ℝ) =
            (qrToQ cLin : ℝ) * (qrToQ s0 : ℝ) / 2 := by
          rw [qrToQ_eq_div, qrToQ_eq_div]; push_cast; ring
        rwa [heq] at h
      have hq1s_mem : iqMem (iqRat (cLin.n * qrDen s0) (2 * qrDen cLin * s0.n))
          ((qrToQ cLin : ℝ) / (2 * (qrToQ s0 : ℝ))) := by
        have hden : (0 : Int) < 2 * qrDen cLin * s0.n := by
          have := qrDen_pos cLin; positivity
        have h := iqMem_rat (cLin.n * qrDen s0) (2 * qrDen cLin * s0.n) hden
        have hds_ne : (qrDen s0 : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr (qrDen_pos s0))
        have hs0n_ne : (s0.n : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hs0_pos)
        have heq : ((cLin.n * qrDen s0 : Int) : ℝ) / ((2 * qrDen cLin * s0.n : Int) : ℝ) =
            (qrToQ cLin : ℝ) / (2 * (qrToQ s0 : ℝ)) := by
          rw [qrToQ_eq_div, qrToQ_eq_div]; push_cast; field_simp [hds_ne, hs0n_ne]
        rwa [heq] at h
      have hRq := encl6_add (encl6_scZ6 hq0s_mem zQ0) (encl6_scZ6 hq1s_mem zQ1)
      have hRtot := encl6_add hRp hRq
      obtain ⟨Rsh, hRsh, hevsh⟩ := shift6_sound
        hc1 hw1 hc2 hw2 hc3 hw3 hc4 hw4 hc5 hw5 hc6 hw6
        hc1n hw1n hc2n hw2n hc3n hw3n hc4n hw4n hc5n hw5n hc6n hw6n _ _ hRtot
      have hgt : (epsErr : ℝ) / (pS32 : ℝ) < evalR6 z1 z2 z3 z4 z5 z6 Rsh := by
        cases useQuad with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            exact checkBound0P6_sound hRsh hchk hz1 hz2 hz3 hz4 hz5 hz6
        | true =>
            simp only [↓reduceIte] at hchk
            exact checkQuadP6_sound hRsh hchk hz1 hz2 hz3 hz4 hz5 hz6
      have hRsh_val : evalR6 z1 z2 z3 z4 z5 z6 Rsh = L4 * Pmid + Qamgm := by
        rw [hevsh, ← hx1_eq, ← hx2_eq, ← hx3_eq, ← hx4_eq, ← hx5_eq, ← hx6_eq,
            evalR6_add, hevp, evalR6_add, evalR6_add, hev1, hev2, hev3,
            evalR6_add, evalR6_liftZ6, evalR6_liftZ6,
            evalZ6_zC1, evalZ6_zC2, evalZ6_zC3, evalZ6_zQ0, evalZ6_zQ1]
      rw [hRsh_val] at hgt
      have hL4P_pos : 0 < L4 * Ptrue + Qamgm := by
        have hlow := (abs_le.mp hLPdiff).1
        linarith only [hgt, hlow]
      have hD_pos : 0 < D := hd_perm
      have hamgm : Real.sqrt D ≤ ((qrToQ s0 : ℝ) + D / (qrToQ s0 : ℝ)) / 2 :=
        sqrt_le_amgm hD_pos hs0_r
      have hQfac : Qamgm = (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D *
          (((qrToQ s0 : ℝ) + D / (qrToQ s0 : ℝ)) / 2) := by
        dsimp only [Qamgm]; field_simp [ne_of_gt hs0_r]
      have hcoef : (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc_r hdiff_nn) (le_of_lt hD_pos)
      have hQamgm_le_Qtrue : Qamgm ≤ Qtrue := by
        rw [hQfac]; exact mul_le_mul_of_nonpos_left hamgm hcoef
      have hQamgm_nonpos : Qamgm ≤ 0 := by
        rw [hQfac]
        exact mul_nonpos_of_nonpos_of_nonneg hcoef (div_nonneg (add_nonneg (le_of_lt hs0_r) (div_nonneg (le_of_lt hD_pos) (le_of_lt hs0_r))) (by norm_num))
      exact pos_of_L4_and_amgm hL4_pos hL4_le_y4 hL4P_pos hQamgm_le_Qtrue hQamgm_nonpos
  have halg := uy2CoreE_algebra (rho y1 + (qrToQ add1 : ℝ)) (rho y2 + (qrToQ add2 : ℝ))
    (rho y3 + (qrToQ add3 : ℝ)) (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6 (ne_of_gt hy4_pos) (ne_of_gt hd_perm)
  have hprod_pos : 0 < y4 * deltaY y1 y2 y3 y4 y5 y6 *
      uy2CoreE (rho y1 + (qrToQ add1 : ℝ)) (rho y2 + (qrToQ add2 : ℝ)) (rho y3 + (qrToQ add3 : ℝ))
        (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6 := by
    rw [halg]; exact mul_pos (mul_pos (mul_pos (by norm_num) hy2_pos) hy3_pos) hnum_pos
  have hden_pos : 0 < y4 * deltaY y1 y2 y3 y4 y5 y6 := mul_pos hy4_pos hd_perm
  exact (mul_pos_iff_of_pos_left hden_pos).mp hprod_pos

/-- **Full recursive tree soundness for `checkFermatTreeADih`**:
`checkFermatTreeADih slot aDih cLin symPairs root tree = true` implies
`0 < uy2TargetADih slot (qrToQ aDih : ℝ) (qrToQ cLin : ℝ) x` on `tBox root` for every
symmetry-ordered point with `0 < deltaY`! -/
theorem checkFermatTreeADih_sound (slot : Fin 3) (aDih cLin : QR) (symPairs : List (Fin 6 × Fin 6))
    (root : CBox6) (tree : FermatTree)
    (hchk : checkFermatTreeADih slot aDih cLin symPairs root tree = true) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x →
      (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
      0 < uy2TargetADih slot (qrToQ aDih : ℝ) (qrToQ cLin : ℝ) x := by
  induction tree generalizing root with
  | leaf s0 useQuad =>
      intro x hx _ hd
      exact checkUy2LeafADih_sound slot aDih cLin s0 useQuad root hchk x hx hd
  | bisect dim cut l r ihl ihr =>
      intro x hx hsym hd
      simp only [checkFermatTreeADih, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨_, _⟩, hL⟩, hR⟩ := hchk
      by_cases hle : x dim ≤ (qrToQ cut : ℝ)
      · refine ihl (boxSplitLeft root dim cut) hL x (fun i => ?_) hsym hd
        unfold tBox boxSplitLeft
        by_cases hi : i = dim
        · subst hi; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [if_neg hi]; exact hx i
      · refine ihr (boxSplitRight root dim cut) hR x (fun i => ?_) hsym hd
        unfold tBox boxSplitRight
        by_cases hi : i = dim
        · subst hi; simp only [↓reduceIte]; exact ⟨le_of_not_ge hle, (hx i).2⟩
        · simp only [if_neg hi]; exact hx i
  | symPrune a b =>
      intro x hx hsym _
      simp only [checkFermatTreeADih, Bool.and_eq_true] at hchk
      have hmem : (a, b) ∈ symPairs := by
        unfold memSymPair at hchk
        obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp hchk.1
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rcases p with ⟨p1, p2⟩; dsimp only at heq; obtain ⟨he1, he2⟩ := heq; subst he1; subst he2; exact hp
      have hle : x a ≤ x b := hsym (a, b) hmem
      have hlt : (qrToQ (root.hi b) : ℝ) < (qrToQ (root.lo a) : ℝ) := qr_lt_real hchk.2
      have hxa : (qrToQ (root.lo a) : ℝ) ≤ x a := (hx a).1
      have hxb : x b ≤ (qrToQ (root.hi b) : ℝ) := (hx b).2
      linarith

/-- General weighted `u/y4^2` derivative identity for arbitrary constant weights `(e1, e2, e3)`. -/
theorem weighted_deriv_uy2E {e1 e2 e3 cLin y1 y2 y3 y4 y5 y6 : ℝ}
    (_hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    let g' : ℝ → ℝ := fun q => q * mPolyCore e1 e2 e3 y1 y2 y3 q y5 y6 /
        (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + cLin
    let W : ℝ → ℝ := fun q => y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) / (q * q)
    HasDerivAt (fun q => W q * g' q)
      (-(1 / (y4 * y4 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) * uy2CoreE e1 e2 e3 cLin y1 y2 y3 y4 y5 y6) y4 := by
  intro g' W
  have hev : (fun s => W s * g' s) =ᶠ[nhds y4]
      (fun s => mPolyCore e1 e2 e3 y1 y2 y3 s y5 y6 / (s * Real.sqrt (deltaY y1 y2 y3 s y5 y6)) +
        cLin * (y2 * y3 * upsX (y2 * y2) (y3 * y3) (s * s) / (s * s))) := by
    have h1 : ∀ᶠ s in nhds y4, (0 : ℝ) < s := continuousAt_id.eventually (Ioi_mem_nhds hy4)
    have h2 : ∀ᶠ s in nhds y4, (0 : ℝ) < upsX (y2 * y2) (y3 * y3) (s * s) :=
      (Kepler.Nli.Engines.LpCompact.hasDerivAt_upsX_y4 y2 y3 y4).continuousAt.eventually (Ioi_mem_nhds hu4)
    have h3 : ∀ᶠ s in nhds y4, (0 : ℝ) < deltaY y1 y2 y3 s y5 y6 :=
      (Kepler.Nli.Engines.LpCompact.hasDerivAt_deltaY_y4 y1 y2 y3 y4 y5 y6).continuousAt.eventually (Ioi_mem_nhds hd)
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    dsimp only [W, g']
    set Us := upsX (y2 * y2) (y3 * y3) (s * s)
    have hUs : Us ≠ 0 := ne_of_gt hs2
    have hsd : Real.sqrt (deltaY y1 y2 y3 s y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs3)
    field_simp [ne_of_gt hs1, ne_of_gt hy2, ne_of_gt hy3, hUs, hsd]
  have hM := Kepler.Nli.Engines.LpCompact.hasDerivAt_mPolyCore_y4 e1 e2 e3 y1 y2 y3 y4 y5 y6
  have hU := Kepler.Nli.Engines.LpCompact.hasDerivAt_upsX_y4 y2 y3 y4
  have hD := Kepler.Nli.Engines.LpCompact.hasDerivAt_deltaY_y4 y1 y2 y3 y4 y5 y6
  have hsD : HasDerivAt (fun s => Real.sqrt (deltaY y1 y2 y3 s y5 y6))
      (2 * y4 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
        (2 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y4 :=
    hD.sqrt (ne_of_gt hd)
  have hsd_ne : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have h1 := hM.div ((hasDerivAt_id y4).mul hsD) (mul_ne_zero (ne_of_gt hy4) hsd_ne)
  have hq2 : HasDerivAt (fun s : ℝ => s * s) (2 * y4) y4 :=
    ((hasDerivAt_id y4).mul (hasDerivAt_id y4)).congr_deriv (by dsimp only [id_eq]; ring)
  have h2 := ((hU.const_mul (y2 * y3)).div hq2 (mul_ne_zero (ne_of_gt hy4) (ne_of_gt hy4))).const_mul cLin
  have hsum := (h1.add h2).congr_of_eventuallyEq hev
  refine hsum.congr_deriv ?_
  have hsd_sq : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ^ 2 = deltaY y1 y2 y3 y4 y5 y6 :=
    Real.sq_sqrt (le_of_lt hd)
  dsimp only [Pi.mul_apply, Pi.div_apply, id_eq]
  by_cases hc : cLin = 0
  · subst hc; simp only [↓reduceIte, uy2CoreE]
    set SD := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
    rw [show deltaY y1 y2 y3 y4 y5 y6 = SD ^ 2 from hsd_sq.symm]
    field_simp [ne_of_gt hy4, hsd_ne]; ring
  · simp only [hc, ↓reduceIte, uy2CoreE]
    set SD := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
    rw [show deltaY y1 y2 y3 y4 y5 y6 = SD ^ 2 from hsd_sq.symm]; unfold upsX
    field_simp [ne_of_gt hy4, hsd_ne]; ring

end Kepler.Nli.Engines.FermatPoly

