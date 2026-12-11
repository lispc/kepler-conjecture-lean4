/-
Kepler.Nli.OxCompact.Masters.Bern2DSound — Soundness of Exact Rational 2D Degree-3 Bernstein Checker.

Bridges the zero-Mathlib `Bern2DCore` (`RatQ`, `RPoly2D`, `checkRPoly2DBern`, `checkSlice7Corners`)
to real-valued `evalPoly2D` + `bump` + linear terms on `[a1, b1] x [a4, b4]` (covering both 2D boxes
and 1D pinned slices `a4 = b4`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.OxCompact.Masters.Bern2DCore
import Kepler.Nli.Engines.OxCompact.CoreSound

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR.toQ)
open Kepler.Nli.Engines.OxCompact
open Kepler.OxIslandBridge (tQR)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ## 1. Real semantics of `RatQ` -/

noncomputable def RatQ.toR (q : RatQ) : ℝ :=
  (q.n : ℝ) / ((q.d : ℝ) + 1)

theorem qrToQ_eq_div (q : OxI.QR) :
    (qrToQ q : ℝ) = (q.n : ℝ) / ((q.d : ℝ) + 1) := by
  simp only [qrToQ, tQR, QR.toQ]
  push_cast
  ring

theorem RatQ.norm_toR (n : Int) (den : Nat) (hden : 0 < den) :
    (RatQ.norm n den).toR = (n : ℝ) / (den : ℝ) := by
  unfold RatQ.norm
  have hden0 : (den == 0) = false := by
    cases den with
    | zero => omega
    | succ k => rfl
  rw [hden0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set g := Nat.gcd n.natAbs den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hden
  split_ifs with hg1
  · unfold RatQ.toR
    have h1 : ((den - 1 : Nat) : ℝ) + 1 = (den : ℝ) := by
      have : den - 1 + 1 = den := by omega
      exact_mod_cast this
    rw [h1]
  · unfold RatQ.toR
    have hgd_dvd : g ∣ den := Nat.gcd_dvd_right n.natAbs den
    have hgn_nat : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs den
    have hgn_int : (g : Int) ∣ n := Int.natCast_dvd.mpr hgn_nat
    have hq_pos : 0 < den / g := Nat.div_pos (Nat.le_of_dvd hden hgd_dvd) hg_pos
    have hden_eq : ((den / g - 1 : Nat) : ℝ) + 1 = ((den / g : Nat) : ℝ) := by
      have : den / g - 1 + 1 = den / g := by omega
      exact_mod_cast this
    rw [hden_eq]
    have hmul_den : ((den / g : Nat) : ℝ) * (g : ℝ) = (den : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hgd_dvd
    have hmul_num : ((n / (g : Int) : Int) : ℝ) * (g : ℝ) = (n : ℝ) := by
      have hi : n / (g : Int) * (g : Int) = n := Int.ediv_mul_cancel hgn_int
      exact_mod_cast hi
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
    have hdg_ne : ((den / g : Nat) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
    have hd_ne : (den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hden)
    rw [div_eq_div_iff hdg_ne hd_ne]
    calc ((n / (g : Int) : Int) : ℝ) * (den : ℝ)
        = ((n / (g : Int) : Int) : ℝ) * (((den / g : Nat) : ℝ) * (g : ℝ)) := by rw [hmul_den]
      _ = (((n / (g : Int) : Int) : ℝ) * (g : ℝ)) * ((den / g : Nat) : ℝ) := by ring
      _ = (n : ℝ) * ((den / g : Nat) : ℝ) := by rw [hmul_num]

@[simp] theorem RatQ.ofQR_toR (q : OxI.QR) : (RatQ.ofQR q).toR = (qrToQ q : ℝ) := by
  rw [RatQ.ofQR, RatQ.norm_toR q.n (q.d + 1) (Nat.succ_pos _), qrToQ_eq_div]
  push_cast; rfl

@[simp] theorem RatQ.zero_toR : RatQ.zero.toR = 0 := by unfold RatQ.zero RatQ.toR; norm_num
@[simp] theorem RatQ.one_toR : RatQ.one.toR = 1 := by unfold RatQ.one RatQ.toR; norm_num
@[simp] theorem RatQ.neg_toR (a : RatQ) : a.neg.toR = -a.toR := by
  unfold RatQ.neg RatQ.toR; push_cast; ring

@[simp] theorem RatQ.add_toR (a b : RatQ) : (a.add b).toR = a.toR + b.toR := by
  unfold RatQ.add
  rw [RatQ.norm_toR _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  unfold RatQ.toR
  have ha : (a.d : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b.d : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [ha, hb]

@[simp] theorem RatQ.sub_toR (a b : RatQ) : (a.sub b).toR = a.toR - b.toR := by
  unfold RatQ.sub
  rw [RatQ.norm_toR _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  unfold RatQ.toR
  have ha : (a.d : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b.d : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [ha, hb]

@[simp] theorem RatQ.mul_toR (a b : RatQ) : (a.mul b).toR = a.toR * b.toR := by
  unfold RatQ.mul
  rw [RatQ.norm_toR _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  unfold RatQ.toR
  have ha : (a.d : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b.d : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [ha, hb]

theorem RatQ.div_toR (a b : RatQ) (hb : b.toR ≠ 0) : (a.div b).toR = a.toR / b.toR := by
  have hbn : b.n ≠ 0 := by
    intro h0; apply hb; unfold RatQ.toR; simp [h0]
  unfold RatQ.div
  rw [if_neg hbn]
  have ha : (a.d : ℝ) + 1 ≠ 0 := by positivity
  have hbd : (b.d : ℝ) + 1 ≠ 0 := by positivity
  have hna_pos : 0 < b.n.natAbs := Int.natAbs_pos.mpr hbn
  split_ifs with hlt
  · rw [RatQ.norm_toR _ _ (Nat.mul_pos (Nat.succ_pos _) hna_pos)]
    have hi : (b.n.natAbs : Int) = -b.n := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)
    have habs : (b.n.natAbs : ℝ) = -(b.n : ℝ) := by
      have h' : ((b.n.natAbs : Int) : ℝ) = ((-b.n : Int) : ℝ) := congrArg (Int.cast (R := ℝ)) hi
      simpa using h'
    unfold RatQ.toR
    have hbnR : (b.n : ℝ) ≠ 0 := by exact_mod_cast hbn
    push_cast
    rw [habs]
    field_simp [ha, hbd, hbnR]
  · rw [RatQ.norm_toR _ _ (Nat.mul_pos (Nat.succ_pos _) hna_pos)]
    have hi : (b.n.natAbs : Int) = b.n := Int.natAbs_of_nonneg (not_lt.mp hlt)
    have habs : (b.n.natAbs : ℝ) = (b.n : ℝ) := by
      have h' : ((b.n.natAbs : Int) : ℝ) = (b.n : ℝ) := congrArg (Int.cast (R := ℝ)) hi
      simpa using h'
    unfold RatQ.toR
    have hbnR : (b.n : ℝ) ≠ 0 := by exact_mod_cast hbn
    push_cast
    rw [habs]
    field_simp [ha, hbd, hbnR]

theorem RatQ.posB_sound {a : RatQ} (h : a.posB = true) : 0 < a.toR := by
  simp only [RatQ.posB, decide_eq_true_eq] at h
  unfold RatQ.toR
  have hnum : (0 : ℝ) < (a.n : ℝ) := by exact_mod_cast h
  have hden : (0 : ℝ) < (a.d : ℝ) + 1 := by positivity
  exact div_pos hnum hden

theorem RatQ.leB_sound {a b : RatQ} (h : a.leB b = true) : a.toR ≤ b.toR := by
  simp only [RatQ.leB, decide_eq_true_eq] at h
  unfold RatQ.toR
  have ha : (0 : ℝ) < (a.d : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (b.d : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ ha hb]
  exact_mod_cast h

theorem RatQ.eqB_sound {a b : RatQ} (h : a.eqB b = true) : a.toR = b.toR := by
  simp only [RatQ.eqB, decide_eq_true_eq] at h
  unfold RatQ.toR
  have ha : (a.d : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b.d : ℝ) + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff ha hb]
  exact_mod_cast h

theorem RatQ.ne_of_eqB_false {a b : RatQ} (h : a.eqB b = false) : a.toR ≠ b.toR := by
  intro heq
  have ha : (a.d : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b.d : ℝ) + 1 ≠ 0 := by positivity
  unfold RatQ.toR at heq
  rw [div_eq_div_iff ha hb] at heq
  have hi : a.n * ((b.d : Int) + 1) = b.n * ((a.d : Int) + 1) := by exact_mod_cast heq
  have ht : a.eqB b = true := by simp [RatQ.eqB, hi]
  rw [ht] at h; cases h

/-! ## 2. Real semantics of `Poly2D` and `RPoly2D` -/

noncomputable def evalPoly2D (p : Poly2D) (y1 y4 : ℝ) : ℝ :=
  let u1 := y1 - (qrToQ p.m1 : ℝ)
  let u4 := y4 - (qrToQ p.m4 : ℝ)
  (qrToQ p.c00 : ℝ)
    + (qrToQ p.c10 : ℝ) * u1 + (qrToQ p.c01 : ℝ) * u4
    + (qrToQ p.c20 : ℝ) * u1 ^ 2 + (qrToQ p.c11 : ℝ) * (u1 * u4) + (qrToQ p.c02 : ℝ) * u4 ^ 2
    + (qrToQ p.c30 : ℝ) * u1 ^ 3 + (qrToQ p.c21 : ℝ) * (u1 ^ 2 * u4)
    + (qrToQ p.c12 : ℝ) * (u1 * u4 ^ 2) + (qrToQ p.c03 : ℝ) * u4 ^ 3

noncomputable def evalRPoly2D (p : RPoly2D) (y1 y4 : ℝ) : ℝ :=
  let u1 := y1 - p.m1.toR
  let u4 := y4 - p.m4.toR
  p.c00.toR
    + p.c10.toR * u1 + p.c01.toR * u4
    + p.c20.toR * u1 ^ 2 + p.c11.toR * (u1 * u4) + p.c02.toR * u4 ^ 2
    + p.c30.toR * u1 ^ 3 + p.c21.toR * (u1 ^ 2 * u4)
    + p.c12.toR * (u1 * u4 ^ 2) + p.c03.toR * u4 ^ 3

theorem evalRPoly2D_ofPoly2D (p : Poly2D) (y1 y4 : ℝ) :
    evalRPoly2D (RPoly2D.ofPoly2D p) y1 y4 = evalPoly2D p y1 y4 := by
  simp [evalRPoly2D, evalPoly2D, RPoly2D.ofPoly2D]

theorem evalRPoly2D_comb (t : RatQ) (pLo pHi : RPoly2D)
    (hm1 : pLo.m1.toR = pHi.m1.toR) (hm4 : pLo.m4.toR = pHi.m4.toR) (y1 y4 : ℝ) :
    evalRPoly2D (RPoly2D.comb t pLo pHi) y1 y4 =
      (1 - t.toR) * evalRPoly2D pLo y1 y4 + t.toR * evalRPoly2D pHi y1 y4 := by
  simp only [evalRPoly2D, RPoly2D.comb, RatQ.add_toR, RatQ.sub_toR, RatQ.mul_toR, RatQ.one_toR]
  rw [← hm1, ← hm4]
  ring

theorem evalRPoly2D_addSliceTerms (p : RPoly2D) (hasBump : Bool) (cA cBb wsum cC : RatQ) (y1 y4 : ℝ) :
    evalRPoly2D (p.addSliceTerms hasBump cA cBb wsum cC) y1 y4 =
      evalRPoly2D p y1 y4
      + (if hasBump then bump (y1 / 2) - bump (y4 / 2) else 0)
      + cA.toR * y1 + cBb.toR * wsum.toR + cC.toR := by
  cases hasBump
  · simp only [RPoly2D.addSliceTerms, Bool.not_false, ↓reduceIte, evalRPoly2D,
      RatQ.add_toR, RatQ.mul_toR, Bool.false_eq_true]
    ring
  · simp only [RPoly2D.addSliceTerms, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalRPoly2D,
      RatQ.add_toR, RatQ.sub_toR, RatQ.mul_toR, RatQ.neg_toR]
    have hhalf : (⟨1, 1⟩ : RatQ).toR = (1 : ℝ) / 2 := by unfold RatQ.toR; norm_num
    have hh0 : (⟨63, 49⟩ : RatQ).toR = (63 : ℝ) / 50 := by unfold RatQ.toR; norm_num
    have hkb : (⟨125000, 106928⟩ : RatQ).toR = (125000 : ℝ) / 106929 := by unfold RatQ.toR; norm_num
    have hqtr : (⟨1, 3⟩ : RatQ).toR = (1 : ℝ) / 4 := by unfold RatQ.toR; norm_num
    rw [hhalf, hh0, hkb, hqtr]
    unfold bump h0 hplus
    ring

/-! ## 3. Exact 1D & 2D degree-3 Bernstein positivity -/

private noncomputable def evalBern3R (b0 b1 b2 b3 t : ℝ) : ℝ :=
  b0 * (1 - t) ^ 3 + b1 * (3 * t * (1 - t) ^ 2) + b2 * (3 * t ^ 2 * (1 - t)) + b3 * t ^ 3

private theorem p2b3_eval (c0 c1 c2 c3 : RatQ) (t : ℝ) :
    let b := p2b3 c0 c1 c2 c3
    c0.toR + c1.toR * t + c2.toR * t ^ 2 + c3.toR * t ^ 3 =
      evalBern3R b.1.toR b.2.1.toR b.2.2.1.toR b.2.2.2.toR t := by
  simp only [p2b3, evalBern3R, RatQ.add_toR, RatQ.mul_toR]
  have h13 : (⟨1, 2⟩ : RatQ).toR = (1 : ℝ) / 3 := by unfold RatQ.toR; norm_num
  have h23 : (⟨2, 2⟩ : RatQ).toR = (2 : ℝ) / 3 := by unfold RatQ.toR; norm_num
  rw [h13, h23]
  ring

private theorem evalBern3R_pos {b0 b1 b2 b3 t : ℝ}
    (h0 : 0 < b0) (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < evalBern3R b0 b1 b2 b3 t := by
  set m := min (min b0 b1) (min b2 b3)
  have hm : 0 < m := lt_min (lt_min h0 h1) (lt_min h2 h3)
  have hm0 : m ≤ b0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm1 : m ≤ b1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm2 : m ≤ b2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : m ≤ b3 := le_trans (min_le_right _ _) (min_le_right _ _)
  have h1t : 0 ≤ 1 - t := by linarith
  have hw0 : 0 ≤ (1 - t) ^ 3 := by positivity
  have hw1 : 0 ≤ 3 * t * (1 - t) ^ 2 := by positivity
  have hw2 : 0 ≤ 3 * t ^ 2 * (1 - t) := by positivity
  have hw3 : 0 ≤ t ^ 3 := by positivity
  have hsum : (1 - t) ^ 3 + 3 * t * (1 - t) ^ 2 + 3 * t ^ 2 * (1 - t) + t ^ 3 = 1 := by ring
  have hge : m * ((1 - t) ^ 3 + 3 * t * (1 - t) ^ 2 + 3 * t ^ 2 * (1 - t) + t ^ 3) ≤
      evalBern3R b0 b1 b2 b3 t := by
    unfold evalBern3R
    nlinarith [mul_le_mul_of_nonneg_right hm0 hw0, mul_le_mul_of_nonneg_right hm1 hw1,
               mul_le_mul_of_nonneg_right hm2 hw2, mul_le_mul_of_nonneg_right hm3 hw3]
  rw [hsum, mul_one] at hge
  linarith

private theorem allPos4_sound {q : RatQ × RatQ × RatQ × RatQ} (h : allPos4 q = true) :
    0 < q.1.toR ∧ 0 < q.2.1.toR ∧ 0 < q.2.2.1.toR ∧ 0 < q.2.2.2.toR := by
  simp only [allPos4, Bool.and_eq_true] at h
  exact ⟨RatQ.posB_sound h.1.1.1, RatQ.posB_sound h.1.1.2,
         RatQ.posB_sound h.1.2, RatQ.posB_sound h.2⟩

private theorem unit_param_exists {a b y : ℝ} (hy1 : a ≤ y) (hy2 : y ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y = a + (b - a) * t := by
  rcases eq_or_lt_of_le (le_trans hy1 hy2) with hab | hab
  · refine ⟨0, le_rfl, by norm_num, ?_⟩; linarith
  · refine ⟨(y - a) / (b - a), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith), ?_⟩
    have hne : b - a ≠ 0 := ne_of_gt (by linarith)
    field_simp [hne]; ring

private theorem checkGrid2D_pos
    (c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 c23 c30 c31 c32 c33 : RatQ)
    (h :
      let (d00, d01, d02, d03) := p2b3 c00 c01 c02 c03
      let (d10, d11, d12, d13) := p2b3 c10 c11 c12 c13
      let (d20, d21, d22, d23) := p2b3 c20 c21 c22 c23
      let (d30, d31, d32, d33) := p2b3 c30 c31 c32 c33
      (allPos4 (p2b3 d00 d10 d20 d30) &&
       allPos4 (p2b3 d01 d11 d21 d31) &&
       allPos4 (p2b3 d02 d12 d22 d32) &&
       allPos4 (p2b3 d03 d13 d23 d33)) = true)
    {t1 t4 : ℝ} (ht1_0 : 0 ≤ t1) (ht1_1 : t1 ≤ 1) (ht4_0 : 0 ≤ t4) (ht4_1 : t4 ≤ 1) :
    0 < (c00.toR + c01.toR * t4 + c02.toR * t4 ^ 2 + c03.toR * t4 ^ 3)
      + (c10.toR + c11.toR * t4 + c12.toR * t4 ^ 2 + c13.toR * t4 ^ 3) * t1
      + (c20.toR + c21.toR * t4 + c22.toR * t4 ^ 2 + c23.toR * t4 ^ 3) * t1 ^ 2
      + (c30.toR + c31.toR * t4 + c32.toR * t4 ^ 2 + c33.toR * t4 ^ 3) * t1 ^ 3 := by
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hq0, hq1⟩, hq2⟩, hq3⟩ := h
  obtain ⟨hp00, hp10, hp20, hp30⟩ := allPos4_sound hq0
  obtain ⟨hp01, hp11, hp21, hp31⟩ := allPos4_sound hq1
  obtain ⟨hp02, hp12, hp22, hp32⟩ := allPos4_sound hq2
  obtain ⟨hp03, hp13, hp23, hp33⟩ := allPos4_sound hq3
  have hv0 := evalBern3R_pos hp00 hp10 hp20 hp30 ht1_0 ht1_1
  have hv1 := evalBern3R_pos hp01 hp11 hp21 hp31 ht1_0 ht1_1
  have hv2 := evalBern3R_pos hp02 hp12 hp22 hp32 ht1_0 ht1_1
  have hv3 := evalBern3R_pos hp03 hp13 hp23 hp33 ht1_0 ht1_1
  have hpos := evalBern3R_pos hv0 hv1 hv2 hv3 ht4_0 ht4_1
  rw [← p2b3_eval _ _ _ _ t1, ← p2b3_eval _ _ _ _ t1,
      ← p2b3_eval _ _ _ _ t1, ← p2b3_eval _ _ _ _ t1] at hpos
  have hswap : ∀ (x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 x23 x30 x31 x32 x33 : ℝ),
      evalBern3R
        (x00 + x10 * t1 + x20 * t1 ^ 2 + x30 * t1 ^ 3)
        (x01 + x11 * t1 + x21 * t1 ^ 2 + x31 * t1 ^ 3)
        (x02 + x12 * t1 + x22 * t1 ^ 2 + x32 * t1 ^ 3)
        (x03 + x13 * t1 + x23 * t1 ^ 2 + x33 * t1 ^ 3) t4 =
      evalBern3R x00 x01 x02 x03 t4
      + evalBern3R x10 x11 x12 x13 t4 * t1
      + evalBern3R x20 x21 x22 x23 t4 * t1 ^ 2
      + evalBern3R x30 x31 x32 x33 t4 * t1 ^ 3 := by
    intros; unfold evalBern3R; ring
  rw [hswap, ← p2b3_eval c00 c01 c02 c03 t4, ← p2b3_eval c10 c11 c12 c13 t4,
      ← p2b3_eval c20 c21 c22 c23 t4, ← p2b3_eval c30 c31 c32 c33 t4] at hpos
  exact hpos

theorem checkRPoly2DBern_sound {p : RPoly2D} {a1 b1 a4 b4 : RatQ}
    (h : checkRPoly2DBern p a1 b1 a4 b4 = true)
    {y1 y4 : ℝ} (h1l : a1.toR ≤ y1) (h1h : y1 ≤ b1.toR)
    (h4l : a4.toR ≤ y4) (h4h : y4 ≤ b4.toR) :
    0 < evalRPoly2D p y1 y4 := by
  obtain ⟨t1, ht1_0, ht1_1, hy1⟩ := unit_param_exists h1l h1h
  obtain ⟨t4, ht4_0, ht4_1, hy4⟩ := unit_param_exists h4l h4h
  unfold checkRPoly2DBern at h
  have hpos := checkGrid2D_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ht1_0 ht1_1 ht4_0 ht4_1
  have heq : evalRPoly2D p y1 y4 =
      ((p.c00.add ((p.c10.mul (a1.sub p.m1)).add
          ((p.c20.mul ((a1.sub p.m1).mul (a1.sub p.m1))).add
            (p.c30.mul (((a1.sub p.m1).mul (a1.sub p.m1)).mul (a1.sub p.m1)))))).add
        (((p.c01.add ((p.c11.mul (a1.sub p.m1)).add (p.c21.mul ((a1.sub p.m1).mul (a1.sub p.m1))))).mul (a4.sub p.m4)).add
          (((p.c02.add (p.c12.mul (a1.sub p.m1))).mul ((a4.sub p.m4).mul (a4.sub p.m4))).add
            (p.c03.mul (((a4.sub p.m4).mul (a4.sub p.m4)).mul (a4.sub p.m4)))))).toR
      + (((p.c01.add ((p.c11.mul (a1.sub p.m1)).add (p.c21.mul ((a1.sub p.m1).mul (a1.sub p.m1))))).mul (b4.sub a4)).add
        (((((⟨2, 0⟩ : RatQ).mul (a4.sub p.m4)).mul ((p.c02.add (p.c12.mul (a1.sub p.m1))).mul (b4.sub a4))).add
          (((⟨3, 0⟩ : RatQ).mul ((a4.sub p.m4).mul (a4.sub p.m4))).mul (p.c03.mul (b4.sub a4)))))).toR * t4
      + (((p.c02.add (p.c12.mul (a1.sub p.m1))).mul ((b4.sub a4).mul (b4.sub a4))).add
        (((⟨3, 0⟩ : RatQ).mul (a4.sub p.m4)).mul (p.c03.mul ((b4.sub a4).mul (b4.sub a4))))).toR * t4 ^ 2
      + (p.c03.mul (((b4.sub a4).mul (b4.sub a4)).mul (b4.sub a4))).toR * t4 ^ 3
      + ((((p.c10.mul (b1.sub a1)).add
          ((((⟨2, 0⟩ : RatQ).mul (a1.sub p.m1)).mul (p.c20.mul (b1.sub a1))).add
            (((⟨3, 0⟩ : RatQ).mul ((a1.sub p.m1).mul (a1.sub p.m1))).mul (p.c30.mul (b1.sub a1))))).add
          ((((p.c11.mul (b1.sub a1)).add (((⟨2, 0⟩ : RatQ).mul (a1.sub p.m1)).mul (p.c21.mul (b1.sub a1)))).mul (a4.sub p.m4)).add
            ((p.c12.mul (b1.sub a1)).mul ((a4.sub p.m4).mul (a4.sub p.m4))))).toR
        + ((((p.c11.mul (b1.sub a1)).add (((⟨2, 0⟩ : RatQ).mul (a1.sub p.m1)).mul (p.c21.mul (b1.sub a1)))).mul (b4.sub a4)).add
          (((⟨2, 0⟩ : RatQ).mul (a4.sub p.m4)).mul ((p.c12.mul (b1.sub a1)).mul (b4.sub a4)))).toR * t4
        + ((p.c12.mul (b1.sub a1)).mul ((b4.sub a4).mul (b4.sub a4))).toR * t4 ^ 2
        + RatQ.zero.toR * t4 ^ 3) * t1
      + ((((p.c20.mul ((b1.sub a1).mul (b1.sub a1))).add
            (((⟨3, 0⟩ : RatQ).mul (a1.sub p.m1)).mul (p.c30.mul ((b1.sub a1).mul (b1.sub a1))))).add
            ((p.c21.mul ((b1.sub a1).mul (b1.sub a1))).mul (a4.sub p.m4))).toR
        + ((p.c21.mul ((b1.sub a1).mul (b1.sub a1))).mul (b4.sub a4)).toR * t4
        + RatQ.zero.toR * t4 ^ 2
        + RatQ.zero.toR * t4 ^ 3) * t1 ^ 2
      + ((p.c30.mul (((b1.sub a1).mul (b1.sub a1)).mul (b1.sub a1))).toR
        + RatQ.zero.toR * t4 + RatQ.zero.toR * t4 ^ 2 + RatQ.zero.toR * t4 ^ 3) * t1 ^ 3 := by
    simp only [evalRPoly2D, hy1, hy4, RatQ.add_toR, RatQ.sub_toR, RatQ.mul_toR, RatQ.zero_toR]
    have h2 : (⟨2, 0⟩ : RatQ).toR = 2 := by unfold RatQ.toR; norm_num
    have h3 : (⟨3, 0⟩ : RatQ).toR = 3 := by unfold RatQ.toR; norm_num
    rw [h2, h3]
    ring
  rw [heq]; exact hpos

/-! ## 4. Full 7-corner slice soundness theorem -/

/-- Wing 4-tuple for canonical corner `k : Fin 7`. -/
def cornerWingsQR (k : Fin 7) : QR × QR × QR × QR :=
  match k with
  | ⟨0, _⟩ => (wLoQR, wLoQR, wLoQR, wLoQR)
  | ⟨1, _⟩ => (wHiQR, wLoQR, wLoQR, wLoQR)
  | ⟨2, _⟩ => (wHiQR, wLoQR, wLoQR, wHiQR)
  | ⟨3, _⟩ => (wHiQR, wHiQR, wLoQR, wLoQR)
  | ⟨4, _⟩ => (wHiQR, wLoQR, wHiQR, wLoQR)
  | ⟨5, _⟩ => (wHiQR, wHiQR, wHiQR, wLoQR)
  | ⟨6, _⟩ => (wHiQR, wHiQR, wHiQR, wHiQR)

theorem cornerWSum_toR (k : Fin 7) :
    (cornerWSum k).toR =
      let w := cornerWingsQR k
      (qrToQ w.1 : ℝ) + (qrToQ w.2.1 : ℝ) + (qrToQ w.2.2.1 : ℝ) + (qrToQ w.2.2.2 : ℝ) := by
  fin_cases k <;>
    (simp only [cornerWSum, cornerWingsQR, RatQ.add_toR, RatQ.ofQR_toR]; ring)

/-- **Master 7-corner Bernstein soundness**: if `checkSlice7Corners = true`, then for EVERY
canonical corner `k : Fin 7` and EVERY `(y1, y4) ∈ [a1, b1] x [a4, b4]`, the convex combination
of `(pLo k, pHi k)` at `cB` plus exact `bump` + linear terms is strictly positive! -/
theorem checkSlice7Corners_sound {cdLo cdHi : QR}
    {pLo pHi : Fin 7 → Poly2D}
    {hasBump : Bool} {cB cA cBb cC a1 b1 a4 b4 : QR}
    (h : checkSlice7Corners cdLo cdHi pLo pHi hasBump cB cA cBb cC a1 b1 a4 b4 = true) :
    (qrToQ cdLo : ℝ) ≤ (qrToQ cB : ℝ) ∧ (qrToQ cB : ℝ) ≤ (qrToQ cdHi : ℝ) ∧
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (qrToQ cB : ℝ) = (1 - t) * (qrToQ cdLo : ℝ) + t * (qrToQ cdHi : ℝ) ∧
      ∀ (k : Fin 7) (y1 y4 : ℝ),
        (qrToQ a1 : ℝ) ≤ y1 → y1 ≤ (qrToQ b1 : ℝ) →
        (qrToQ a4 : ℝ) ≤ y4 → y4 ≤ (qrToQ b4 : ℝ) →
        let w := cornerWingsQR k
        0 < (1 - t) * evalPoly2D (pLo k) y1 y4 + t * evalPoly2D (pHi k) y1 y4
            + (if hasBump then bump (y1 / 2) - bump (y4 / 2) else 0)
            + (qrToQ cA : ℝ) * y1
            + (qrToQ cBb : ℝ) * ((qrToQ w.1 : ℝ) + (qrToQ w.2.1 : ℝ) + (qrToQ w.2.2.1 : ℝ) + (qrToQ w.2.2.2 : ℝ))
            + (qrToQ cC : ℝ) := by
  unfold checkSlice7Corners at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨⟨hLo, hHi⟩, hall⟩ := h
  have hLoR : (qrToQ cdLo : ℝ) ≤ (qrToQ cB : ℝ) := by
    simpa [RatQ.ofQR_toR] using RatQ.leB_sound hLo
  have hHiR : (qrToQ cB : ℝ) ≤ (qrToQ cdHi : ℝ) := by
    simpa [RatQ.ofQR_toR] using RatQ.leB_sound hHi
  refine ⟨hLoR, hHiR, ?_⟩
  set tQ : RatQ :=
    if (RatQ.ofQR cdLo).eqB (RatQ.ofQR cdHi) then RatQ.zero
    else RatQ.div (RatQ.sub (RatQ.ofQR cB) (RatQ.ofQR cdLo))
                  (RatQ.sub (RatQ.ofQR cdHi) (RatQ.ofQR cdLo))
  have ht_props : 0 ≤ tQ.toR ∧ tQ.toR ≤ 1 ∧
      (qrToQ cB : ℝ) = (1 - tQ.toR) * (qrToQ cdLo : ℝ) + tQ.toR * (qrToQ cdHi : ℝ) := by
    dsimp only [tQ]
    cases heq : (RatQ.ofQR cdLo).eqB (RatQ.ofQR cdHi)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : (RatQ.ofQR cdLo).toR ≠ (RatQ.ofQR cdHi).toR := RatQ.ne_of_eqB_false heq
      have hsub_ne : (RatQ.sub (RatQ.ofQR cdHi) (RatQ.ofQR cdLo)).toR ≠ 0 := by
        rw [RatQ.sub_toR]; exact sub_ne_zero.mpr (Ne.symm hne)
      rw [RatQ.div_toR _ _ hsub_ne, RatQ.sub_toR, RatQ.sub_toR,
          RatQ.ofQR_toR, RatQ.ofQR_toR, RatQ.ofQR_toR]
      have hpos : 0 < (qrToQ cdHi : ℝ) - (qrToQ cdLo : ℝ) := by
        have hlt : (qrToQ cdLo : ℝ) < (qrToQ cdHi : ℝ) :=
          lt_of_le_of_ne (le_trans hLoR hHiR) (by simpa [RatQ.ofQR_toR] using hne)
        linarith
      refine ⟨div_nonneg (by linarith) (le_of_lt hpos),
              (div_le_one hpos).mpr (by linarith), ?_⟩
      have hne' : (qrToQ cdHi : ℝ) - (qrToQ cdLo : ℝ) ≠ 0 := ne_of_gt hpos
      field_simp [hne']; ring
    · simp only [↓reduceIte, RatQ.zero_toR]
      have heqR : (qrToQ cdLo : ℝ) = (qrToQ cdHi : ℝ) := by
        simpa [RatQ.ofQR_toR] using RatQ.eqB_sound heq
      refine ⟨le_rfl, by norm_num, ?_⟩
      linarith
  refine ⟨tQ.toR, ht_props.1, ht_props.2.1, ht_props.2.2, ?_⟩
  intro k y1 y4 h1l h1h h4l h4h
  obtain ⟨⟨hm1, hm4⟩, hbern⟩ := hall k
  have hpos := checkRPoly2DBern_sound hbern
    (by simpa [RatQ.ofQR_toR] using h1l)
    (by simpa [RatQ.ofQR_toR] using h1h)
    (by simpa [RatQ.ofQR_toR] using h4l)
    (by simpa [RatQ.ofQR_toR] using h4h)
  rw [evalRPoly2D_addSliceTerms,
      evalRPoly2D_comb tQ _ _ (RatQ.eqB_sound hm1) (RatQ.eqB_sound hm4),
      evalRPoly2D_ofPoly2D, evalRPoly2D_ofPoly2D,
      RatQ.ofQR_toR, RatQ.ofQR_toR, RatQ.ofQR_toR, cornerWSum_toR] at hpos
  exact hpos

end Kepler.Nli.OxCompact.Masters
