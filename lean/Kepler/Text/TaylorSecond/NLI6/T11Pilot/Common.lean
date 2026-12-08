/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common — lane `t11-bfarm-pilot-w1` (2026-11-30).

Shared infrastructure for T11 B-farm `taum` NLI6 certificates (pilot case 7881254908):
* Exact rational brackets `piV` (for `Real.pi`) and `const1V` (for `Kepler.Text.const1`)
  and their kernel-checked membership proofs `piMem` and `const1Mem`;
* Tag-7 triple-constant precondition `preC` (`nd.a = 0` for `piLit`, `nd.a = 1` for
  `const1Lit`, `nd.a = 2` for `sol0Lit`) and the tag-11 wide-`atan` branch (lane
  `t11-fastwin-fleet-w1`, 2026-12-01; extensions are additive: the pilot
  `7881254908` certificate family has no tag-11 / `a = 2` nodes, so its kernel
  replay path is unchanged);
* Generic leaf context builder `mkCtx`, semantic step `sStepOf`, agreement theorem `hstepOf`,
  and concrete leaf positivity wrapper `leaf_pos_of` (using the `generalize` transport so the
  elaborator never unfolds the 186-node `Fold`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/
import Kepler.Text.TaylorSecond.NLI6.AccKit
import Kepler.Text.Gamma4Val
import Kepler.Text.SphereKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)

set_option autoImplicit false

/-! ## 1. `atn2` right-half-plane branch (for `const1` and bank bridge) -/

/-- `atn2` circle branch: for `0 < A`, `atn2 A B = Real.arctan (B / A)`. -/
theorem atn2_eq_arctan {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  split_ifs with hb hb2 hb3
  · rfl
  · have hBA : 0 < B / A := div_pos hb2 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_pos hBA]
    ring
  · have hBA : B / A < 0 := div_neg_of_neg_of_pos hb3 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_neg hBA]
    ring
  · have hB : B = 0 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb3)
    have hle : A ≤ |B| := le_of_not_gt hb
    rw [hB, abs_zero] at hle
    linarith

/-! ## 2. Exact rational brackets for `Real.pi` and `const1` -/

/-- The `Real.pi` literal bracket (from `Real.pi_gt_d20` / `Real.pi_lt_d20`). -/
def piV : QI :=
  ⟨⟨(157079632679489661923 : Int), 49999999999999999999⟩,
   ⟨(314159265358979323847 : Int), 99999999999999999999⟩⟩

def piLit : Jet 6 := dCst piV

/-- The `const1 = solY 2 2 2 2 2 2 / π` literal bracket: `[175479 / 10^6, 175481 / 10^6]`. -/
def const1V : QI :=
  ⟨⟨(175479 : Int), 999999⟩, ⟨(175481 : Int), 999999⟩⟩

def const1Lit : Jet 6 := dCst const1V

/-- The `sol0` literal bracket, reusing `Gamma4Val.g4v_sol0_bounds`
(`sol0 = 3 * Real.arccos (1 / 3) - Real.pi`). -/
def sol0V : QI :=
  ⟨⟨(551285596 : Int), 999999999⟩, ⟨(551285600 : Int), 999999999⟩⟩

def sol0Lit : Jet 6 := dCst sol0V

theorem sol0Mem : sol0V.toQI.mem sol0 := by
  obtain ⟨h1, h2⟩ := g4v_sol0_bounds
  have heq1 : (0.551285596 : ℝ) = (((551285596 : ℚ) / 1000000000 : ℚ) : ℝ) := by norm_num
  have heq2 : (0.551285600 : ℝ) = (((551285600 : ℚ) / 1000000000 : ℚ) : ℝ) := by norm_num
  constructor
  · show ((sol0V.lo.toQ : ℚ) : ℝ) ≤ sol0
    rw [show sol0V.lo.toQ = (551285596 : ℚ) / 1000000000 from by norm_num [sol0V, QR.toQ]]
    rw [← heq1]
    exact h1
  · show sol0 ≤ ((sol0V.hi.toQ : ℚ) : ℝ)
    rw [show sol0V.hi.toQ = (551285600 : ℚ) / 1000000000 from by norm_num [sol0V, QR.toQ]]
    rw [← heq2]
    exact h2

theorem piMem : piV.toQI.mem Real.pi := by
  have h1 : (((314159265358979323846 : ℚ) / (10 : ℚ) ^ 20 : ℚ) : ℝ) ≤ Real.pi := by
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    linarith
  have h2 : Real.pi ≤ (((314159265358979323847 : ℚ) / (10 : ℚ) ^ 20 : ℚ) : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  constructor
  · show ((piV.lo.toQ : ℚ) : ℝ) ≤ Real.pi
    rw [show piV.lo.toQ = (314159265358979323846 : ℚ) / 10 ^ 20 from by norm_num [piV, QR.toQ]]
    exact h1
  · show Real.pi ≤ ((piV.hi.toQ : ℚ) : ℝ)
    rw [show piV.hi.toQ = (314159265358979323847 : ℚ) / 10 ^ 20 from by norm_num [piV, QR.toQ]]
    exact h2

/-- Closed form of `const1` in terms of `Real.arctan (1 / √8)` and `Real.pi`. -/
theorem const1_eq_arctan :
    const1 = 1 / 2 - 3 * Real.arctan (1 / Real.sqrt 8) / Real.pi := by
  have hd : deltaX 4 4 4 4 4 4 = 128 := by unfold deltaX; norm_num
  have hd4 : deltaX4 4 4 4 4 4 4 = 16 := by unfold deltaX4; norm_num
  have hsqpos : (0 : ℝ) < Real.sqrt (4 * 4 * deltaX 4 4 4 4 4 4) := by
    rw [hd]; positivity
  have hsqrt8_pos : (0 : ℝ) < Real.sqrt 8 := by positivity
  have hsq_eq : Real.sqrt (4 * 4 * deltaX 4 4 4 4 4 4) = 16 * Real.sqrt 8 := by
    rw [hd]
    have h2048 : (4 * 4 * 128 : ℝ) = (16 : ℝ) ^ 2 * 8 := by norm_num
    rw [h2048, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 16 ^ 2), Real.sqrt_sq (by norm_num)]
  have harg : (-(deltaX4 4 4 4 4 4 4)) / Real.sqrt (4 * 4 * deltaX 4 4 4 4 4 4) =
      -(1 / Real.sqrt 8) := by
    rw [hd4, hsq_eq]
    field_simp
  have hdih : dihY 2 2 2 2 2 2 = Real.pi / 2 - Real.arctan (1 / Real.sqrt 8) := by
    unfold dihY dihXf
    have h22 : (2 : ℝ) * 2 = 4 := by norm_num
    simp only [h22]
    rw [atn2_eq_arctan hsqpos, harg, Real.arctan_neg]
    ring
  have hsol : solY 2 2 2 2 2 2 = Real.pi / 2 - 3 * Real.arctan (1 / Real.sqrt 8) := by
    unfold solY
    rw [hdih]
    ring
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  unfold const1
  rw [hsol]
  field_simp

theorem const1Mem : const1V.toQI.mem const1 := by
  have hsq8_pos : (0 : ℝ) < Real.sqrt 8 := by positivity
  have ha : (353553 / 1000000 : ℝ) ≤ 1 / Real.sqrt 8 := by
    rw [le_div_iff₀ hsq8_pos]
    have h1 : ((353553 / 1000000 : ℝ) * Real.sqrt 8) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
      norm_num
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 353553 / 1000000) (le_of_lt hsq8_pos)]
  have hb : 1 / Real.sqrt 8 ≤ (353554 / 1000000 : ℝ) := by
    rw [div_le_iff₀ hsq8_pos]
    have h1 : (1 : ℝ) ^ 2 ≤ ((353554 / 1000000 : ℝ) * Real.sqrt 8) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
      norm_num
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 353554 / 1000000) (le_of_lt hsq8_pos)]
  have hatan_lo : atanNLo (353553 / 1000000 : ℝ) ≤ Real.arctan (1 / Real.sqrt 8) :=
    atanNLo_le_arctan_of_le (by norm_num) ha
  have hatan_hi : Real.arctan (1 / Real.sqrt 8) ≤ atanNHi (353554 / 1000000 : ℝ) :=
    arctan_le_atanNHi_of_le (by norm_num) hb
  have hnum_lo : (3398365 / 10000000 : ℝ) ≤ atanNLo (353553 / 1000000 : ℝ) := by
    unfold atanNLo; norm_num
  have hnum_hi : atanNHi (353554 / 1000000 : ℝ) ≤ (3398375 / 10000000 : ℝ) := by
    unfold atanNHi; norm_num
  have harc_lo : (3398365 / 10000000 : ℝ) ≤ Real.arctan (1 / Real.sqrt 8) :=
    le_trans hnum_lo hatan_lo
  have harc_hi : Real.arctan (1 / Real.sqrt 8) ≤ (3398375 / 10000000 : ℝ) :=
    le_trans hatan_hi hnum_hi
  have hpi_lo : (31415926 / 10000000 : ℝ) ≤ Real.pi := by
    have h := Real.pi_gt_d20; norm_num at h ⊢; linarith
  have hpi_hi : Real.pi ≤ (31415927 / 10000000 : ℝ) := by
    have h := Real.pi_lt_d20; norm_num at h ⊢; linarith
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hdiv_hi : Real.arctan (1 / Real.sqrt 8) / Real.pi ≤
      (3398375 / 10000000 : ℝ) / (31415926 / 10000000 : ℝ) := by
    rw [div_le_div_iff₀ hpi_pos (by norm_num)]
    nlinarith
  have hdiv_lo : (3398365 / 10000000 : ℝ) / (31415927 / 10000000 : ℝ) ≤
      Real.arctan (1 / Real.sqrt 8) / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi_pos]
    nlinarith
  rw [const1_eq_arctan]
  constructor
  · show ((const1V.lo.toQ : ℚ) : ℝ) ≤ 1 / 2 - 3 * Real.arctan (1 / Real.sqrt 8) / Real.pi
    rw [show const1V.lo.toQ = (175479 : ℚ) / 1000000 from by norm_num [const1V, QR.toQ]]
    push_cast
    have hstep : 3 * (Real.arctan (1 / Real.sqrt 8) / Real.pi) ≤
        3 * ((3398375 / 10000000 : ℝ) / (31415926 / 10000000 : ℝ)) := by linarith
    have hmul : 3 * Real.arctan (1 / Real.sqrt 8) / Real.pi =
        3 * (Real.arctan (1 / Real.sqrt 8) / Real.pi) := by ring
    rw [hmul]
    norm_num at hstep ⊢
    linarith
  · show 1 / 2 - 3 * Real.arctan (1 / Real.sqrt 8) / Real.pi ≤ ((const1V.hi.toQ : ℚ) : ℝ)
    rw [show const1V.hi.toQ = (175481 : ℚ) / 1000000 from by norm_num [const1V, QR.toQ]]
    push_cast
    have hstep : 3 * ((3398365 / 10000000 : ℝ) / (31415927 / 10000000 : ℝ)) ≤
        3 * (Real.arctan (1 / Real.sqrt 8) / Real.pi) := by linarith
    have hmul : 3 * Real.arctan (1 / Real.sqrt 8) / Real.pi =
        3 * (Real.arctan (1 / Real.sqrt 8) / Real.pi) := by ring
    rw [hmul]
    norm_num at hstep ⊢
    linarith

/-! ## 3. Shared NLI6 precondition, semantic context builder, and leaf pass -/

/-- Triple-constant precondition: tags `0`–`6`, tag `10` (narrow `atan`), tag `11`
(wide `atan`), tag `12` (tight `atan`), and tag `7` for `piLit` (`a = 0`),
`const1Lit` (`a = 1`) or `sol0Lit` (`a = 2`). -/
def preC (nd : NNode 6) : Bool :=
  nodeOK nd &&
    (decide (nd.op ≤ 6) || decide (nd.op = 10) || decide (nd.op = 11) ||
      decide (nd.op = 12) ||
      (decide (nd.op = 7) &&
        ((decide (nd.a = 0) && jetEqB nd.lit piLit) ||
         (decide (nd.a = 1) && jetEqB nd.lit const1Lit) ||
         (decide (nd.a = 2) && jetEqB nd.lit sol0Lit))))

/-- Standard box set for an `NLICert6`. -/
def certBox (cert : NLICert6) : Set (Fin 6 → ℝ) :=
  {x | ∀ i, ((cert.lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((cert.hi i).toQ : ℝ)}

/-- Construct an `NLCtx cert` from the four per-coordinate endpoint inequalities. -/
noncomputable def mkCtx (cert : NLICert6)
    (hlo : ∀ i : Fin 6, ((cert.lo i).toQ : ℝ) ≤ ((cert.cq i).toQ : ℝ))
    (hhi : ∀ i : Fin 6, ((cert.cq i).toQ : ℝ) ≤ ((cert.hi i).toQ : ℝ))
    (hwlo : ∀ i : Fin 6, ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ))
    (hwhi : ∀ i : Fin 6, ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ)) :
    NLCtx cert where
  D := certBox cert
  c := fun i => ((cert.cq i).toQ : ℝ)
  wQ := fun i => (cert.wq i).toQ
  hc := fun i => ⟨hlo i, hhi i⟩
  hcdef := rfl
  hW := fun _ => rfl
  hconv := by
    intro x hx t ht i
    simp only [certBox, Set.mem_setOf_eq] at hx ⊢
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨ht0, ht1⟩ := ht
    have hc0 := hlo i
    have hc1 := hhi i
    have key : ((cert.cq i).toQ : ℝ) + t * (x i - ((cert.cq i).toQ : ℝ)) =
        (1 - t) * ((cert.cq i).toQ : ℝ) + t * x i := by ring
    rw [key]
    constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)
          (by linarith : (0 : ℝ) ≤ ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ)),
        mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ x i - ((cert.lo i).toQ : ℝ))]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)
          (by linarith : (0 : ℝ) ≤ ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ)),
        mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ ((cert.hi i).toQ : ℝ) - x i)]
  hw := by
    intro x hx i
    have h1 : ((cert.lo i).toQ : ℝ) ≤ x i := (hx i).1
    have h2 : x i ≤ ((cert.hi i).toQ : ℝ) := (hx i).2
    rw [abs_le]
    constructor
    · linarith [hwlo i, hlo i]
    · linarith [hwhi i, hhi i]

noncomputable def piSJet {cert : NLICert6} (ctx : NLCtx cert) :
    SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => Real.pi,
    gridJetN (hCstN Real.pi piV.toQI piMem ctx.D ctx.c ctx.wQ ctx.hc),
    piLit, stepCstN Real.pi piV piMem ctx.hc⟩

noncomputable def const1SJet {cert : NLICert6} (ctx : NLCtx cert) :
    SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => const1,
    gridJetN (hCstN const1 const1V.toQI const1Mem ctx.D ctx.c ctx.wQ ctx.hc),
    const1Lit, stepCstN const1 const1V const1Mem ctx.hc⟩

noncomputable def sol0SJet {cert : NLICert6} (ctx : NLCtx cert) :
    SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => sol0,
    gridJetN (hCstN sol0 sol0V.toQI sol0Mem ctx.D ctx.c ctx.wQ ctx.hc),
    sol0Lit, stepCstN sol0 sol0V sol0Mem ctx.hc⟩

/-- Semantic step handling tags `0`–`6`, tags `10`/`11` (`atan`, narrow/wide), and the
triple tag-`7` constants (`a = 0` → `Real.pi`, `a = 1` → `const1`, `a = 2` → `sol0`). -/
noncomputable def sStepOf {cert : NLICert6} (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if nd.op = 7 then
    if nd.a = 0 then some (piSJet ctx)
    else if nd.a = 2 then some (sol0SJet ctx) else some (const1SJet ctx)
  else stdStep cert ctx prev nd

theorem hstepOf {cert : NLICert6} (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) (X : Jet 6),
    preC nd = true → evalStep cert (prev.map (·.X)) nd = some X →
    ∃ S, sStepOf ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre h
  obtain ⟨hok, hop⟩ := Bool.and_eq_true_iff.mp hpre
  by_cases h7 : nd.op = 7
  · have h7branch : ((decide (nd.a = 0) && jetEqB nd.lit piLit) ||
        (decide (nd.a = 1) && jetEqB nd.lit const1Lit) ||
        (decide (nd.a = 2) && jetEqB nd.lit sol0Lit)) = true := by
      rcases Bool.or_eq_true_iff.mp hop with h6abc12 | h7c
      · rcases Bool.or_eq_true_iff.mp h6abc12 with h6abc | h12
        · rcases Bool.or_eq_true_iff.mp h6abc with h610 | h11
          · rcases Bool.or_eq_true_iff.mp h610 with h6 | h10
            · have h6' : nd.op ≤ 6 := of_decide_eq_true h6; omega
            · have h10' : nd.op = 10 := of_decide_eq_true h10; omega
          · have h11' : nd.op = 11 := of_decide_eq_true h11; omega
        · have h12' : nd.op = 12 := of_decide_eq_true h12; omega
      · exact (Bool.and_eq_true_iff.mp h7c).2
    have hX : X = nd.lit := by
      simp only [evalStep, h7, Option.some.injEq] at h
      exact h.symm
    rcases Bool.or_eq_true_iff.mp h7branch with ha01 | ha2
    · rcases Bool.or_eq_true_iff.mp ha01 with ha0 | ha1
      · obtain ⟨h0d, hlit⟩ := Bool.and_eq_true_iff.mp ha0
        have ha0' : nd.a = 0 := of_decide_eq_true h0d
        refine ⟨piSJet ctx, by simp only [sStepOf, if_pos h7, if_pos ha0'], ?_⟩
        rw [hX, jetEqB_eq hlit]; rfl
      · obtain ⟨h1d, hlit⟩ := Bool.and_eq_true_iff.mp ha1
        have ha1' : nd.a = 1 := of_decide_eq_true h1d
        have hne0 : nd.a ≠ 0 := by omega
        have hne2 : ¬(nd.a = 2) := by omega
        refine ⟨const1SJet ctx,
          by simp only [sStepOf, if_pos h7, if_neg hne0, if_neg hne2], ?_⟩
        rw [hX, jetEqB_eq hlit]; rfl
    · obtain ⟨h2d, hlit⟩ := Bool.and_eq_true_iff.mp ha2
      have ha2' : nd.a = 2 := of_decide_eq_true h2d
      have hne0 : nd.a ≠ 0 := by omega
      refine ⟨sol0SJet ctx, by simp only [sStepOf, if_pos h7, if_neg hne0, if_pos ha2'], ?_⟩
      rw [hX, jetEqB_eq hlit]; rfl
  · have hs : sStepOf ctx prev nd = stdStep cert ctx prev nd := by
      simp only [sStepOf, if_neg h7]
    have hop' : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 ∨ nd.op = 12 := by
      rcases Bool.or_eq_true_iff.mp hop with h6abc12 | h7c
      · rcases Bool.or_eq_true_iff.mp h6abc12 with h6abc | h12
        · rcases Bool.or_eq_true_iff.mp h6abc with h610 | h11
          · rcases Bool.or_eq_true_iff.mp h610 with h6 | h10
            · exact Or.inl (of_decide_eq_true h6)
            · exact Or.inr (Or.inl (of_decide_eq_true h10))
          · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true h11)))
        · exact Or.inr (Or.inr (Or.inr (of_decide_eq_true h12)))
      · have h7' : nd.op = 7 := of_decide_eq_true (Bool.and_eq_true_iff.mp h7c).1
        exact absurd h7' h7
    obtain ⟨S, hS, hSX⟩ := stdStep_sound_atanW12 cert ctx prev nd X hok hop' h
    exact ⟨S, by rw [hs]; exact hS, hSX⟩

/-- Concrete leaf positivity wrapper: `generalize` keeps `Fold` stuck during
elaboration while checking the concrete statement in the kernel. -/
theorem leaf_pos_of (cert : NLICert6) (ctx : NLCtx cert)
    (hchk : checkNLI6 preC cert = true) :
    ∀ x ∈ ctx.D, 0 < ((sRoot cert ctx (sStepOf ctx) : SJet ctx.D ctx.c ctx.wQ)).f x := by
  generalize h : sStepOf ctx = s
  exact checkNLI6_sound preC cert ctx s (h ▸ hstepOf ctx) hchk

#print axioms piMem
#print axioms const1Mem
#print axioms sol0Mem
#print axioms hstepOf
#print axioms leaf_pos_of

end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
