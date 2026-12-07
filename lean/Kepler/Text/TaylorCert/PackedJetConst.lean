/-
Kepler.Text.TaylorCert.PackedJetConst — lane `t11-222-perfopt2-w1` (2026-12-07).

**The constant-operand degenerate product rule.**  When one operand of a
`dMul` node is an *exact constant* jet (`g = e = 0` in every channel), the
exact kit product collapses to the scalar jet

* `v = A.v * B.v`, `g i = B.v * A.g i`, `e i j = B.v * A.e i j`

(`dVB w B = B.v` and `dPB w B = 0`, so the two cross terms and the two
`VB · e` / `PB ⊗ PA` terms with the constant operand vanish exactly).  This
is exactly the shape `pMulJetK` computes with `mulS`, so it contains the kit's
`dMul` on valid children — `coversJet_pMulJetK_right` (`B` constant) and
`coversJet_pMulJetK_left` (`A` constant).

`pjConstB` is the runtime (packed) zero test used by the fused rule; its two
projections `pjConstB_g` / `pjConstB_e` are the witnesses the soundness proof
consumes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; this file only adds
definitions and lemmas (no landed statement or definition is modified).
-/
import Kepler.Text.TaylorCert.PackedJetSym

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_add toQ_sub toQ_neg toQ_mul toQ_min toQ_max
   dZero dOne dTwo dZeroI dHalf toQ_dZero toQ_dHalf)
open Kepler.Text.TaylorSecond.NLI6
  (Jet Jet.eL dSum2 dErr dInfl dVB dPB dMul)
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## The constant test -/

/-- Exact zero test for a packed interval. -/
def pqiZeroB (I : PQI) : Bool := (I.lo.n == 0) && (I.hi.n == 0)

/-- `true` iff every gradient/Hessian channel of the packed jet is the exact
zero interval. -/
def pjConstB {n : Nat} (X : PJet n) : Bool :=
  ((List.finRange n).all (fun i => pqiZeroB (X.g i))) &&
  ((List.finRange n).all (fun i => (List.finRange n).all (fun j => pqiZeroB (X.e i j))))

/-- The scalar product jet: `B` constant (`g = e = 0`), `A` arbitrary. -/
def pMulJetK {n : Nat} (A B : PJet n) : PJet n :=
  { v := A.v.mulS B.v
    g := fun i => B.v.mulS (A.g i)
    e := fun i j => if j ≤ i then B.v.mulS (A.e i j) else B.v.mulS (A.e j i) }

/-! ## Soundness of the zero test -/

theorem pqiZeroB_lo {I : PQI} (h : pqiZeroB I = true) : I.toQI.lo.toQ = 0 := by
  unfold pqiZeroB at h
  rw [Bool.and_eq_true] at h
  have h1 : I.lo.n = 0 := by simpa using h.1
  rw [PQI.toQI_lo]
  simp [PInt.toQ, h1]

theorem pqiZeroB_hi {I : PQI} (h : pqiZeroB I = true) : I.toQI.hi.toQ = 0 := by
  unfold pqiZeroB at h
  rw [Bool.and_eq_true] at h
  have h2 : I.hi.n = 0 := by simpa using h.2
  rw [PQI.toQI_hi]
  simp [PInt.toQ, h2]

theorem pjConstB_g {n : Nat} {X : PJet n} (h : pjConstB X = true) (i : Fin n) :
    pqiZeroB (X.g i) = true := by
  unfold pjConstB at h
  rw [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1 i (List.mem_finRange i)

theorem pjConstB_e {n : Nat} {X : PJet n} (h : pjConstB X = true) (i j : Fin n) :
    pqiZeroB (X.e i j) = true := by
  unfold pjConstB at h
  rw [Bool.and_eq_true] at h
  exact List.all_eq_true.mp (List.all_eq_true.mp h.2 i (List.mem_finRange i)) j
    (List.mem_finRange j)

/-- The gradient channels of the exact image of a constant jet are zero. -/
theorem pjConstB_g_toQ {n : Nat} {X : PJet n} (h : pjConstB X = true) (i : Fin n) :
    (X.toJet.g i).lo.toQ = 0 ∧ (X.toJet.g i).hi.toQ = 0 :=
  ⟨pqiZeroB_lo (pjConstB_g h i), pqiZeroB_hi (pjConstB_g h i)⟩

/-- The Hessian channels of the exact image of a constant jet are zero. -/
theorem pjConstB_e_toQ {n : Nat} {X : PJet n} (h : pjConstB X = true) (i j : Fin n) :
    (X.toJet.e i j).lo.toQ = 0 ∧ (X.toJet.e i j).hi.toQ = 0 :=
  ⟨pqiZeroB_lo (pjConstB_e h i j), pqiZeroB_hi (pjConstB_e h i j)⟩

/-! ## Zero-bookkeeping for the `toQ` forms -/

theorem iabs_zero {I : QI} (hlo : I.lo.toQ = 0) (hhi : I.hi.toQ = 0) :
    I.iabs.toQ = 0 := by
  rw [PInt.toQ_iabs_QI, hlo, hhi]
  norm_num

theorem foldl_add_zero {α : Type} (l : List α) (f : α → ℚ) (hf : ∀ a ∈ l, f a = 0) :
    l.foldl (fun s a => s + f a) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      have ha : f a = 0 := hf a (by simp)
      have has : ∀ b ∈ as, f b = 0 := fun b hb => hf b (by simp [hb])
      simp only [List.foldl_cons]
      rw [show (0 : ℚ) + f a = 0 by rw [ha, add_zero]]
      exact ih has

theorem add_zero_zero {X Y : QI} (hx : X.lo.toQ = 0 ∧ X.hi.toQ = 0)
    (hy : Y.lo.toQ = 0 ∧ Y.hi.toQ = 0) :
    (X.add Y).lo.toQ = 0 ∧ (X.add Y).hi.toQ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [show (X.add Y).lo.toQ = X.lo.toQ + Y.lo.toQ from toQ_add X.lo Y.lo, hx.1, hy.1]
    ring
  · rw [show (X.add Y).hi.toQ = X.hi.toQ + Y.hi.toQ from toQ_add X.hi Y.hi, hx.2, hy.2]
    ring

theorem mul_zero_right {A B : QI} (hbl : B.lo.toQ = 0) (hbh : B.hi.toQ = 0) :
    (A.mul B).lo.toQ = 0 ∧ (A.mul B).hi.toQ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [PQI.QI_mul_lo_toQ, hbl, hbh]
    simp [min4]
  · rw [PQI.QI_mul_hi_toQ, hbl, hbh]
    simp [max4]

theorem mul_zero_left {A B : QI} (hal : A.lo.toQ = 0) (hah : A.hi.toQ = 0) :
    (A.mul B).lo.toQ = 0 ∧ (A.mul B).hi.toQ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [PQI.QI_mul_lo_toQ, hal, hah]
    simp [min4]
  · rw [PQI.QI_mul_hi_toQ, hal, hah]
    simp [max4]

/-! ## The kit inflation vanishes on a constant jet -/

theorem dInfl_zero {n : Nat} (w : Fin n → QR) (X : Jet n)
    (hg : ∀ i, (X.g i).lo.toQ = 0 ∧ (X.g i).hi.toQ = 0)
    (he : ∀ i j, (X.e i j).lo.toQ = 0 ∧ (X.e i j).hi.toQ = 0) :
    (NLI6.dInfl w X).toQ = 0 := by
  have heL : ∀ i j, (X.eL i j).lo.toQ = 0 ∧ (X.eL i j).hi.toQ = 0 := by
    intro i j
    unfold Jet.eL
    by_cases hij : j ≤ i
    · rw [dif_pos hij]; exact he i j
    · rw [dif_neg hij]; exact he j i
  have hsum : (NLI6.dSum2 w X).toQ = 0 := by
    rw [dSum2_toQ]
    refine foldl_add_zero _ (fun i => (w i).toQ * (X.g i).iabs.toQ) ?_
    intro i _
    rw [iabs_zero (hg i).1 (hg i).2, mul_zero]
  have herr : (NLI6.dErr w X).toQ = 0 := by
    rw [dErr_toQ]
    refine foldl_add_zero _ (fun i => (w i).toQ *
      ((List.finRange n).foldl (fun s j => s + (w j).toQ * ((X.eL i j).iabs).toQ) 0)) ?_
    intro i _
    have hinner : (List.finRange n).foldl
        (fun s j => s + (w j).toQ * ((X.eL i j).iabs).toQ) 0 = 0 := by
      refine foldl_add_zero _ (fun j => (w j).toQ * ((X.eL i j).iabs).toQ) ?_
      intro j _
      rw [iabs_zero (heL i j).1 (heL i j).2, mul_zero]
    rw [hinner, mul_zero]
  unfold NLI6.dInfl
  rw [toQ_add, toQ_mul, toQ_dHalf, hsum, herr]
  ring

/-- A constant jet's `dVB` contains its value box exactly (`dInfl = 0`). -/
theorem covers_self_dVB {n : Nat} (w : Fin n → QR) (X : Jet n)
    (h : (NLI6.dInfl w X).toQ = 0) :
    covers X.v (NLI6.dVB w X) = true := by
  rw [covers, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [toQ_le, dVB_lo_toQ, h]; linarith
  · rw [toQ_le, dVB_hi_toQ, h]; linarith

/-- A constant jet's `dPB` is the exact zero interval. -/
theorem dPB_zero {n : Nat} (w : Fin n → QR) (X : Jet n)
    (he : ∀ i j, (X.e i j).lo.toQ = 0 ∧ (X.e i j).hi.toQ = 0)
    (hg : ∀ i, (X.g i).lo.toQ = 0 ∧ (X.g i).hi.toQ = 0) (i : Fin n) :
    (NLI6.dPB w X i).lo.toQ = 0 ∧ (NLI6.dPB w X i).hi.toQ = 0 := by
  have heL : ∀ j, (X.eL i j).lo.toQ = 0 ∧ (X.eL i j).hi.toQ = 0 := by
    intro j
    unfold Jet.eL
    by_cases hij : j ≤ i
    · rw [dif_pos hij]; exact he i j
    · rw [dif_neg hij]; exact he j i
  have hs : ((List.finRange n).foldl
      (fun acc k => QR.add acc (QR.mul (w k) ((X.eL i k).iabs))) dZero).toQ = 0 := by
    rw [foldl_QRadd_toQ, show dZero.toQ = 0 from by norm_num [dZero, QR.toQ], zero_add]
    refine foldl_add_zero _ (fun k => (QR.mul (w k) ((X.eL i k).iabs)).toQ) ?_
    intro k _
    rw [toQ_mul, iabs_zero (heL k).1 (heL k).2, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [dPB_lo_toQ, (hg i).1, hs]; ring
  · rw [dPB_hi_toQ, (hg i).2, hs]; ring

/-! ## Covering an exact interval while absorbing zero addends -/

theorem covers_add_zero_right {P : PQI} {X Y : QI} (h : covers P.toQI X = true)
    (hyl : Y.lo.toQ = 0) (hyh : Y.hi.toQ = 0) : covers P.toQI (X.add Y) = true := by
  rw [covers, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [toQ_le] at h1 ⊢
    rw [show (X.add Y).lo.toQ = X.lo.toQ + Y.lo.toQ from toQ_add X.lo Y.lo, hyl]
    linarith
  · rw [toQ_le] at h2 ⊢
    rw [show (X.add Y).hi.toQ = X.hi.toQ + Y.hi.toQ from toQ_add X.hi Y.hi, hyh]
    linarith

theorem covers_add_zero_left {P : PQI} {X Y : QI} (h : covers P.toQI X = true)
    (hyl : Y.lo.toQ = 0) (hyh : Y.hi.toQ = 0) : covers P.toQI (Y.add X) = true := by
  rw [covers, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [toQ_le] at h1 ⊢
    rw [show (Y.add X).lo.toQ = Y.lo.toQ + X.lo.toQ from toQ_add Y.lo X.lo, hyl]
    linarith
  · rw [toQ_le] at h2 ⊢
    rw [show (Y.add X).hi.toQ = Y.hi.toQ + X.hi.toQ from toQ_add Y.hi X.hi, hyh]
    linarith

/-! ## Commutation of the exact interval product -/

theorem QI_mul_comm_toQ (X Y : QI) :
    (X.mul Y).lo.toQ = (Y.mul X).lo.toQ ∧ (X.mul Y).hi.toQ = (Y.mul X).hi.toQ := by
  constructor
  · rw [PQI.QI_mul_lo_toQ, PQI.QI_mul_lo_toQ]
    unfold min4
    rw [mul_comm (X.lo.toQ) (Y.lo.toQ), mul_comm (X.lo.toQ) (Y.hi.toQ),
        mul_comm (X.hi.toQ) (Y.lo.toQ), mul_comm (X.hi.toQ) (Y.hi.toQ)]
    simp only [min_assoc, min_comm, min_left_comm]
  · rw [PQI.QI_mul_hi_toQ, PQI.QI_mul_hi_toQ]
    unfold max4
    rw [mul_comm (X.lo.toQ) (Y.lo.toQ), mul_comm (X.lo.toQ) (Y.hi.toQ),
        mul_comm (X.hi.toQ) (Y.lo.toQ), mul_comm (X.hi.toQ) (Y.hi.toQ)]
    simp only [max_assoc, max_comm, max_left_comm]

/-- `covers` is insensitive to the order of an exact interval product. -/
theorem covers_mul_swap {P : PQI} {X Y : QI}
    (h : covers P.toQI (X.mul Y) = true) : covers P.toQI (Y.mul X) = true := by
  rw [covers, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [toQ_le] at h1 ⊢
    rw [← (QI_mul_comm_toQ X Y).1]
    exact h1
  · rw [toQ_le] at h2 ⊢
    rw [← (QI_mul_comm_toQ X Y).2]
    exact h2

/-! ## Validity of `pMulJetK` -/

theorem wfP_pMulJetK {n : Nat} (A B : PJet n) (hA : wfP A) (hB : wfP B) :
    wfP (pMulJetK A B) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · exact PQI.wfI_mulS hA.1 hB.1
  · exact PQI.wfI_mulS hB.1 (hA.2.1 i)
  · by_cases hij : j ≤ i
    · simp only [pMulJetK, if_pos hij]
      exact PQI.wfI_mulS hB.1 (hA.2.2 i j)
    · simp only [pMulJetK, if_neg hij]
      exact PQI.wfI_mulS hB.1 (hA.2.2 j i)

/-! ## Containment of the kit's `dMul` on a constant operand -/

/-- **`pMulJetK A B` contains `dMul w A B` when `B` is constant.** -/
theorem coversJet_pMulJetK_right {n : Nat} (w : Fin n → QR) (A B : PJet n)
    (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A) (hB : wfP B)
    (hconst : pjConstB B = true) :
    coversJet (pMulJetK A B).toJet (NLI6.dMul w A.toJet B.toJet) = true := by
  have hgB : ∀ i, (B.toJet.g i).lo.toQ = 0 ∧ (B.toJet.g i).hi.toQ = 0 :=
    fun i => pjConstB_g_toQ hconst i
  have heB : ∀ i j, (B.toJet.e i j).lo.toQ = 0 ∧ (B.toJet.e i j).hi.toQ = 0 :=
    fun i j => pjConstB_e_toQ hconst i j
  have hinfl : (NLI6.dInfl w B.toJet).toQ = 0 :=
    dInfl_zero w B.toJet hgB heB
  have hVB : covers B.v.toQI (NLI6.dVB w B.toJet) = true :=
    covers_self_dVB w B.toJet hinfl
  have hBval : wfJet B.toJet := wfJet_toJet B hB
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  unfold coversJet NLI6.dMul PJet.toJet pMulJetK
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- value channel
    exact covers_roundQI_p (covers_mulS_exact hA.1 hB.1)
  · -- gradient channels
    exact List.all_eq_true.mpr fun i _ => by
      have hm : covers ((B.v.mulS (A.g i)).toQI) ((B.v.toQI).mul ((A.g i).toQI)) = true :=
        covers_mulS_exact hB.1 (hA.2.1 i)
      have hz : ((A.v.toQI).mul ((B.g i).toQI)).lo.toQ = 0 ∧
          ((A.v.toQI).mul ((B.g i).toQI)).hi.toQ = 0 :=
        mul_zero_right (hgB i).1 (hgB i).2
      exact covers_roundQI_p (covers_add_zero_left hm hz.1 hz.2)
  · -- Hessian channels (lower triangle only)
    exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · simp only [if_pos hij]
        -- the surviving product `dVB w B · A.e i j`
        have hm : covers ((B.v.mulS (A.e i j)).toQI)
            ((NLI6.dVB w B.toJet).mul ((A.e i j).toQI)) = true :=
          PQI.covers_mulS hVB (covers_refl (A.e i j).toQI)
            (dVB_valid w B.toJet hw hBval) (wfI_toQI (hA.2.2 i j))
        -- `PA i · PB j` vanishes (`PB j = 0`)
        have hz4 : ((NLI6.dPB w A.toJet i).mul (NLI6.dPB w B.toJet j)).lo.toQ = 0 ∧
            ((NLI6.dPB w A.toJet i).mul (NLI6.dPB w B.toJet j)).hi.toQ = 0 :=
          mul_zero_right (dPB_zero w B.toJet heB hgB j).1 (dPB_zero w B.toJet heB hgB j).2
        have h4 : covers ((B.v.mulS (A.e i j)).toQI)
            (((NLI6.dVB w B.toJet).mul ((A.e i j).toQI)).add
              ((NLI6.dPB w A.toJet i).mul (NLI6.dPB w B.toJet j))) = true :=
          covers_add_zero_right hm hz4.1 hz4.2
        -- `(dVB w A · B.e) + (PB i · PA j)` vanishes
        have hz1 : ((NLI6.dVB w A.toJet).mul ((B.e i j).toQI)).lo.toQ = 0 ∧
            ((NLI6.dVB w A.toJet).mul ((B.e i j).toQI)).hi.toQ = 0 :=
          mul_zero_right (heB i j).1 (heB i j).2
        have hz2 : ((NLI6.dPB w B.toJet i).mul (NLI6.dPB w A.toJet j)).lo.toQ = 0 ∧
            ((NLI6.dPB w B.toJet i).mul (NLI6.dPB w A.toJet j)).hi.toQ = 0 :=
          mul_zero_left (dPB_zero w B.toJet heB hgB i).1 (dPB_zero w B.toJet heB hgB i).2
        have hz12 := add_zero_zero hz1 hz2
        exact covers_roundQI_p (covers_add_zero_left h4 hz12.1 hz12.2)
      · simp only [if_neg hij]

/-- **`pMulJetK B A` contains `dMul w A B` when `A` is constant.** -/
theorem coversJet_pMulJetK_left {n : Nat} (w : Fin n → QR) (A B : PJet n)
    (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A) (hB : wfP B)
    (hconst : pjConstB A = true) :
    coversJet (pMulJetK B A).toJet (NLI6.dMul w A.toJet B.toJet) = true := by
  have hgA : ∀ i, (A.toJet.g i).lo.toQ = 0 ∧ (A.toJet.g i).hi.toQ = 0 :=
    fun i => pjConstB_g_toQ hconst i
  have heA : ∀ i j, (A.toJet.e i j).lo.toQ = 0 ∧ (A.toJet.e i j).hi.toQ = 0 :=
    fun i j => pjConstB_e_toQ hconst i j
  have hinfl : (NLI6.dInfl w A.toJet).toQ = 0 :=
    dInfl_zero w A.toJet hgA heA
  have hVA : covers A.v.toQI (NLI6.dVB w A.toJet) = true :=
    covers_self_dVB w A.toJet hinfl
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hBval : wfJet B.toJet := wfJet_toJet B hB
  unfold coversJet NLI6.dMul PJet.toJet pMulJetK
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- value channel
    exact covers_roundQI_p (covers_mul_swap (covers_mulS_exact hB.1 hA.1))
  · -- gradient channels
    exact List.all_eq_true.mpr fun i _ => by
      have hm : covers ((A.v.mulS (B.g i)).toQI) ((A.v.toQI).mul ((B.g i).toQI)) = true :=
        covers_mulS_exact hA.1 (hB.2.1 i)
      have hz : ((B.v.toQI).mul ((A.g i).toQI)).lo.toQ = 0 ∧
          ((B.v.toQI).mul ((A.g i).toQI)).hi.toQ = 0 :=
        mul_zero_right (hgA i).1 (hgA i).2
      exact covers_roundQI_p (covers_add_zero_right hm hz.1 hz.2)
  · -- Hessian channels (lower triangle only)
    exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · simp only [if_pos hij]
        -- the surviving product `dVB w A · B.e i j`
        have hm : covers ((A.v.mulS (B.e i j)).toQI)
            ((NLI6.dVB w A.toJet).mul ((B.e i j).toQI)) = true :=
          PQI.covers_mulS hVA (covers_refl (B.e i j).toQI)
            (dVB_valid w A.toJet hw hAval) (wfI_toQI (hB.2.2 i j))
        -- `PB i · PA j` vanishes (`PA j = 0`)
        have hz2 : ((NLI6.dPB w B.toJet i).mul (NLI6.dPB w A.toJet j)).lo.toQ = 0 ∧
            ((NLI6.dPB w B.toJet i).mul (NLI6.dPB w A.toJet j)).hi.toQ = 0 :=
          mul_zero_right (dPB_zero w A.toJet heA hgA j).1 (dPB_zero w A.toJet heA hgA j).2
        have h2 : covers ((A.v.mulS (B.e i j)).toQI)
            (((NLI6.dVB w A.toJet).mul ((B.e i j).toQI)).add
              ((NLI6.dPB w B.toJet i).mul (NLI6.dPB w A.toJet j))) = true :=
          covers_add_zero_right hm hz2.1 hz2.2
        -- `(dVB w B · A.e) + (PA i · PB j)` vanishes
        have hz3 : ((NLI6.dVB w B.toJet).mul ((A.e i j).toQI)).lo.toQ = 0 ∧
            ((NLI6.dVB w B.toJet).mul ((A.e i j).toQI)).hi.toQ = 0 :=
          mul_zero_right (heA i j).1 (heA i j).2
        have hz4 : ((NLI6.dPB w A.toJet i).mul (NLI6.dPB w B.toJet j)).lo.toQ = 0 ∧
            ((NLI6.dPB w A.toJet i).mul (NLI6.dPB w B.toJet j)).hi.toQ = 0 :=
          mul_zero_left (dPB_zero w A.toJet heA hgA i).1 (dPB_zero w A.toJet heA hgA i).2
        have hz34 := add_zero_zero hz3 hz4
        exact covers_roundQI_p (covers_add_zero_right h2 hz34.1 hz34.2)
      · simp only [if_neg hij]

#print axioms pqiZeroB_lo
#print axioms pqiZeroB_hi
#print axioms dInfl_zero
#print axioms covers_self_dVB
#print axioms dPB_zero
#print axioms wfP_pMulJetK
#print axioms coversJet_pMulJetK_right
#print axioms coversJet_pMulJetK_left

end Packed
end Kepler.Text.TaylorCert
