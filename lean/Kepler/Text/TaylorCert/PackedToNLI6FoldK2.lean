/-
Kepler.Text.TaylorCert.PackedToNLI6FoldK2 — lane `t11-prulex-k2-chain-w1`
(2026-12-07).  **C2 for the K2 walk** (`pFuseNodesSymK2`): a successful packed
walk rebuilds the exact data fold.

This is `PackedToNLI6FoldK.evalStep_fold_of_pFuseNodesSymK` with

* `pRuleSymK2` in place of `pRuleSymK`;
* the per-node transposition rebuilt with the tag-class hypotheses
  `hAtanW` (tag 11: narrow / below `-1` / above `1`) and `hAtanT` (tag 12:
  inside one open band side) that the K2 rule's class guards provide;
* the **tag-10 case transplanted** (`hno10` dropped): the child guard
  `dAtanOK` transfers through `coversJet` and the narrow `dAtan` jet
  containment comes from `PackedAtanMono2.coversJet_dAtan`.
* the tag-12 case (`dAtanT` band containment).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedFuseSymK2
import Kepler.Text.TaylorCert.PackedToNLI6FoldK

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI toQ_le toQ_lt toQ_neg toQ_add toQ_sub toQ_mul dZero dOne dTwo dZeroI
   toQ_dOne toQ_dZero dPos dNeg dInvOK dInvOK_sound dSqrtOK dSqrtOK_sound)
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.NliKit (nliRuleWithX2 s1TagOKX2)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## Guard extraction from the K2 rule -/

theorem pRuleSymK2_classGuard {n : Nat} (lit7P : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (preP : List (PJet n)) (nd : NNode n)
    {Rp : PJet n} (hR : pRuleSymK2 lit7P wp cert preP nd = some Rp)
    (h11 : nd.op = 11) (A : Jet n)
    (hA : idxGetG (preP.map PJet.toJet) nd.a = some A) :
    ((-1 : ℚ) < A.v.lo.toQ ∧ A.v.hi.toQ < 1) ∨ A.v.hi.toQ < -1 ∨ 1 < A.v.lo.toQ := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at h11
  subst h11
  rw [show pRuleSymK2 lit7P wp cert preP ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
      = (match idxGetG preP a with
         | some A₀ => if pAtanClassOK A₀.v then some (pAtanNativeJetSX wp A₀) else none
         | none => none) from rfl] at hR
  cases hA₀ : idxGetG preP a with
  | none => rw [hA₀] at hR; cases hR
  | some A₀ =>
    simp only [hA₀] at hR
    by_cases hOK : pAtanClassOK A₀.v = true
    · rw [if_pos hOK] at hR
      have hmap : (idxGetG preP a).map PJet.toJet = some A := by
        rw [← Kepler.Text.TaylorSecond.NLI6.idxGetG_map (f := PJet.toJet)]; exact hA
      rw [hA₀] at hmap
      injection hmap with hmap
      subst hmap
      have := pAtanClassOK_facts hOK
      simpa only [PJet.toJet, PQI.toQI_lo, PQI.toQI_hi] using this
    · rw [if_neg hOK] at hR
      cases hR

theorem pRuleSymK2_bandGuard {n : Nat} (lit7P : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (preP : List (PJet n)) (nd : NNode n)
    {Rp : PJet n} (hR : pRuleSymK2 lit7P wp cert preP nd = some Rp)
    (h12 : nd.op = 12) (A : Jet n)
    (hA : idxGetG (preP.map PJet.toJet) nd.a = some A) :
    ((-1 : ℚ) < A.v.lo.toQ ∧ A.v.hi.toQ < -((4 : ℚ) / 5))
      ∨ (((4 : ℚ) / 5) < A.v.lo.toQ ∧ A.v.hi.toQ < 1) := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at h12
  subst h12
  rw [show pRuleSymK2 lit7P wp cert preP ⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩
      = (match idxGetG preP a with
         | some A₀ => if pAtanBandOK A₀.v then some (pAtanNativeJetST wp A₀) else none
         | none => none) from rfl] at hR
  cases hA₀ : idxGetG preP a with
  | none => rw [hA₀] at hR; cases hR
  | some A₀ =>
    simp only [hA₀] at hR
    by_cases hOK : pAtanBandOK A₀.v = true
    · rw [if_pos hOK] at hR
      have hmap : (idxGetG preP a).map PJet.toJet = some A := by
        rw [← Kepler.Text.TaylorSecond.NLI6.idxGetG_map (f := PJet.toJet)]; exact hA
      rw [hA₀] at hmap
      injection hmap with hmap
      subst hmap
      have := pAtanBandOK_facts hOK
      simpa only [PJet.toJet, PQI.toQI_lo, PQI.toQI_hi] using this
    · rw [if_neg hOK] at hR
      cases hR

/-! ## The `dAtanOK` guard transfers through `coversJet` -/

theorem dAtanVOK_coversJet {n : Nat} {A A' : Jet n} (hA : coversJet A A')
    (hwfA' : wfJet A') (h : dAtanVOK A = true) : dAtanVOK A' = true := by
  rw [dAtanVOK, Bool.and_eq_true] at h ⊢
  obtain ⟨hsign, hR⟩ := h
  constructor
  · exact dInvOK_mono (coversJet_fst hA) hsign
  · have hR' : (atanR A.v).toQ ≤ 1 := by
      have := (toQ_le _ _).mp hR
      rwa [toQ_dOne] at this
    have := atanR_covers_mono (coversJet_fst hA) hwfA'.v
    exact (toQ_le _ _).mpr (by rw [toQ_dOne]; linarith)

theorem dAtanFOK_mono {V V' : QI} (h : covers V V' = true)
    (hV' : V'.lo.toQ ≤ V'.hi.toQ) (hF : dAtanFOK V = true) : dAtanFOK V' = true := by
  rw [dAtanFOK, Bool.and_eq_true] at hF ⊢
  constructor
  · exact (toQ_le _ _).mpr hV'
  · have hR : (atanR V).toQ ≤ 1 := by
      have := (toQ_le _ _).mp hF.2
      rwa [toQ_dOne] at this
    have := atanR_covers_mono h hV'
    exact (toQ_le _ _).mpr (by rw [toQ_dOne]; linarith)

theorem dAtanOK_coversJet {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') (hwfA' : wfJet A')
    (h : dAtanOK w A = true) : dAtanOK w A' = true := by
  rw [dAtanOK, Bool.and_eq_true] at h ⊢
  exact ⟨dAtanVOK_coversJet hA hwfA' h.1,
    dAtanFOK_mono (covers_dVB w hw hA) (dVB_valid w A' hw hwfA') h.2⟩

/-! ## Per-node transposition (tag 10 transplanted; tags 11/12 class-guarded) -/

theorem evalStep_covers_of_rule10W12 {n : Nat} (cert : NLICert n)
    (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (lit7E : NNode n → Option (Jet n))
    (hcovE : ∀ (nd : NNode n) (Re : Jet n), lit7E nd = some Re → coversJet Re nd.lit = true)
    (preP preD : List (Jet n)) (nd : NNode n) {Re : Jet n}
    (hwfE : ∀ (Re' : Jet n), lit7E nd = some Re' → wfJet Re')
    (hlen : preD.length = preP.length)
    (hpre : ∀ (a : Nat) (A A' : Jet n), idxGetG preP a = some A →
      idxGetG preD a = some A' → coversJet A A' = true)
    (hwfP : ∀ A ∈ preP, wfJet A)
    (hwfD : ∀ A' ∈ preD, wfJet A')
    (hkids : pKidsOK preP.length nd = true)
    (hOK : nodeOK nd = true)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12)
    (hAtanW : nd.op = 11 → ∀ A : Jet n, idxGetG preP nd.a = some A →
      ((-1 : ℚ) < A.v.lo.toQ ∧ A.v.hi.toQ < 1) ∨ A.v.hi.toQ < -1 ∨ 1 < A.v.lo.toQ)
    (hAtanT : nd.op = 12 → ∀ A : Jet n, idxGetG preP nd.a = some A →
      ((-1 : ℚ) < A.v.lo.toQ ∧ A.v.hi.toQ < -((4 : ℚ) / 5))
        ∨ (((4 : ℚ) / 5) < A.v.lo.toQ ∧ A.v.hi.toQ < 1))
    (hwfW : ∀ (Re' : Jet n), lit7E nd = some Re' → wfJet Re')
    (hlitE : ∀ (nd' : NNode n), lit7E nd' = some nd'.lit ∨ lit7E nd' = none)
    (hrule : nliRuleWithX2 lit7E cert preP nd = some Re) :
    ∃ Re' : Jet n, evalStep cert preD nd = some Re' ∧ wfJet Re' ∧
      coversJet Re Re' = true := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at hkids hOK hvocab hAtanW hAtanT hrule
  have hle : op ≤ 12 := by
    rcases hvocab with h | h | h | h
    · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at h; omega
    · omega
    · omega
    · omega
  have kidD : ∀ (i : Nat) (hi : i < preP.length) (A : Jet n), idxGetG preP i = some A →
      ∃ A' : Jet n, idxGetG preD i = some A' ∧ coversJet A A' = true ∧ wfJet A' := by
    intro i hi A hA
    obtain ⟨A', hA'⟩ := idxGetG_exists preD (a := i) (by omega)
    exact ⟨A', hA', hpre i A A' hA hA', hwfD A' (mem_of_idxGetG hA')⟩
  have hnot7 : ∀ (k : Nat) (hk : k ≠ 7)
      (hok : s1TagOKX2 ⟨k, a, b, p0, p1, p2, p3, n0, n1, lit⟩ = true),
      nliRuleWithX2 lit7E cert preP ⟨k, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        = evalStep cert preP ⟨k, a, b, p0, p1, p2, p3, n0, n1, lit⟩ := by
    intro k hk hok
    rw [nliRuleWithX2]
    simp only [if_neg hk, if_pos hok]
  interval_cases op
  · -- tag 0
    have hok : s1TagOKX2 (⟨0, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX2, Kepler.Text.TaylorCert.S1Trace.s1TagOKX]
    rw [hnot7 0 (by decide) hok] at hrule
    simp only [evalStep] at hrule
    injection hrule with hRe
    subst hRe
    exact ⟨NLI6.dRat p0, by simp only [evalStep], wfJet_dRat p0, coversJet_refl _⟩
  · -- tag 1
    have ha : a < n := nodeOK_coord hOK rfl
    have hgi : ∀ m : Fin n, QV (if m.val = a then QI.const dOne else dZeroI) := by
      intro m
      by_cases hm : m.val = a
      · rw [if_pos hm]; exact QV.const _
      · rw [if_neg hm]; exact QV.const _
    have hok : s1TagOKX2 (⟨1, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX2, Kepler.Text.TaylorCert.S1Trace.s1TagOKX]
    rw [hnot7 1 (by decide) hok] at hrule
    simp only [evalStep, dif_pos ha] at hrule
    injection hrule with hRe
    subst hRe
    exact ⟨NLI6.dCoordK (n := n) (cert.cq ⟨a, ha⟩)
        (fun m => if m.val = a then QI.const dOne else dZeroI),
      by simp only [evalStep, dif_pos ha], wfJet_dCoordK _ _ hgi, coversJet_refl _⟩
  · -- tag 2
    have hk : a < preP.length ∧ b < preP.length := by
      simp only [pKidsOK] at hkids
      exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hkids).1,
        of_decide_eq_true (Bool.and_eq_true_iff.mp hkids).2⟩
    obtain ⟨A, hA⟩ := idxGetG_exists preP (a := a) hk.1
    obtain ⟨B, hB⟩ := idxGetG_exists preP (a := b) hk.2
    obtain ⟨A', hA', hcovA, hwfA⟩ := kidD a hk.1 A hA
    obtain ⟨B', hB', hcovB, hwfB⟩ := kidD b hk.2 B hB
    have hok : s1TagOKX2 (⟨2, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX2, Kepler.Text.TaylorCert.S1Trace.s1TagOKX]
    rw [hnot7 2 (by decide) hok] at hrule
    simp only [evalStep, hA, hB] at hrule
    injection hrule with hRe
    subst hRe
    refine ⟨NLI6.dAdd A' B', ?_, wfJet_dAdd hwfA hwfB, coversJet_dAdd hcovA hcovB⟩
    simp only [evalStep, hA', hB']
  · -- tag 3
    have hk : a < preP.length ∧ b < preP.length := by
      simp only [pKidsOK] at hkids
      exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hkids).1,
        of_decide_eq_true (Bool.and_eq_true_iff.mp hkids).2⟩
    obtain ⟨A, hA⟩ := idxGetG_exists preP (a := a) hk.1
    obtain ⟨B, hB⟩ := idxGetG_exists preP (a := b) hk.2
    obtain ⟨A', hA', hcovA, hwfA⟩ := kidD a hk.1 A hA
    obtain ⟨B', hB', hcovB, hwfB⟩ := kidD b hk.2 B hB
    have hok : s1TagOKX2 (⟨3, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX2, Kepler.Text.TaylorCert.S1Trace.s1TagOKX]
    rw [hnot7 3 (by decide) hok] at hrule
    simp only [evalStep, hA, hB] at hrule
    injection hrule with hRe
    subst hRe
    refine ⟨NLI6.dSub A' B', ?_, wfJet_dSub hwfA hwfB, coversJet_dSub hcovA hcovB⟩
    simp only [evalStep, hA', hB']
  · -- tag 4
    have hk : a < preP.length ∧ b < preP.length := by
      simp only [pKidsOK] at hkids
      exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hkids).1,
        of_decide_eq_true (Bool.and_eq_true_iff.mp hkids).2⟩
    obtain ⟨A, hA⟩ := idxGetG_exists preP (a := a) hk.1
    obtain ⟨B, hB⟩ := idxGetG_exists preP (a := b) hk.2
    obtain ⟨A', hA', hcovA, hwfA⟩ := kidD a hk.1 A hA
    obtain ⟨B', hB', hcovB, hwfB⟩ := kidD b hk.2 B hB
    have hok : s1TagOKX2 (⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX2, Kepler.Text.TaylorCert.S1Trace.s1TagOKX]
    rw [hnot7 4 (by decide) hok] at hrule
    simp only [evalStep, hA, hB] at hrule
    injection hrule with hRe
    subst hRe
    refine ⟨NLI6.dMul cert.wq A' B', ?_, wfJet_dMul cert.wq A' B',
      coversJet_dMul cert.wq hw hcovA hcovB hwfA hwfB⟩
    simp only [evalStep, hA', hB']
  · -- tag 5
    have hk : a < preP.length := by
      simp only [pKidsOK] at hkids
      exact of_decide_eq_true hkids
    obtain ⟨A, hA⟩ := idxGetG_exists preP (a := a) hk
    obtain ⟨A', hA', hcovA, hwfA⟩ := kidD a hk A hA
    have hok : s1TagOKX2 (⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX2, Kepler.Text.TaylorCert.S1Trace.s1TagOKX]
    rw [hnot7 5 (by decide) hok] at hrule
    simp only [evalStep, hA] at hrule
    split at hrule
    · rename_i han
      injection hrule with hRe
      subst hRe
      have hinv1 : dInvOK A.v = true := (Bool.and_eq_true_iff.mp han).1
      have hinv2 : dInvOK (NLI6.dVB cert.wq A) = true := (Bool.and_eq_true_iff.mp han).2
      have hinv1' : dInvOK A'.v = true := dInvOK_mono (coversJet_fst hcovA) hinv1
      have hinv2' : dInvOK (NLI6.dVB cert.wq A') = true :=
        dInvOK_mono (covers_dVB cert.wq hw hcovA) hinv2
      refine ⟨NLI6.dInv cert.wq A', ?_, wfJet_dInv cert.wq A',
        coversJet_dInv cert.wq hw hcovA hinv1 hinv2 (hwfP A (mem_of_idxGetG hA)) hwfA⟩
      simp only [evalStep, hA']
      rw [dif_pos (show (dInvOK A'.v && dInvOK (NLI6.dVB cert.wq A')) = true from by
        rw [hinv1', hinv2']; rfl)]
    · cases hrule
  · -- tag 6
    have hk : a < preP.length := by
      simp only [pKidsOK] at hkids
      exact of_decide_eq_true hkids
    obtain ⟨A, hA⟩ := idxGetG_exists preP (a := a) hk
    obtain ⟨A', hA', hcovA, hwfA⟩ := kidD a hk A hA
    have hok : s1TagOKX2 (⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX2, Kepler.Text.TaylorCert.S1Trace.s1TagOKX]
    rw [hnot7 6 (by decide) hok] at hrule
    simp only [evalStep, hA] at hrule
    split at hrule
    · rename_i han
      injection hrule with hRe
      subst hRe
      have hs1 : dSqrtOK A.v ⟨p0, p1⟩ = true := (Bool.and_eq_true_iff.mp han).1
      have hs2 : dSqrtOK (NLI6.dVB cert.wq A) ⟨p2, p3⟩ = true := (Bool.and_eq_true_iff.mp han).2
      have hs1' : dSqrtOK A'.v ⟨p0, p1⟩ = true := dSqrtOK_mono (coversJet_fst hcovA) hwfA.v hs1
      have hs2' : dSqrtOK (NLI6.dVB cert.wq A') ⟨p2, p3⟩ = true :=
        dSqrtOK_mono (covers_dVB cert.wq hw hcovA) (dVB_valid cert.wq A' hw hwfA) hs2
      have hV1 : QV (⟨p0, p1⟩ : QI) := (dSqrtOK_sound hs1).Vlo_hi
      refine ⟨NLI6.dSqrt cert.wq ⟨p0, p1⟩ ⟨p2, p3⟩ A', ?_,
        wfJet_dSqrt cert.wq ⟨p0, p1⟩ ⟨p2, p3⟩ A' hV1,
        coversJet_dSqrt cert.wq hw ⟨p0, p1⟩ ⟨p2, p3⟩ hcovA hV1 hs2
          (hwfP A (mem_of_idxGetG hA)) hwfA⟩
      simp only [evalStep, hA']
      rw [dif_pos (show (dSqrtOK A'.v ⟨p0, p1⟩ && dSqrtOK (NLI6.dVB cert.wq A') ⟨p2, p3⟩)
          = true from by rw [hs1', hs2']; rfl)]
    · cases hrule
  · -- tag 7
    have h : nliRuleWithX2 lit7E cert preP ⟨7, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        = lit7E ⟨7, a, b, p0, p1, p2, p3, n0, n1, lit⟩ := by
      rw [nliRuleWithX2]; simp
    rw [h] at hrule
    rcases hlitE ⟨7, a, b, p0, p1, p2, p3, n0, n1, lit⟩ with hsome | hnone
    · have hwf := hwfW _ hsome
      have hcov := hcovE _ _ hsome
      rw [hsome] at hrule
      injection hrule with hRe
      subst hRe
      exact ⟨lit, by rfl, hwf, hcov⟩
    · rw [hnone] at hrule
      cases hrule
  · -- tag 8: excluded by the vocabulary
    exfalso
    rcases hvocab with hv | hv | hv | hv
    · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at hv; omega
    · omega
    · omega
    · omega
  · -- tag 9: excluded
    exfalso
    rcases hvocab with hv | hv | hv | hv
    · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at hv; omega
    · omega
    · omega
    · omega
  · -- tag 10: the transplant
    have hk : a < preP.length := by
      simp only [pKidsOK] at hkids
      exact of_decide_eq_true hkids
    obtain ⟨A, hA⟩ := idxGetG_exists preP (a := a) hk
    obtain ⟨A', hA', hcovA, hwfA⟩ := kidD a hk A hA
    have hok : s1TagOKX2 (⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX2, Kepler.Text.TaylorCert.S1Trace.s1TagOKX]
    rw [hnot7 10 (by decide) hok] at hrule
    simp only [evalStep, hA] at hrule
    split at hrule
    · rename_i hOKA
      injection hrule with hRe
      subst hRe
      have hsign : (dPos A.v.lo || dNeg A.v.hi) = true :=
        (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp hOKA).1)).1
      have hRv : (atanR A.v).toQ ≤ 1 := by
        have := (toQ_le _ _).mp
          (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp hOKA).1)).2
        rwa [toQ_dOne] at this
      have hFOK := (Bool.and_eq_true_iff.mp hOKA).2
      have hRI : (atanR (NLI6.dVB cert.wq A)).toQ ≤ 1 := by
        have := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp hFOK).2
        rwa [toQ_dOne] at this
      have hOKA' : NLI6.dAtanOK cert.wq A' = true :=
        dAtanOK_coversJet cert.wq hw hcovA hwfA hOKA
      refine ⟨NLI6.dAtan cert.wq A', ?_,
        wfJet_dAtan cert.wq A' hwfA.v
          (dInvOK_mono (coversJet_fst hcovA) hsign),
        coversJet_dAtan cert.wq hw hcovA (hwfP A (mem_of_idxGetG hA)) hwfA
          hsign hRv hRI⟩
      simp only [evalStep, hA']
      rw [dif_pos hOKA']
    · cases hrule
  · -- tag 11: class dispatch
    have hk : a < preP.length ∧ b < preP.length := by
      simp only [pKidsOK] at hkids
      exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hkids).1,
        of_decide_eq_true (Bool.and_eq_true_iff.mp hkids).2⟩
    obtain ⟨A, hA⟩ := idxGetG_exists preP (a := a) hk.1
    obtain ⟨A', hA', hcovA, hwfA⟩ := kidD a hk.1 A hA
    have hok : s1TagOKX2 (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX2, Kepler.Text.TaylorCert.S1Trace.s1TagOKX]
    rw [hnot7 11 (by decide) hok] at hrule
    simp only [evalStep, hA] at hrule
    injection hrule with hRe
    subst hRe
    rcases hAtanW rfl A hA with ⟨hlo, hhi⟩ | hbelow | habove
    · exact ⟨NLI6.dAtanWide cert.wq A', by simp only [evalStep, hA'],
        wfJet_dAtanWide cert.wq A' hwfA.v,
        coversJet_dAtanWide cert.wq hw hcovA (hwfP A (mem_of_idxGetG hA)) hwfA hlo hhi⟩
    · exact ⟨NLI6.dAtanWide cert.wq A', by simp only [evalStep, hA'],
        wfJet_dAtanWide cert.wq A' hwfA.v,
        coversJet_dAtanWide_neg cert.wq hw hcovA (hwfP A (mem_of_idxGetG hA)) hwfA hbelow⟩
    · exact ⟨NLI6.dAtanWide cert.wq A', by simp only [evalStep, hA'],
        wfJet_dAtanWide cert.wq A' hwfA.v,
        coversJet_dAtanWide_pos cert.wq hw hcovA (hwfP A (mem_of_idxGetG hA)) hwfA habove⟩
  · -- tag 12: band dispatch
    have hk : a < preP.length := by
      simp only [pKidsOK] at hkids
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hkids).1
    obtain ⟨A, hA⟩ := idxGetG_exists preP (a := a) hk
    obtain ⟨A', hA', hcovA, hwfA⟩ := kidD a hk A hA
    have hok : s1TagOKX2 (⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX2]
    rw [hnot7 12 (by decide) hok] at hrule
    simp only [evalStep, hA] at hrule
    injection hrule with hRe
    subst hRe
    have hband := hAtanT rfl A hA
    exact ⟨NLI6.dAtanT cert.wq A', by simp only [evalStep, hA'],
      wfJet_dAtanT cert.wq A' hwfA.v,
      coversJet_dAtanT_band cert.wq hw hcovA (hwfP A (mem_of_idxGetG hA)) hwfA hband⟩

#print axioms pRuleSymK2_classGuard
#print axioms pRuleSymK2_bandGuard
#print axioms dAtanOK_coversJet
#print axioms evalStep_covers_of_rule10W12

/-! ## The fold induction -/

/-- **C2**: a successful K2 walk yields the exact data fold, with the packed
accumulator containing the exact one. -/
theorem evalStep_fold_of_pFuseNodesSymK2 {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (lit7E : NNode n → Option (Jet n))
    (hcovE : ∀ (nd : NNode n) (Re : Jet n), lit7E nd = some Re → coversJet Re nd.lit = true)
    (hlitE : ∀ (nd : NNode n), lit7E nd = some nd.lit ∨ lit7E nd = none)
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLitP : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)) (preD : List (Jet n))
      (out : List (PJet n)),
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12) →
      (∀ nd ∈ nodes, nodeOK nd = true) →
      (∀ nd ∈ nodes, ∀ (Re : Jet n), lit7E nd = some Re → wfJet Re) →
      preD.length = preP.length →
      (∀ (a : Nat) (A : PJet n) (A' : Jet n), idxGetG preP a = some A →
        idxGetG preD a = some A' → coversJet A.toJet A' = true) →
      (∀ A ∈ preP, wfP A) →
      (∀ A' ∈ preD, wfJet A') →
      pFuseNodesSymK2 lit7P wp cert nodes preP = some out →
      ∃ outD : List (Jet n),
        Fold (evalStep cert) nodes preD = some outD ∧
        outD.length = preD.length + nodes.length ∧
        (∀ (a : Nat) (A : PJet n) (A' : Jet n), idxGetG out a = some A →
          idxGetG outD a = some A' → coversJet A.toJet A' = true) ∧
        (∀ A' ∈ outD, wfJet A') := by
  intro nodes
  induction nodes with
  | nil =>
    intro preP preD out _ _ _ hlen hpre _ hwfD hwalk
    simp only [pFuseNodesSymK2, Option.some.injEq] at hwalk
    subst hwalk
    exact ⟨preD, by simp only [Fold],
      by simp only [List.length_nil, Nat.add_zero],
      hpre, hwfD⟩
  | cons nd rest ih =>
    intro preP preD out hvocab hOK hwfE7 hlen hpre hwfP hwfD hwalk
    have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := hvocab nd (by simp)
    have hOKNd : nodeOK nd = true := hOK nd (by simp)
    -- the invariant makers for the recursive call
    have mkRest : ∀ (R : PJet n) (Re' : Jet n),
        evalStep cert preD nd = some Re' →
        coversJet R.toJet Re' = true → wfP R → wfJet Re' →
        pFuseNodesSymK2 lit7P wp cert rest (R :: preP) = some out →
        ∃ outD : List (Jet n),
          Fold (evalStep cert) (nd :: rest) preD = some outD ∧
          outD.length = preD.length + (nd :: rest).length ∧
          (∀ (a : Nat) (A : PJet n) (A' : Jet n), idxGetG out a = some A →
            idxGetG outD a = some A' → coversJet A.toJet A' = true) ∧
          (∀ A' ∈ outD, wfJet A') := by
      intro R Re' hRe' hcovR' hwfR hwfRe' hwalkRest
      have hlen' : (Re' :: preD).length = (R :: preP).length := by
        simp only [List.length_cons]; omega
      have hpre' := coversJet_cons_pre R Re' preP preD hlen hcovR' hpre
      have hwfP' : ∀ A ∈ R :: preP, wfP A := by
        intro A hA
        rcases List.mem_cons.mp hA with rfl | hA
        · exact hwfR
        · exact hwfP A hA
      have hwfD' : ∀ A' ∈ Re' :: preD, wfJet A' := by
        intro A' hA'
        rcases List.mem_cons.mp hA' with rfl | hA'
        · exact hwfRe'
        · exact hwfD A' hA'
      obtain ⟨outD, hfold, hlenOut, hcovOut, hwfOut⟩ :=
        ih (R :: preP) (Re' :: preD) out
          (fun m hm => hvocab m (List.mem_cons_of_mem nd hm))
          (fun m hm => hOK m (List.mem_cons_of_mem nd hm))
          (fun m hm Re hE => hwfE7 m (List.mem_cons_of_mem nd hm) Re hE)
          hlen' hpre' hwfP' hwfD' hwalkRest
      exact ⟨outD, by simp only [Fold, hRe']; exact hfold,
        by simp only [List.length_cons] at hlenOut ⊢; omega,
        hcovOut,
        hwfOut⟩
    simp only [pFuseNodesSymK2] at hwalk
    split at hwalk
    · rename_i hkids
      split at hwalk
      · rename_i R hR
        have hpreP : ∀ A ∈ preP, wfP A := hwfP
        split at hwalk
        · rename_i hneed
          split at hwalk
          · rename_i hwfB
            have hwfCond : pWfNeed nd = true → pjWfB R = true := fun _ => hwfB
            obtain ⟨Re, hRe, hcovR, hwfR⟩ := pRuleSymK2_sound lit7P lit7E hLit hwfLitP cert wp
              hW hw preP hpreP nd hR hwfCond hvocabNd
            have hwfEsc : ∀ (Re : Jet n), lit7E nd = some Re → wfJet Re :=
              fun Re hE => hwfE7 nd List.mem_cons_self Re hE
            obtain ⟨Re', hEval, hwfRe', hcovRe⟩ :=
              evalStep_covers_of_rule10W12 cert hw lit7E hcovE
                (preP.map PJet.toJet) preD nd hwfEsc (by simpa using hlen)
                (fun a A A' hA hA' => by
                  rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map] at hA
                  cases hB : idxGetG preP a with
                  | none => rw [hB] at hA; simp at hA
                  | some B =>
                    rw [hB] at hA
                    simp only [Option.map, Option.some.injEq] at hA
                    subst hA
                    exact hpre a B A' hB hA')
                (fun A hA => by
                  simp only [List.mem_map] at hA
                  obtain ⟨B, hB, rfl⟩ := hA
                  exact wfJet_toJet B (hwfP B hB))
                hwfD (by simpa using hkids) hOKNd hvocabNd
                (fun h11 A hA => pRuleSymK2_classGuard lit7P wp cert preP nd hR h11 A hA)
                (fun h12 A hA => pRuleSymK2_bandGuard lit7P wp cert preP nd hR h12 A hA)
                hwfEsc hlitE hRe
            exact mkRest R Re' hEval (coversJet_trans hcovR hcovRe) hwfR hwfRe' hwalk
          · cases hwalk
        · rename_i hneedf
          have hwfCond : pWfNeed nd = true → pjWfB R = true := fun h => absurd h hneedf
          obtain ⟨Re, hRe, hcovR, hwfR⟩ := pRuleSymK2_sound lit7P lit7E hLit hwfLitP cert wp
            hW hw preP hpreP nd hR hwfCond hvocabNd
          have hwfEsc : ∀ (Re : Jet n), lit7E nd = some Re → wfJet Re :=
            fun Re hE => hwfE7 nd List.mem_cons_self Re hE
          obtain ⟨Re', hEval, hwfRe', hcovRe⟩ :=
            evalStep_covers_of_rule10W12 cert hw lit7E hcovE
              (preP.map PJet.toJet) preD nd hwfEsc (by simpa using hlen)
              (fun a A A' hA hA' => by
                rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map] at hA
                cases hB : idxGetG preP a with
                | none => rw [hB] at hA; simp at hA
                | some B =>
                  rw [hB] at hA
                  simp only [Option.map, Option.some.injEq] at hA
                  subst hA
                  exact hpre a B A' hB hA')
              (fun A hA => by
                simp only [List.mem_map] at hA
                obtain ⟨B, hB, rfl⟩ := hA
                exact wfJet_toJet B (hwfP B hB))
              hwfD (by simpa using hkids) hOKNd hvocabNd
              (fun h11 A hA => pRuleSymK2_classGuard lit7P wp cert preP nd hR h11 A hA)
              (fun h12 A hA => pRuleSymK2_bandGuard lit7P wp cert preP nd hR h12 A hA)
              hwfEsc hlitE hRe
          exact mkRest R Re' hEval (coversJet_trans hcovR hcovRe) hwfR hwfRe' hwalk
      · cases hwalk
    · cases hwalk

#print axioms evalStep_fold_of_pFuseNodesSymK2

end Packed
end Kepler.Text.TaylorCert
