
/-
Kepler.Text.TaylorCert.PackedToNLI6Fold — lane `t11-222-land-w1` (2026-12-06).

**C2: the packed walk rebuilds the exact data fold.**

`pFuseNodesSym` walks the certificate DAG in packed arithmetic; `checkNLI6`'s
data fold `Fold (evalStep cert)` walks it in exact `QR` arithmetic.  The
invariant is: same length, and every exact accumulator entry is contained in
its wider counterpart (`coversJet`), with both sides valid.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; this file only adds
definitions and lemmas.
-/
import Kepler.Text.TaylorCert.PackedToNLI6Ops
import Kepler.Text.TaylorCert.PackedFuseSym

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI toQ_le toQ_lt toQ_neg toQ_add toQ_sub toQ_mul dZero dOne dZeroI dInvOK dSqrtOK
   dSqrtOK_sound)
open Kepler.Text.TaylorCert.S1Trace
  (coversJet coversJet_fst coversJet_g coversJet_e covers_refl coversJet_refl
   s1TagOK s1TagOKX s1KidsOKX)
open Kepler.Text.TaylorCert.NliKit (nliRuleWithX)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## Containment is transitive -/

theorem coversJet_trans {n : Nat} {A B C : Jet n}
    (h1 : coversJet A B = true) (h2 : coversJet B C = true) :
    coversJet A C = true := by
  unfold coversJet at *
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1 h2 ⊢
  refine ⟨⟨covers_trans h1.1.1 h2.1.1, ?_⟩, ?_⟩
  · exact List.all_eq_true.mpr fun i _ =>
      covers_trans (List.all_eq_true.mp h1.1.2 i (List.mem_finRange i))
        (List.all_eq_true.mp h2.1.2 i (List.mem_finRange i))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · have hh1 := List.all_eq_true.mp (List.all_eq_true.mp h1.2 i (List.mem_finRange i))
          j (List.mem_finRange j)
        have hh2 := List.all_eq_true.mp (List.all_eq_true.mp h2.2 i (List.mem_finRange i))
          j (List.mem_finRange j)
        rw [if_pos hij] at hh1 hh2 ⊢
        exact covers_trans hh1 hh2
      · rw [if_neg hij]

/-! ## Accumulator index arithmetic -/

theorem idxGetG_cons_new {β : Type} (x : β) (l : List β) :
    idxGetG (x :: l) l.length = some x := by
  have h : l.length + 1 - 1 - l.length = 0 := by omega
  simp only [idxGetG, List.length_cons, h, nthOptG]

theorem idxGetG_cons_old {β : Type} (x : β) (l : List β) {a : Nat} (h : a < l.length) :
    idxGetG (x :: l) a = idxGetG l a := by
  have h1 : l.length + 1 - 1 - a = (l.length - 1 - a) + 1 := by omega
  simp only [idxGetG, List.length_cons, h1, nthOptG]

theorem idxGetG_exists {β : Type} : ∀ (l : List β) {a : Nat}, a < l.length →
    ∃ x, idxGetG l a = some x
  | [], a, h => absurd h (by simp)
  | x :: xs, a, h => by
    by_cases ha : a = xs.length
    · exact ⟨x, by rw [ha]; exact idxGetG_cons_new x xs⟩
    · have ha' : a < xs.length := by
        simp only [List.length_cons] at h
        omega
      obtain ⟨y, hy⟩ := idxGetG_exists xs (a := a) ha'
      exact ⟨y, by rw [idxGetG_cons_old x xs ha']; exact hy⟩

/-! ## The per-node transposition -/

/-- Tag-`k` (with `k ≠ 7`) unified-rule unfolding: the rule is `evalStep`. -/
theorem nliRuleWithX_of_ne7 {n : Nat} (lit7E : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) (nd : NNode n) (h7 : nd.op ≠ 7)
    (hok : s1TagOKX nd = true) :
    nliRuleWithX lit7E cert pre nd = evalStep cert pre nd := by
  rw [nliRuleWithX]
  simp only [if_neg h7, if_pos hok]

/-- **Per-node transposition.** -/
theorem evalStep_covers_of_rule {n : Nat} (cert : NLICert n) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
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
    (hno10 : nd.op ≠ 10)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hAtan : nd.op = 11 → ∀ A : Jet n, idxGetG preP nd.a = some A →
      (-1 : ℚ) < A.v.lo.toQ ∧ A.v.hi.toQ < 1)
    (hwfW : ∀ (Re' : Jet n), lit7E nd = some Re' → wfJet Re')
    (hlitE : ∀ (nd' : NNode n), lit7E nd' = some nd'.lit ∨ lit7E nd' = none)
    (hrule : nliRuleWithX lit7E cert preP nd = some Re) :
    ∃ Re' : Jet n, evalStep cert preD nd = some Re' ∧ wfJet Re' ∧
      coversJet Re Re' = true := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at hkids hOK hno10 hvocab hAtan hrule
  have hle : op ≤ 11 := by
    rcases hvocab with h | h | h
    · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at h; omega
    · omega
    · omega
  -- child helpers
  have kidD : ∀ (i : Nat) (hi : i < preP.length) (A : Jet n), idxGetG preP i = some A →
      ∃ A' : Jet n, idxGetG preD i = some A' ∧ coversJet A A' = true ∧ wfJet A' := by
    intro i hi A hA
    obtain ⟨A', hA'⟩ := idxGetG_exists preD (a := i) (by omega)
    exact ⟨A', hA', hpre i A A' hA hA', hwfD A' (mem_of_idxGetG hA')⟩
  -- the "not tag 7" rule unfolding
  have hnot7 : ∀ (k : Nat) (hk : k ≠ 7) (hok : s1TagOKX ⟨k, a, b, p0, p1, p2, p3, n0, n1, lit⟩ = true),
      nliRuleWithX lit7E cert preP ⟨k, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        = evalStep cert preP ⟨k, a, b, p0, p1, p2, p3, n0, n1, lit⟩ := by
    intro k hk hok
    rw [nliRuleWithX]
    simp only [if_neg hk, if_pos hok]
  interval_cases op
  · -- tag 0
    have hok : s1TagOKX (⟨0, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX]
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
    have hok : s1TagOKX (⟨1, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX]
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
    have hok : s1TagOKX (⟨2, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX]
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
    have hok : s1TagOKX (⟨3, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX]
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
    have hok : s1TagOKX (⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX]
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
    have hok : s1TagOKX (⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX]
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
    have hok : s1TagOKX (⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX]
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
    have h : nliRuleWithX lit7E cert preP ⟨7, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        = lit7E ⟨7, a, b, p0, p1, p2, p3, n0, n1, lit⟩ := by
      rw [nliRuleWithX]; simp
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
    rcases hvocab with hv | hv | hv
    · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at hv; omega
    · omega
    · omega
  · -- tag 9: excluded
    exfalso
    rcases hvocab with hv | hv | hv
    · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at hv; omega
    · omega
    · omega
  · -- tag 10: excluded
    exact absurd rfl hno10
  · -- tag 11
    have hk : a < preP.length ∧ b < preP.length := by
      simp only [pKidsOK] at hkids
      exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hkids).1,
        of_decide_eq_true (Bool.and_eq_true_iff.mp hkids).2⟩
    obtain ⟨A, hA⟩ := idxGetG_exists preP (a := a) hk.1
    obtain ⟨A', hA', hcovA, hwfA⟩ := kidD a hk.1 A hA
    obtain ⟨hlo, hhi⟩ := hAtan rfl A hA
    have hok : s1TagOKX (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX]
    rw [hnot7 11 (by decide) hok] at hrule
    simp only [evalStep, hA] at hrule
    injection hrule with hRe
    subst hRe
    refine ⟨NLI6.dAtanWide cert.wq A', ?_, wfJet_dAtanWide cert.wq A' hwfA.v,
      coversJet_dAtanWide cert.wq hw hcovA (hwfP A (mem_of_idxGetG hA)) hwfA hlo hhi⟩
    simp only [evalStep, hA']




/-! ## Accumulator invariants under `cons` -/

theorem idxGetG_cons_new' {β : Type} (x : β) (l : List β) {a : Nat} (h : ¬ a < l.length) :
    idxGetG (x :: l) a = some x := by
  have h1 : l.length + 1 - 1 - a = 0 := by omega
  simp only [idxGetG, List.length_cons, h1, nthOptG]

theorem coversJet_cons_pre {n : Nat} (R : PJet n) (Re' : Jet n)
    (preP : List (PJet n)) (preD : List (Jet n))
    (hlen : preD.length = preP.length)
    (hcov : coversJet R.toJet Re' = true)
    (h : ∀ (a : Nat) (A : PJet n) (A' : Jet n), idxGetG preP a = some A →
      idxGetG preD a = some A' → coversJet A.toJet A' = true) :
    ∀ (a : Nat) (A : PJet n) (A' : Jet n), idxGetG (R :: preP) a = some A →
      idxGetG (Re' :: preD) a = some A' → coversJet A.toJet A' = true := by
  intro a A A' hA hA'
  by_cases ha : a < preP.length
  · rw [idxGetG_cons_old R preP ha] at hA
    rw [idxGetG_cons_old Re' preD (by omega)] at hA'
    exact h a A A' hA hA'
  · rw [idxGetG_cons_new' R preP ha] at hA
    rw [idxGetG_cons_new' Re' preD (by omega)] at hA'
    injection hA with hA
    injection hA' with hA'
    subst hA
    subst hA'
    exact hcov

/-! ## The tag-`11` guard, read off the packed rule -/

/-- The packed rule's tag-`11` branch checks `pAtanValOK` on the child; the
child's exact image then has its value box in `(-1, 1)`. -/
theorem pRuleSym_atanGuard {n : Nat} (lit7P : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (preP : List (PJet n)) (nd : NNode n)
    {Rp : PJet n} (hR : pRuleSym lit7P wp cert preP nd = some Rp)
    (h11 : nd.op = 11) (A : Jet n)
    (hA : idxGetG (preP.map PJet.toJet) nd.a = some A) :
    (-1 : ℚ) < A.v.lo.toQ ∧ A.v.hi.toQ < 1 := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at h11
  subst h11
  rw [show pRuleSym lit7P wp cert preP ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
      = (match idxGetG preP a with
         | some A₀ => if pAtanValOK A₀.v then some (pAtanNativeJetT wp A₀) else none
         | none => none) from rfl] at hR
  cases hA₀ : idxGetG preP a with
  | none => rw [hA₀] at hR; cases hR
  | some A₀ =>
    simp only [hA₀] at hR
    by_cases hOK : pAtanValOK A₀.v = true
    · rw [if_pos hOK] at hR
      have hmap : (idxGetG preP a).map PJet.toJet = some A := by
        rw [← Kepler.Text.TaylorSecond.NLI6.idxGetG_map (f := PJet.toJet)]; exact hA
      rw [hA₀] at hmap
      injection hmap with hmap
      subst hmap
      exact ⟨by rw [PJet.toJet_v_lo]; exact pAtanValOK_lo hOK,
        by rw [PJet.toJet_v_hi]; exact pAtanValOK_hi hOK⟩
    · rw [if_neg hOK] at hR
      cases hR

/-! ## The fold induction -/

/-- **C2**: a successful packed walk yields the exact data fold, with the
packed accumulator containing the exact one. -/
theorem evalStep_fold_of_pFuseNodesSym {n : Nat}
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
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11) →
      (∀ nd ∈ nodes, nodeOK nd = true) →
      (∀ nd ∈ nodes, nd.op ≠ 10) →
      (∀ nd ∈ nodes, ∀ (Re : Jet n), lit7E nd = some Re → wfJet Re) →
      preD.length = preP.length →
      (∀ (a : Nat) (A : PJet n) (A' : Jet n), idxGetG preP a = some A →
        idxGetG preD a = some A' → coversJet A.toJet A' = true) →
      (∀ A ∈ preP, wfP A) →
      (∀ A' ∈ preD, wfJet A') →
      pFuseNodesSym lit7P wp cert nodes preP = some out →
      ∃ outD : List (Jet n),
        Fold (evalStep cert) nodes preD = some outD ∧
        outD.length = preD.length + nodes.length ∧
        (∀ (a : Nat) (A : PJet n) (A' : Jet n), idxGetG out a = some A →
          idxGetG outD a = some A' → coversJet A.toJet A' = true) ∧
        (∀ A' ∈ outD, wfJet A') := by
  intro nodes
  induction nodes with
  | nil =>
    intro preP preD out _ _ _ _ hlen hpre _ hwfD hwalk
    simp only [pFuseNodesSym, Option.some.injEq] at hwalk
    subst hwalk
    exact ⟨preD, by simp only [Fold],
      by simp only [List.length_nil, Nat.add_zero],
      hpre, hwfD⟩
  | cons nd rest ih =>
    intro preP preD out hvocab hOK hno10 hwfE7 hlen hpre hwfP hwfD hwalk
    have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := hvocab nd (by simp)
    have hOKNd : nodeOK nd = true := hOK nd (by simp)
    have hno10Nd : nd.op ≠ 10 := hno10 nd (by simp)
    -- the invariant makers for the recursive call
    have mkRest : ∀ (R : PJet n) (Re' : Jet n),
        evalStep cert preD nd = some Re' →
        coversJet R.toJet Re' = true → wfP R → wfJet Re' →
        pFuseNodesSym lit7P wp cert rest (R :: preP) = some out →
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
          (fun m hm => hno10 m (List.mem_cons_of_mem nd hm))
          (fun m hm Re hE => hwfE7 m (List.mem_cons_of_mem nd hm) Re hE)
          hlen' hpre' hwfP' hwfD' hwalkRest
      exact ⟨outD, by simp only [Fold, hRe']; exact hfold,
        by simp only [List.length_cons] at hlenOut ⊢; omega,
        hcovOut,
        hwfOut⟩
    simp only [pFuseNodesSym] at hwalk
    split at hwalk
    · rename_i hkids
      split at hwalk
      · rename_i R hR
        have hpreP : ∀ A ∈ preP, wfP A := hwfP
        -- the two branches of `pWfNeed`
        split at hwalk
        · rename_i hneed
          split at hwalk
          · rename_i hwfB
            have hwfCond : pWfNeed nd = true → pjWfB R = true := fun _ => hwfB
            obtain ⟨Re, hRe, hcovR, hwfR⟩ := pRuleSym_sound lit7P lit7E hLit hwfLitP cert wp
              hW hw preP hpreP nd hR hwfCond hvocabNd
            have hwfEsc : ∀ (Re : Jet n), lit7E nd = some Re → wfJet Re :=
              fun Re hE => hwfE7 nd List.mem_cons_self Re hE
            obtain ⟨Re', hEval, hwfRe', hcovRe⟩ :=
              evalStep_covers_of_rule cert hw lit7E hcovE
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
                hwfD (by simpa using hkids) hOKNd hno10Nd hvocabNd
                (fun h11 A hA => pRuleSym_atanGuard lit7P wp cert preP nd hR h11 A hA)
                hwfEsc hlitE hRe
            exact mkRest R Re' hEval (coversJet_trans hcovR hcovRe) hwfR hwfRe' hwalk
          · cases hwalk
        · rename_i hneedf
          have hwfCond : pWfNeed nd = true → pjWfB R = true := fun h => absurd h hneedf
          obtain ⟨Re, hRe, hcovR, hwfR⟩ := pRuleSym_sound lit7P lit7E hLit hwfLitP cert wp
            hW hw preP hpreP nd hR hwfCond hvocabNd
          have hwfEsc : ∀ (Re : Jet n), lit7E nd = some Re → wfJet Re :=
            fun Re hE => hwfE7 nd List.mem_cons_self Re hE
          obtain ⟨Re', hEval, hwfRe', hcovRe⟩ :=
            evalStep_covers_of_rule cert hw lit7E hcovE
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
              hwfD (by simpa using hkids) hOKNd hno10Nd hvocabNd
              (fun h11 A hA => pRuleSym_atanGuard lit7P wp cert preP nd hR h11 A hA)
              hwfEsc hlitE hRe
          exact mkRest R Re' hEval (coversJet_trans hcovR hcovRe) hwfR hwfRe' hwalk
      · cases hwalk
    · cases hwalk

end Packed
end Kepler.Text.TaylorCert
