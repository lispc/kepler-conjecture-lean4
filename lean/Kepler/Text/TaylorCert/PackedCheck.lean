/-
Kepler.Text.TaylorCert.PackedCheck — lane `taylor-cert-packed-sound-w1` (2026-12-02).

**Rule-layer soundness of the packed recompute checker.**

The packed rule (`PackedRule.pRuleWith`) is proved to *dominate* the kit's
exact rule (`NliKit.nliRuleWith`) on the exact images of the packed inputs:

* tags `0`/`1`: outward packing of the kit literal (`coversJet_packJet`);
* tags `2`/`3`: packed exact `add`/`sub` + grid absorption of the kit's
  `roundQI`;
* tag `4`: `coversJet_pMulJet` (weight bridge `w ≤ wp`);
* delegated tags (`5`/`6`/`8`/`9`/`10`/`11`): the packed rule *is* the kit's
  `evalStep` on the exact images, re-packed outward;
* tag `7`: the per-certificate literal table, guarded by `hLit`.

The fold reduction then turns a passing `pCheckNodes` into a passing
`nliCheckWith` on the packed recomputation (declared hints = `toJet` of the
packed fold), and `nliCheck_soundWith` yields the S1 envelopes.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.PackedDom
import Kepler.Text.TaylorCert.PackedRule
import Kepler.Text.TaylorCert.NliKit
import Kepler.Text.TaylorCert.NliBridge

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_add toQ_sub toQ_neg toQ_mul dZero dOne dTwo dZeroI dInvOK dSqrtOK dSqrtOK_sound)
open Kepler.Text.TaylorSecond.NLI6
  (Jet Jet.eL NNode NLICert NLCtx SJet Fold evalStep dRat dCoordK dZeroJet dAdd dSub dMul
   idxGetG)
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl coversJet_fst coversJet_g coversJet_e
  s1TagOK s1KidsOK)
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false

/-! ## Membership of an `idxGetG` result -/

theorem nthOptG_mem {α : Type} : ∀ (l : List α) (k : Nat) {x : α},
    Kepler.Text.TaylorSecond.NLI6.nthOptG l k = some x → x ∈ l
  | [], k, x, h => by simp only [Kepler.Text.TaylorSecond.NLI6.nthOptG] at h; cases h
  | y :: ys, 0, x, h => by
      simp only [Kepler.Text.TaylorSecond.NLI6.nthOptG, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
  | y :: ys, k + 1, x, h => by
      simp only [Kepler.Text.TaylorSecond.NLI6.nthOptG] at h
      exact List.mem_cons_of_mem y (nthOptG_mem ys k h)

theorem mem_of_idxGetG {α : Type} {l : List α} {i : Nat} {x : α}
    (h : idxGetG l i = some x) : x ∈ l := by
  unfold idxGetG at h
  exact nthOptG_mem l _ h

/-! ## `wfP` preservation (tags `2`/`3`/`4`) -/

theorem wfP_pAddJet {n : Nat} {A B : PJet n} (hA : wfP A) (hB : wfP B) :
    wfP (pAddJet A B) :=
  ⟨wfI_add hA.1 hB.1, fun i => wfI_add (hA.2.1 i) (hB.2.1 i),
    fun i j => wfI_add (hA.2.2 i j) (hB.2.2 i j)⟩

theorem wfP_pSubJet {n : Nat} {A B : PJet n} (hA : wfP A) (hB : wfP B) :
    wfP (pSubJet A B) :=
  ⟨wfI_sub hA.1 hB.1, fun i => wfI_sub (hA.2.1 i) (hB.2.1 i),
    fun i j => wfI_sub (hA.2.2 i j) (hB.2.2 i j)⟩

/-- `pMulJet` is valid unconditionally (every channel is `mul` or `add` of
`mul`s, and `PQI.mul` is always valid). -/
theorem wfP_pMulJet {n : Nat} (w : Fin n → PInt) (A B : PJet n) :
    wfP (pMulJet w A B) :=
  ⟨wfI_mul A.v B.v, fun i => wfI_add (wfI_mul A.v (B.g i)) (wfI_mul B.v (A.g i)),
    fun i j => wfI_add
      (wfI_add (wfI_mul (pVB w A) (B.e i j)) (wfI_mul (pPB w B i) (pPB w A j)))
      (wfI_add (wfI_mul (pVB w B) (A.e i j)) (wfI_mul (pPB w A i) (pPB w B j)))⟩

/-- `dRat` is valid. -/
theorem wfP_dRat {n : Nat} (q : QR) : wfP (packJet (NLI6.dRat (n := n) q)) :=
  wfP_packJet (validQI_roundQI (le_refl _)) (fun _ => validQI_roundQI (le_refl _))
    (fun _ _ => validQI_roundQI (le_refl _))

/-- `dCoordK` is valid whenever its gradient channels are. -/
theorem wfP_dCoordK {n : Nat} (cq : QR) (gi : Fin n → QI)
    (hgi : ∀ m, (gi m).lo.toQ ≤ (gi m).hi.toQ) :
    wfP (packJet (NLI6.dCoordK (n := n) cq gi)) :=
  wfP_packJet (validQI_roundQI (le_refl _)) (fun m => validQI_roundQI (hgi m))
    (fun _ _ => validQI_roundQI (le_refl _))

/-! ## Packed `add`/`sub` contain the kit's -/

theorem coversJet_pAddJet {n : Nat} (A B : PJet n) :
    coversJet (pAddJet A B).toJet (NLI6.dAdd A.toJet B.toJet) = true := by
  unfold coversJet PJet.toJet pAddJet NLI6.dAdd
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨covers_roundQI_p (PQI.covers_add (covers_refl _) (covers_refl _)), ?_⟩, ?_⟩
  · exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_p (PQI.covers_add (covers_refl _) (covers_refl _))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        exact covers_roundQI_p (PQI.covers_add (covers_refl _) (covers_refl _))
      · rw [if_neg hij]

theorem coversJet_pSubJet {n : Nat} (A B : PJet n) :
    coversJet (pSubJet A B).toJet (NLI6.dSub A.toJet B.toJet) = true := by
  unfold coversJet PJet.toJet pSubJet NLI6.dSub
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨covers_roundQI_p (PQI.covers_sub (covers_refl _) (covers_refl _)), ?_⟩, ?_⟩
  · exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_p (PQI.covers_sub (covers_refl _) (covers_refl _))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        exact covers_roundQI_p (PQI.covers_sub (covers_refl _) (covers_refl _))
      · rw [if_neg hij]

/-! ## `coversJet_pMulJet` -/

/-- Packed multiplication covers the exact `QI.mul` of the exact images. -/
theorem covers_mul_exact {I J : PQI} (hI : wfI I) (hJ : wfI J) :
    covers (I.mul J).toQI (I.toQI.mul J.toQI) = true :=
  PQI.covers_mul (covers_refl I.toQI) (covers_refl J.toQI)
    (wfI_toQI hI) (wfI_toQI hJ)

/-- `pMulJet` contains the kit's `dMul` under the weight bridge `w ≤ wp`. -/
theorem coversJet_pMulJet {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (A B : PJet n) (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A) (hB : wfP B) :
    coversJet (pMulJet wp A B).toJet (NLI6.dMul w A.toJet B.toJet) = true := by
  have hVA := covers_pVB_dom w wp A hW hw hA
  have hVB := covers_pVB_dom w wp B hW hw hB
  have hPA : ∀ j, covers (pPB wp A j).toQI (NLI6.dPB w A.toJet j) = true :=
    fun j => covers_pPB_dom w wp A hW hw hA j
  have hPB : ∀ j, covers (pPB wp B j).toQI (NLI6.dPB w B.toJet j) = true :=
    fun j => covers_pPB_dom w wp B hW hw hB j
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hBval : wfJet B.toJet := wfJet_toJet B hB
  unfold coversJet PJet.toJet pMulJet NLI6.dMul
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- value channel
    exact covers_roundQI_p (covers_mul_exact hA.1 hB.1)
  · -- gradient channels
    exact List.all_eq_true.mpr fun i _ => by
      have h1 : covers ((A.v.mul (B.g i)).toQI) ((A.v.toQI).mul ((B.g i).toQI)) = true :=
        covers_mul_exact hA.1 (hB.2.1 i)
      have h2 : covers ((B.v.mul (A.g i)).toQI) ((B.v.toQI).mul ((A.g i).toQI)) = true :=
        covers_mul_exact hB.1 (hA.2.1 i)
      exact covers_roundQI_p (PQI.covers_add h1 h2)
  · -- Hessian channels
    exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        have h1 : covers (((pVB wp A).mul (B.e i j)).toQI)
            ((NLI6.dVB w A.toJet).mul ((B.e i j).toQI)) = true :=
          PQI.covers_mul hVA (covers_refl (B.e i j).toQI)
            (dVB_valid w A.toJet hw hAval) (wfI_toQI (hB.2.2 i j))
        have h2 : covers (((pPB wp B i).mul (pPB wp A j)).toQI)
            ((NLI6.dPB w B.toJet i).mul ((NLI6.dPB w A.toJet j))) = true :=
          PQI.covers_mul (hPB i) (hPA j)
            (dPB_valid w B.toJet hw hBval i) (dPB_valid w A.toJet hw hAval j)
        have h3 : covers (((pVB wp B).mul (A.e i j)).toQI)
            ((NLI6.dVB w B.toJet).mul ((A.e i j).toQI)) = true :=
          PQI.covers_mul hVB (covers_refl (A.e i j).toQI)
            (dVB_valid w B.toJet hw hBval) (wfI_toQI (hA.2.2 i j))
        have h4 : covers (((pPB wp A i).mul (pPB wp B j)).toQI)
            ((NLI6.dPB w A.toJet i).mul ((NLI6.dPB w B.toJet j))) = true :=
          PQI.covers_mul (hPA i) (hPB j)
            (dPB_valid w A.toJet hw hAval i) (dPB_valid w B.toJet hw hBval j)
        exact covers_roundQI_p (PQI.covers_add (PQI.covers_add h1 h2) (PQI.covers_add h3 h4))
      · rw [if_neg hij]

/-! ## Rule soundness -/

/-- `nliRuleWith` is the kit's `evalStep` on every non-literal node whose tag is
in the S1 vocabulary. -/
theorem nliRuleWith_eval {n : Nat} (lit7E : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) (nd : NNode n)
    (h7 : nd.op ≠ 7) (hok : s1TagOK nd = true) :
    nliRuleWith lit7E cert pre nd = evalStep cert pre nd := by
  simp only [nliRuleWith, if_neg h7, if_pos hok]

/-- **Per-node dominance**: a successful packed rule application dominates a
successful exact rule application on the exact image of the packed children. -/
theorem pRuleWith_sound {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (preP : List (PJet n))
    (hpre : ∀ A ∈ preP, wfP A)
    (nd : NNode n) {Rp : PJet n}
    (hR : pRuleWith lit7P wp cert preP nd = some Rp)
    (hwfB : pWfNeed nd = true → pjWfB Rp = true)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7) :
    ∃ Re : Jet n,
      nliRuleWith lit7E cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp := by
  have hlt : nd.op ≤ 10 := by
    rcases hvocab with h | h
    · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at h; omega
    · omega
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at hlt hvocab ⊢
  interval_cases op
  · -- tag 0: rational constant
    simp only [pRuleWith, Option.some.injEq] at hR
    subst hR
    refine ⟨dRat p0, ?_, coversJet_packJet _, wfP_dRat p0⟩
    rw [nliRuleWith_eval lit7E cert (preP.map PJet.toJet)
      ⟨0, a, b, p0, p1, p2, p3, n0, n1, lit⟩ (by simp) (by rfl)]
    simp only [evalStep]
  · -- tag 1: coordinate
    by_cases ha : a < n
    · simp only [pRuleWith, dif_pos ha, Option.some.injEq] at hR
      subst hR
      refine ⟨dCoordK (cert.cq ⟨a, ha⟩)
        (fun m => if m.val = a then QI.const dOne else dZeroI), ?_, coversJet_packJet _, ?_⟩
      · rw [nliRuleWith_eval lit7E cert (preP.map PJet.toJet)
          ⟨1, a, b, p0, p1, p2, p3, n0, n1, lit⟩ (by simp) (by rfl)]
        simp only [evalStep, dif_pos ha]
      · exact wfP_dCoordK (cert.cq ⟨a, ha⟩)
          (fun m => if m.val = a then QI.const dOne else dZeroI) (fun m => by
            split <;> exact le_refl _)
    · simp only [pRuleWith, dif_neg ha] at hR
      cases hR
  · -- tag 2: add
    simp only [pRuleWith] at hR
    split at hR
    · rename_i A B hA hB
      simp only [Option.some.injEq] at hR
      subst hR
      have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
        rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
      have hB' : idxGetG (preP.map PJet.toJet) b = some B.toJet := by
        rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hB]; rfl
      have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
      have hwfB : wfP B := hpre B (mem_of_idxGetG hB)
      refine ⟨NLI6.dAdd A.toJet B.toJet, ?_, coversJet_pAddJet A B, wfP_pAddJet hwfA hwfB⟩
      rw [nliRuleWith_eval lit7E cert (preP.map PJet.toJet)
        ⟨2, a, b, p0, p1, p2, p3, n0, n1, lit⟩ (by simp) (by rfl)]
      simp only [evalStep, hA', hB']
    · cases hR
  · -- tag 3: sub
    simp only [pRuleWith] at hR
    split at hR
    · rename_i A B hA hB
      simp only [Option.some.injEq] at hR
      subst hR
      have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
        rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
      have hB' : idxGetG (preP.map PJet.toJet) b = some B.toJet := by
        rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hB]; rfl
      have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
      have hwfB : wfP B := hpre B (mem_of_idxGetG hB)
      refine ⟨NLI6.dSub A.toJet B.toJet, ?_, coversJet_pSubJet A B, wfP_pSubJet hwfA hwfB⟩
      rw [nliRuleWith_eval lit7E cert (preP.map PJet.toJet)
        ⟨3, a, b, p0, p1, p2, p3, n0, n1, lit⟩ (by simp) (by rfl)]
      simp only [evalStep, hA', hB']
    · cases hR
  · -- tag 4: mul
    simp only [pRuleWith] at hR
    split at hR
    · rename_i A B hA hB
      simp only [Option.some.injEq] at hR
      subst hR
      have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
        rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
      have hB' : idxGetG (preP.map PJet.toJet) b = some B.toJet := by
        rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hB]; rfl
      have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
      have hwfB : wfP B := hpre B (mem_of_idxGetG hB)
      refine ⟨NLI6.dMul cert.wq A.toJet B.toJet, ?_,
        coversJet_pMulJet cert.wq wp A B hW hw hwfA hwfB, wfP_pMulJet wp A B⟩
      rw [nliRuleWith_eval lit7E cert (preP.map PJet.toJet)
        ⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩ (by simp) (by rfl)]
      simp only [evalStep, hA', hB']
    · cases hR
  · -- tag 5: inv (delegated, symbolic validity)
    rw [show pRuleWith lit7P wp cert preP ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        = packJet <$> evalStep cert (preP.map PJet.toJet)
            ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩ from rfl] at hR
    cases hE : evalStep cert (preP.map PJet.toJet) ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩ with
    | none =>
      rw [hE] at hR
      have hR2 : (none : Option (PJet n)) = some Rp := hR
      cases hR2
    | some X =>
      rw [hE] at hR
      have hR2 : some (packJet X) = some Rp := hR
      injection hR2 with hRp
      subst hRp
      cases hA : idxGetG preP a with
      | none =>
        have hA' : idxGetG (preP.map PJet.toJet) a = none := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        simp only [evalStep, hA'] at hE
        cases hE
      | some A =>
        have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        simp only [evalStep, hA'] at hE
        by_cases han : dInvOK A.toJet.v && dInvOK (NLI6.dVB cert.wq A.toJet)
        · rw [dif_pos han] at hE
          have hX : X = NLI6.dInv cert.wq A.toJet := by
            injection hE with h
            exact h.symm
          subst hX
          refine ⟨NLI6.dInv cert.wq A.toJet, ?_, coversJet_packJet _,
            wfP_packJet_dInv cert.wq A.toJet⟩
          rw [nliRuleWith_eval lit7E cert (preP.map PJet.toJet)
            ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩ (by simp) (by rfl)]
          simp only [evalStep, hA', dif_pos han]
        · rw [dif_neg han] at hE
          cases hE
  · -- tag 6: sqrt (delegated, symbolic validity from `dSqrtOK`)
    rw [show pRuleWith lit7P wp cert preP ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        = packJet <$> evalStep cert (preP.map PJet.toJet)
            ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩ from rfl] at hR
    cases hE : evalStep cert (preP.map PJet.toJet) ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩ with
    | none =>
      rw [hE] at hR
      have hR2 : (none : Option (PJet n)) = some Rp := hR
      cases hR2
    | some X =>
      rw [hE] at hR
      have hR2 : some (packJet X) = some Rp := hR
      injection hR2 with hRp
      subst hRp
      cases hA : idxGetG preP a with
      | none =>
        have hA' : idxGetG (preP.map PJet.toJet) a = none := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        simp only [evalStep, hA'] at hE
        cases hE
      | some A =>
        have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        simp only [evalStep, hA'] at hE
        by_cases han : dSqrtOK A.toJet.v ⟨p0, p1⟩ && dSqrtOK (NLI6.dVB cert.wq A.toJet) ⟨p2, p3⟩
        · rw [dif_pos han] at hE
          have hX : X = NLI6.dSqrt cert.wq ⟨p0, p1⟩ ⟨p2, p3⟩ A.toJet := by
            injection hE with h
            exact h.symm
          subst hX
          refine ⟨NLI6.dSqrt cert.wq ⟨p0, p1⟩ ⟨p2, p3⟩ A.toJet, ?_, coversJet_packJet _, ?_⟩
          · rw [nliRuleWith_eval lit7E cert (preP.map PJet.toJet)
              ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩ (by simp) (by rfl)]
            simp only [evalStep, hA', dif_pos han]
          · exact wfP_packJet_dSqrt cert.wq ⟨p0, p1⟩ ⟨p2, p3⟩ A.toJet
              (dSqrtOK_sound (Bool.and_eq_true_iff.mp han).1).Vlo_hi
        · rw [dif_neg han] at hE
          cases hE
  · -- tag 7: literal table
    simp only [pRuleWith] at hR
    exact ⟨(hLit _ _ hR).choose, (hLit _ _ hR).choose_spec.1, (hLit _ _ hR).choose_spec.2,
      hwfLit _ _ hR⟩
  · -- tag 8: outside the S1 vocabulary
    exfalso
    rcases hvocab with hh | hh
    · rw [show s1TagOK (⟨8, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = false from rfl] at hh
      exact Bool.false_ne_true hh
    · exact absurd hh (by decide)
  · -- tag 9: outside the S1 vocabulary
    exfalso
    rcases hvocab with hh | hh
    · rw [show s1TagOK (⟨9, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = false from rfl] at hh
      exact Bool.false_ne_true hh
    · exact absurd hh (by decide)
  · -- tag 10: atan (delegated, symbolic validity)
    rw [show pRuleWith lit7P wp cert preP ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        = packJet <$> evalStep cert (preP.map PJet.toJet)
            ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩ from rfl] at hR
    cases hE : evalStep cert (preP.map PJet.toJet) ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩ with
    | none =>
      rw [hE] at hR
      have hR2 : (none : Option (PJet n)) = some Rp := hR
      cases hR2
    | some X =>
      rw [hE] at hR
      have hR2 : some (packJet X) = some Rp := hR
      injection hR2 with hRp
      subst hRp
      cases hA : idxGetG preP a with
      | none =>
        have hA' : idxGetG (preP.map PJet.toJet) a = none := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        simp only [evalStep, hA'] at hE
        cases hE
      | some A =>
        have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        simp only [evalStep, hA'] at hE
        by_cases han : NLI6.dAtanOK cert.wq A.toJet = true
        · rw [dif_pos han] at hE
          have hX : X = NLI6.dAtan cert.wq A.toJet := by
            injection hE with h
            exact h.symm
          subst hX
          refine ⟨NLI6.dAtan cert.wq A.toJet, ?_, coversJet_packJet _, ?_⟩
          · rw [nliRuleWith_eval lit7E cert (preP.map PJet.toJet)
              ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩ (by simp) (by rfl)]
            simp only [evalStep, hA', dif_pos han]
          · exact wfP_packJet_dAtan cert.wq A.toJet han
              (wfJet_toJet A (hpre A (mem_of_idxGetG hA)))
        · rw [dif_neg han] at hE
          cases hE

/-! ## Shape tests -/

/-- Under the S1 vocabulary, the packed shape test implies the kit's. -/
theorem pKidsOK_s1KidsOK {n : Nat} (nd : NNode n) (bound : Nat)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7) (h : pKidsOK bound nd = true) :
    s1KidsOK bound nd = true := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  have hlt : op ≤ 10 := by
    rcases hvocab with hh | hh
    · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at hh
      omega
    · simp only at hh
      omega
  interval_cases op
  · simp [pKidsOK, s1KidsOK]
  · simp [pKidsOK, s1KidsOK]
  · simpa [pKidsOK, s1KidsOK] using h
  · simpa [pKidsOK, s1KidsOK] using h
  · simpa [pKidsOK, s1KidsOK] using h
  · simpa [pKidsOK, s1KidsOK] using h
  · simpa [pKidsOK, s1KidsOK] using h
  · simp [pKidsOK, s1KidsOK]
  · exfalso
    rcases hvocab with hh | hh
    · rw [show s1TagOK (⟨8, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = false from rfl] at hh
      exact Bool.false_ne_true hh
    · exact absurd hh (by simp)
  · exfalso
    rcases hvocab with hh | hh
    · rw [show s1TagOK (⟨9, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = false from rfl] at hh
      exact Bool.false_ne_true hh
    · exact absurd hh (by simp)
  · simpa [pKidsOK, s1KidsOK] using h

/-! ## Fold reduction -/

/-- **The packed forward walk is a valid declarative trace**: a passing
`pCheckNodes` produces the packed fold, whose exact image is a passing
`nliCheckTraceWith` trace. -/
theorem pCheckNodes_soundWith {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)),
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7) →
      (∀ A ∈ preP, wfP A) →
      pCheckNodes lit7P wp cert nodes preP = true →
      ∃ outP zs : List (PJet n),
        Fold (pRuleWith lit7P wp cert) nodes preP = some outP ∧
        outP = zs.reverse ++ preP ∧
        (∀ A ∈ outP, wfP A) ∧
        nliCheckTraceWith lit7E cert (preP.map PJet.toJet)
          (nodes.zip (zs.map PJet.toJet)) = true
  | [], preP, _, hpre, _ => by
      exact ⟨preP, [], by simp [Fold], by simp, hpre, by simp [nliCheckTraceWith]⟩
  | nd :: rest, preP, hvocab, hpre, hcheck => by
      simp only [pCheckNodes] at hcheck
      rw [Bool.and_eq_true] at hcheck
      obtain ⟨hkids, hrest⟩ := hcheck
      cases hR : pRuleWith lit7P wp cert preP nd with
      | none => rw [hR] at hrest; cases hrest
      | some Rp =>
        rw [hR] at hrest
        rw [Bool.and_eq_true] at hrest
        obtain ⟨hwfB, hrest⟩ := hrest
        have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 := hvocab nd (by simp)
        obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleWith_sound lit7P lit7E hLit hwfLit cert wp hW hw
          preP hpre nd hR (fun h => by rw [if_pos h] at hwfB; exact hwfB) hvocabNd
        have hnode : nliCheckNodeWith lit7E cert (preP.map PJet.toJet) Rp.toJet nd = true := by
          unfold nliCheckNodeWith
          rw [Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · have hk := pKidsOK_s1KidsOK nd preP.length hvocabNd hkids
            simpa only [List.length_map] using hk
          · rw [hRe]; exact hcov
        obtain ⟨outP, zs, hfold, hout, hwf, htrace⟩ :=
          pCheckNodes_soundWith lit7P lit7E hLit hwfLit cert wp hW hw rest (Rp :: preP)
            (fun m hm => hvocab m (List.mem_cons_of_mem nd hm))
            (fun A hA => by
              rcases List.mem_cons.mp hA with rfl | hA
              · exact hwfRp
              · exact hpre A hA)
            hrest
        refine ⟨outP, Rp :: zs, ?_, ?_, hwf, ?_⟩
        · simp only [Fold, hR]; exact hfold
        · rw [hout]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        · simp only [List.map_cons, List.zip_cons_cons, nliCheckTraceWith, hnode, Bool.true_and]
          exact htrace

/-- **`pCheck` implies the exact `nliCheckWith`** on the packed recomputation
(the declared hints are the exact images of the packed fold). -/
theorem pCheck_nliCheck {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7)
    (hcheck : pCheck lit7P wp cert = true) :
    ∃ outP : List (PJet n),
      pFoldWith lit7P wp cert [] cert.nodes = some outP ∧
        nliCheckWith lit7E ⟨cert, outP.map PJet.toJet⟩ = true := by
  unfold pCheck at hcheck
  obtain ⟨outP, zs, hfold, hout, hwf, htrace⟩ :=
    pCheckNodes_soundWith lit7P lit7E hLit hwfLit cert wp hW hw cert.nodes [] hvocab
      (fun A hA => by simp at hA) hcheck
  have hlen : (outP.map PJet.toJet).length = cert.nodes.length := by
    rw [List.length_map, hout, List.append_nil, List.length_reverse]
    have h := S1Trace.Fold_length (pRuleWith lit7P wp cert) cert.nodes [] outP hfold
    rw [hout] at h
    simpa using h
  refine ⟨outP, hfold, ?_⟩
  unfold nliCheckWith
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · simp only [decide_eq_true_eq]
    exact hlen
  · have htr : (NliCert.mk cert (outP.map PJet.toJet)).trace
        = cert.nodes.zip (zs.map PJet.toJet) := by
      unfold NliCert.trace
      rw [show outP = zs.reverse by rw [hout]; simp]
      simp only [List.map_reverse, List.reverse_reverse]
    rw [htr]
    exact htrace

#print axioms wfP_pAddJet
#print axioms wfP_pSubJet
#print axioms wfP_pMulJet
#print axioms coversJet_pAddJet
#print axioms coversJet_pSubJet
#print axioms coversJet_pMulJet
#print axioms pRuleWith_sound
#print axioms pKidsOK_s1KidsOK
#print axioms pCheckNodes_soundWith
#print axioms pCheck_nliCheck

end Packed
end Kepler.Text.TaylorCert
