import Kepler.Text.TaylorCert.PackedAcceptOx
import Kepler.Text.TaylorCert.NliUnifiedX
import Kepler.Text.TaylorSecond.FhbSeamKit6
import Kepler.Text.TaylorCert.OxCse432Data

namespace Kepler.Text.TaylorCert.OxCse432

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## Packed widths -/

def cseWP {n : Nat} (cert : NLICert n) : Fin n → PInt := fun i => PackedAcceptOx.packQRup (cert.wq i)

theorem cseW_le {n : Nat} (cert : NLICert n) :
    ∀ i, (cert.wq i).toQ ≤ (cseWP cert i).toQ := fun i => PackedAcceptOx.packQRup_le _

/-! ## Per-cert tag-7 tables -/

def cseLit7E (nd : NNode 6) : Option (Jet 6) :=
  if nd.op = 7 then (cseLitOf nd.a).map (fun V => dCst (n := 6) V) else none

def cseLit7P (nd : NNode 6) : Option (PJet 6) :=
  if nd.op = 7 then (cseLitOf nd.a).map (fun V => packJet (dCst (n := 6) V)) else none

theorem cseLitOf_valid {sel : Nat} {V : QI} (h : cseLitOf sel = some V) :
    V.lo.toQ ≤ V.hi.toQ := by
  match sel with
  | 0 => simp [cseLitOf] at h
  | 1 => simp only [cseLitOf, Option.some.injEq] at h; subst h; norm_num [a2V, QR.toQ]
  | 2 => simp only [cseLitOf, Option.some.injEq] at h; subst h; norm_num [twoA1V, QR.toQ]
  | n + 3 => simp [cseLitOf] at h

theorem cseLit_guard (nd : NNode 6) (Rp : PJet 6)
    (h : cseLit7P nd = some Rp) :
    ∃ Re : Jet 6, cseLit7E nd = some Re ∧ coversJet Rp.toJet Re = true := by
  by_cases h7 : nd.op = 7
  · simp only [cseLit7P, if_pos h7] at h
    cases hof : cseLitOf nd.a with
    | none => rw [hof] at h; cases h
    | some V =>
      rw [hof] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨dCst V, by simp only [cseLit7E, if_pos h7, hof, Option.map_some], coversJet_packJet _⟩
  · simp [cseLit7P, if_neg h7] at h

theorem cseLit_wf (nd : NNode 6) (Rp : PJet 6) (h : cseLit7P nd = some Rp) : wfP Rp := by
  by_cases h7 : nd.op = 7
  · simp only [cseLit7P, if_pos h7] at h
    cases hof : cseLitOf nd.a with
    | none => rw [hof] at h; cases h
    | some V =>
      rw [hof] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hV : V.lo.toQ ≤ V.hi.toQ := cseLitOf_valid hof
      exact wfP_packJet (validQI_roundQI hV) (fun i => validQI_roundQI (le_refl _))
        (fun i j => validQI_roundQI (le_refl _))
  · simp [cseLit7P, if_neg h7] at h



/-! ## Literal membership: `A2 = 8*MM2/pi`, `TWO_A1 = 4*MM1/pi` -/

open Kepler.Text.TaylorSecond.NLI6.FhbSeamKit6 (piV piVMem mm1V mm1VMem mm2V mm2VMem)

theorem piV_lo_pos : (0 : ℝ) < ((piV.lo.toQ : ℚ) : ℝ) := by
  have h : (0 : ℚ) < piV.lo.toQ := by norm_num [piV, QR.toQ]
  exact_mod_cast h

theorem mm2V_lo_pos : (0 : ℝ) < ((mm2V.lo.toQ : ℚ) : ℝ) := by
  have h : (0 : ℚ) < mm2V.lo.toQ := by norm_num [mm2V, QR.toQ]
  exact_mod_cast h

theorem mm1V_lo_pos : (0 : ℝ) < ((mm1V.lo.toQ : ℚ) : ℝ) := by
  have h : (0 : ℚ) < mm1V.lo.toQ := by norm_num [mm1V, QR.toQ]
  exact_mod_cast h

theorem a2V_mem : a2V.toQI.mem (8 * Kepler.Text.TaylorSecond.HOL26.mm2r / Real.pi) := by
  have hmm := mm2VMem
  have hpi := piVMem
  simp only [QInterval.mem] at hmm hpi
  have hmm_lo : ((mm2V.lo.toQ : ℚ) : ℝ) ≤ Kepler.Text.TaylorSecond.HOL26.mm2r := hmm.1
  have hmm_hi : Kepler.Text.TaylorSecond.HOL26.mm2r ≤ ((mm2V.hi.toQ : ℚ) : ℝ) := hmm.2
  have hpi_lo : ((piV.lo.toQ : ℚ) : ℝ) ≤ Real.pi := hpi.1
  have hpi_hi : Real.pi ≤ ((piV.hi.toQ : ℚ) : ℝ) := hpi.2
  constructor
  · show ((a2V.lo.toQ : ℚ) : ℝ) ≤ 8 * Kepler.Text.TaylorSecond.HOL26.mm2r / Real.pi
    have hq : (a2V.lo.toQ : ℚ) ≤ 8 * (mm2V.lo.toQ : ℚ) / (piV.hi.toQ : ℚ) := by
      norm_num [a2V, mm2V, piV, QR.toQ]
    have hqr : ((8 * (mm2V.lo.toQ : ℚ) / (piV.hi.toQ : ℚ) : ℚ) : ℝ)
        ≤ 8 * Kepler.Text.TaylorSecond.HOL26.mm2r / Real.pi := by
      have hcast : ((8 * (mm2V.lo.toQ : ℚ) / (piV.hi.toQ : ℚ) : ℚ) : ℝ)
          = 8 * ((mm2V.lo.toQ : ℚ) : ℝ) / ((piV.hi.toQ : ℚ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact div_le_div₀ (by linarith [mm2V_lo_pos, hmm_lo]) (by linarith) Real.pi_pos hpi_hi
    exact le_trans (by exact_mod_cast hq) hqr
  · show 8 * Kepler.Text.TaylorSecond.HOL26.mm2r / Real.pi ≤ ((a2V.hi.toQ : ℚ) : ℝ)
    have hq : 8 * (mm2V.hi.toQ : ℚ) / (piV.lo.toQ : ℚ) ≤ (a2V.hi.toQ : ℚ) := by
      norm_num [a2V, mm2V, piV, QR.toQ]
    have hqr : 8 * Kepler.Text.TaylorSecond.HOL26.mm2r / Real.pi
        ≤ ((8 * (mm2V.hi.toQ : ℚ) / (piV.lo.toQ : ℚ) : ℚ) : ℝ) := by
      have hcast : ((8 * (mm2V.hi.toQ : ℚ) / (piV.lo.toQ : ℚ) : ℚ) : ℝ)
          = 8 * ((mm2V.hi.toQ : ℚ) : ℝ) / ((piV.lo.toQ : ℚ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact div_le_div₀ (by linarith [mm2V_lo_pos, hmm_lo, hmm_hi]) (by linarith) piV_lo_pos hpi_lo
    exact le_trans hqr (by exact_mod_cast hq)

theorem twoA1V_mem : twoA1V.toQI.mem (4 * Kepler.Text.TaylorSecond.HOL26.mm1r / Real.pi) := by
  have hmm := mm1VMem
  have hpi := piVMem
  simp only [QInterval.mem] at hmm hpi
  have hmm_lo : ((mm1V.lo.toQ : ℚ) : ℝ) ≤ Kepler.Text.TaylorSecond.HOL26.mm1r := hmm.1
  have hmm_hi : Kepler.Text.TaylorSecond.HOL26.mm1r ≤ ((mm1V.hi.toQ : ℚ) : ℝ) := hmm.2
  have hpi_lo : ((piV.lo.toQ : ℚ) : ℝ) ≤ Real.pi := hpi.1
  have hpi_hi : Real.pi ≤ ((piV.hi.toQ : ℚ) : ℝ) := hpi.2
  constructor
  · show ((twoA1V.lo.toQ : ℚ) : ℝ) ≤ 4 * Kepler.Text.TaylorSecond.HOL26.mm1r / Real.pi
    have hq : (twoA1V.lo.toQ : ℚ) ≤ 4 * (mm1V.lo.toQ : ℚ) / (piV.hi.toQ : ℚ) := by
      norm_num [twoA1V, mm1V, piV, QR.toQ]
    have hqr : ((4 * (mm1V.lo.toQ : ℚ) / (piV.hi.toQ : ℚ) : ℚ) : ℝ)
        ≤ 4 * Kepler.Text.TaylorSecond.HOL26.mm1r / Real.pi := by
      have hcast : ((4 * (mm1V.lo.toQ : ℚ) / (piV.hi.toQ : ℚ) : ℚ) : ℝ)
          = 4 * ((mm1V.lo.toQ : ℚ) : ℝ) / ((piV.hi.toQ : ℚ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact div_le_div₀ (by linarith [mm1V_lo_pos, hmm_lo]) (by linarith) Real.pi_pos hpi_hi
    exact le_trans (by exact_mod_cast hq) hqr
  · show 4 * Kepler.Text.TaylorSecond.HOL26.mm1r / Real.pi ≤ ((twoA1V.hi.toQ : ℚ) : ℝ)
    have hq : 4 * (mm1V.hi.toQ : ℚ) / (piV.lo.toQ : ℚ) ≤ (twoA1V.hi.toQ : ℚ) := by
      norm_num [twoA1V, mm1V, piV, QR.toQ]
    have hqr : 4 * Kepler.Text.TaylorSecond.HOL26.mm1r / Real.pi
        ≤ ((4 * (mm1V.hi.toQ : ℚ) / (piV.lo.toQ : ℚ) : ℚ) : ℝ) := by
      have hcast : ((4 * (mm1V.hi.toQ : ℚ) / (piV.lo.toQ : ℚ) : ℚ) : ℝ)
          = 4 * ((mm1V.hi.toQ : ℚ) : ℝ) / ((piV.lo.toQ : ℚ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact div_le_div₀ (by linarith [mm1V_lo_pos, hmm_lo, hmm_hi]) (by linarith) piV_lo_pos hpi_lo
    exact le_trans hqr (by exact_mod_cast hq)


/-! ## Semantic step (tag `7` = per-cert literal, rest = `stdStep`) -/

theorem cseLitOf_1 : cseLitOf 1 = some a2V := rfl
theorem cseLitOf_2 : cseLitOf 2 = some twoA1V := rfl

theorem cseLitOf_sel {sel : Nat} {V : QI} (h : cseLitOf sel = some V) : sel = 1 ∨ sel = 2 := by
  match sel with
  | 0 => simp [cseLitOf] at h
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr rfl
  | n + 3 => simp [cseLitOf] at h

noncomputable def cseLitSJet (cert : NLICert 6) (ctx : NLCtx cert) (nd : NNode 6) :
    SJet ctx.D ctx.c ctx.wQ :=
  if nd.a = 1 then litSJet ctx (8 * Kepler.Text.TaylorSecond.HOL26.mm2r / Real.pi) a2V a2V_mem
  else litSJet ctx (4 * Kepler.Text.TaylorSecond.HOL26.mm1r / Real.pi) twoA1V twoA1V_mem

theorem cseLitSJet_X_1 {cert : NLICert 6} (ctx : NLCtx cert) (nd : NNode 6) (h : nd.a = 1) :
    (cseLitSJet cert ctx nd).X = dCst (n := 6) a2V := by
  simp [cseLitSJet, h, litSJet]

theorem cseLitSJet_X_2 {cert : NLICert 6} (ctx : NLCtx cert) (nd : NNode 6) (h : nd.a = 2) :
    (cseLitSJet cert ctx nd).X = dCst (n := 6) twoA1V := by
  simp [cseLitSJet, h, litSJet]

noncomputable def cseStep (cert : NLICert 6) (ctx : NLCtx cert) :
    List (SJet ctx.D ctx.c ctx.wQ) → NNode 6 → Option (SJet ctx.D ctx.c ctx.wQ)
  | prev, nd => if nd.op = 7 then some (cseLitSJet cert ctx nd) else stdStep cert ctx prev nd

theorem cseLitInv_spec (nd : NNode 6) (h : cseLitInv nd = true) (h7 : nd.op = 7) :
    (nd.a = 1 ∧ nd.lit = dCst a2V) ∨ (nd.a = 2 ∧ nd.lit = dCst twoA1V) := by
  simp only [cseLitInv, if_pos h7, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases ha : nd.a = 1
  · left
    refine ⟨ha, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact jetEqB_eq h2
    · omega
  · right
    refine ⟨?_, ?_⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1 ha
      · exact h1
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1 ha
      · exact jetEqB_eq h2

theorem cseStep_agree (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) (X : Jet 6),
      csePre nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, cseStep cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hp h
  rw [csePre, Bool.and_eq_true] at hp
  obtain ⟨hok, hrest⟩ := hp
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at hrest h
  by_cases h7 : op = 7
  · subst h7
    have hinv : cseLitInv ⟨7, a, b, p0, p1, p2, p3, n0, n1, lit⟩ = true := by
      rcases Bool.or_eq_true_iff.mp hrest with hh | hh
      · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at hh
        omega
      · exact (Bool.and_eq_true_iff.mp hh).2
    have hspec := cseLitInv_spec ⟨7, a, b, p0, p1, p2, p3, n0, n1, lit⟩ hinv rfl
    simp only [evalStep, Option.some.injEq] at h
    rcases hspec with ⟨ha, hlit⟩ | ⟨ha, hlit⟩
    · subst ha
      refine ⟨cseLitSJet cert ctx ⟨7, 1, b, p0, p1, p2, p3, n0, n1, lit⟩,
        by simp [cseStep], ?_⟩
      rw [cseLitSJet_X_1 ctx _ rfl]
      subst h
      exact hlit.symm
    · subst ha
      refine ⟨cseLitSJet cert ctx ⟨7, 2, b, p0, p1, p2, p3, n0, n1, lit⟩,
        by simp [cseStep], ?_⟩
      rw [cseLitSJet_X_2 ctx _ rfl]
      subst h
      exact hlit.symm
  · have htag : s1TagOK ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩ = true := by
      rcases Bool.or_eq_true_iff.mp hrest with hh | hh
      · exact hh
      · exact absurd (of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1) h7
    have hop : op ≤ 6 ∨ op = 10 := by
      simpa only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] using htag
    obtain ⟨S, hS, hSX⟩ := stdStep_sound_atan cert ctx prev
      ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩ X hok hop h
    exact ⟨S, by simp only [cseStep, if_neg h7]; exact hS, hSX⟩

theorem cseStep_sound (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet 6))
      (nd : NNode 6) (R Z : Jet 6) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet 6),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRuleWith cseLit7E cert preD nd = some R → cseStep cert ctx preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  intro preS preD nd R Z S hen hrule hS hcov
  by_cases h7 : nd.op = 7
  · have hlit : cseLit7E nd = some R := by
      simpa only [nliRuleWith, if_pos h7] using hrule
    simp only [cseLit7E, if_pos h7] at hlit
    cases hof : cseLitOf nd.a with
    | none => rw [hof] at hlit; simp only [Option.map_none] at hlit; cases hlit
    | some V =>
      rw [hof] at hlit
      simp only [Option.map_some, Option.some.injEq] at hlit
      have hsel := cseLitOf_sel hof
      have hS' : cseStep cert ctx preS nd = some (cseLitSJet cert ctx nd) := by
        simp only [cseStep, if_pos h7]
      rw [hS'] at hS
      simp only [Option.some.injEq] at hS
      subst hS
      subst hlit
      rcases hsel with h1 | h2
      · have hV : V = a2V := by
          rw [h1] at hof; simp only [cseLitOf_1, Option.some.injEq] at hof; exact hof.symm
        subst hV
        have hSJ : cseLitSJet cert ctx nd = litSJet ctx (8 * Kepler.Text.TaylorSecond.HOL26.mm2r / Real.pi) a2V a2V_mem := by
          simp only [cseLitSJet, if_pos h1]
        rw [hSJ]
        exact S1Encl.mono (s1encl_constReal _ a2V a2V_mem) hcov
      · have hV : V = twoA1V := by
          rw [h2] at hof; simp only [cseLitOf_2, Option.some.injEq] at hof; exact hof.symm
        subst hV
        have hSJ : cseLitSJet cert ctx nd = litSJet ctx (4 * Kepler.Text.TaylorSecond.HOL26.mm1r / Real.pi) twoA1V twoA1V_mem := by
          simp only [cseLitSJet, if_neg (by omega : nd.a ≠ 1)]
        rw [hSJ]
        exact S1Encl.mono (s1encl_constReal _ twoA1V twoA1V_mem) hcov
  · have hs1 : s1rule cert preD nd = some R := by
      have hEq : nliRuleWith cseLit7E cert preD nd = s1rule cert preD nd := by
        simp only [nliRuleWith, s1rule, if_neg h7]
      rw [← hEq]; exact hrule
    have hS' : stdStep cert ctx preS nd = some S := by
      simpa only [cseStep, if_neg h7] using hS
    exact s1step_std cert ctx hen hs1 hS' hcov


/-! ## Fold glue -/

theorem cseDataFold (cert : NLICert 6) {m : Nat}
    (h : (Fold (evalStep cert) cert.nodes []).map List.length = some (m + 1)) :
    ∃ acc : List (Jet 6), Fold (evalStep cert) cert.nodes [] = some acc ∧ acc.length = m + 1 := by
  cases hf : Fold (evalStep cert) cert.nodes [] with
  | none => rw [hf] at h; simp at h
  | some acc => rw [hf, Option.map_some, Option.some.injEq] at h; exact ⟨acc, rfl, h⟩

theorem cseSemFold (cert : NLICert 6) (ctx : NLCtx cert)
    (hpre : ∀ nd ∈ cert.nodes, csePre nd = true)
    {acc : List (Jet 6)} (hF : Fold (evalStep cert) cert.nodes [] = some acc)
    (hlen : acc.length = 432) :
    ∃ (r : SJet ctx.D ctx.c ctx.wQ) (rs : List (SJet ctx.D ctx.c ctx.wQ)),
      Fold (cseStep cert ctx) cert.nodes [] = some (r :: rs) := by
  obtain ⟨prev', hfold', hmap⟩ :=
    NLI6.fold_sound (evalStep cert) (cseStep cert ctx) csePre
      (fun prev nd X hp hE => cseStep_agree cert ctx prev nd X hp hE)
      cert.nodes [] [] hpre rfl acc hF
  cases prev' with
  | nil => simp only [List.map_nil] at hmap; subst hmap; simp at hlen
  | cons r rs => exact ⟨r, rs, hfold'⟩

theorem cseNodesPre : cseNodes.all csePre = true := by decide +kernel

theorem csePreAll : ∀ nd ∈ cseNodes, csePre nd = true :=
  fun nd h => List.all_eq_true.mp cseNodesPre nd h

theorem cseNodes_vocab : ∀ nd ∈ cseNodes, s1TagOK nd = true ∨ nd.op = 7 := by
  have hall : cseNodes.all (fun nd => s1TagOK nd || decide (nd.op = 7)) = true := by
    decide +kernel
  intro nd h
  have h' := List.all_eq_true.mp hall nd h
  rw [Bool.or_eq_true] at h'
  rcases h' with h | h
  · exact Or.inl h
  · exact Or.inr (of_decide_eq_true h)

/-! ## Leaf 0 -/

def cseCert0 : NLICert 6 where
  lo := cseLeaf0Lo
  hi := cseLeaf0Hi
  cq := cseLeaf0Cq
  wq := cseLeaf0Wq
  nodes := cseNodes

theorem cseW0_nonneg : ∀ i, 0 ≤ (cseCert0.wq i).toQ := by
  intro i; fin_cases i <;> norm_num [cseCert0, cseLeaf0Wq, QR.toQ]

noncomputable def cseCtx0 : NLCtx cseCert0 :=
  mkCtx cseCert0
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert0, cseLeaf0Lo, cseLeaf0Cq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert0, cseLeaf0Cq, cseLeaf0Hi])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert0, cseLeaf0Cq, cseLeaf0Lo, cseLeaf0Wq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert0, cseLeaf0Hi, cseLeaf0Cq, cseLeaf0Wq])

theorem cseFoldLen0 : (Fold (evalStep cseCert0) cseNodes []).map List.length = some 432 := by
  decide +kernel

theorem cse0Packed : pCheck cseLit7P (cseWP cseCert0) cseCert0 = true := by
  decide +kernel

theorem cse0Valid :
    ∃ (r : SJet cseCtx0.D cseCtx0.c cseCtx0.wQ) (root : Jet 6),
      ValidA r.f (nliBox cseCert0) (nliData cseCert0 root) := by
  obtain ⟨acc, hF, hlen⟩ := cseDataFold cseCert0 cseFoldLen0
  obtain ⟨r, rs, hfold⟩ := cseSemFold cseCert0 cseCtx0 csePreAll hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck cseLit7P cseLit7E cseLit_guard cseLit_wf cseCert0 (cseWP cseCert0)
      (cseW_le cseCert0) cseW0_nonneg cseNodes_vocab cse0Packed
  have hn432 : cseCert0.nodes.length = 432 := by decide
  have hlenP : outP.length = 432 := by
    have h := S1Trace.Fold_length (pRuleWith cseLit7P (cseWP cseCert0) cseCert0)
      cseCert0.nodes [] outP hP
    simpa [hn432] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith cseLit7E ⟨cseCert0, (root :: rest).map PJet.toJet⟩ cseCtx0
      (cseStep cseCert0 cseCtx0) (cseStep_sound cseCert0 cseCtx0) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Leaf 1 -/

def cseCert1 : NLICert 6 where
  lo := cseLeaf1Lo
  hi := cseLeaf1Hi
  cq := cseLeaf1Cq
  wq := cseLeaf1Wq
  nodes := cseNodes

theorem cseW1_nonneg : ∀ i, 0 ≤ (cseCert1.wq i).toQ := by
  intro i; fin_cases i <;> norm_num [cseCert1, cseLeaf1Wq, QR.toQ]

noncomputable def cseCtx1 : NLCtx cseCert1 :=
  mkCtx cseCert1
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert1, cseLeaf1Lo, cseLeaf1Cq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert1, cseLeaf1Cq, cseLeaf1Hi])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert1, cseLeaf1Cq, cseLeaf1Lo, cseLeaf1Wq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert1, cseLeaf1Hi, cseLeaf1Cq, cseLeaf1Wq])

theorem cseFoldLen1 : (Fold (evalStep cseCert1) cseNodes []).map List.length = some 432 := by
  decide +kernel

theorem cse1Packed : pCheck cseLit7P (cseWP cseCert1) cseCert1 = true := by
  decide +kernel

theorem cse1Valid :
    ∃ (r : SJet cseCtx1.D cseCtx1.c cseCtx1.wQ) (root : Jet 6),
      ValidA r.f (nliBox cseCert1) (nliData cseCert1 root) := by
  obtain ⟨acc, hF, hlen⟩ := cseDataFold cseCert1 cseFoldLen1
  obtain ⟨r, rs, hfold⟩ := cseSemFold cseCert1 cseCtx1 csePreAll hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck cseLit7P cseLit7E cseLit_guard cseLit_wf cseCert1 (cseWP cseCert1)
      (cseW_le cseCert1) cseW1_nonneg cseNodes_vocab cse1Packed
  have hn432 : cseCert1.nodes.length = 432 := by decide
  have hlenP : outP.length = 432 := by
    have h := S1Trace.Fold_length (pRuleWith cseLit7P (cseWP cseCert1) cseCert1)
      cseCert1.nodes [] outP hP
    simpa [hn432] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith cseLit7E ⟨cseCert1, (root :: rest).map PJet.toJet⟩ cseCtx1
      (cseStep cseCert1 cseCtx1) (cseStep_sound cseCert1 cseCtx1) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Leaf 2 -/

def cseCert2 : NLICert 6 where
  lo := cseLeaf2Lo
  hi := cseLeaf2Hi
  cq := cseLeaf2Cq
  wq := cseLeaf2Wq
  nodes := cseNodes

theorem cseW2_nonneg : ∀ i, 0 ≤ (cseCert2.wq i).toQ := by
  intro i; fin_cases i <;> norm_num [cseCert2, cseLeaf2Wq, QR.toQ]

noncomputable def cseCtx2 : NLCtx cseCert2 :=
  mkCtx cseCert2
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert2, cseLeaf2Lo, cseLeaf2Cq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert2, cseLeaf2Cq, cseLeaf2Hi])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert2, cseLeaf2Cq, cseLeaf2Lo, cseLeaf2Wq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert2, cseLeaf2Hi, cseLeaf2Cq, cseLeaf2Wq])

theorem cseFoldLen2 : (Fold (evalStep cseCert2) cseNodes []).map List.length = some 432 := by
  decide +kernel

theorem cse2Packed : pCheck cseLit7P (cseWP cseCert2) cseCert2 = true := by
  decide +kernel

theorem cse2Valid :
    ∃ (r : SJet cseCtx2.D cseCtx2.c cseCtx2.wQ) (root : Jet 6),
      ValidA r.f (nliBox cseCert2) (nliData cseCert2 root) := by
  obtain ⟨acc, hF, hlen⟩ := cseDataFold cseCert2 cseFoldLen2
  obtain ⟨r, rs, hfold⟩ := cseSemFold cseCert2 cseCtx2 csePreAll hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck cseLit7P cseLit7E cseLit_guard cseLit_wf cseCert2 (cseWP cseCert2)
      (cseW_le cseCert2) cseW2_nonneg cseNodes_vocab cse2Packed
  have hn432 : cseCert2.nodes.length = 432 := by decide
  have hlenP : outP.length = 432 := by
    have h := S1Trace.Fold_length (pRuleWith cseLit7P (cseWP cseCert2) cseCert2)
      cseCert2.nodes [] outP hP
    simpa [hn432] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith cseLit7E ⟨cseCert2, (root :: rest).map PJet.toJet⟩ cseCtx2
      (cseStep cseCert2 cseCtx2) (cseStep_sound cseCert2 cseCtx2) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Leaf 3 -/

def cseCert3 : NLICert 6 where
  lo := cseLeaf3Lo
  hi := cseLeaf3Hi
  cq := cseLeaf3Cq
  wq := cseLeaf3Wq
  nodes := cseNodes

theorem cseW3_nonneg : ∀ i, 0 ≤ (cseCert3.wq i).toQ := by
  intro i; fin_cases i <;> norm_num [cseCert3, cseLeaf3Wq, QR.toQ]

noncomputable def cseCtx3 : NLCtx cseCert3 :=
  mkCtx cseCert3
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert3, cseLeaf3Lo, cseLeaf3Cq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert3, cseLeaf3Cq, cseLeaf3Hi])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert3, cseLeaf3Cq, cseLeaf3Lo, cseLeaf3Wq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert3, cseLeaf3Hi, cseLeaf3Cq, cseLeaf3Wq])

theorem cseFoldLen3 : (Fold (evalStep cseCert3) cseNodes []).map List.length = some 432 := by
  decide +kernel

theorem cse3Packed : pCheck cseLit7P (cseWP cseCert3) cseCert3 = true := by
  decide +kernel

theorem cse3Valid :
    ∃ (r : SJet cseCtx3.D cseCtx3.c cseCtx3.wQ) (root : Jet 6),
      ValidA r.f (nliBox cseCert3) (nliData cseCert3 root) := by
  obtain ⟨acc, hF, hlen⟩ := cseDataFold cseCert3 cseFoldLen3
  obtain ⟨r, rs, hfold⟩ := cseSemFold cseCert3 cseCtx3 csePreAll hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck cseLit7P cseLit7E cseLit_guard cseLit_wf cseCert3 (cseWP cseCert3)
      (cseW_le cseCert3) cseW3_nonneg cseNodes_vocab cse3Packed
  have hn432 : cseCert3.nodes.length = 432 := by decide
  have hlenP : outP.length = 432 := by
    have h := S1Trace.Fold_length (pRuleWith cseLit7P (cseWP cseCert3) cseCert3)
      cseCert3.nodes [] outP hP
    simpa [hn432] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith cseLit7E ⟨cseCert3, (root :: rest).map PJet.toJet⟩ cseCtx3
      (cseStep cseCert3 cseCtx3) (cseStep_sound cseCert3 cseCtx3) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Leaf 4 -/

def cseCert4 : NLICert 6 where
  lo := cseLeaf4Lo
  hi := cseLeaf4Hi
  cq := cseLeaf4Cq
  wq := cseLeaf4Wq
  nodes := cseNodes

theorem cseW4_nonneg : ∀ i, 0 ≤ (cseCert4.wq i).toQ := by
  intro i; fin_cases i <;> norm_num [cseCert4, cseLeaf4Wq, QR.toQ]

noncomputable def cseCtx4 : NLCtx cseCert4 :=
  mkCtx cseCert4
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert4, cseLeaf4Lo, cseLeaf4Cq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert4, cseLeaf4Cq, cseLeaf4Hi])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert4, cseLeaf4Cq, cseLeaf4Lo, cseLeaf4Wq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert4, cseLeaf4Hi, cseLeaf4Cq, cseLeaf4Wq])

theorem cseFoldLen4 : (Fold (evalStep cseCert4) cseNodes []).map List.length = some 432 := by
  decide +kernel

theorem cse4Packed : pCheck cseLit7P (cseWP cseCert4) cseCert4 = true := by
  decide +kernel

theorem cse4Valid :
    ∃ (r : SJet cseCtx4.D cseCtx4.c cseCtx4.wQ) (root : Jet 6),
      ValidA r.f (nliBox cseCert4) (nliData cseCert4 root) := by
  obtain ⟨acc, hF, hlen⟩ := cseDataFold cseCert4 cseFoldLen4
  obtain ⟨r, rs, hfold⟩ := cseSemFold cseCert4 cseCtx4 csePreAll hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck cseLit7P cseLit7E cseLit_guard cseLit_wf cseCert4 (cseWP cseCert4)
      (cseW_le cseCert4) cseW4_nonneg cseNodes_vocab cse4Packed
  have hn432 : cseCert4.nodes.length = 432 := by decide
  have hlenP : outP.length = 432 := by
    have h := S1Trace.Fold_length (pRuleWith cseLit7P (cseWP cseCert4) cseCert4)
      cseCert4.nodes [] outP hP
    simpa [hn432] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith cseLit7E ⟨cseCert4, (root :: rest).map PJet.toJet⟩ cseCtx4
      (cseStep cseCert4 cseCtx4) (cseStep_sound cseCert4 cseCtx4) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Leaf 5 -/

def cseCert5 : NLICert 6 where
  lo := cseLeaf5Lo
  hi := cseLeaf5Hi
  cq := cseLeaf5Cq
  wq := cseLeaf5Wq
  nodes := cseNodes

theorem cseW5_nonneg : ∀ i, 0 ≤ (cseCert5.wq i).toQ := by
  intro i; fin_cases i <;> norm_num [cseCert5, cseLeaf5Wq, QR.toQ]

noncomputable def cseCtx5 : NLCtx cseCert5 :=
  mkCtx cseCert5
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert5, cseLeaf5Lo, cseLeaf5Cq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert5, cseLeaf5Cq, cseLeaf5Hi])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert5, cseLeaf5Cq, cseLeaf5Lo, cseLeaf5Wq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert5, cseLeaf5Hi, cseLeaf5Cq, cseLeaf5Wq])

theorem cseFoldLen5 : (Fold (evalStep cseCert5) cseNodes []).map List.length = some 432 := by
  decide +kernel

theorem cse5Packed : pCheck cseLit7P (cseWP cseCert5) cseCert5 = true := by
  decide +kernel

theorem cse5Valid :
    ∃ (r : SJet cseCtx5.D cseCtx5.c cseCtx5.wQ) (root : Jet 6),
      ValidA r.f (nliBox cseCert5) (nliData cseCert5 root) := by
  obtain ⟨acc, hF, hlen⟩ := cseDataFold cseCert5 cseFoldLen5
  obtain ⟨r, rs, hfold⟩ := cseSemFold cseCert5 cseCtx5 csePreAll hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck cseLit7P cseLit7E cseLit_guard cseLit_wf cseCert5 (cseWP cseCert5)
      (cseW_le cseCert5) cseW5_nonneg cseNodes_vocab cse5Packed
  have hn432 : cseCert5.nodes.length = 432 := by decide
  have hlenP : outP.length = 432 := by
    have h := S1Trace.Fold_length (pRuleWith cseLit7P (cseWP cseCert5) cseCert5)
      cseCert5.nodes [] outP hP
    simpa [hn432] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith cseLit7E ⟨cseCert5, (root :: rest).map PJet.toJet⟩ cseCtx5
      (cseStep cseCert5 cseCtx5) (cseStep_sound cseCert5 cseCtx5) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Leaf 6 -/

def cseCert6 : NLICert 6 where
  lo := cseLeaf6Lo
  hi := cseLeaf6Hi
  cq := cseLeaf6Cq
  wq := cseLeaf6Wq
  nodes := cseNodes

theorem cseW6_nonneg : ∀ i, 0 ≤ (cseCert6.wq i).toQ := by
  intro i; fin_cases i <;> norm_num [cseCert6, cseLeaf6Wq, QR.toQ]

noncomputable def cseCtx6 : NLCtx cseCert6 :=
  mkCtx cseCert6
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert6, cseLeaf6Lo, cseLeaf6Cq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert6, cseLeaf6Cq, cseLeaf6Hi])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert6, cseLeaf6Cq, cseLeaf6Lo, cseLeaf6Wq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert6, cseLeaf6Hi, cseLeaf6Cq, cseLeaf6Wq])

theorem cseFoldLen6 : (Fold (evalStep cseCert6) cseNodes []).map List.length = some 432 := by
  decide +kernel

theorem cse6Packed : pCheck cseLit7P (cseWP cseCert6) cseCert6 = true := by
  decide +kernel

theorem cse6Valid :
    ∃ (r : SJet cseCtx6.D cseCtx6.c cseCtx6.wQ) (root : Jet 6),
      ValidA r.f (nliBox cseCert6) (nliData cseCert6 root) := by
  obtain ⟨acc, hF, hlen⟩ := cseDataFold cseCert6 cseFoldLen6
  obtain ⟨r, rs, hfold⟩ := cseSemFold cseCert6 cseCtx6 csePreAll hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck cseLit7P cseLit7E cseLit_guard cseLit_wf cseCert6 (cseWP cseCert6)
      (cseW_le cseCert6) cseW6_nonneg cseNodes_vocab cse6Packed
  have hn432 : cseCert6.nodes.length = 432 := by decide
  have hlenP : outP.length = 432 := by
    have h := S1Trace.Fold_length (pRuleWith cseLit7P (cseWP cseCert6) cseCert6)
      cseCert6.nodes [] outP hP
    simpa [hn432] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith cseLit7E ⟨cseCert6, (root :: rest).map PJet.toJet⟩ cseCtx6
      (cseStep cseCert6 cseCtx6) (cseStep_sound cseCert6 cseCtx6) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Leaf 7 -/

def cseCert7 : NLICert 6 where
  lo := cseLeaf7Lo
  hi := cseLeaf7Hi
  cq := cseLeaf7Cq
  wq := cseLeaf7Wq
  nodes := cseNodes

theorem cseW7_nonneg : ∀ i, 0 ≤ (cseCert7.wq i).toQ := by
  intro i; fin_cases i <;> norm_num [cseCert7, cseLeaf7Wq, QR.toQ]

noncomputable def cseCtx7 : NLCtx cseCert7 :=
  mkCtx cseCert7
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert7, cseLeaf7Lo, cseLeaf7Cq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert7, cseLeaf7Cq, cseLeaf7Hi])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert7, cseLeaf7Cq, cseLeaf7Lo, cseLeaf7Wq])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, cseCert7, cseLeaf7Hi, cseLeaf7Cq, cseLeaf7Wq])

theorem cseFoldLen7 : (Fold (evalStep cseCert7) cseNodes []).map List.length = some 432 := by
  decide +kernel

theorem cse7Packed : pCheck cseLit7P (cseWP cseCert7) cseCert7 = true := by
  decide +kernel

theorem cse7Valid :
    ∃ (r : SJet cseCtx7.D cseCtx7.c cseCtx7.wQ) (root : Jet 6),
      ValidA r.f (nliBox cseCert7) (nliData cseCert7 root) := by
  obtain ⟨acc, hF, hlen⟩ := cseDataFold cseCert7 cseFoldLen7
  obtain ⟨r, rs, hfold⟩ := cseSemFold cseCert7 cseCtx7 csePreAll hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck cseLit7P cseLit7E cseLit_guard cseLit_wf cseCert7 (cseWP cseCert7)
      (cseW_le cseCert7) cseW7_nonneg cseNodes_vocab cse7Packed
  have hn432 : cseCert7.nodes.length = 432 := by decide
  have hlenP : outP.length = 432 := by
    have h := S1Trace.Fold_length (pRuleWith cseLit7P (cseWP cseCert7) cseCert7)
      cseCert7.nodes [] outP hP
    simpa [hn432] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith cseLit7E ⟨cseCert7, (root :: rest).map PJet.toJet⟩ cseCtx7
      (cseStep cseCert7 cseCtx7) (cseStep_sound cseCert7 cseCtx7) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Axiom audit -/

#print axioms cseLit_guard
#print axioms cseLit_wf
#print axioms a2V_mem
#print axioms twoA1V_mem
#print axioms cseLitSJet_X_1
#print axioms cseLitSJet_X_2
#print axioms cseStep_agree
#print axioms cseStep_sound
#print axioms cseSemFold
#print axioms cse0Valid
#print axioms cse1Valid
#print axioms cse2Valid
#print axioms cse3Valid
#print axioms cse4Valid
#print axioms cse5Valid
#print axioms cse6Valid
#print axioms cse7Valid

end Kepler.Text.TaylorCert.OxCse432
