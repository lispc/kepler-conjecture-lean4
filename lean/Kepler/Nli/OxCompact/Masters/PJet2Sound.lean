/-
Kepler.Nli.OxCompact.Masters.PJet2Sound — Soundness & 2D Terminal Theorem for `PJet2Core`.

Proves:
1. Static-wf `SymK2` terminal positivity at `n = 2`: `pCheckFuseSymK2S_pos_2D`
   (reusing polymorphic `PackedFuseSymK2.pRuleSymK2_sound`, `CoreSound.c_pCheckFuseSymK2S`,
    `NLI6.Sound.stdStep_sound_atanW`, and `CoreSound.mem_qPi2..mem_qGchi1`).
2. Symbolic evaluation `mkOxCorner2DNodes_eval`: `FoldI evalOxFun2I (mkOxCorner2DNodes cfg ...)`
   equals `oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) - evalPoly2D cfg.poly (x 0) (x 1)`.
3. Master one-shot 2D corner theorem `oxCorner2D_gt_poly`:
   `checkCornerRoot2DB = true` + all leaf batches (`checkLeaf2DBatch = true`) + `checkTree2D = true`
   ⇒ `∀ y1 y4 ∈ root, evalPoly2D cfg.poly y1 y4 < oxGenFCfg (cornerOxCfg cfg) (embedY cfg ...)`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.OxCompact.Masters.PJet2Core
import Kepler.Nli.OxCompact.Masters.Bern2DSound
import Kepler.Nli.Engines.OxCompact.ShapeBank

namespace Kepler.Nli.OxCompact.Masters

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dHalf dZeroI dCst QR.toQ toQ_le toQ_lt
  toQ_add toQ_sub toQ_mul toQ_neg toQ_dZero toQ_dHalf)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace (coversJet coversJet_refl s1TagOK s1KidsOK s1TagOKX s1KidsOKX)
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.QitnpeaTerm (packQRup packQRup_le)
open Kepler.Text.QitnpeaAlign (slackN_margin pos_of_slackN_margin)
open Kepler.Nli.Engines.OxCompact
open Kepler.OxIslandBridge

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

/-! ## 1. Landed `n = 2` mirrors of the 6 Ox constants & `pCheckFuseSymK2S_pos_2D` -/

def pCst2L (v : PQI) : PJet 2 :=
  ⟨v, fun _ => ⟨⟨0⟩, ⟨0⟩⟩, fun _ _ => ⟨⟨0⟩, ⟨0⟩⟩⟩

def oxLit7PL2 (nd : NNode 2) : Option (PJet 2) :=
  match nd.a with
  | 0 => some (pCst2L (tPQI pPi2))
  | 1 => some (pCst2L (tPQI pPi4))
  | 2 => some (pCst2L (tPQI p8Mm1))
  | 3 => some (pCst2L (tPQI p4Mm1Pi))
  | 4 => some (pCst2L (tPQI pGchi0))
  | 5 => some (pCst2L (tPQI pGchi1))
  | _ => none

def oxLit7E2 (nd : NNode 2) : Option (Jet 2) :=
  match nd.a with
  | 0 => some (NLI6.dCst (n := 2) qPi2)
  | 1 => some (NLI6.dCst (n := 2) qPi4)
  | 2 => some (NLI6.dCst (n := 2) q8Mm1)
  | 3 => some (NLI6.dCst (n := 2) q4Mm1Pi)
  | 4 => some (NLI6.dCst (n := 2) qGchi0)
  | 5 => some (NLI6.dCst (n := 2) qGchi1)
  | _ => none

theorem c_oxLit7P2 (nd : OxI.NNode 2) :
    (oxLit7P2 nd).map tPJet = oxLit7PL2 (tNNode nd) := by
  unfold oxLit7P2 oxLit7PL2
  simp only [tNNode_a]
  match nd.a with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _ + 6 => rfl

private theorem covers_pCst2L (v : PQI) (q : QI)
    (hv : Kepler.Text.TaylorCert.covers v.toQI (Wt0Jet.roundQI q) = true) :
    coversJet (pCst2L v).toJet (NLI6.dCst (n := 2) q) = true := by
  have h0 : Kepler.Text.TaylorCert.covers (PQI.mk ⟨0⟩ ⟨0⟩).toQI dZeroI = true := by
    decide +kernel
  unfold coversJet
  simp only [pCst2L, PJet.toJet, NLI6.dCst, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨hv, fun i _ => h0⟩, fun i _ j _ => ?_⟩
  split <;> exact h0

private theorem wfP_pCst2L (v : PQI) (hv : v.lo.n ≤ v.hi.n) : wfP (pCst2L v) := by
  have hq : v.lo.toQ ≤ v.hi.toQ := by
    simp only [PInt.toQ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hv) (le_of_lt pS_pos)
  exact ⟨hq, fun _ => le_refl _, fun _ _ => le_refl _⟩

theorem oxLit7_2_guard (nd : NNode 2) (Rp : PJet 2) (h : oxLit7PL2 nd = some Rp) :
    ∃ Re : Jet 2, oxLit7E2 nd = some Re ∧ coversJet Rp.toJet Re = true := by
  unfold oxLit7PL2 at h
  match ha : nd.a with
  | 0 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qPi2, by simp [oxLit7E2, ha], covers_pCst2L (tPQI pPi2) qPi2 (by decide +kernel)⟩
  | 1 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qPi4, by simp [oxLit7E2, ha], covers_pCst2L (tPQI pPi4) qPi4 (by decide +kernel)⟩
  | 2 => simp [ha] at h; subst h; exact ⟨NLI6.dCst q8Mm1, by simp [oxLit7E2, ha], covers_pCst2L (tPQI p8Mm1) q8Mm1 (by decide +kernel)⟩
  | 3 => simp [ha] at h; subst h; exact ⟨NLI6.dCst q4Mm1Pi, by simp [oxLit7E2, ha], covers_pCst2L (tPQI p4Mm1Pi) q4Mm1Pi (by decide +kernel)⟩
  | 4 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qGchi0, by simp [oxLit7E2, ha], covers_pCst2L (tPQI pGchi0) qGchi0 (by decide +kernel)⟩
  | 5 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qGchi1, by simp [oxLit7E2, ha], covers_pCst2L (tPQI pGchi1) qGchi1 (by decide +kernel)⟩
  | _ + 6 => simp [ha] at h

theorem oxLit7_2_wf (nd : NNode 2) (Rp : PJet 2) (h : oxLit7PL2 nd = some Rp) : wfP Rp := by
  unfold oxLit7PL2 at h
  match ha : nd.a with
  | 0 => simp [ha] at h; subst h; exact wfP_pCst2L (tPQI pPi2) (by decide)
  | 1 => simp [ha] at h; subst h; exact wfP_pCst2L (tPQI pPi4) (by decide)
  | 2 => simp [ha] at h; subst h; exact wfP_pCst2L (tPQI p8Mm1) (by decide)
  | 3 => simp [ha] at h; subst h; exact wfP_pCst2L (tPQI p4Mm1Pi) (by decide)
  | 4 => simp [ha] at h; subst h; exact wfP_pCst2L (tPQI pGchi0) (by decide)
  | 5 => simp [ha] at h; subst h; exact wfP_pCst2L (tPQI pGchi1) (by decide)
  | _ + 6 => simp [ha] at h

theorem pRuleSymK2_sound11_2D (cert : NLICert 2) (wp : Fin 2 → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (preP : List (PJet 2)) (hpre : ∀ A ∈ preP, wfP A)
    (nd : NNode 2) {Rp : PJet 2}
    (hR : pRuleSymK2 oxLit7PL2 wp cert preP nd = some Rp)
    (hvocab : nd.op ≤ 7 ∨ nd.op = 11) :
    ∃ Re : Jet 2,
      nliRuleWithX oxLit7E2 cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp := by
  by_cases h11 : nd.op = 11
  · rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h11; subst h11
    unfold pRuleSymK2 at hR
    simp only [↓reduceIte] at hR
    cases hA : idxGetG preP a with
    | none => rw [hA] at hR; cases hR
    | some A =>
      simp only [hA] at hR
      by_cases hOK : pAtanClassOK A.v = true
      · rw [if_pos hOK] at hR
        injection hR with hRp; subst hRp
        have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
        have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
          rw [NLI6.idxGetG_map, hA]; rfl
        have hval : evalStep cert (preP.map PJet.toJet)
            ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ = some (NLI6.dAtanWide cert.wq A.toJet) := by
          simp only [NLI6.evalStep, hA']
        have h7 : ¬ (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode 2).op = 7 := by simp
        have hok : s1TagOKX (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode 2) = true := by
          simp [s1TagOKX]
        exact ⟨NLI6.dAtanWide cert.wq A.toJet,
          by simp only [nliRuleWithX, if_neg h7, if_pos hok, hval],
          coversJet_pAtanNativeJetSX cert.wq wp A hW hw hwfA,
          wfP_pAtanNativeJetSX cert.wq wp A hW hw hwfA⟩
      · rw [if_neg hOK] at hR; cases hR
  · have hle7 : nd.op ≤ 7 := hvocab.resolve_right h11
    have hwfFalse : pWfNeed nd = false := by
      unfold pWfNeed
      match h : nd.op with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
      | n + 8 => omega
    have hvocX : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := by
      by_cases h7 : nd.op = 7
      · exact Or.inr (Or.inl h7)
      · left; unfold s1TagOK
        match h : nd.op with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
        | n + 7 => omega
    have hvocX2 : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := by
      rcases hvocX with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    obtain ⟨Re, hRe2, hcov, hwf⟩ :=
      pRuleSymK2_sound oxLit7PL2 oxLit7E2 oxLit7_2_guard oxLit7_2_wf cert wp hW hw preP hpre nd hR
        (fun h => by rw [hwfFalse] at h; cases h) hvocX2
    have h12 : nd.op ≠ 12 := by omega
    rw [nliRuleWithX2_eq_X oxLit7E2 cert (preP.map PJet.toJet) nd hvocX h12] at hRe2
    exact ⟨Re, hRe2, hcov, hwf⟩

theorem pFuseNodesSymK2SL_sound_2D (cert : NLICert 2) (wp : Fin 2 → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ) :
    ∀ (nodes : List (NNode 2)) (preP out : List (PJet 2)),
      (∀ nd ∈ nodes, nd.op ≤ 7 ∨ nd.op = 11) →
      (∀ A ∈ preP, wfP A) →
      pFuseNodesSymK2SL oxLit7PL2 wp cert nodes preP = some out →
      ∃ zs : List (PJet 2),
        out = zs.reverse ++ preP ∧
        (∀ A ∈ out, wfP A) ∧
        nliCheckTraceWithX oxLit7E2 cert (preP.map PJet.toJet) (nodes.zip (zs.map PJet.toJet)) = true
  | [], preP, out, _, hpre, hout => by
      simp only [pFuseNodesSymK2SL, Option.some.injEq] at hout; subst hout
      exact ⟨[], by simp, hpre, by simp [nliCheckTraceWithX]⟩
  | nd :: rest, preP, out, hvocab, hpre, hout => by
      simp only [pFuseNodesSymK2SL] at hout
      split at hout
      · rename_i hkids
        split at hout
        · rename_i R hR
          have hvocNd : nd.op ≤ 7 ∨ nd.op = 11 := hvocab nd (by simp)
          have hvocX : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := by
            rcases hvocNd with h | h
            · by_cases h7 : nd.op = 7
              · exact Or.inr (Or.inl h7)
              · left; unfold s1TagOK; match hop : nd.op with | 0|1|2|3|4|5|6 => rfl | n+7 => omega
            · exact Or.inr (Or.inr h)
          obtain ⟨Re, hRe, hcov, hwfR⟩ :=
            pRuleSymK2_sound11_2D cert wp hW hw preP hpre nd hR hvocNd
          have hnode : nliCheckNodeWithX oxLit7E2 cert (preP.map PJet.toJet) R.toJet nd = true := by
            unfold nliCheckNodeWithX
            rw [Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · simpa only [List.length_map] using pKidsOK_s1KidsOKX nd preP.length hvocX hkids
            · rw [hRe]; exact hcov
          obtain ⟨zs, hout', hwf, htrace⟩ :=
            pFuseNodesSymK2SL_sound_2D cert wp hW hw rest (R :: preP) out
              (fun m hm => hvocab m (List.mem_cons_of_mem nd hm))
              (fun A hA => by rcases List.mem_cons.mp hA with rfl | hA; exact hwfR; exact hpre A hA)
              hout
          refine ⟨R :: zs, ?_, hwf, ?_⟩
          · rw [hout']; simp [List.reverse_cons, List.append_assoc]
          · simp only [List.map_cons, List.zip_cons_cons, nliCheckTraceWithX, Bool.and_eq_true]
            exact ⟨hnode, htrace⟩
        · cases hout
      · cases hout

theorem pFuseNodesSymK2SL_length_2D (cert : NLICert 2) (wp : Fin 2 → PInt) :
    ∀ (nodes : List (NNode 2)) (pre out : List (PJet 2)),
      pFuseNodesSymK2SL oxLit7PL2 wp cert nodes pre = some out →
      out.length = pre.length + nodes.length
  | [], pre, out, h => by simp only [pFuseNodesSymK2SL, Option.some.injEq] at h; subst h; simp
  | nd :: rest, pre, out, h => by
      simp only [pFuseNodesSymK2SL] at h
      split at h
      · split at h
        · have ih := pFuseNodesSymK2SL_length_2D cert wp rest (_ :: pre) out h
          simp only [List.length_cons] at ih ⊢; omega
        · cases h
      · cases h

/-! ## 2. Pure 2D real-function evaluator & semantic trace soundness -/

noncomputable def evalOxFun2 (prev : List ((Fin 2 → ℝ) → ℝ)) (nd : NNode 2) :
    Option ((Fin 2 → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (nd.p0.toQ : ℝ))
  | 1 => if h : nd.a < 2 then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x + B x) | _, _ => none
  | 3 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x - B x) | _, _ => none
  | 4 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x * B x) | _, _ => none
  | 5 => match idxGetG prev nd.a with
         | some A => some (fun x => (A x)⁻¹) | none => none
  | 6 => match idxGetG prev nd.a with
         | some A => some (fun x => Real.sqrt (A x)) | none => none
  | 7 => match nd.a with
         | 0 => some (fun _ => Real.pi / 2)
         | 1 => some (fun _ => Real.pi / 4)
         | 2 => some (fun _ => 8 * mm1)
         | 3 => some (fun _ => 4 * mm1 / Real.pi)
         | 4 => some (fun _ => gchi0R)
         | 5 => some (fun _ => gchi1R)
         | _ => none
  | 11 => match idxGetG prev nd.a with
          | some A => some (fun x => Real.arctan (A x)) | none => none
  | _ => none

noncomputable def evalOxFun2I (prev : List ((Fin 2 → ℝ) → ℝ)) (nd : OxI.NNode 2) :
    Option ((Fin 2 → ℝ) → ℝ) :=
  evalOxFun2 prev (tNNode nd)

theorem fold_evalOxFun2_map (nodes : List (OxI.NNode 2)) (acc : List ((Fin 2 → ℝ) → ℝ)) :
    Fold evalOxFun2 (nodes.map tNNode) acc = FoldI evalOxFun2I nodes acc := by
  induction nodes generalizing acc with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.map_cons, Fold, FoldI, evalOxFun2I]
    cases evalOxFun2 acc (tNNode nd) with
    | none => rfl
    | some f => exact ih (f :: acc)

private noncomputable def oxSStep2 {cert : NLICert 2} (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 2) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if nd.op = 7 then
    match nd.a with
    | 0 => some (litSJet ctx (Real.pi / 2) qPi2 mem_qPi2)
    | 1 => some (litSJet ctx (Real.pi / 4) qPi4 mem_qPi4)
    | 2 => some (litSJet ctx (8 * mm1) q8Mm1 mem_q8Mm1)
    | 3 => some (litSJet ctx (4 * mm1 / Real.pi) q4Mm1Pi mem_q4Mm1Pi)
    | 4 => some (litSJet ctx gchi0R qGchi0 mem_qGchi0)
    | 5 => some (litSJet ctx gchi1R qGchi1 mem_qGchi1)
    | _ => none
  else stdStep cert ctx prev nd

private theorem sjet_s1encl {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ} {wQ : Fin n → ℚ}
    (S : SJet D cR wQ) : Kepler.Text.TaylorCert.S1Trace.S1Encl D cR wQ S.f S.X where
  diff2 := S.J.diff2c
  v_mem := by rw [← S.ok.v]; exact S.J.v_mem
  g_mem := fun i => by rw [← S.ok.g i]; exact S.J.g_mem i
  e_mem := fun x hx i j hij => by
    have hok := S.ok.e i j
    simp only [eLN, Jet.eL, dif_pos hij] at hok
    rw [← hok]
    exact S.J.e_mem x hx i j hij

private theorem oxSStep2_lit {cert : NLICert 2} (ctx : NLCtx cert)
    {prev : List (SJet ctx.D ctx.c ctx.wQ)} {nd : NNode 2} {R Z : Jet 2}
    (h7 : nd.op = 7) (hlit : oxLit7E2 nd = some R) (hcov : coversJet Z R = true) :
    ∃ S : SJet ctx.D ctx.c ctx.wQ,
      oxSStep2 ctx prev nd = some S ∧
      Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  have hstep : ∀ (v : ℝ) (q : QI) (hm : q.toQI.mem v),
      coversJet Z (dCst (n := 2) q) = true →
      Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ (litSJet ctx v q hm).f Z :=
    fun v q hm hc => Kepler.Text.TaylorCert.S1Trace.S1Encl.mono (sjet_s1encl (litSJet ctx v q hm)) hc
  unfold oxLit7E2 at hlit
  unfold oxSStep2; rw [if_pos h7]
  match ha : nd.a with
  | 0 => simp [ha] at hlit; subst hlit; exact ⟨_, rfl, hstep _ _ _ hcov⟩
  | 1 => simp [ha] at hlit; subst hlit; exact ⟨_, rfl, hstep _ _ _ hcov⟩
  | 2 => simp [ha] at hlit; subst hlit; exact ⟨_, rfl, hstep _ _ _ hcov⟩
  | 3 => simp [ha] at hlit; subst hlit; exact ⟨_, rfl, hstep _ _ _ hcov⟩
  | 4 => simp [ha] at hlit; subst hlit; exact ⟨_, rfl, hstep _ _ _ hcov⟩
  | 5 => simp [ha] at hlit; subst hlit; exact ⟨_, rfl, hstep _ _ _ hcov⟩
  | _ + 6 => simp [ha] at hlit

private theorem oxSStep2_f {cert : NLICert 2} (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 2 → ℝ) → ℝ))
    (nd : NNode 2) (hprev : prev.map (·.f) = prevF)
    (hvoc : nd.op ≤ 7 ∨ nd.op = 11) (S : SJet ctx.D ctx.c ctx.wQ)
    (hS : oxSStep2 ctx prev nd = some S) :
    evalOxFun2 prevF nd = some S.f := by
  subst hprev
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at hvoc
  by_cases h7 : op = 7
  · subst h7; unfold oxSStep2 at hS; simp only [↓reduceIte] at hS
    match a, hS with
    | 0, hS | 1, hS | 2, hS | 3, hS | 4, hS | 5, hS =>
      injection hS with hS; subst hS; rfl
    | _ + 6, hS => cases hS
  · unfold oxSStep2 at hS; rw [if_neg h7] at hS
    have hop : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 11 := by
      rcases hvoc with h | h <;> omega
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [stdStep, Option.some.injEq] at hS; subst hS; simp [evalOxFun2, QR.toQ]
    · simp only [stdStep] at hS; split_ifs at hS with ha
      injection hS with hS; subst hS; simp [evalOxFun2, ha]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalOxFun2, NLI6.idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalOxFun2, NLI6.idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalOxFun2, NLI6.idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalOxFun2, NLI6.idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalOxFun2, NLI6.idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA, Option.some.injEq] at hS; subst hS
                  simp [evalOxFun2, NLI6.idxGetG_map, hA]

private theorem nodeOK_of_evalStep {n : Nat} {cert : NLICert n} {pre : List (Jet n)}
    {nd : NNode n} {R : Jet n} (h : nd.op ≤ 6 ∨ nd.op = 11) (hE : evalStep cert pre nd = some R) :
    nodeOK nd = true := by
  unfold nodeOK
  rcases h with h6 | h11
  · match hop : nd.op with
    | 0 | 2 | 3 | 4 | 5 | 6 => rfl
    | 1 =>
      simp only [evalStep, hop] at hE
      split_ifs at hE with ha
      exact decide_eq_true ha
    | _ + 7 => omega
  · rw [h11]; rfl

theorem semTraceOx2 (cert : NLICert 2) (ctx : NLCtx cert) :
    ∀ (nodes : List (NNode 2)) (hints : List (Jet 2))
      (preS : List (SJet ctx.D ctx.c ctx.wQ))
      (prevF : List ((Fin 2 → ℝ) → ℝ)),
      hints.length = nodes.length →
      preS.map (·.f) = prevF →
      (∀ nd ∈ nodes, nd.op ≤ 7 ∨ nd.op = 11) →
      nliCheckTraceWithX oxLit7E2 cert (preS.map (·.X)) (nodes.zip hints) = true →
      ∃ (out : List (SJet ctx.D ctx.c ctx.wQ)) (outF : List ((Fin 2 → ℝ) → ℝ)),
        out.length = preS.length + nodes.length ∧
        out.map (·.X) = hints.reverse ++ preS.map (·.X) ∧
        out.map (·.f) = outF ∧
        Fold evalOxFun2 nodes prevF = some outF
  | [], [], preS, prevF, _, hprev, _, _ => ⟨preS, prevF, by simp, by simp, hprev, rfl⟩
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen
  | nd :: ns, Z :: zs, preS, prevF, hlen, hprev, hvoc, htr => by
      simp only [List.zip_cons_cons, nliCheckTraceWithX, Bool.and_eq_true] at htr
      obtain ⟨hnode, htail⟩ := htr
      simp only [nliCheckNodeWithX, Bool.and_eq_true] at hnode
      obtain ⟨_hkids, hnode⟩ := hnode
      cases hR : nliRuleWithX oxLit7E2 cert (preS.map (·.X)) nd with
      | none => rw [hR] at hnode; cases hnode
      | some R =>
        rw [hR] at hnode
        have hvocNd : nd.op ≤ 7 ∨ nd.op = 11 := hvoc nd (by simp)
        obtain ⟨S', hS', hS1Z⟩ : ∃ S' : SJet ctx.D ctx.c ctx.wQ,
            oxSStep2 ctx preS nd = some S' ∧
            Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ S'.f Z := by
          by_cases h7 : nd.op = 7
          · have hlit : oxLit7E2 nd = some R := by simpa only [nliRuleWithX, if_pos h7] using hR
            exact oxSStep2_lit ctx h7 hlit hnode
          · have hok_tag : s1TagOKX nd = true := by
              by_cases h : s1TagOKX nd = true
              · exact h
              · rw [nliRuleWithX, if_neg h7, if_neg h] at hR; cases hR
            have hE : evalStep cert (preS.map (·.X)) nd = some R := by
              simpa only [nliRuleWithX, if_neg h7, if_pos hok_tag] using hR
            have hop : nd.op ≤ 6 ∨ nd.op = 11 := by rcases hvocNd with h | h; exact Or.inl (by omega); exact Or.inr h
            have hop3 : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 := by rcases hop with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
            obtain ⟨S', hS', hS'X⟩ := stdStep_sound_atanW cert ctx preS nd R (nodeOK_of_evalStep hop hE) hop3 hE
            have hSox : oxSStep2 ctx preS nd = some S' := by rw [oxSStep2, if_neg h7]; exact hS'
            refine ⟨S', hSox, ?_⟩
            have h1 : Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ S'.f R := by
              rw [← hS'X]; exact sjet_s1encl S'
            exact Kepler.Text.TaylorCert.S1Trace.S1Encl.mono h1 hnode
        have hfev : evalOxFun2 prevF nd = some S'.f := oxSStep2_f ctx preS prevF nd hprev hvocNd S' hS'
        let S : SJet ctx.D ctx.c ctx.wQ := ⟨S'.f, hS1Z.toJetN ctx.hc, Z, hS1Z.jetEqN ctx.hc⟩
        obtain ⟨out, outF, hlenOut, hmapX, hmapF, hfold⟩ :=
          semTraceOx2 cert ctx ns zs (S :: preS) (S'.f :: prevF)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (by simp only [List.map_cons, hprev]; rfl)
            (fun m hm => hvoc m (List.mem_cons_of_mem nd hm))
            (by simpa only [List.map_cons] using htail)
        refine ⟨out, outF, ?_, ?_, hmapF, ?_⟩
        · rw [hlenOut]; simp only [List.length_cons]; omega
        · rw [hmapX, List.map_cons, List.reverse_cons]; simp only [List.append_assoc, List.singleton_append]; rfl
        · simp only [Fold, hfev]; exact hfold

theorem pCheckFuseSymK2S_pos_2D {cert : OxI.NLICert 2} {ctx : NLCtx (tNLICert cert)}
    {wp : Fin 2 → OxI.PInt} {ff : (Fin 2 → ℝ) → ℝ} {fs : List ((Fin 2 → ℝ) → ℝ)}
    (hW : ∀ i, ((tNLICert cert).wq i).toQ ≤ (tWP wp i).toQ)
    (hw : ∀ i, 0 ≤ ((tNLICert cert).wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, nd.op ≤ 7 ∨ nd.op = 11)
    (hfoldF : FoldI evalOxFun2I cert.nodes [] = some (ff :: fs))
    (hcheck : SymK2.pCheckFuseSymK2S oxLit7P2 wp cert = true) :
    ∀ x ∈ ctx.D, 0 < ff x := by
  have h12 : ∀ nd ∈ cert.nodes, nd.op ≠ 12 := fun nd hnd => by
    rcases hvocab nd hnd with h | h <;> omega
  have hchkL : pCheckFuseSymK2SL oxLit7PL2 (tWP wp) (tNLICert cert) = true := by
    rwa [← c_pCheckFuseSymK2S oxLit7P2 oxLit7PL2 c_oxLit7P2 wp cert h12]
  have hvocL : ∀ nd ∈ (tNLICert cert).nodes, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro nd hnd; obtain ⟨nd0, hnd0, rfl⟩ := List.mem_map.mp hnd; exact hvocab nd0 hnd0
  have hfoldL : Fold evalOxFun2 (tNLICert cert).nodes [] = some (ff :: fs) := by
    rw [tNLICert_nodes, fold_evalOxFun2_map]; exact hfoldF
  unfold pCheckFuseSymK2SL at hchkL
  generalize hwalk : pFuseNodesSymK2SL oxLit7PL2 (tWP wp) (tNLICert cert) (tNLICert cert).nodes [] = acc at hchkL
  cases acc with
  | none => simp at hchkL
  | some l =>
    cases l with
    | nil => simp at hchkL
    | cons root rest =>
      simp only [] at hchkL
      obtain ⟨zs, hout, hwf, htrace⟩ :=
        pFuseNodesSymK2SL_sound_2D (tNLICert cert) (tWP wp) hW hw (tNLICert cert).nodes [] (root :: rest)
          hvocL (fun _ h => by simp at h) hwalk
      have hlen : (root :: rest).length = (tNLICert cert).nodes.length := by
        simpa using pFuseNodesSymK2SL_length_2D (tNLICert cert) (tWP wp) (tNLICert cert).nodes [] (root :: rest) hwalk
      have hlenZs : (zs.map PJet.toJet).length = (tNLICert cert).nodes.length := by
        have h1 : (root :: rest).length = zs.length := by rw [hout]; simp
        simp [← h1, hlen]
      have hslack : dSlackOk (tNLICert cert).wq root.toJet = true :=
        pSlackOk_sound (tNLICert cert).wq (tWP wp) root hW hw (hwf root (by simp)) hchkL
      obtain ⟨out, outF, hlenOut, hmapX, hmapF, hfoldEv⟩ :=
        semTraceOx2 (tNLICert cert) ctx (tNLICert cert).nodes (zs.map PJet.toJet) [] [] hlenZs rfl hvocL htrace
      cases out with
      | nil => simp only [List.length_nil, Nat.zero_add] at hlenOut; simp only [List.length_cons] at hlen; omega
      | cons Sroot restS =>
        have hSrootX : Sroot.X = root.toJet := by
          have h := hmapX
          simp only [List.map_cons, List.map_nil, List.append_nil] at h
          have hz : zs.reverse = root :: rest := by simpa using hout.symm
          rw [← List.map_reverse, hz, List.map_cons] at h
          exact (List.cons.inj h).1
        have hS1 : Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ Sroot.f root.toJet := by
          rw [← hSrootX]; exact sjet_s1encl Sroot
        let J : HOL2JetN ctx.D ctx.c ctx.wQ Sroot.f := hS1.toJetN ctx.hc
        have hsl : (0 : ℝ) < slackN J :=
          slack_of_checkN (J := J) (X := root.toJet) (w := (tNLICert cert).wq)
            (hS1.jetEqN ctx.hc) (fun i => ctx.hW i) hslack
        have hposall := pos_of_slackN J ctx.hconv ctx.hw hsl
        have hff : Sroot.f = ff := by
          rw [hfoldL, Option.some.injEq] at hfoldEv
          rw [← hfoldEv, List.map_cons] at hmapF
          exact (List.cons.inj hmapF).1
        intro x hx; rw [← hff]; exact hposall x hx

/-! ## 3. Embedding `Fin 2 → ℝ` into `Fin 6 → ℝ` & `mkOxCorner2DNodes_eval` -/

noncomputable def embedY (cfg : Poly2DCfg) (x : Fin 2 → ℝ) : Fin 6 → ℝ :=
  vec6 (x 0) (qrToQ cfg.w2 : ℝ) (qrToQ cfg.w3 : ℝ) (x 1) (qrToQ cfg.w5 : ℝ) (qrToQ cfg.w6 : ℝ)

def box2Mem (b : CBox2) (x : Fin 2 → ℝ) : Prop :=
  ∀ i : Fin 2, (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ)

theorem embedY_mem_box6 {cfg : Poly2DCfg} {b : CBox2} {x : Fin 2 → ℝ} (hx : box2Mem b x) :
    (tBox (embedCornerBox6 cfg b)).mem (embedY cfg x) := by
  intro i
  fin_cases i
  · exact hx 0
  · simp [tBox, embedCornerBox6, embedY, vec6, qrToQ]
  · simp [tBox, embedCornerBox6, embedY, vec6, qrToQ]
  · exact hx 1
  · simp [tBox, embedCornerBox6, embedY, vec6, qrToQ]
  · simp [tBox, embedCornerBox6, embedY, vec6, qrToQ]

/-- Pullback of a 6D real function along `embedY cfg`. -/
private noncomputable def pullY (cfg : Poly2DCfg) (f : (Fin 6 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun x => f (embedY cfg x)

/-- Map an `NNode 6` with NO `op = 1` variable nodes to an `NNode 2` with identical fields. -/
private def castNoVar6To2 (nd : OxI.NNode 6) : OxI.NNode 2 :=
  ⟨nd.op, nd.a, nd.b, nd.p0, nd.p1, nd.p2, nd.p3, nd.n0, nd.n1, OxI.dZeroJet 2⟩

private theorem evalOxFun2I_cast (cfg : Poly2DCfg) (acc6 : List ((Fin 6 → ℝ) → ℝ))
    (nd : OxI.NNode 6) (hno1 : nd.op ≠ 1) :
    evalOxFun2I (acc6.map (pullY cfg)) (castNoVar6To2 nd) =
      (evalOxFunI acc6 nd).map (pullY cfg) := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at hno1
  unfold evalOxFun2I evalOxFun2 evalOxFunI evalOxFun castNoVar6To2
  simp only [tNNode]
  match op with
  | 0 => rfl
  | 1 => exact absurd rfl hno1
  | 2 =>
    rw [NLI6.idxGetG_map, NLI6.idxGetG_map]
    cases idxGetG acc6 a <;> cases idxGetG acc6 b <;> rfl
  | 3 =>
    rw [NLI6.idxGetG_map, NLI6.idxGetG_map]
    cases idxGetG acc6 a <;> cases idxGetG acc6 b <;> rfl
  | 4 =>
    rw [NLI6.idxGetG_map, NLI6.idxGetG_map]
    cases idxGetG acc6 a <;> cases idxGetG acc6 b <;> rfl
  | 5 =>
    rw [NLI6.idxGetG_map]
    cases idxGetG acc6 a <;> rfl
  | 6 =>
    rw [NLI6.idxGetG_map]
    cases idxGetG acc6 a <;> rfl
  | 7 =>
    match a with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => rfl
  | 8 | 9 | 10 => rfl
  | 11 =>
    rw [NLI6.idxGetG_map]
    cases idxGetG acc6 a <;> rfl
  | _ + 12 => rfl

private theorem fold_castNoVar (cfg : Poly2DCfg) :
    ∀ (nodes : List (OxI.NNode 6)) (acc6 : List ((Fin 6 → ℝ) → ℝ)),
      (∀ nd ∈ nodes, nd.op ≠ 1) →
      FoldI evalOxFun2I (nodes.map castNoVar6To2) (acc6.map (pullY cfg)) =
        (FoldI evalOxFunI nodes acc6).map (List.map (pullY cfg))
  | [], _, _ => rfl
  | nd :: rest, acc6, hno1 => by
      simp only [List.map_cons, FoldI]
      rw [evalOxFun2I_cast cfg acc6 nd (hno1 nd (by simp))]
      cases evalOxFunI acc6 nd with
      | none => rfl
      | some f =>
        simp only [Option.map_some]
        simpa only [List.map_cons] using
          fold_castNoVar cfg rest (f :: acc6) (fun m hm => hno1 m (List.mem_cons_of_mem nd hm))

private theorem fold_prelude2D_eq (cfg : Poly2DCfg) (s0 s1 s2 s3 : OxI.QR) :
    ∃ acc0 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI (preludeNodes s0 s1 s2 s3) [] = some acc0 ∧
      FoldI evalOxFun2I (prelude2DNodes cfg.w2 cfg.w3 cfg.w5 cfg.w6 s0 s1 s2 s3) [] =
        some (acc0.map (pullY cfg)) ∧
      acc0.length = 50 ∧ PreludeInv acc0 := by
  obtain ⟨acc0, hf0, hl0, hp0⟩ := fold_prelude s0 s1 s2 s3
  -- Split preludeNodes into first 6 variable nodes + remaining 44 op≠1 nodes!
  let head6_6 : List (OxI.NNode 6) :=
    [mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0]
  let head6_2 : List (OxI.NNode 2) :=
    [mk2_2 1 0 0, mkc_2 cfg.w2, mkc_2 cfg.w3, mk2_2 1 1 0, mkc_2 cfg.w5, mkc_2 cfg.w6]
  let tail44 : List (OxI.NNode 6) := (preludeNodes s0 s1 s2 s3).drop 6
  have hpre6 : preludeNodes s0 s1 s2 s3 = head6_6 ++ tail44 := rfl
  have hpre2 : prelude2DNodes cfg.w2 cfg.w3 cfg.w5 cfg.w6 s0 s1 s2 s3 =
      head6_2 ++ tail44.map castNoVar6To2 := rfl
  have hno1 : ∀ nd ∈ tail44, nd.op ≠ 1 := by
    intro nd hnd
    dsimp only [tail44, preludeNodes, List.drop] at hnd
    simp [mk2, mkc, mks, mk7] at hnd
    rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hf_h6 : FoldI evalOxFunI head6_6 [] =
      some [fun x : Fin 6 → ℝ => x 5, fun x => x 4, fun x => x 3,
            fun x => x 2, fun x => x 1, fun x => x 0] := rfl
  have hf_h2 : FoldI evalOxFun2I head6_2 [] =
      some ([fun x : Fin 6 → ℝ => x 5, fun x => x 4, fun x => x 3,
             fun x => x 2, fun x => x 1, fun x => x 0].map (pullY cfg)) := by
    rfl
  rw [hpre6, fold_append, hf_h6, Option.bind_some] at hf0
  refine ⟨acc0, by rw [hpre6, fold_append, hf_h6, Option.bind_some]; exact hf0, ?_, hl0, hp0⟩
  rw [hpre2, fold_append, hf_h2, Option.bind_some, fold_castNoVar cfg tail44 _ hno1, hf0]
  rfl

private theorem dih2DNodes_eq_map (k : Nat) (shifted : Bool) (base : Nat) :
    dih2DNodes k shifted base = (dihNodes k shifted base).map castNoVar6To2 := by
  unfold dih2DNodes dihNodes
  cases shifted <;> rfl

private theorem dihAcc2DBlock_eq_map (isLin isZeroAxis : Bool) (k negGIdx bIdx accIdx di curBase : Nat) :
    dihAcc2DBlock isLin isZeroAxis k negGIdx bIdx accIdx di curBase =
      (dihAccBlock isLin isZeroAxis k negGIdx bIdx accIdx di curBase).map castNoVar6To2 := by
  unfold dihAcc2DBlock dihAccBlock
  cases isLin <;> cases isZeroAxis <;> rfl

private theorem fold_polyTermNodes (c : OxI.QR) (monIdx accIdx : Nat)
    (monF accF : (Fin 2 → ℝ) → ℝ) (acc : List ((Fin 2 → ℝ) → ℝ))
    (hmon : idxGetG acc monIdx = some monF) (hacc : idxGetG acc accIdx = some accF)
    (hlt_m : monIdx < acc.length) (hlt_a : accIdx < acc.length) :
    let res := polyTermNodes c monIdx accIdx acc.length
    ∃ (more : List ((Fin 2 → ℝ) → ℝ)) (f_out : (Fin 2 → ℝ) → ℝ),
      FoldI evalOxFun2I res.1 acc = some (more ++ acc) ∧
      more.length = res.1.length ∧
      res.2 < (more ++ acc).length ∧
      idxGetG (more ++ acc) res.2 = some f_out ∧
      (∀ x, f_out x = accF x + monF x * (qrToQ c : ℝ)) := by
  dsimp only [polyTermNodes]
  by_cases hc0 : (c.n == 0) = true
  · simp only [hc0, ↓reduceIte]
    have hcn : c.n = 0 := by simpa using hc0
    have hq0 : (qrToQ c : ℝ) = 0 := by rw [qrToQ_eq_div, hcn]; simp
    refine ⟨[], accF, rfl, rfl, hlt_a, hacc, fun x => by rw [hq0]; ring⟩
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
    let fc : (Fin 2 → ℝ) → ℝ := fun _ => (qrToQ c : ℝ)
    let fmul : (Fin 2 → ℝ) → ℝ := fun x => monF x * fc x
    let fadd : (Fin 2 → ℝ) → ℝ := fun x => accF x + fmul x
    have s0 : evalOxFun2I acc (mkc_2 c) = some fc := rfl
    have s1 : evalOxFun2I (fc :: acc) (mk2_2 4 monIdx acc.length) = some fmul := by
      dsimp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]
      rw [idxGetG_cons_old fc acc monIdx hlt_m, hmon, idxGetG_cons_top fc acc]; rfl
    have s2 : evalOxFun2I (fmul :: fc :: acc) (mk2_2 2 accIdx (acc.length + 1)) = some fadd := by
      dsimp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]
      have ha1 : idxGetG (fmul :: fc :: acc) accIdx = some accF := by
        rw [idxGetG_cons_old fmul (fc :: acc) accIdx (by simp; omega),
            idxGetG_cons_old fc acc accIdx hlt_a, hacc]
      have ha2 : idxGetG (fmul :: fc :: acc) (acc.length + 1) = some fmul := by
        simpa [List.length_cons] using idxGetG_cons_top fmul (fc :: acc)
      rw [ha1, ha2]; rfl
    refine ⟨[fadd, fmul, fc], fadd, fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl)),
      rfl, by simp, ?_, fun x => rfl⟩
    have htop : idxGetG (fadd :: (fmul :: fc :: acc)) (fmul :: fc :: acc).length = some fadd :=
      idxGetG_cons_top fadd (fmul :: fc :: acc)
    simpa [List.length_cons, Nat.add_assoc] using htop

private theorem fold_polyTermsNodes :
    ∀ (terms : List (OxI.QR × Nat)) (accIdx : Nat) (fAcc : (Fin 2 → ℝ) → ℝ)
      (acc : List ((Fin 2 → ℝ) → ℝ))
      (mons : List ((Fin 2 → ℝ) → ℝ)),
      terms.length = mons.length →
      idxGetG acc accIdx = some fAcc →
      accIdx < acc.length →
      (∀ (k : Nat) (h1 : k < terms.length) (h2 : k < mons.length),
        terms[k].2 < acc.length ∧ idxGetG acc terms[k].2 = some mons[k]) →
      ∃ (more : List ((Fin 2 → ℝ) → ℝ)) (fOut : (Fin 2 → ℝ) → ℝ),
        FoldI evalOxFun2I (polyTermsNodes terms accIdx acc.length).1 acc = some (more ++ acc) ∧
        more.length = (polyTermsNodes terms accIdx acc.length).1.length ∧
        (polyTermsNodes terms accIdx acc.length).2 < (more ++ acc).length ∧
        idxGetG (more ++ acc) (polyTermsNodes terms accIdx acc.length).2 = some fOut ∧
        (∀ x, fOut x = fAcc x + ((terms.zip mons).foldl (fun s p => s + p.2 x * (qrToQ p.1.1 : ℝ)) 0))
  | [], accIdx, fAcc, acc, [], _, hacc, hacc_lt, _ =>
      ⟨[], fAcc, rfl, rfl, hacc_lt, hacc, fun x => by simp⟩
  | (c, m) :: rest, accIdx, fAcc, acc, fm :: mrest, hlen, hacc, hacc_lt, hmons => by
      have hm0 := hmons 0 (by simp) (by simp)
      obtain ⟨m1, f1, hft1, hlm1, ha1_lt, ha1_get, hf1_eq⟩ :=
        fold_polyTermNodes c m accIdx fm fAcc acc hm0.2 hacc hm0.1 hacc_lt
      set acc1 := m1 ++ acc
      set a1 := (polyTermNodes c m accIdx acc.length).2
      have hlen1 : acc1.length = acc.length + (polyTermNodes c m accIdx acc.length).1.length := by
        simp [acc1, hlm1]; omega
      have hmons1 : ∀ (k : Nat) (h1 : k < rest.length) (h2 : k < mrest.length),
          rest[k].2 < acc1.length ∧ idxGetG acc1 rest[k].2 = some mrest[k] := by
        intro k h1 h2
        have hk := hmons (k + 1) (by simp; omega) (by simp; omega)
        simp only [List.getElem_cons_succ] at hk
        refine ⟨by simp [acc1]; omega, ?_⟩
        rw [show acc1 = m1 ++ acc from rfl, idxGetG_append m1 acc _ hk.1]
        exact hk.2
      obtain ⟨m2, fOut, hft2, hlm2, ha2_lt, ha2_get, hf2_eq⟩ :=
        fold_polyTermsNodes rest a1 f1 acc1 mrest (by simp at hlen; exact hlen) ha1_get ha1_lt hmons1
      refine ⟨m2 ++ m1, fOut, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [polyTermsNodes]
        rw [← hlen1]
        have hch := fold_append_chain hft1 hft2
        simpa [acc1, List.append_assoc] using hch
      · simp only [polyTermsNodes, List.length_append, hlm2, hlm1, ← hlen1, a1]; omega
      · simp only [polyTermsNodes, ← hlen1]
        simpa [acc1, List.append_assoc] using ha2_lt
      · simp only [polyTermsNodes, ← hlen1]
        simpa [acc1, List.append_assoc] using ha2_get
      · intro x
        rw [hf2_eq x, hf1_eq x]
        have hfold_shift : ∀ (l : List ((OxI.QR × Nat) × ((Fin 2 → ℝ) → ℝ))) (s0 : ℝ),
            l.foldl (fun s p => s + p.2 x * (qrToQ p.1.1 : ℝ)) s0 =
              s0 + l.foldl (fun s p => s + p.2 x * (qrToQ p.1.1 : ℝ)) 0 := by
          intro l; induction l with
          | nil => intro s0; simp
          | cons hd tl ih =>
            intro s0; simp only [List.foldl_cons, zero_add]
            rw [ih, ih (hd.2 x * (qrToQ hd.1.1 : ℝ))]; ring
        simp only [List.zip_cons_cons, List.foldl_cons, zero_add]
        rw [hfold_shift (rest.zip mrest) (fm x * (qrToQ c : ℝ))]; ring
  | [], _, _, _, _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, _, _, _, [], hlen, _, _, _ => by simp at hlen

private theorem fold_poly2DSubTail (p : Poly2D) (accOx : Nat)
    (fOx : (Fin 2 → ℝ) → ℝ) (acc : List ((Fin 2 → ℝ) → ℝ))
    (hlen : 50 ≤ acc.length) (haccOx_lt : accOx < acc.length)
    (hy0 : idxGetG acc 0 = some (fun x => x 0))
    (hy3 : idxGetG acc 3 = some (fun x => x 1))
    (hox : idxGetG acc accOx = some fOx) :
    ∃ (f : (Fin 2 → ℝ) → ℝ) (rest : List ((Fin 2 → ℝ) → ℝ)),
      FoldI evalOxFun2I (poly2DSubTail p accOx acc.length) acc = some (f :: rest) ∧
      (∀ x, f x = fOx x - evalPoly2D p (x 0) (x 1)) := by
  unfold poly2DSubTail
  set B := acc.length
  let fm1    : (Fin 2 → ℝ) → ℝ := fun _ => (qrToQ p.m1 : ℝ)
  let fu1    : (Fin 2 → ℝ) → ℝ := fun x => x 0 - fm1 x
  let fm4    : (Fin 2 → ℝ) → ℝ := fun _ => (qrToQ p.m4 : ℝ)
  let fu4    : (Fin 2 → ℝ) → ℝ := fun x => x 1 - fm4 x
  let fu1_2  : (Fin 2 → ℝ) → ℝ := fun x => fu1 x * fu1 x
  let fu1u4  : (Fin 2 → ℝ) → ℝ := fun x => fu1 x * fu4 x
  let fu4_2  : (Fin 2 → ℝ) → ℝ := fun x => fu4 x * fu4 x
  let fu1_3  : (Fin 2 → ℝ) → ℝ := fun x => fu1_2 x * fu1 x
  let fu12u4 : (Fin 2 → ℝ) → ℝ := fun x => fu1_2 x * fu4 x
  let fu1u42 : (Fin 2 → ℝ) → ℝ := fun x => fu1 x * fu4_2 x
  let fu4_3  : (Fin 2 → ℝ) → ℝ := fun x => fu4_2 x * fu4 x
  let fu1_4  : (Fin 2 → ℝ) → ℝ := fun x => fu1_3 x * fu1 x
  let fu13u4 : (Fin 2 → ℝ) → ℝ := fun x => fu1_3 x * fu4 x
  let fu12u42 : (Fin 2 → ℝ) → ℝ := fun x => fu1_2 x * fu4_2 x
  let fu1u43 : (Fin 2 → ℝ) → ℝ := fun x => fu1 x * fu4_3 x
  let fu4_4  : (Fin 2 → ℝ) → ℝ := fun x => fu4_3 x * fu4 x
  let fu1_5  : (Fin 2 → ℝ) → ℝ := fun x => fu1_4 x * fu1 x
  let fu14u4 : (Fin 2 → ℝ) → ℝ := fun x => fu1_4 x * fu4 x
  let fu13u42 : (Fin 2 → ℝ) → ℝ := fun x => fu1_3 x * fu4_2 x
  let fu12u43 : (Fin 2 → ℝ) → ℝ := fun x => fu1_2 x * fu4_3 x
  let fu1u44 : (Fin 2 → ℝ) → ℝ := fun x => fu1 x * fu4_4 x
  let fu4_5  : (Fin 2 → ℝ) → ℝ := fun x => fu4_4 x * fu4 x
  let fc00   : (Fin 2 → ℝ) → ℝ := fun _ => (qrToQ p.c00 : ℝ)
  let setupList : List ((Fin 2 → ℝ) → ℝ) :=
    [fc00, fu4_5, fu1u44, fu12u43, fu13u42, fu14u4, fu1_5,
     fu4_4, fu1u43, fu12u42, fu13u4, fu1_4,
     fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1]
  let setupAcc : List ((Fin 2 → ℝ) → ℝ) := setupList ++ acc
  have stepAt : ∀ (l : List ((Fin 2 → ℝ) → ℝ)) (k : Nat), k < l.length →
      idxGetG (l ++ acc) (acc.length + k) = idxGetG l k := by
    intro l k hk
    unfold idxGetG
    have hsub : (l ++ acc).length - 1 - (acc.length + k) = l.length - 1 - k := by simp; omega
    rw [hsub]; clear hsub
    have hnth : ∀ (l : List ((Fin 2 → ℝ) → ℝ)) (m : Nat), m < l.length →
        nthOptG (l ++ acc) m = nthOptG l m := by
      intro l; induction l with
      | nil => intro m hm; simp at hm
      | cons a as ih =>
        intro m hm; cases m with
        | zero => rfl
        | succ m' => exact ih m' (by simp at hm; omega)
    exact hnth l (l.length - 1 - k) (by omega)
  have hsetup : FoldI evalOxFun2I
      [mkc_2 p.m1, mk2_2 3 0 B, mkc_2 p.m4, mk2_2 3 3 (B + 2),
       mk2_2 4 (B + 1) (B + 1), mk2_2 4 (B + 1) (B + 3), mk2_2 4 (B + 3) (B + 3),
       mk2_2 4 (B + 4) (B + 1), mk2_2 4 (B + 4) (B + 3), mk2_2 4 (B + 1) (B + 6),
       mk2_2 4 (B + 6) (B + 3),
       mk2_2 4 (B + 7) (B + 1), mk2_2 4 (B + 7) (B + 3), mk2_2 4 (B + 4) (B + 6),
       mk2_2 4 (B + 1) (B + 10), mk2_2 4 (B + 10) (B + 3),
       mk2_2 4 (B + 11) (B + 1), mk2_2 4 (B + 11) (B + 3), mk2_2 4 (B + 7) (B + 6),
       mk2_2 4 (B + 4) (B + 10), mk2_2 4 (B + 1) (B + 15), mk2_2 4 (B + 15) (B + 3),
       mkc_2 p.c00] acc = some setupAcc := by
    have s0 : evalOxFun2I acc (mkc_2 p.m1) = some fm1 := rfl
    have s1 : evalOxFun2I (fm1 :: acc) (mk2_2 3 0 B) = some fu1 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]
      rw [idxGetG_cons_old _ _ 0 (by omega), hy0, idxGetG_cons_top]
    have s2 : evalOxFun2I (fu1 :: fm1 :: acc) (mkc_2 p.m4) = some fm4 := rfl
    have s3 : evalOxFun2I (fm4 :: fu1 :: fm1 :: acc) (mk2_2 3 3 (B + 2)) = some fu4 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]
      rw [show fm4 :: fu1 :: fm1 :: acc = [fm4, fu1, fm1] ++ acc from rfl,
          idxGetG_append [fm4, fu1, fm1] acc 3 (by omega), hy3,
          stepAt [fm4, fu1, fm1] 2 (by simp)]; rfl
    have s4 : evalOxFun2I ([fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 1) (B + 1)) = some fu1_2 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 1 (by simp)]; rfl
    have s5 : evalOxFun2I ([fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 1) (B + 3)) = some fu1u4 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 1 (by simp), stepAt _ 3 (by simp)]; rfl
    have s6 : evalOxFun2I ([fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 3) (B + 3)) = some fu4_2 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 3 (by simp)]; rfl
    have s7 : evalOxFun2I ([fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 4) (B + 1)) = some fu1_3 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 4 (by simp), stepAt _ 1 (by simp)]; rfl
    have s8 : evalOxFun2I ([fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 4) (B + 3)) = some fu12u4 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 4 (by simp), stepAt _ 3 (by simp)]; rfl
    have s9 : evalOxFun2I ([fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 1) (B + 6)) = some fu1u42 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 1 (by simp), stepAt _ 6 (by simp)]; rfl
    have s10 : evalOxFun2I ([fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 6) (B + 3)) = some fu4_3 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 6 (by simp), stepAt _ 3 (by simp)]; rfl
    have s11 : evalOxFun2I ([fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 7) (B + 1)) = some fu1_4 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 7 (by simp), stepAt _ 1 (by simp)]; rfl
    have s12 : evalOxFun2I ([fu1_4, fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 7) (B + 3)) = some fu13u4 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 7 (by simp), stepAt _ 3 (by simp)]; rfl
    have s13 : evalOxFun2I ([fu13u4, fu1_4, fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 4) (B + 6)) = some fu12u42 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 4 (by simp), stepAt _ 6 (by simp)]; rfl
    have s14 : evalOxFun2I ([fu12u42, fu13u4, fu1_4, fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 1) (B + 10)) = some fu1u43 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 1 (by simp), stepAt _ 10 (by simp)]; rfl
    have s15 : evalOxFun2I ([fu1u43, fu12u42, fu13u4, fu1_4, fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 10) (B + 3)) = some fu4_4 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 10 (by simp), stepAt _ 3 (by simp)]; rfl
    have s16 : evalOxFun2I ([fu4_4, fu1u43, fu12u42, fu13u4, fu1_4, fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 11) (B + 1)) = some fu1_5 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 11 (by simp), stepAt _ 1 (by simp)]; rfl
    have s17 : evalOxFun2I ([fu1_5, fu4_4, fu1u43, fu12u42, fu13u4, fu1_4, fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 11) (B + 3)) = some fu14u4 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 11 (by simp), stepAt _ 3 (by simp)]; rfl
    have s18 : evalOxFun2I ([fu14u4, fu1_5, fu4_4, fu1u43, fu12u42, fu13u4, fu1_4, fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 7) (B + 6)) = some fu13u42 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 7 (by simp), stepAt _ 6 (by simp)]; rfl
    have s19 : evalOxFun2I ([fu13u42, fu14u4, fu1_5, fu4_4, fu1u43, fu12u42, fu13u4, fu1_4, fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 4) (B + 10)) = some fu12u43 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 4 (by simp), stepAt _ 10 (by simp)]; rfl
    have s20 : evalOxFun2I ([fu12u43, fu13u42, fu14u4, fu1_5, fu4_4, fu1u43, fu12u42, fu13u4, fu1_4, fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 1) (B + 15)) = some fu1u44 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 1 (by simp), stepAt _ 15 (by simp)]; rfl
    have s21 : evalOxFun2I ([fu1u44, fu12u43, fu13u42, fu14u4, fu1_5, fu4_4, fu1u43, fu12u42, fu13u4, fu1_4, fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mk2_2 4 (B + 15) (B + 3)) = some fu4_5 := by
      simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [stepAt _ 15 (by simp), stepAt _ 3 (by simp)]; rfl
    have s22 : evalOxFun2I ([fu4_5, fu1u44, fu12u43, fu13u42, fu14u4, fu1_5, fu4_4, fu1u43, fu12u42, fu13u4, fu1_4, fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1] ++ acc) (mkc_2 p.c00) = some fc00 := rfl
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
      (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7
      (fold_cons_eq s8 (fold_cons_eq s9 (fold_cons_eq s10 (fold_cons_eq s11
      (fold_cons_eq s12 (fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15
      (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19
      (fold_cons_eq s20 (fold_cons_eq s21 (fold_cons_eq s22 rfl))))))))))))))))))))))
  have hlenS : setupAcc.length = B + 23 := by simp [setupAcc, setupList, B]
  have getS : ∀ (k : Nat) (hk : k < 23), idxGetG setupAcc (B + k) = idxGetG setupList k := by
    intro k hk; exact stepAt setupList k (by simpa [setupList] using hk)
  have hoxS : idxGetG setupAcc accOx = some fOx := by
    rw [show setupAcc = setupList ++ acc from rfl, idxGetG_append _ acc accOx haccOx_lt]; exact hox
  let terms : List (OxI.QR × Nat) := [
    (p.c10, B+1),  (p.c01, B+3),
    (p.c20, B+4),  (p.c11, B+5),  (p.c02, B+6),
    (p.c30, B+7),  (p.c21, B+8),  (p.c12, B+9),  (p.c03, B+10),
    (p.c40, B+11), (p.c31, B+12), (p.c22, B+13), (p.c13, B+14), (p.c04, B+15),
    (p.c50, B+16), (p.c41, B+17), (p.c32, B+18), (p.c23, B+19), (p.c14, B+20), (p.c05, B+21)
  ]
  let mons : List ((Fin 2 → ℝ) → ℝ) := [
    fu1, fu4,
    fu1_2, fu1u4, fu4_2,
    fu1_3, fu12u4, fu1u42, fu4_3,
    fu1_4, fu13u4, fu12u42, fu1u43, fu4_4,
    fu1_5, fu14u4, fu13u42, fu12u43, fu1u44, fu4_5
  ]
  have hmons : ∀ (k : Nat) (h1 : k < terms.length) (h2 : k < mons.length),
      terms[k].2 < setupAcc.length ∧ idxGetG setupAcc terms[k].2 = some mons[k] := by
    intro k h1 _
    simp only [terms, List.length_cons, List.length_nil] at h1
    interval_cases k <;> simp only [terms, mons, List.getElem_cons_zero, List.getElem_cons_succ] <;>
      first | exact ⟨by omega, getS 1 (by decide)⟩ | exact ⟨by omega, getS 3 (by decide)⟩ |
              exact ⟨by omega, getS 4 (by decide)⟩ | exact ⟨by omega, getS 5 (by decide)⟩ |
              exact ⟨by omega, getS 6 (by decide)⟩ | exact ⟨by omega, getS 7 (by decide)⟩ |
              exact ⟨by omega, getS 8 (by decide)⟩ | exact ⟨by omega, getS 9 (by decide)⟩ |
              exact ⟨by omega, getS 10 (by decide)⟩ | exact ⟨by omega, getS 11 (by decide)⟩ |
              exact ⟨by omega, getS 12 (by decide)⟩ | exact ⟨by omega, getS 13 (by decide)⟩ |
              exact ⟨by omega, getS 14 (by decide)⟩ | exact ⟨by omega, getS 15 (by decide)⟩ |
              exact ⟨by omega, getS 16 (by decide)⟩ | exact ⟨by omega, getS 17 (by decide)⟩ |
              exact ⟨by omega, getS 18 (by decide)⟩ | exact ⟨by omega, getS 19 (by decide)⟩ |
              exact ⟨by omega, getS 20 (by decide)⟩ | exact ⟨by omega, getS 21 (by decide)⟩
  obtain ⟨mAll, fPoly, hftAll, _, haFinal_lt, haFinal_get, hfPoly_eq⟩ :=
    fold_polyTermsNodes terms (B + 22) fc00 setupAcc mons rfl (getS 22 (by decide)) (by omega) hmons
  set AFinal := mAll ++ setupAcc
  set aFinal := (polyTermsNodes terms (B + 22) (B + 23)).2
  have hftAll' : FoldI evalOxFun2I (polyTermsNodes terms (B + 22) (B + 23)).1 setupAcc = some AFinal := by
    simpa [hlenS] using hftAll
  have haFinal_get' : idxGetG AFinal aFinal = some fPoly := by simpa [hlenS, aFinal] using haFinal_get
  have hoxFinal : idxGetG AFinal accOx = some fOx := by
    rw [idxGetG_append mAll setupAcc accOx (by omega)]; exact hoxS
  have hsub : evalOxFun2I AFinal (mk2_2 3 accOx aFinal) = some (fun x => fOx x - fPoly x) := by
    simp only [evalOxFun2I, evalOxFun2, tNNode, mk2_2]; rw [hoxFinal, haFinal_get']
  have hsubFold : FoldI evalOxFun2I [mk2_2 3 accOx aFinal] AFinal =
      some ((fun x => fOx x - fPoly x) :: AFinal) := fold_cons_eq hsub rfl
  have hchain := fold_append_chain (fold_append_chain hsetup hftAll') hsubFold
  refine ⟨fun x => fOx x - fPoly x, AFinal, ?_, fun x => ?_⟩
  · simpa only [B, terms, aFinal] using hchain
  · dsimp only
    congr 1
    rw [hfPoly_eq x]
    simp only [terms, mons, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil,
      fc00, fu1_5, fu14u4, fu13u42, fu12u43, fu1u44, fu4_5,
      fu1_4, fu13u4, fu12u42, fu1u43, fu4_4,
      fu1_3, fu12u4, fu1u42, fu4_3,
      fu1_2, fu1u4, fu4_2, fu1, fu4, fm1, fm4, evalPoly2D]
    generalize x 0 - (qrToQ p.m1 : ℝ) = u1
    generalize x 1 - (qrToQ p.m4 : ℝ) = u4
    ring

/-- Symbolic evaluation of `mkOxCorner2DNodes`: evaluates to
`oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) - evalPoly2D cfg.poly (x 0) (x 1)` on `root`. -/
theorem mkOxCorner2DNodes_eval {cfg : Poly2DCfg} {root : CBox2}
    (hroot : OxRootCond (cornerOxCfg cfg) (embedCornerBox6 cfg root))
    (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∃ (f : (Fin 2 → ℝ) → ℝ) (rest : List ((Fin 2 → ℝ) → ℝ)),
      FoldI evalOxFun2I (mkOxCorner2DNodes cfg sig s0 s1 s2 s3) [] = some (f :: rest) ∧
      (∀ x, box2Mem root x →
        f x = oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) - evalPoly2D cfg.poly (x 0) (x 1)) := by
  -- Reuse `mkOxNodes_eval` from `ShapeBank` for the prefix up to `tLin`!
  set oxCfg := cornerOxCfg cfg
  -- Note: `mkOxNodes oxCfg sig s0 s1 s2 s3` has `hasBump = false` and `cA = cBb = cC = dZero`.
  -- Its prefix `n0 ++ d0..d5 ++ tHead ++ a0..a5` is IDENTICAL to `mkOxCorner2DNodes`'s prefix!
  obtain ⟨acc0, hf0_6, hf0_2, hl0, hp0⟩ := fold_prelude2D_eq cfg s0 s1 s2 s3
  -- Define the 6D middle block (d0..d5 ++ tHead ++ a0..a5), which has ZERO op=1 nodes!
  let b0 := 50
  let d0 := dihNodes 0 (sigBit sig 0) b0; let idx0 := b0 + d0.length - 1
  let b1 := b0 + d0.length
  let d1 := dihNodes 1 (sigBit sig 1) b1; let idx1 := b1 + d1.length - 1
  let b2 := b1 + d1.length
  let d2 := dihNodes 2 (sigBit sig 2) b2; let idx2 := b2 + d2.length - 1
  let b3 := b2 + d2.length
  let d3 := dihNodes 3 (sigBit sig 3) b3; let idx3 := b3 + d3.length - 1
  let b4 := b3 + d3.length
  let d4 := dihNodes 4 (sigBit sig 4) b4; let idx4 := b4 + d4.length - 1
  let b5 := b4 + d4.length
  let d5 := dihNodes 5 (sigBit sig 5) b5; let idx5 := b5 + d5.length - 1
  let base := b5 + d5.length
  let cVol : OxI.QR := if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩
  let cG : OxI.QR := if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩
  let cNegG : OxI.QR := if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩
  let tHead : List (OxI.NNode 6) :=
    [mkc cVol, mk2 4 38 base, mkc cG, mk2 4 45 (base + 2), mk2 2 (base + 1) (base + 3),
     mkc cNegG, mkc cfg.cB]
  let a0 := dihAccBlock cfg.lm0 true  0 (base + 5) (base + 6) (base + 4) idx0 (base + 7)
  let c1 := base + 7 + a0.length
  let a1 := dihAccBlock true    false 1 (base + 5) (base + 6) (c1 - 1) idx1 c1
  let c2 := c1 + a1.length
  let a2 := dihAccBlock true    false 2 (base + 5) (base + 6) (c2 - 1) idx2 c2
  let c3 := c2 + a2.length
  let a3 := dihAccBlock cfg.lm3 false 3 (base + 5) (base + 6) (c3 - 1) idx3 c3
  let c4 := c3 + a3.length
  let a4 := dihAccBlock true    false 4 (base + 5) (base + 6) (c4 - 1) idx4 c4
  let c5 := c4 + a4.length
  let a5 := dihAccBlock true    false 5 (base + 5) (base + 6) (c5 - 1) idx5 c5
  let mid6 : List (OxI.NNode 6) := d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ tHead ++ a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5
  -- Prove `mid6` has no op=1 nodes
  have hdih_no1 : ∀ k sh b, ∀ nd ∈ dihNodes k sh b, nd.op ≠ 1 := by
    intro k sh b nd hnd; unfold dihNodes at hnd; cases sh <;> (simp [mk2] at hnd; rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide))
  have hacc_no1 : ∀ il iz k n b a di cb, ∀ nd ∈ dihAccBlock il iz k n b a di cb, nd.op ≠ 1 := by
    intro il iz k n b a di cb nd hnd; unfold dihAccBlock at hnd; cases il <;> cases iz <;> (simp [mk2] at hnd; rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide))
  have hmid_no1 : ∀ nd ∈ mid6, nd.op ≠ 1 := by
    intro nd hnd
    dsimp only [mid6] at hnd
    simp only [List.mem_append] at hnd
    rcases hnd with ((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
    · exact hdih_no1 _ _ _ nd h
    · exact hdih_no1 _ _ _ nd h
    · exact hdih_no1 _ _ _ nd h
    · exact hdih_no1 _ _ _ nd h
    · exact hdih_no1 _ _ _ nd h
    · exact hdih_no1 _ _ _ nd h
    · dsimp only [tHead] at h; simp [mk2, mkc] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)
    · exact hacc_no1 _ _ _ _ _ _ _ _ nd h
    · exact hacc_no1 _ _ _ _ _ _ _ _ nd h
    · exact hacc_no1 _ _ _ _ _ _ _ _ nd h
    · exact hacc_no1 _ _ _ _ _ _ _ _ nd h
    · exact hacc_no1 _ _ _ _ _ _ _ _ nd h
    · exact hacc_no1 _ _ _ _ _ _ _ _ nd h
  -- Extract the exact 6D evaluation of `preludeNodes ++ mid6` from `ShapeBank.mkOxNodes_eval`!
  obtain ⟨fFull, restFull, hfoldFull, heqFull⟩ := mkOxNodes_eval hroot sig s0 s1 s2 s3
  -- Notice `mkOxNodes oxCfg sig s0 s1 s2 s3 = preludeNodes ++ mid6 ++ tLin`!
  let curLin := 50 + mid6.length
  let tLin : List (OxI.NNode 6) := [
    mk2 2 1 2, mk2 2 4 5, mk2 2 curLin (curLin + 1),
    mkc OxI.dZero, mk2 4 0 (curLin + 3), mkc OxI.dZero, mk2 4 (curLin + 2) (curLin + 5),
    mk2 2 (curLin + 4) (curLin + 6), mkc OxI.dZero, mk2 2 (curLin + 7) (curLin + 8),
    mk2 2 (curLin - 1) (curLin + 9)
  ]
  have hox_eq : mkOxNodes oxCfg sig s0 s1 s2 s3 = (preludeNodes s0 s1 s2 s3 ++ mid6) ++ tLin := by
    have hcur : c5 + a5.length = curLin := by
      dsimp only [curLin, mid6, c5, c4, c3, c2, c1, base, b5, b4, b3, b2, b1, b0, tHead]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hm0 : oxCfg.lmMask 0 = cfg.lm0 := rfl
    have hm1 : oxCfg.lmMask 1 = true := rfl
    have hm2 : oxCfg.lmMask 2 = true := rfl
    have hm3 : oxCfg.lmMask 3 = cfg.lm3 := rfl
    have hm4 : oxCfg.lmMask 4 = true := rfl
    have hm5 : oxCfg.lmMask 5 = true := rfl
    have hhb : oxCfg.hasBump = false := rfl
    have hgh : oxCfg.gHalf = cfg.gHalf := rfl
    have hcB : oxCfg.cB = cfg.cB := rfl
    have hcA : oxCfg.cA = OxI.dZero := rfl
    have hcBb : oxCfg.cBb = OxI.dZero := rfl
    have hcC : oxCfg.cC = OxI.dZero := rfl
    unfold mkOxNodes
    simp only [hm0, hm1, hm2, hm3, hm4, hm5, hhb, hgh, hcB, hcA, hcBb, hcC,
      Bool.false_eq_true, ↓reduceIte, List.append_nil, List.length_nil, Nat.add_zero]
    change preludeNodes s0 s1 s2 s3 ++ d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ tHead ++
        a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++
        [mk2 2 1 2, mk2 2 4 5, mk2 2 (c5 + a5.length) (c5 + a5.length + 1),
         mkc OxI.dZero, mk2 4 0 (c5 + a5.length + 3), mkc OxI.dZero, mk2 4 (c5 + a5.length + 2) (c5 + a5.length + 5),
         mk2 2 (c5 + a5.length + 4) (c5 + a5.length + 6), mkc OxI.dZero, mk2 2 (c5 + a5.length + 7) (c5 + a5.length + 8),
         mk2 2 (c5 + a5.length - 1) (c5 + a5.length + 9)] =
      (preludeNodes s0 s1 s2 s3 ++ mid6) ++ tLin
    rw [hcur]
    simp only [mid6, tLin, List.append_assoc]
  rw [hox_eq, fold_append] at hfoldFull
  cases hpreMid : FoldI evalOxFunI (preludeNodes s0 s1 s2 s3 ++ mid6) [] with
  | none => rw [hpreMid] at hfoldFull; cases hfoldFull
  | some accMid =>
    rw [hpreMid, Option.bind_some] at hfoldFull
    have hpreMid_len : accMid.length = curLin := by
      -- Length of fold = initial length + nodes.length
      have hfold_len : ∀ (ns : List (OxI.NNode 6)) (a b : List ((Fin 6 → ℝ) → ℝ)),
          FoldI evalOxFunI ns a = some b → b.length = a.length + ns.length := by
        intro ns; induction ns with
        | nil => intro a b h; simp only [FoldI, Option.some.injEq] at h; subst h; simp
        | cons nd rs ih =>
          intro a b h; simp only [FoldI] at h
          cases hs : evalOxFunI a nd with
          | none => rw [hs] at h; cases h
          | some g => rw [hs] at h; have := ih (g :: a) b h; simp at this ⊢; omega
      have h1 := hfold_len _ [] accMid hpreMid
      simp only [List.length_nil, Nat.zero_add, List.length_append] at h1
      have hp50 : (preludeNodes s0 s1 s2 s3).length = 50 := rfl
      omega
    -- `accMid` starts with `acc0` at the bottom, so it preserves `PreludeInv`!
    have hmid_fold : FoldI evalOxFunI mid6 acc0 = some accMid := by
      rw [fold_append, hf0_6, Option.bind_some] at hpreMid; exact hpreMid
    have haccMid_tail : ∃ mMid : List ((Fin 6 → ℝ) → ℝ), accMid = mMid ++ acc0 := by
      have hfold_suf : ∀ (ns : List (OxI.NNode 6)) (a b : List ((Fin 6 → ℝ) → ℝ)),
          FoldI evalOxFunI ns a = some b → ∃ m, b = m ++ a := by
        intro ns; induction ns with
        | nil => intro a b h; simp only [FoldI, Option.some.injEq] at h; subst h; exact ⟨[], rfl⟩
        | cons nd rs ih =>
          intro a b h; simp only [FoldI] at h
          cases hs : evalOxFunI a nd with
          | none => rw [hs] at h; cases h
          | some g => rw [hs] at h; obtain ⟨m, hm⟩ := ih (g :: a) b h; exact ⟨m ++ [g], by simpa [List.append_assoc] using hm⟩
      exact hfold_suf mid6 acc0 accMid hmid_fold
    obtain ⟨mMid, hmMid⟩ := haccMid_tail
    have hpMid : PreludeInv accMid := by rw [hmMid]; exact hp0.append mMid
    -- Evaluate `tLin` on `accMid`: since cA = cBb = cC = 0, fFull x = fOx6 x + 0!
    cases haccMid_ne : accMid with
    | nil => rw [haccMid_ne] at hpreMid_len; dsimp only [curLin] at hpreMid_len; simp at hpreMid_len; omega
    | cons fOx6 accMidRest =>
      have htopOx : idxGetG accMid (curLin - 1) = some fOx6 := by
        have h1 : curLin - 1 = accMidRest.length := by rw [← hpreMid_len, haccMid_ne]; simp
        rw [h1, haccMid_ne]; exact idxGetG_cons_top fOx6 accMidRest
      have hlin_eval : ∀ x, fFull x = fOx6 x := by
        -- Directly evaluate the 11 steps of `tLin`!
        have hlen50 : 50 ≤ accMid.length := hpMid.hlen
        have hy0 : idxGetG accMid 0 = some (fun x => x 0) := hpMid.hy 0
        have hy1 : idxGetG accMid 1 = some (fun x => x 1) := hpMid.hy 1
        have hy2 : idxGetG accMid 2 = some (fun x => x 2) := hpMid.hy 2
        have hy4 : idxGetG accMid 4 = some (fun x => x 4) := hpMid.hy 4
        have hy5 : idxGetG accMid 5 = some (fun x => x 5) := hpMid.hy 5
        have hq0 : ((tQR OxI.dZero).toQ : ℝ) = 0 := by rw [OxI.dZero, tQR_mk]; norm_num [QR.toQ]
        let f0 : (Fin 6 → ℝ) → ℝ := fun x => x 1 + x 2
        let f1 : (Fin 6 → ℝ) → ℝ := fun x => x 4 + x 5
        let f2 : (Fin 6 → ℝ) → ℝ := fun x => f0 x + f1 x
        let f3 : (Fin 6 → ℝ) → ℝ := fun _ => (0 : ℝ)
        let f4 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * 0
        let f5 : (Fin 6 → ℝ) → ℝ := fun _ => (0 : ℝ)
        let f6 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * 0
        let f7 : (Fin 6 → ℝ) → ℝ := fun x => f4 x + f6 x
        let f8 : (Fin 6 → ℝ) → ℝ := fun _ => (0 : ℝ)
        let f9 : (Fin 6 → ℝ) → ℝ := fun x => f7 x + 0
        let f10 : (Fin 6 → ℝ) → ℝ := fun x => fOx6 x + f9 x
        have hfLin : FoldI evalOxFunI tLin accMid =
            some (f10 :: f9 :: f8 :: f7 :: f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) := by
          dsimp only [tLin]
          have g0 : evalOxFunI accMid (mk2 2 1 2) = some f0 := by
            simp only [evalOxFunI, evalOxFun, tNNode, mk2, hy1, hy2]; rfl
          have g1 : evalOxFunI (f0 :: accMid) (mk2 2 4 5) = some f1 := by
            simp only [evalOxFunI, evalOxFun, tNNode, mk2]
            rw [idxGetG_cons_old _ _ 4 (by omega), hy4, idxGetG_cons_old _ _ 5 (by omega), hy5]
          have g2 : evalOxFunI (f1 :: f0 :: accMid) (mk2 2 curLin (curLin + 1)) = some f2 := by
            simp only [evalOxFunI, evalOxFun, tNNode, mk2]
            rw [← hpreMid_len, idxGetG_cons_old _ _ accMid.length (by simp), idxGetG_cons_top,
                show accMid.length + 1 = (f0 :: accMid).length by simp, idxGetG_cons_top]
          have g3 : evalOxFunI (f2 :: f1 :: f0 :: accMid) (mkc OxI.dZero) = some f3 := by
            simp only [evalOxFunI, evalOxFun, tNNode, mkc, hq0]; rfl
          have g4 : evalOxFunI (f3 :: f2 :: f1 :: f0 :: accMid) (mk2 4 0 (curLin + 3)) = some f4 := by
            simp only [evalOxFunI, evalOxFun, tNNode, mk2]
            rw [show f3 :: f2 :: f1 :: f0 :: accMid = [f3, f2, f1, f0] ++ accMid from rfl,
                idxGetG_append [f3, f2, f1, f0] accMid 0 (by omega), hy0,
                show curLin + 3 = ([f2, f1, f0] ++ accMid).length by simp [hpreMid_len],
                show [f3, f2, f1, f0] ++ accMid = f3 :: ([f2, f1, f0] ++ accMid) from rfl, idxGetG_cons_top]
          have g5 : evalOxFunI (f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (mkc OxI.dZero) = some f5 := by
            simp only [evalOxFunI, evalOxFun, tNNode, mkc, hq0]; rfl
          have g6 : evalOxFunI (f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (mk2 4 (curLin + 2) (curLin + 5)) = some f6 := by
            simp only [evalOxFunI, evalOxFun, tNNode, mk2]
            have hA : idxGetG (f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (curLin + 2) = some f2 := by
              rw [show f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid = [f5, f4, f3] ++ (f2 :: [f1, f0] ++ accMid) from rfl,
                  idxGetG_append [f5, f4, f3] _ (curLin + 2) (by simp [hpreMid_len]),
                  show curLin + 2 = ([f1, f0] ++ accMid).length by simp [hpreMid_len]]
              exact idxGetG_cons_top f2 _
            have hB : idxGetG (f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (curLin + 5) = some f5 := by
              rw [show curLin + 5 = (f4 :: f3 :: f2 :: f1 :: f0 :: accMid).length by simp [hpreMid_len]]
              exact idxGetG_cons_top f5 _
            rw [hA, hB]
          have g7 : evalOxFunI (f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (mk2 2 (curLin + 4) (curLin + 6)) = some f7 := by
            simp only [evalOxFunI, evalOxFun, tNNode, mk2]
            have hA : idxGetG (f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (curLin + 4) = some f4 := by
              rw [show f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid = [f6, f5] ++ (f4 :: [f3, f2, f1, f0] ++ accMid) from rfl,
                  idxGetG_append [f6, f5] _ (curLin + 4) (by simp [hpreMid_len]),
                  show curLin + 4 = ([f3, f2, f1, f0] ++ accMid).length by simp [hpreMid_len]]
              exact idxGetG_cons_top f4 _
            have hB : idxGetG (f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (curLin + 6) = some f6 := by
              rw [show curLin + 6 = (f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid).length by simp [hpreMid_len]]
              exact idxGetG_cons_top f6 _
            rw [hA, hB]
          have g8 : evalOxFunI (f7 :: f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (mkc OxI.dZero) = some f8 := by
            simp only [evalOxFunI, evalOxFun, tNNode, mkc, hq0]; rfl
          have g9 : evalOxFunI (f8 :: f7 :: f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (mk2 2 (curLin + 7) (curLin + 8)) = some f9 := by
            simp only [evalOxFunI, evalOxFun, tNNode, mk2]
            have hA : idxGetG (f8 :: f7 :: f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (curLin + 7) = some f7 := by
              rw [show f8 :: f7 :: f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid = [f8] ++ (f7 :: [f6, f5, f4, f3, f2, f1, f0] ++ accMid) from rfl,
                  idxGetG_append [f8] _ (curLin + 7) (by simp [hpreMid_len]),
                  show curLin + 7 = ([f6, f5, f4, f3, f2, f1, f0] ++ accMid).length by simp [hpreMid_len]]
              exact idxGetG_cons_top f7 _
            have hB : idxGetG (f8 :: f7 :: f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (curLin + 8) = some f8 := by
              rw [show curLin + 8 = (f7 :: f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid).length by simp [hpreMid_len]]
              exact idxGetG_cons_top f8 _
            rw [hA, hB]
          have g10 : evalOxFunI (f9 :: f8 :: f7 :: f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (mk2 2 (curLin - 1) (curLin + 9)) = some f10 := by
            simp only [evalOxFunI, evalOxFun, tNNode, mk2]
            have hA : idxGetG (f9 :: f8 :: f7 :: f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (curLin - 1) = some fOx6 := by
              rw [show f9 :: f8 :: f7 :: f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid = [f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accMid from rfl,
                  idxGetG_append _ accMid (curLin - 1) (by omega)]; exact htopOx
            have hB : idxGetG (f9 :: f8 :: f7 :: f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid) (curLin + 9) = some f9 := by
              rw [show curLin + 9 = (f8 :: f7 :: f6 :: f5 :: f4 :: f3 :: f2 :: f1 :: f0 :: accMid).length by simp [hpreMid_len]]
              exact idxGetG_cons_top f9 _
            rw [hA, hB]
          exact fold_cons_eq g0 (fold_cons_eq g1 (fold_cons_eq g2 (fold_cons_eq g3
            (fold_cons_eq g4 (fold_cons_eq g5 (fold_cons_eq g6 (fold_cons_eq g7
            (fold_cons_eq g8 (fold_cons_eq g9 (fold_cons_eq g10 rfl))))))))))
        rw [hfLin, Option.some.injEq] at hfoldFull
        have hfEq := (List.cons.inj hfoldFull).1
        intro x; rw [← hfEq]; dsimp only [f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0]; ring
      -- Now transport `prelude2DNodes ++ mid6.map castNoVar6To2` to 2D!
      set accMid2 := accMid.map (pullY cfg)
      have hfoldMid2 : FoldI evalOxFun2I
          (prelude2DNodes cfg.w2 cfg.w3 cfg.w5 cfg.w6 s0 s1 s2 s3 ++ mid6.map castNoVar6To2) [] =
          some accMid2 := by
        rw [fold_append, hf0_2, Option.bind_some, fold_castNoVar cfg mid6 acc0 hmid_no1, hmid_fold]
        rfl
      have hlen2 : accMid2.length = curLin := by simp [accMid2, hpreMid_len]
      have hy0_2 : idxGetG accMid2 0 = some (fun x => x 0) := by
        have h0 : idxGetG accMid 0 = some (fun x => x 0) := hpMid.hy 0
        simp only [accMid2, NLI6.idxGetG_map, h0]; rfl
      have hy3_2 : idxGetG accMid2 3 = some (fun x => x 1) := by
        have h3 : idxGetG accMid 3 = some (fun x => x 3) := hpMid.hy 3
        simp only [accMid2, NLI6.idxGetG_map, h3]; rfl
      have hox2 : idxGetG accMid2 (curLin - 1) = some (pullY cfg fOx6) := by
        simp only [accMid2, NLI6.idxGetG_map, htopOx]; rfl
      obtain ⟨fOut, restOut, htail2, heqOut⟩ :=
        fold_poly2DSubTail cfg.poly (curLin - 1) (pullY cfg fOx6) accMid2
          (by simp [accMid2, hpMid.hlen]) (by simp [accMid2, hpreMid_len]; dsimp [curLin]; omega)
          hy0_2 hy3_2 hox2
      -- Match `mkOxCorner2DNodes` with `(prelude2DNodes ++ mid6.map castNoVar6To2) ++ poly2DSubTail`!
      have hnodes2 : mkOxCorner2DNodes cfg sig s0 s1 s2 s3 =
          (prelude2DNodes cfg.w2 cfg.w3 cfg.w5 cfg.w6 s0 s1 s2 s3 ++ mid6.map castNoVar6To2) ++
          poly2DSubTail cfg.poly (curLin - 1) accMid2.length := by
        unfold mkOxCorner2DNodes
        have hcur : c5 + a5.length = curLin := by
          dsimp only [curLin, mid6, c5, c4, c3, c2, c1, base, b5, b4, b3, b2, b1, b0, tHead]
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        simp only [dih2DNodes_eq_map, dihAcc2DBlock_eq_map, List.map_append, List.length_map,
          hlen2, hcur, mid6, List.append_assoc,
          d0, d1, d2, d3, d4, d5, tHead, a0, a1, a2, a3, a4, a5,
          cVol, cG, cNegG, b0, b1, b2, b3, b4, b5, base, idx0, idx1, idx2, idx3, idx4, idx5, c1, c2, c3, c4, c5]
        rfl
      refine ⟨fOut, restOut, ?_, ?_⟩
      · rw [hnodes2, fold_append, hfoldMid2, Option.bind_some]; exact htail2
      · intro x hx
        rw [heqOut x, pullY, ← hlin_eval (embedY cfg x), heqFull (embedY cfg x) (embedY_mem_box6 hx)]

theorem mkOxCorner2DNodes_vocab (cfg : Poly2DCfg) (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ mkOxCorner2DNodes cfg sig s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd
  unfold mkOxCorner2DNodes at hnd
  simp only [List.mem_append] at hnd
  have hd : ∀ k sh b, ∀ m ∈ dih2DNodes k sh b, m.op ≤ 7 ∨ m.op = 11 := by
    intro k sh b m hm; unfold dih2DNodes at hm
    cases sh <;> (simp [mk2_2] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide))
  have ha : ∀ il iz k n b a di cb, ∀ m ∈ dihAcc2DBlock il iz k n b a di cb, m.op ≤ 7 ∨ m.op = 11 := by
    intro il iz k n b a di cb m hm; unfold dihAcc2DBlock at hm
    cases il <;> cases iz <;> (simp [mk2_2] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide))
  have hp : ∀ c m a cb, ∀ x ∈ (polyTermNodes c m a cb).1, x.op ≤ 7 ∨ x.op = 11 := by
    intro c m a cb x hx; unfold polyTermNodes at hx; split at hx
    · simp at hx
    · simp [mkc_2, mk2_2] at hx; rcases hx with rfl|rfl|rfl <;> (dsimp only; decide)
  rcases hnd with ((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · unfold prelude2DNodes at h; simp [mk2_2, mkc_2, mks_2, mk7_2] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · simp [mk2_2, mkc_2] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · have hps : ∀ (terms : List (OxI.QR × Nat)) (accIdx curBase : Nat) (nd : OxI.NNode 2),
        nd ∈ (polyTermsNodes terms accIdx curBase).1 → nd.op ≤ 7 ∨ nd.op = 11 := by
      intro terms; induction terms with
      | nil => intro _ _ nd h; simp [polyTermsNodes] at h
      | cons hd tl ih =>
        intro accIdx curBase nd h
        simp only [polyTermsNodes, List.mem_append] at h
        rcases h with h | h
        · exact hp hd.1 hd.2 accIdx curBase nd h
        · exact ih _ _ nd h
    unfold poly2DSubTail at h; simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · simp [mkc_2, mk2_2] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)
    · exact hps _ _ _ nd h
    · simp [mk2_2] at h; subst h; dsimp only; decide

/-! ## 4. 2D leaf, batch, tree, and master corner theorem `oxCorner2D_gt_poly` -/

private theorem box2SubB_mem {bSub bSup : CBox2} (h : box2SubB bSub bSup = true)
    {x : Fin 2 → ℝ} (hx : box2Mem bSub x) : box2Mem bSup x := by
  unfold box2SubB at h
  simp only [Bool.and_eq_true, c_QR_le] at h
  intro i
  fin_cases i
  · exact ⟨le_trans (by exact_mod_cast (toQ_le _ _).mp h.1.1.1) (hx 0).1,
           le_trans (hx 0).2 (by exact_mod_cast (toQ_le _ _).mp h.1.1.2)⟩
  · exact ⟨le_trans (by exact_mod_cast (toQ_le _ _).mp h.1.2) (hx 1).1,
           le_trans (hx 1).2 (by exact_mod_cast (toQ_le _ _).mp h.2)⟩

private theorem leaf2D_wq_nonneg (cfg : Poly2DCfg) (lf : Leaf2D)
    (hval : box2ValidB (leaf2DBox lf) = true) (i : Fin 2) :
    0 ≤ ((tNLICert (mkOxCorner2DCert cfg lf)).wq i).toQ := by
  unfold box2ValidB leaf2DBox at hval
  simp only [Bool.and_eq_true, c_QR_le] at hval
  have hle : qrToQ ((vec2 lf.lo0 lf.lo1) i) ≤ qrToQ ((vec2 lf.hi0 lf.hi1) i) := by
    fin_cases i
    · exact (toQ_le _ _).mp hval.1
    · exact (toQ_le _ _).mp hval.2
  change 0 ≤ qrToQ (qrRad ((vec2 lf.lo0 lf.lo1) i) ((vec2 lf.hi0 lf.hi1) i))
  rw [qrRad_toQ]; linarith

private theorem leaf2D_wp_le (cfg : Poly2DCfg) (lf : Leaf2D) (i : Fin 2) :
    ((tNLICert (mkOxCorner2DCert cfg lf)).wq i).toQ ≤ (tWP (wpOfLeaf2D lf) i).toQ := by
  simp only [tNLICert_wq, mkOxCorner2DCert, tWP, wpOfLeaf2D, Engines.OxCompact.c_packQRup]
  exact packQRup_le _

private noncomputable def mkLeaf2DCtx (cfg : Poly2DCfg) (lf : Leaf2D)
    (hval : box2ValidB (leaf2DBox lf) = true) :
    NLCtx (tNLICert (mkOxCorner2DCert cfg lf)) where
  D := { x : Fin 2 → ℝ | box2Mem (leaf2DBox lf) x }
  hconv := by
    intro x hx t ht i
    dsimp only
    have hxi := hx i
    have hle : (qrToQ ((leaf2DBox lf).lo i) : ℝ) ≤ (qrToQ ((leaf2DBox lf).hi i) : ℝ) := by
      unfold box2ValidB leaf2DBox at hval; simp only [Bool.and_eq_true, c_QR_le] at hval
      fin_cases i
      · exact_mod_cast (toQ_le _ _).mp hval.1
      · exact_mod_cast (toQ_le _ _).mp hval.2
    have hmid : (((tNLICert (mkOxCorner2DCert cfg lf)).cq i).toQ : ℝ) =
        ((qrToQ ((leaf2DBox lf).lo i) : ℝ) + (qrToQ ((leaf2DBox lf).hi i) : ℝ)) / 2 := by
      change (qrToQ (qrMid ((vec2 lf.lo0 lf.lo1) i) ((vec2 lf.hi0 lf.hi1) i)) : ℝ) = _
      rw [qrMid_toQ]; push_cast; rfl
    rw [hmid]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    constructor <;> nlinarith
  c := fun i => ((tNLICert (mkOxCorner2DCert cfg lf)).cq i).toQ
  hcdef := rfl
  hc := by
    intro i
    change (qrToQ ((vec2 lf.lo0 lf.lo1) i) : ℝ) ≤ (qrToQ (qrMid ((vec2 lf.lo0 lf.lo1) i) ((vec2 lf.hi0 lf.hi1) i)) : ℝ) ∧
           (qrToQ (qrMid ((vec2 lf.lo0 lf.lo1) i) ((vec2 lf.hi0 lf.hi1) i)) : ℝ) ≤ (qrToQ ((vec2 lf.hi0 lf.hi1) i) : ℝ)
    rw [qrMid_toQ]; push_cast
    unfold box2ValidB leaf2DBox at hval; simp only [Bool.and_eq_true, c_QR_le] at hval
    have hle : (qrToQ ((vec2 lf.lo0 lf.lo1) i) : ℝ) ≤ (qrToQ ((vec2 lf.hi0 lf.hi1) i) : ℝ) := by
      fin_cases i
      · exact_mod_cast (toQ_le _ _).mp hval.1
      · exact_mod_cast (toQ_le _ _).mp hval.2
    constructor <;> linarith
  wQ := fun i => ((tNLICert (mkOxCorner2DCert cfg lf)).wq i).toQ
  hW := fun _ => rfl
  hw := by
    intro x hx i
    change |x i - (qrToQ (qrMid ((vec2 lf.lo0 lf.lo1) i) ((vec2 lf.hi0 lf.hi1) i)) : ℝ)| ≤
           (qrToQ (qrRad ((vec2 lf.lo0 lf.lo1) i) ((vec2 lf.hi0 lf.hi1) i)) : ℝ)
    rw [qrMid_toQ, qrRad_toQ]; push_cast
    have hxi := hx i
    dsimp only [leaf2DBox] at hxi
    rw [abs_le]; constructor <;> linarith

theorem checkLeaf2D_sound {cfg : Poly2DCfg} {root : CBox2}
    (hroot : OxRootCond (cornerOxCfg cfg) (embedCornerBox6 cfg root))
    {lf : Leaf2D} (hchk : checkLeaf2D cfg root lf = true) :
    ∀ x, box2Mem (leaf2DBox lf) x →
      evalPoly2D cfg.poly (x 0) (x 1) < oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) := by
  unfold checkLeaf2D at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hsub, hval⟩, hpack⟩ := hchk
  obtain ⟨ff, fs, hfoldF, heqF⟩ := mkOxCorner2DNodes_eval hroot lf.sig lf.s0 lf.s1 lf.s2 lf.s3
  have hpos := pCheckFuseSymK2S_pos_2D
    (cert := mkOxCorner2DCert cfg lf) (ctx := mkLeaf2DCtx cfg lf hval) (wp := wpOfLeaf2D lf)
    (leaf2D_wp_le cfg lf) (leaf2D_wq_nonneg cfg lf hval)
    (mkOxCorner2DNodes_vocab cfg lf.sig lf.s0 lf.s1 lf.s2 lf.s3) hfoldF hpack
  intro x hx
  have hxr : box2Mem root x := box2SubB_mem hsub hx
  have hgt : 0 < ff x := hpos x (show x ∈ (mkLeaf2DCtx cfg lf hval).D from hx)
  rw [heqF x hxr] at hgt
  linarith

theorem checkTree2D_sound (P : (Fin 2 → ℝ) → Prop) (certBoxes : Array CBox2)
    (hcert : ∀ idx (h : idx < certBoxes.size), ∀ x, box2Mem (certBoxes[idx]) x → P x) :
    ∀ (t : Tree2D) (cur : CBox2),
      checkTree2D certBoxes cur t = true →
      ∀ x, box2Mem cur x → P x
  | .cert idx, cur, hchk, x, hx => by
      simp only [checkTree2D] at hchk
      cases hget : certBoxes[idx]? with
      | none => rw [hget] at hchk; cases hchk
      | some cb =>
        rw [hget] at hchk
        have hlt : idx < certBoxes.size := by
          cases Decidable.em (idx < certBoxes.size) with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
        have hcb : certBoxes[idx] = cb := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        rw [← hcb] at hchk
        exact hcert idx hlt x (box2SubB_mem hchk hx)
  | .node d c l r, cur, hchk, x, hx => by
      simp only [checkTree2D, Bool.and_eq_true] at hchk
      rcases le_total (x d) (qrToQ c : ℝ) with hle | hge
      · refine checkTree2D_sound P certBoxes hcert l (box2SplitLeft cur d c) hchk.1 x (fun i => ?_)
        by_cases hid : i = d
        · subst hid; simp [box2SplitLeft]; exact ⟨(hx i).1, hle⟩
        · simp [box2SplitLeft, hid]; exact hx i
      · refine checkTree2D_sound P certBoxes hcert r (box2SplitRight cur d c) hchk.2 x (fun i => ?_)
        by_cases hid : i = d
        · subst hid; simp [box2SplitRight]; exact ⟨hge, (hx i).2⟩
        · simp [box2SplitRight, hid]; exact hx i

theorem oxRootCond_of_checkCornerRoot2DB (cfg : Poly2DCfg) (root : CBox2)
    (h : checkCornerRoot2DB cfg root = true) :
    OxRootCond (cornerOxCfg cfg) (embedCornerBox6 cfg root) := by
  unfold checkCornerRoot2DB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hdirect | ⟨⟨⟨hLL, hLR⟩, hRL⟩, hRR⟩
  · exact oxRootCond_of_checkOxRootB _ _ hdirect
  · set m0 := qrMid (root.lo 0) (root.hi 0)
    set m1 := qrMid (root.lo 1) (root.hi 1)
    have cLL := oxRootCond_of_checkOxRootB _ _ hLL
    have cLR := oxRootCond_of_checkOxRootB _ _ hLR
    have cRL := oxRootCond_of_checkOxRootB _ _ hRL
    have cRR := oxRootCond_of_checkOxRootB _ _ hRR
    have hsplit : ∀ x, (tBox (embedCornerBox6 cfg root)).mem x →
        (tBox (embedCornerBox6 cfg (box2SplitLeft (box2SplitLeft root 0 m0) 1 m1))).mem x ∨
        (tBox (embedCornerBox6 cfg (box2SplitRight (box2SplitLeft root 0 m0) 1 m1))).mem x ∨
        (tBox (embedCornerBox6 cfg (box2SplitLeft (box2SplitRight root 0 m0) 1 m1))).mem x ∨
        (tBox (embedCornerBox6 cfg (box2SplitRight (box2SplitRight root 0 m0) 1 m1))).mem x := by
      intro x hx
      rcases le_total (x 0) (qrToQ m0 : ℝ) with h0 | h0 <;>
      rcases le_total (x 3) (qrToQ m1 : ℝ) with h3 | h3
      · left; intro i; fin_cases i
        · exact ⟨(hx 0).1, h0⟩
        · exact hx 1
        · exact hx 2
        · exact ⟨(hx 3).1, h3⟩
        · exact hx 4
        · exact hx 5
      · right; left; intro i; fin_cases i
        · exact ⟨(hx 0).1, h0⟩
        · exact hx 1
        · exact hx 2
        · exact ⟨h3, (hx 3).2⟩
        · exact hx 4
        · exact hx 5
      · right; right; left; intro i; fin_cases i
        · exact ⟨h0, (hx 0).2⟩
        · exact hx 1
        · exact hx 2
        · exact ⟨(hx 3).1, h3⟩
        · exact hx 4
        · exact hx 5
      · right; right; right; intro i; fin_cases i
        · exact ⟨h0, (hx 0).2⟩
        · exact hx 1
        · exact hx 2
        · exact ⟨h3, (hx 3).2⟩
        · exact hx 4
        · exact hx 5
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rcases hsplit x hx with h | h | h | h
      · exact cLL.delta_ge50 x h
      · exact cLR.delta_ge50 x h
      · exact cRL.delta_ge50 x h
      · exact cRR.delta_ge50 x h
    · intro x hx; rcases hsplit x hx with h | h | h | h
      · exact cLL.coord_pos x h
      · exact cLR.coord_pos x h
      · exact cRL.coord_pos x h
      · exact cRR.coord_pos x h
    · intro x hx; rcases hsplit x hx with h | h | h | h
      · exact cLL.coord_ge2 x h
      · exact cLR.coord_ge2 x h
      · exact cRL.coord_ge2 x h
      · exact cRR.coord_ge2 x h
    · intro x hx; rcases hsplit x hx with h | h | h | h
      · exact cLL.lm_ok x h
      · exact cLR.lm_ok x h
      · exact cRL.lm_ok x h
      · exact cRR.lm_ok x h
    · intro x hx; rcases hsplit x hx with h | h | h | h
      · exact cLL.shift_ok x h
      · exact cLR.shift_ok x h
      · exact cRL.shift_ok x h
      · exact cRR.shift_ok x h

/-- **MASTER ONE-SHOT 2D CORNER POLYNOMIAL THEOREM (`PJet 2`)**:
Given `checkCornerRoot2DB = true`, all `PJet 2` leaf batches verified, and `checkTree2D = true`,
proves `evalPoly2D cfg.poly y1 y4 < oxGenFCfg (cornerOxCfg cfg) (vec6 y1 w2 w3 y4 w5 w6)`
everywhere on `root`. -/
theorem oxCorner2D_gt_poly (cfg : Poly2DCfg) (root : CBox2)
    (batches : List (List Leaf2D)) (tree : Tree2D)
    (hrootB : checkCornerRoot2DB cfg root = true)
    (hbatches : ∀ b ∈ batches, checkLeaf2DBatch cfg root b = true)
    (htree : checkTree2D ((batches.flatten.map leaf2DBox).toArray) root tree = true) :
    ∀ y1 y4 : ℝ,
      (qrToQ (root.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root.hi 0) : ℝ) →
      (qrToQ (root.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root.hi 1) : ℝ) →
      evalPoly2D cfg.poly y1 y4 <
        oxGenFCfg (cornerOxCfg cfg)
          (vec6 y1 (qrToQ cfg.w2 : ℝ) (qrToQ cfg.w3 : ℝ) y4 (qrToQ cfg.w5 : ℝ) (qrToQ cfg.w6 : ℝ)) := by
  have hroot := oxRootCond_of_checkCornerRoot2DB cfg root hrootB
  have hcert : ∀ idx (h : idx < ((batches.flatten.map leaf2DBox).toArray).size),
      ∀ x, box2Mem (((batches.flatten.map leaf2DBox).toArray)[idx]) x →
        evalPoly2D cfg.poly (x 0) (x 1) < oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map leaf2DBox).toArray)[idx] ∈ batches.flatten.map leaf2DBox := by
      simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    rw [← hbox_eq] at hx
    exact checkLeaf2D_sound hroot (List.all_eq_true.mp (hbatches b hb_mem) lf hlf_b) x hx
  intro y1 y4 h1l h1h h4l h4h
  have hx : box2Mem root (vec2 y1 y4) := by
    intro i; fin_cases i
    · exact ⟨h1l, h1h⟩
    · exact ⟨h4l, h4h⟩
  exact checkTree2D_sound _ _ hcert tree root htree (vec2 y1 y4) hx

end Kepler.Nli.OxCompact.Masters
