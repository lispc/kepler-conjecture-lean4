/-
Kepler.Nli.Engines.LpCompact.CoreSound — Mathlib-side Soundness for `LpCompact.Core`.

Compiled ONCE for the entire LP debt family (all 89 open LP debts).
Proves:
1. Formal membership, `covers`, and `wfP` for all 7 pre-packed tag-7 LP constants
   (`pi/2`, `pi/4`, `pi`, `sol0`, `const1`, `25*const1/13`, `sqrt 8`).
2. `pEvalRoot_sound`: running `Core.pEvalRoot` on any valid box produces an exact
   `HOL2JetN` + `JetEqN` + `wfP` for the real-function fold `FoldI evalLpFunI`.
3. Soundness of ALL 4 root evaluators:
   - `pSlackOk_pos` (standard K2T terminal)
   - `pCheckQuadCert_pos` (pure-`Int` completing-the-square signed-Hessian terminal)
   - `pCheckMonoDir_sound` (`pPB` whole-box monotonicity pinning)
   - `pCheckConcave_sound` (diagonal Hessian concavity splitting)
4. Master recursive `checkLpTree_sound` for ANY DAG builder `mkNodes` and ANY real
   function `F` matching `FoldI evalLpFunI (mkNodes tags sqrts) []`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Engines.LpCompact.Core
import Kepler.Nli.Engines.LpCompact.LegacyOxBridge
import Kepler.Nli.Engines.OxCompact.CoreSound
import Kepler.Nli.Engines.OxCompact.ShapeBank

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dHalf dZeroI dCst QR.toQ toQ_le toQ_lt
  toQ_add toQ_sub toQ_mul toQ_neg toQ_dZero toQ_dHalf)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace (coversJet s1TagOK s1TagOKX)
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.QitnpeaTerm (packQRup packQRup_le)
open Kepler.Text.TaylorCert.QitnpeaTermX (sStepOf_exists_of_evalStepX)
open Kepler.Text.QitnpeaAlign (slackN_margin pos_of_slackN_margin)
open Kepler.OxIslandBridge
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxSubB boxValidB
  boxSplitLeft boxSplitRight pPi2 pPi4 pCst6 tBox qrToQ qPi2 qPi4 pCst6L
  mem_qPi2 mem_qPi4 qrMid_toQ qrRad_toQ boxSubB_mem FoldI c_pRuleSymK2 c_pFuseNodesSymK2S
  pFuseNodesSymK2SL c_packQRup)
open Filter
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

/-! ## 1. Seven pre-packed LP constants: formal membership & guards -/

def qPi : QI := ⟨⟨157079632679489661923, 49999999999999999999⟩, ⟨314159265358979323847, 99999999999999999999⟩⟩
def qSol0 : QI := ⟨⟨137821399, 249999999⟩, ⟨689107, 1249999⟩⟩
def qConst1 : QI := ⟨⟨35095931, 199999999⟩, ⟨175479657, 999999999⟩⟩
def qRhoSlope : QI := ⟨⟨2699687, 7999999⟩, ⟨175479657, 519999999⟩⟩
def qSqrt8 : QI := ⟨⟨1414213562373, 499999999999⟩, ⟨2828427124747, 999999999999⟩⟩

def lpLit7PL (nd : NNode 6) : Option (PJet 6) :=
  match nd.a with
  | 0 => some (pCst6L (tPQI pPi2))
  | 1 => some (pCst6L (tPQI pPi4))
  | 2 => some (pCst6L (tPQI pPi))
  | 3 => some (pCst6L (tPQI pSol0))
  | 4 => some (pCst6L (tPQI pConst1))
  | 5 => some (pCst6L (tPQI pRhoSlope))
  | 6 => some (pCst6L (tPQI pSqrt8))
  | _ => none

def lpLit7E (nd : NNode 6) : Option (Jet 6) :=
  match nd.a with
  | 0 => some (dCst (n := 6) qPi2)
  | 1 => some (dCst (n := 6) qPi4)
  | 2 => some (dCst (n := 6) qPi)
  | 3 => some (dCst (n := 6) qSol0)
  | 4 => some (dCst (n := 6) qConst1)
  | 5 => some (dCst (n := 6) qRhoSlope)
  | 6 => some (dCst (n := 6) qSqrt8)
  | _ => none

theorem c_lpLit7P (nd : OxI.NNode 6) :
    (lpLit7P nd).map tPJet = lpLit7PL (tNNode nd) := by
  unfold lpLit7P lpLit7PL
  simp only [tNNode_a]
  match nd.a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl

private theorem pi_bounds_lp :
    ((157079632679489661923 / 50000000000000000000 : ℚ) : ℝ) ≤ Real.pi ∧
    Real.pi ≤ ((314159265358979323847 / 100000000000000000000 : ℚ) : ℝ) := by
  have hm := piMem
  simp only [QInterval.mem, QI.toQI] at hm
  have h1 : piV.lo.toQ = (157079632679489661923 : ℚ) / 50000000000000000000 := by
    norm_num [piV, QR.toQ]
  have h2 : piV.hi.toQ = (314159265358979323847 : ℚ) / 100000000000000000000 := by
    norm_num [piV, QR.toQ]
  rw [h1, h2] at hm
  exact hm

private theorem sol0_bounds_lp :
    ((551285596 / 1000000000 : ℚ) : ℝ) ≤ sol0 ∧
    sol0 ≤ ((551285600 / 1000000000 : ℚ) : ℝ) := by
  have hm := sol0Mem
  simp only [QInterval.mem, QI.toQI] at hm
  have h1 : sol0V.lo.toQ = (551285596 : ℚ) / 1000000000 := by norm_num [sol0V, QR.toQ]
  have h2 : sol0V.hi.toQ = (551285600 : ℚ) / 1000000000 := by norm_num [sol0V, QR.toQ]
  rw [h1, h2] at hm
  exact hm

theorem mem_qPi : qPi.toQI.mem Real.pi := by
  obtain ⟨h1, h2⟩ := pi_bounds_lp
  simp only [QInterval.mem, QI.toQI]
  rw [show qPi.lo.toQ = (157079632679489661923 : ℚ) / 50000000000000000000 by norm_num [qPi, QR.toQ],
      show qPi.hi.toQ = (314159265358979323847 : ℚ) / 100000000000000000000 by norm_num [qPi, QR.toQ]]
  exact ⟨h1, h2⟩

theorem mem_qSol0 : qSol0.toQI.mem sol0 := by
  obtain ⟨h1, h2⟩ := sol0_bounds_lp
  simp only [QInterval.mem, QI.toQI]
  rw [show qSol0.lo.toQ = (551285596 : ℚ) / 1000000000 by norm_num [qSol0, QR.toQ],
      show qSol0.hi.toQ = (551285600 : ℚ) / 1000000000 by norm_num [qSol0, QR.toQ]]
  exact ⟨h1, h2⟩

private theorem const1_eq_sol0_div_pi : const1 = sol0 / Real.pi := by
  have hdx : (deltaX 4 4 4 4 4 4 : ℝ) = 128 := by norm_num [deltaX]
  have hdx4 : (deltaX4 4 4 4 4 4 4 : ℝ) = 16 := by norm_num [deltaX4]
  have hd : dihY 2 2 2 2 2 2 = Real.pi / 2 + atn2 (Real.sqrt 2048) (-16) := by
    simp only [dihY, dihXf]
    norm_num [hdx, hdx4]
  have hsqrt2 : Real.sqrt (2048 : ℝ) = 32 * Real.sqrt 2 := by
    rw [show (2048 : ℝ) = 1024 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sin (Real.arctan (1 / (2 * Real.sqrt 2))) = 1 / 3 := by
    rw [Real.sin_arctan]
    have hden : (1 : ℝ) + (1 / (2 * Real.sqrt 2)) ^ 2 = 9 / 8 := by
      have e1 : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / (2 * Real.sqrt 2) ^ 2 := by rw [one_div_pow]
      have e2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, hsq2]; norm_num
      rw [e1, e2]; norm_num
    have hr8 : Real.sqrt (9 / 8) = 3 / (2 * Real.sqrt 2) := by
      have hval : (9 / 8 : ℝ) = (3 / (2 * Real.sqrt 2)) ^ 2 := by
        rw [div_pow, mul_pow, hsq2]; norm_num
      rw [hval, Real.sqrt_sq (by positivity)]
    rw [hden, hr8]; field_simp
  have hθ : Real.arcsin (1 / 3) = Real.arctan (1 / (2 * Real.sqrt 2)) := by
    rw [← hs]
    obtain ⟨hm1, hm2⟩ := Real.arctan_mem_Ioo (1 / (2 * Real.sqrt 2))
    exact Real.arcsin_sin' ⟨le_of_lt hm1, le_of_lt hm2⟩
  have hv : atn2 (32 * Real.sqrt 2) (-16) = -(Real.arcsin (1 / 3)) := by
    have h1s : (1 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (x := (1 : ℝ)) (by norm_num)).mpr (by norm_num)
    have hbr : |(-16 : ℝ)| < 32 * Real.sqrt 2 := by
      rw [abs_of_neg (by norm_num : (-16 : ℝ) < 0), neg_neg]
      calc (16 : ℝ) = 16 * 1 := by ring
        _ < 16 * (2 * Real.sqrt 2) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 32 * Real.sqrt 2 := by ring
    have hconv : (-16 : ℝ) / (32 * Real.sqrt 2) = -(1 / (2 * Real.sqrt 2)) := by
      field_simp; ring
    simp only [atn2, hbr, if_true, hconv, Real.arctan_neg, ← hθ]
  have hd222 : dihY 2 2 2 2 2 2 = Real.arccos (1 / 3) := by
    rw [hd, hsqrt2, hv, Real.arccos_eq_pi_div_two_sub_arcsin (1 / 3)]; ring
  have hsol : solY 2 2 2 2 2 2 = 3 * Real.arccos (1 / 3) - Real.pi := by
    show dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 - Real.pi = _
    rw [hd222]; ring
  show solY 2 2 2 2 2 2 / Real.pi = sol0 / Real.pi
  rw [hsol]; rfl

theorem mem_qConst1 : qConst1.toQI.mem const1 := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_lp
  obtain ⟨hs1, hs2⟩ := sol0_bounds_lp
  push_cast at hp1 hp2 hs1 hs2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  simp only [QInterval.mem, QI.toQI]
  rw [show qConst1.lo.toQ = (35095931 : ℚ) / 200000000 by norm_num [qConst1, QR.toQ],
      show qConst1.hi.toQ = (175479657 : ℚ) / 1000000000 by norm_num [qConst1, QR.toQ],
      const1_eq_sol0_div_pi]
  push_cast
  constructor
  · rw [le_div_iff₀ hpi]; nlinarith
  · rw [div_le_iff₀ hpi]; nlinarith

theorem mem_qRhoSlope : qRhoSlope.toQI.mem ((25 / 13 : ℝ) * const1) := by
  have hm := mem_qConst1
  simp only [QInterval.mem, QI.toQI] at hm ⊢
  rw [show qConst1.lo.toQ = (35095931 : ℚ) / 200000000 by norm_num [qConst1, QR.toQ],
      show qConst1.hi.toQ = (175479657 : ℚ) / 1000000000 by norm_num [qConst1, QR.toQ]] at hm
  rw [show qRhoSlope.lo.toQ = (2699687 : ℚ) / 8000000 by norm_num [qRhoSlope, QR.toQ],
      show qRhoSlope.hi.toQ = (175479657 : ℚ) / 520000000 by norm_num [qRhoSlope, QR.toQ]]
  push_cast at hm ⊢
  constructor <;> linarith

theorem mem_qSqrt8 : qSqrt8.toQI.mem (Real.sqrt 8) := by
  simp only [QInterval.mem, QI.toQI]
  rw [show qSqrt8.lo.toQ = (1414213562373 : ℚ) / 500000000000 by norm_num [qSqrt8, QR.toQ],
      show qSqrt8.hi.toQ = (2828427124747 : ℚ) / 1000000000000 by norm_num [qSqrt8, QR.toQ]]
  push_cast
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

private theorem covers_pCst6L_lp (v : PQI) (q : QI)
    (hv : Kepler.Text.TaylorCert.covers v.toQI (Wt0Jet.roundQI q) = true) :
    coversJet (pCst6L v).toJet (NLI6.dCst (n := 6) q) = true := by
  have h0 : Kepler.Text.TaylorCert.covers (PQI.mk ⟨0⟩ ⟨0⟩).toQI dZeroI = true := by
    decide +kernel
  unfold coversJet
  simp only [pCst6L, PJet.toJet, NLI6.dCst, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨hv, fun i _ => h0⟩, fun i _ j _ => ?_⟩
  split <;> exact h0

private theorem wfP_pCst6L_lp (v : PQI) (hv : v.lo.n ≤ v.hi.n) : wfP (pCst6L v) := by
  have hq : v.lo.toQ ≤ v.hi.toQ := by
    simp only [PInt.toQ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hv) (le_of_lt pS_pos)
  exact ⟨hq, fun _ => le_refl _, fun _ _ => le_refl _⟩

theorem lpLit7_guard (nd : NNode 6) (Rp : PJet 6) (h : lpLit7PL nd = some Rp) :
    ∃ Re : Jet 6, lpLit7E nd = some Re ∧ coversJet Rp.toJet Re = true := by
  unfold lpLit7PL at h
  match ha : nd.a with
  | 0 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qPi2, by simp [lpLit7E, ha], covers_pCst6L_lp (tPQI pPi2) qPi2 (by decide +kernel)⟩
  | 1 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qPi4, by simp [lpLit7E, ha], covers_pCst6L_lp (tPQI pPi4) qPi4 (by decide +kernel)⟩
  | 2 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qPi, by simp [lpLit7E, ha], covers_pCst6L_lp (tPQI pPi) qPi (by decide +kernel)⟩
  | 3 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qSol0, by simp [lpLit7E, ha], covers_pCst6L_lp (tPQI pSol0) qSol0 (by decide +kernel)⟩
  | 4 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qConst1, by simp [lpLit7E, ha], covers_pCst6L_lp (tPQI pConst1) qConst1 (by decide +kernel)⟩
  | 5 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qRhoSlope, by simp [lpLit7E, ha], covers_pCst6L_lp (tPQI pRhoSlope) qRhoSlope (by decide +kernel)⟩
  | 6 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qSqrt8, by simp [lpLit7E, ha], covers_pCst6L_lp (tPQI pSqrt8) qSqrt8 (by decide +kernel)⟩
  | _ + 7 => simp [ha] at h

theorem lpLit7_wf (nd : NNode 6) (Rp : PJet 6) (h : lpLit7PL nd = some Rp) : wfP Rp := by
  unfold lpLit7PL at h
  match ha : nd.a with
  | 0 => simp [ha] at h; subst h; exact wfP_pCst6L_lp (tPQI pPi2) (by decide)
  | 1 => simp [ha] at h; subst h; exact wfP_pCst6L_lp (tPQI pPi4) (by decide)
  | 2 => simp [ha] at h; subst h; exact wfP_pCst6L_lp (tPQI pPi) (by decide)
  | 3 => simp [ha] at h; subst h; exact wfP_pCst6L_lp (tPQI pSol0) (by decide)
  | 4 => simp [ha] at h; subst h; exact wfP_pCst6L_lp (tPQI pConst1) (by decide)
  | 5 => simp [ha] at h; subst h; exact wfP_pCst6L_lp (tPQI pRhoSlope) (by decide)
  | 6 => simp [ha] at h; subst h; exact wfP_pCst6L_lp (tPQI pSqrt8) (by decide)
  | _ + 7 => simp [ha] at h

/-! ## 2. Real-function evaluator & `pEvalRoot_sound` -/

/-- Real-function evaluator for LP DAGs on tags `{0..7, 11}`. -/
noncomputable def evalLpFun (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (nd.p0.toQ : ℝ))
  | 1 => if h : nd.a < 6 then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x + B x)
         | _, _ => none
  | 3 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x - B x)
         | _, _ => none
  | 4 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x * B x)
         | _, _ => none
  | 5 => match idxGetG prev nd.a with
         | some A => some (fun x => (A x)⁻¹)
         | none => none
  | 6 => match idxGetG prev nd.a with
         | some A => some (fun x => Real.sqrt (A x))
         | none => none
  | 7 => match nd.a with
         | 0 => some (fun _ => Real.pi / 2)
         | 1 => some (fun _ => Real.pi / 4)
         | 2 => some (fun _ => Real.pi)
         | 3 => some (fun _ => sol0)
         | 4 => some (fun _ => const1)
         | 5 => some (fun _ => (25 / 13 : ℝ) * const1)
         | 6 => some (fun _ => Real.sqrt 8)
         | _ => none
  | 11 => match idxGetG prev nd.a with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | _ => none

/-- `OxI.NNode 6`-indexed real-function step (`evalLpFun` composed with `tNNode`). -/
noncomputable def evalLpFunI (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  evalLpFun prev (tNNode nd)

theorem fold_evalLpFun_map (nodes : List (OxI.NNode 6)) (acc : List ((Fin 6 → ℝ) → ℝ)) :
    Fold evalLpFun (nodes.map tNNode) acc = FoldI evalLpFunI nodes acc := by
  induction nodes generalizing acc with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.map_cons, Fold, FoldI, evalLpFunI]
    cases evalLpFun acc (tNNode nd) with
    | none => rfl
    | some v => exact ih (v :: acc)

noncomputable def lpSStep {cert : NLICert 6} (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if nd.op = 7 then
    match nd.a with
    | 0 => some (litSJet ctx (Real.pi / 2) qPi2 mem_qPi2)
    | 1 => some (litSJet ctx (Real.pi / 4) qPi4 mem_qPi4)
    | 2 => some (litSJet ctx Real.pi qPi mem_qPi)
    | 3 => some (litSJet ctx sol0 qSol0 mem_qSol0)
    | 4 => some (litSJet ctx const1 qConst1 mem_qConst1)
    | 5 => some (litSJet ctx ((25 / 13 : ℝ) * const1) qRhoSlope mem_qRhoSlope)
    | 6 => some (litSJet ctx (Real.sqrt 8) qSqrt8 mem_qSqrt8)
    | _ => none
  else stdStep cert ctx prev nd

private theorem lpSStep_lit {cert : NLICert 6} (ctx : NLCtx cert)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)} {nd : NNode 6} {R Z : Jet 6}
    (h7 : nd.op = 7) (hlit : lpLit7E nd = some R) (hcov : coversJet Z R = true) :
    ∃ S : SJet ctx.D ctx.c ctx.wQ,
      lpSStep ctx preS nd = some S ∧
      Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  have hstep : ∀ (v : ℝ) (q : QI) (hm : q.toQI.mem v),
      coversJet Z (dCst (n := 6) q) = true →
      Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ (litSJet ctx v q hm).f Z := by
    intro v q hm hc
    have h1 := Kepler.Text.TaylorCert.QitnpeaTerm.SJet.s1encl (litSJet ctx v q hm)
    exact Kepler.Text.TaylorCert.S1Trace.S1Encl.mono h1 hc
  unfold lpLit7E at hlit
  match ha : nd.a with
  | 0 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx (Real.pi / 2) qPi2 mem_qPi2, by simp [lpSStep, h7, ha], hstep _ _ _ hcov⟩
  | 1 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx (Real.pi / 4) qPi4 mem_qPi4, by simp [lpSStep, h7, ha], hstep _ _ _ hcov⟩
  | 2 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx Real.pi qPi mem_qPi, by simp [lpSStep, h7, ha], hstep _ _ _ hcov⟩
  | 3 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx sol0 qSol0 mem_qSol0, by simp [lpSStep, h7, ha], hstep _ _ _ hcov⟩
  | 4 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx const1 qConst1 mem_qConst1, by simp [lpSStep, h7, ha], hstep _ _ _ hcov⟩
  | 5 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx ((25 / 13 : ℝ) * const1) qRhoSlope mem_qRhoSlope, by simp [lpSStep, h7, ha], hstep _ _ _ hcov⟩
  | 6 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx (Real.sqrt 8) qSqrt8 mem_qSqrt8, by simp [lpSStep, h7, ha], hstep _ _ _ hcov⟩
  | _ + 7 => simp [ha] at hlit

private theorem lpSStep_f {cert : NLICert 6} (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 6 → ℝ) → ℝ))
    (nd : NNode 6) (hprev : prev.map (·.f) = prevF)
    (hvoc : nd.op ≤ 7 ∨ nd.op = 11) (S : SJet ctx.D ctx.c ctx.wQ)
    (hS : lpSStep ctx prev nd = some S) :
    evalLpFun prevF nd = some S.f := by
  by_cases h7 : nd.op = 7
  · rw [lpSStep, if_pos h7] at hS
    rw [evalLpFun]
    simp only [h7]
    match ha : nd.a with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [ha] at hS; subst hS; rfl
    | _ + 7 => simp [ha] at hS
  · rw [lpSStep, if_neg h7] at hS
    have hS' : sStepOf ctx prev nd = some S := by rw [sStepOf, if_neg h7]; exact hS
    obtain ⟨sf, hsf, hSf⟩ := sStepOf_f cert ctx prev prevF nd hprev S hS'
    rw [hSf]
    have hle6_or_11 : nd.op ≤ 6 ∨ nd.op = 11 := by omega
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at hle6_or_11 hsf ⊢
    rcases hle6_or_11 with h6 | h11
    · match op with
      | 0 => simp [evalLpFun, fStepS, nodeShape, QR.toQ] at hsf ⊢; exact hsf
      | 1 | 2 | 3 | 4 | 5 | 6 => exact hsf
      | _ + 7 => omega
    · subst h11; exact hsf

theorem pRuleSymK2_lp_sound11 (cert : NLICert 6) (wp : Fin 6 → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (preP : List (PJet 6)) (hpre : ∀ A ∈ preP, wfP A)
    (nd : NNode 6) {Rp : PJet 6}
    (hR : pRuleSymK2 lpLit7PL wp cert preP nd = some Rp)
    (hvocab : nd.op ≤ 7 ∨ nd.op = 11) :
    ∃ Re : Jet 6,
      nliRuleWithX lpLit7E cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp := by
  by_cases h11 : nd.op = 11
  · rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h11; subst h11
    unfold pRuleSymK2 at hR; simp only [↓reduceIte] at hR
    cases hA : idxGetG preP a with
    | none => rw [hA] at hR; cases hR
    | some A =>
      simp only [hA] at hR
      by_cases hOK : pAtanClassOK A.v = true
      · rw [if_pos hOK] at hR; injection hR with hRp; subst hRp
        have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
        have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
          rw [NLI6.idxGetG_map, hA]; rfl
        have hval : evalStep cert (preP.map PJet.toJet)
            ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ = some (NLI6.dAtanWide cert.wq A.toJet) := by
          simp only [NLI6.evalStep, hA']
        have h7 : ¬ (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode 6).op = 7 := by simp
        have hok : s1TagOKX (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode 6) = true := by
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
        match h : nd.op with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | n + 7 => omega
    have hvocX2 : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := by
      rcases hvocX with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    obtain ⟨Re, hRe2, hcov, hwf⟩ :=
      pRuleSymK2_sound lpLit7PL lpLit7E lpLit7_guard lpLit7_wf cert wp hW hw preP hpre nd hR
        (fun h => by rw [hwfFalse] at h; cases h) hvocX2
    have h12 : nd.op ≠ 12 := by omega
    rw [nliRuleWithX2_eq_X lpLit7E cert (preP.map PJet.toJet) nd hvocX h12] at hRe2
    exact ⟨Re, hRe2, hcov, hwf⟩

theorem pFuseNodesSymK2SL_lp_sound (cert : NLICert 6) (wp : Fin 6 → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ) :
    ∀ (nodes : List (NNode 6)) (preP out : List (PJet 6)),
      (∀ nd ∈ nodes, nd.op ≤ 7 ∨ nd.op = 11) →
      (∀ A ∈ preP, wfP A) →
      pFuseNodesSymK2SL lpLit7PL wp cert nodes preP = some out →
      ∃ zs : List (PJet 6),
        out = zs.reverse ++ preP ∧
        (∀ A ∈ out, wfP A) ∧
        nliCheckTraceWithX lpLit7E cert (preP.map PJet.toJet) (nodes.zip (zs.map PJet.toJet)) = true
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
            pRuleSymK2_lp_sound11 cert wp hW hw preP hpre nd hR hvocNd
          have hnode : nliCheckNodeWithX lpLit7E cert (preP.map PJet.toJet) R.toJet nd = true := by
            unfold nliCheckNodeWithX
            rw [Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · simpa only [List.length_map] using pKidsOK_s1KidsOKX nd preP.length hvocX hkids
            · rw [hRe]; exact hcov
          obtain ⟨zs, hout', hwf, htrace⟩ :=
            pFuseNodesSymK2SL_lp_sound cert wp hW hw rest (R :: preP) out
              (fun m hm => hvocab m (List.mem_cons_of_mem nd hm))
              (fun A hA => by rcases List.mem_cons.mp hA with rfl | hA; exact hwfR; exact hpre A hA)
              hout
          refine ⟨R :: zs, ?_, hwf, ?_⟩
          · rw [hout']; simp [List.reverse_cons, List.append_assoc]
          · simp only [List.map_cons, List.zip_cons_cons, nliCheckTraceWithX, hnode, Bool.true_and]
            exact htrace
        · cases hout
      · cases hout

theorem pFuseNodesSymK2SL_lp_length (cert : NLICert 6) (wp : Fin 6 → PInt) :
    ∀ (nodes : List (NNode 6)) (preP out : List (PJet 6)),
      pFuseNodesSymK2SL lpLit7PL wp cert nodes preP = some out →
      out.length = nodes.length + preP.length
  | [], preP, out, h => by simp only [pFuseNodesSymK2SL, Option.some.injEq] at h; subst h; simp
  | nd :: rest, preP, out, h => by
      simp only [pFuseNodesSymK2SL] at h
      split at h
      · split at h
        · rename_i R hR
          have ih := pFuseNodesSymK2SL_lp_length cert wp rest (R :: preP) out h
          simp only [List.length_cons] at ih ⊢; omega
        · cases h
      · cases h

theorem semTraceLp (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (nodes : List (NNode 6)) (hints : List (Jet 6))
      (preS : List (SJet ctx.D ctx.c ctx.wQ))
      (prevF : List ((Fin 6 → ℝ) → ℝ)),
      hints.length = nodes.length →
      preS.map (·.f) = prevF →
      (∀ nd ∈ nodes, nd.op ≤ 7 ∨ nd.op = 11) →
      nliCheckTraceWithX lpLit7E cert (preS.map (·.X)) (nodes.zip hints) = true →
      ∃ (out : List (SJet ctx.D ctx.c ctx.wQ)) (outF : List ((Fin 6 → ℝ) → ℝ)),
        out.length = preS.length + nodes.length ∧
        out.map (·.X) = hints.reverse ++ preS.map (·.X) ∧
        out.map (·.f) = outF ∧
        Fold evalLpFun nodes prevF = some outF
  | [], [], preS, prevF, _, hprev, _, _ =>
      ⟨preS, prevF, by simp, by simp, hprev, rfl⟩
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen
  | nd :: ns, Z :: zs, preS, prevF, hlen, hprev, hvoc, htr => by
      simp only [List.zip_cons_cons, nliCheckTraceWithX, Bool.and_eq_true] at htr
      obtain ⟨hnode, htail⟩ := htr
      simp only [nliCheckNodeWithX, Bool.and_eq_true] at hnode
      obtain ⟨_hkids, hnode⟩ := hnode
      cases hR : nliRuleWithX lpLit7E cert (preS.map (·.X)) nd with
      | none => rw [hR] at hnode; cases hnode
      | some R =>
        rw [hR] at hnode
        have hvocNd : nd.op ≤ 7 ∨ nd.op = 11 := hvoc nd (by simp)
        obtain ⟨S', hS', hS1Z⟩ : ∃ S' : SJet ctx.D ctx.c ctx.wQ,
            lpSStep ctx preS nd = some S' ∧
            Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ S'.f Z := by
          by_cases h7 : nd.op = 7
          · have hlit : lpLit7E nd = some R := by simpa only [nliRuleWithX, if_pos h7] using hR
            exact lpSStep_lit ctx h7 hlit hnode
          · have hok : s1TagOKX nd = true := by
              by_cases h : s1TagOKX nd = true
              · exact h
              · rw [nliRuleWithX, if_neg h7, if_neg h] at hR; cases hR
            have hE : evalStep cert (preS.map (·.X)) nd = some R := by
              simpa only [nliRuleWithX, if_neg h7, if_pos hok] using hR
            have hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 := by
              rcases hvocNd with h | h
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inr h)
            obtain ⟨S', hS', hS'X⟩ := sStepOf_exists_of_evalStepX cert ctx hop h7 hE
            have hSlp : lpSStep ctx preS nd = some S' := by
              rw [lpSStep, if_neg h7]; rwa [sStepOf, if_neg h7] at hS'
            refine ⟨S', hSlp, ?_⟩
            have h1 := hS'X ▸ Kepler.Text.TaylorCert.QitnpeaTerm.SJet.s1encl S'
            exact Kepler.Text.TaylorCert.S1Trace.S1Encl.mono h1 hnode
        have hfev : evalLpFun prevF nd = some S'.f := lpSStep_f ctx preS prevF nd hprev hvocNd S' hS'
        let S : SJet ctx.D ctx.c ctx.wQ := ⟨S'.f, hS1Z.toJetN ctx.hc, Z, hS1Z.jetEqN ctx.hc⟩
        obtain ⟨out, outF, hlenOut, hmapX, hmapF, hfold⟩ :=
          semTraceLp cert ctx ns zs (S :: preS) (S'.f :: prevF)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (by simp only [List.map_cons, hprev]; rfl)
            (fun m hm => hvoc m (List.mem_cons_of_mem nd hm))
            (by simpa only [List.map_cons] using htail)
        refine ⟨out, outF, ?_, ?_, hmapF, ?_⟩
        · rw [hlenOut]; simp only [List.length_cons]; omega
        · rw [hmapX, List.map_cons, List.reverse_cons]; simp only [List.append_assoc, List.singleton_append]; rfl
        · simp only [Fold, hfev]; exact hfold

noncomputable def mkLpCtx (b : CBox6) (nodes : List (OxI.NNode 6))
    (hv : boxValidB b.lo b.hi = true) : NLCtx (tNLICert (mkLpCert b nodes)) := by
  have hle : ∀ i : Fin 6, qrToQ (b.lo i) ≤ qrToQ (b.hi i) := fun i =>
    (toQ_le _ _).mp (by simpa only [c_QR_le] using List.all_eq_true.mp hv i (List.mem_finRange i))
  refine Kepler.Text.TaylorCert.NliKit.mkCtx (tNLICert (mkLpCert b nodes)) ?_ ?_ ?_ ?_
  · intro i; simp only [tNLICert_lo, tNLICert_cq, mkLpCert]
    rw [show (tQR (qrMid (b.lo i) (b.hi i))).toQ = qrToQ (qrMid (b.lo i) (b.hi i)) from rfl, qrMid_toQ]
    have := hle i; exact_mod_cast (show qrToQ (b.lo i) ≤ (qrToQ (b.lo i) + qrToQ (b.hi i)) / 2 by linarith)
  · intro i; simp only [tNLICert_hi, tNLICert_cq, mkLpCert]
    rw [show (tQR (qrMid (b.lo i) (b.hi i))).toQ = qrToQ (qrMid (b.lo i) (b.hi i)) from rfl, qrMid_toQ]
    have := hle i; exact_mod_cast (show (qrToQ (b.lo i) + qrToQ (b.hi i)) / 2 ≤ qrToQ (b.hi i) by linarith)
  · intro i; simp only [tNLICert_lo, tNLICert_cq, tNLICert_wq, mkLpCert]
    rw [show (tQR (qrMid (b.lo i) (b.hi i))).toQ = qrToQ (qrMid (b.lo i) (b.hi i)) from rfl,
        show (tQR (qrRad (b.lo i) (b.hi i))).toQ = qrToQ (qrRad (b.lo i) (b.hi i)) from rfl,
        qrMid_toQ, qrRad_toQ]; push_cast; linarith
  · intro i; simp only [tNLICert_hi, tNLICert_cq, tNLICert_wq, mkLpCert]
    rw [show (tQR (qrMid (b.lo i) (b.hi i))).toQ = qrToQ (qrMid (b.lo i) (b.hi i)) from rfl,
        show (tQR (qrRad (b.lo i) (b.hi i))).toQ = qrToQ (qrRad (b.lo i) (b.hi i)) from rfl,
        qrMid_toQ, qrRad_toQ]; push_cast; linarith

theorem lp_wq_nonneg (b : CBox6) (nodes : List (OxI.NNode 6))
    (hv : boxValidB b.lo b.hi = true) (i : Fin 6) :
    0 ≤ ((tNLICert (mkLpCert b nodes)).wq i).toQ := by
  have hle : qrToQ (b.lo i) ≤ qrToQ (b.hi i) :=
    (toQ_le _ _).mp (by simpa only [c_QR_le] using List.all_eq_true.mp hv i (List.mem_finRange i))
  simp only [tNLICert_wq, mkLpCert]
  rw [show (tQR (qrRad (b.lo i) (b.hi i))).toQ = qrToQ (qrRad (b.lo i) (b.hi i)) from rfl, qrRad_toQ]
  linarith

theorem lp_wp_le (b : CBox6) (nodes : List (OxI.NNode 6)) (i : Fin 6) :
    ((tNLICert (mkLpCert b nodes)).wq i).toQ ≤ (tWP (wpOfBox b) i).toQ := by
  simp only [tNLICert_wq, mkLpCert, tWP, wpOfBox, OxCompact.c_packQRup]
  exact packQRup_le _

/-- **Unified root soundness**: if `pEvalRoot` returns `some root` on a valid box, then
the real function `ff` has a certified `HOL2JetN` matching `(tPJet root).toJet` and `wfP (tPJet root)`. -/
theorem pEvalRoot_sound {b : CBox6} {nodes : List (OxI.NNode 6)} {root : OxI.PJet 6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hv : boxValidB b.lo b.hi = true)
    (hvocab : ∀ nd ∈ nodes, nd.op ≤ 7 ∨ nd.op = 11)
    (hfoldF : FoldI evalLpFunI nodes [] = some (ff :: fs))
    (heval : pEvalRoot (wpOfBox b) (mkLpCert b nodes) = some root) :
    let ctx := mkLpCtx b nodes hv
    ∃ J : HOL2JetN ctx.D ctx.c ctx.wQ ff,
      JetEqN J (tPJet root).toJet ∧ wfP (tPJet root) := by
  intro ctx
  have h12 : ∀ nd ∈ nodes, nd.op ≠ 12 := fun nd hnd => by
    rcases hvocab nd hnd with h | h <;> omega
  unfold pEvalRoot at heval
  cases hwalk : OxCompact.SymK2.pFuseNodesSymK2S lpLit7P (wpOfBox b) (mkLpCert b nodes) (mkLpCert b nodes).nodes [] with
  | none => rw [hwalk] at heval; cases heval
  | some l =>
    rw [hwalk] at heval
    cases l with
    | nil => cases heval
    | cons r0 rest =>
      injection heval with heq; subst heq
      have hwalk' : OxCompact.SymK2.pFuseNodesSymK2S lpLit7P (wpOfBox b) (mkLpCert b nodes) nodes [] = some (r0 :: rest) := hwalk
      have hmap := c_pFuseNodesSymK2S lpLit7P lpLit7PL c_lpLit7P (wpOfBox b) (mkLpCert b nodes) nodes [] h12
      rw [hwalk'] at hmap
      simp only [Option.map_some, List.map_cons, List.map_nil] at hmap
      have hwalkL : pFuseNodesSymK2SL lpLit7PL (tWP (wpOfBox b)) (tNLICert (mkLpCert b nodes))
          (tNLICert (mkLpCert b nodes)).nodes [] = some (tPJet r0 :: rest.map tPJet) := by
        simpa only [tNLICert_nodes, mkLpCert] using hmap.symm
      have hvocL : ∀ nd ∈ (tNLICert (mkLpCert b nodes)).nodes, nd.op ≤ 7 ∨ nd.op = 11 := by
        intro nd hnd; obtain ⟨nd0, hnd0, rfl⟩ := List.mem_map.mp hnd; exact hvocab nd0 hnd0
      obtain ⟨zs, hout, hwf, htrace⟩ :=
        pFuseNodesSymK2SL_lp_sound (tNLICert (mkLpCert b nodes)) (tWP (wpOfBox b))
          (lp_wp_le b nodes) (lp_wq_nonneg b nodes hv)
          (tNLICert (mkLpCert b nodes)).nodes [] (tPJet r0 :: rest.map tPJet)
          hvocL (fun _ h => by simp at h) hwalkL
      have hlen : (tPJet r0 :: rest.map tPJet).length = (tNLICert (mkLpCert b nodes)).nodes.length := by
        simpa using pFuseNodesSymK2SL_lp_length (tNLICert (mkLpCert b nodes)) (tWP (wpOfBox b))
          (tNLICert (mkLpCert b nodes)).nodes [] (tPJet r0 :: rest.map tPJet) hwalkL
      have hlenZs : (zs.map PJet.toJet).length = (tNLICert (mkLpCert b nodes)).nodes.length := by
        have h1 : (tPJet r0 :: rest.map tPJet).length = zs.length := by rw [hout]; simp
        simp [← h1, hlen]
      obtain ⟨out, outF, hlenOut, hmapX, hmapF, hfoldEv⟩ :=
        semTraceLp (tNLICert (mkLpCert b nodes)) ctx (tNLICert (mkLpCert b nodes)).nodes
          (zs.map PJet.toJet) [] [] hlenZs rfl hvocL htrace
      cases out with
      | nil =>
        simp only [List.length_nil, Nat.zero_add] at hlenOut
        simp only [List.length_cons] at hlen; omega
      | cons Sroot restS =>
        have hSrootX : Sroot.X = (tPJet r0).toJet := by
          have h := hmapX
          simp only [List.map_cons, List.map_nil, List.append_nil] at h
          have hz : zs.reverse = tPJet r0 :: rest.map tPJet := by simpa using hout.symm
          rw [← List.map_reverse, hz, List.map_cons] at h
          exact (List.cons.inj h).1
        have hS1 : Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ Sroot.f (tPJet r0).toJet := by
          rw [← hSrootX]; exact Kepler.Text.TaylorCert.QitnpeaTerm.SJet.s1encl Sroot
        have hfoldL : Fold evalLpFun (tNLICert (mkLpCert b nodes)).nodes [] = some (ff :: fs) := by
          rw [tNLICert_nodes, fold_evalLpFun_map]; exact hfoldF
        have hff : Sroot.f = ff := by
          rw [hfoldL, Option.some.injEq] at hfoldEv
          rw [← hfoldEv, List.map_cons] at hmapF
          exact (List.cons.inj hmapF).1
        rw [hff] at hS1
        exact ⟨hS1.toJetN ctx.hc, hS1.jetEqN ctx.hc, hwf (tPJet r0) (by simp)⟩

/-! ## 3. Exact 2nd-order Taylor identity & Soundness of all 4 root evaluators -/

/-- Exact 2nd-order Taylor point identity on convex `C²` domains (extracted from `TaylorN.lean`). -/
theorem taylorN_exact_point {n : Nat} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {c : Fin n → ℝ}
    (hc : c ∈ D)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hC2 : ∀ x ∈ D, ContDiffAt ℝ 2 f x)
    {x : Fin n → ℝ} (hx : x ∈ D) :
    ∃ ξ ∈ D,
      f x = f c + (∑ i, (x i - c i) * partial1 i f c) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, (x i - c i) * (x j - c j) * partial2 j i f ξ := by
  set h : Fin n → ℝ := fun i => x i - c i with hh
  set γ : ℝ → (Fin n → ℝ) := fun t i => c i + t * h i with hγ
  set G : ℝ → ℝ := fun t => f (γ t) with hG
  have hγ0 : γ 0 = c := by funext i; simp [hγ]
  have hγ1 : γ 1 = x := by funext i; simp only [hγ, one_mul, hh]; ring
  have hγγ : γ = fun t => c + t • h := by funext t i; simp [hγ, Pi.add_apply, Pi.smul_apply]
  have hγderiv : ∀ t, HasDerivAt γ h t := by
    intro t; rw [hγγ]
    have h1 : HasDerivAt (fun t : ℝ => t • h) ((1 : ℝ) • h) t := (hasDerivAt_id t).smul_const h
    exact (h1.const_add c).congr_deriv (by simp)
  have hγmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := fun t ht => hconv x hx t ht
  have hG2 : ContDiffOn ℝ 2 G (Set.Icc (0 : ℝ) 1) := by
    have hf2 : ContDiffOn ℝ 2 f D := fun y hy => (hC2 y hy).contDiffWithinAt
    have hγ2 : ContDiffOn ℝ 2 γ (Set.Icc (0 : ℝ) 1) := by
      rw [hγγ]; exact contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)
    exact hf2.comp hγ2 hγmem
  have hG1 : ∀ t, γ t ∈ D → HasDerivAt G (∑ i, h i * partial1 i f (γ t)) t := by
    intro t hmem
    have hfD : DifferentiableAt ℝ f (γ t) := (hC2 (γ t) hmem).differentiableAt (by norm_num)
    have hG' : HasDerivAt G (fderiv ℝ f (γ t) h) t := hfD.hasFDerivAt.comp_hasDerivAt t (hγderiv t)
    have hexp : fderiv ℝ f (γ t) h = ∑ i, h i * partial1 i f (γ t) :=
      clm_apply_eq_sum_coordN (fderiv ℝ f (γ t)) h
    simpa [hexp] using hG'
  have hG1c : ContDiffOn ℝ 1 G (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]; exact hG2.of_le (by norm_num)
  have hGd : DifferentiableOn ℝ (iteratedDerivWithin 1 G (Set.uIcc (0 : ℝ) 1))
      (Set.uIoo (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (hG2.differentiableOn_iteratedDerivWithin (m := 1)
      (by norm_num) (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))).mono Set.Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, hLag⟩ :=
    taylor_mean_remainder_lagrange (f := G) (x := 1) (x₀ := 0) (n := 1) (by norm_num) hG1c hGd
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hLag
  have hξmem : ξ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hξ; exact hξ
  have hset : Set.Icc (0 : ℝ) 1 =ᶠ[𝓝[{(0 : ℝ)}ᶜ] 0] Set.Ici 0 := by
    have hmem' : Set.Iio (1 : ℝ) ∈ 𝓝[{(0 : ℝ)}ᶜ] (0 : ℝ) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num))
    filter_upwards [hmem'] with y hy
    have hiff : y ∈ Set.Icc (0:ℝ) 1 ↔ y ∈ Set.Ici (0:ℝ) :=
      ⟨fun h => h.1, fun h => ⟨h, le_of_lt (Set.mem_Iio.mp hy)⟩⟩
    exact propext hiff
  have hd0 : deriv G 0 = ∑ i, h i * partial1 i f c := by
    have h := (hG1 0 (by rw [hγ0]; exact hc)).deriv; rw [hγ0] at h; exact h
  have hdw : derivWithin G (Set.Icc (0 : ℝ) 1) 0 = deriv G 0 := by
    rw [derivWithin_congr_set' 0 hset]
    have h := ((hG1 0 (by rw [hγ0]; exact hc)).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ici 0)
    rw [hγ0] at h; exact h.trans hd0.symm
  have htw : taylorWithinEval G 1 (Set.Icc (0 : ℝ) 1) 0 1 = G 0 + deriv G 0 := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    have h1 : iteratedDerivWithin (0 + 1) G (Set.Icc (0 : ℝ) 1) 0 = deriv G 0 := by
      rw [iteratedDerivWithin_one, hdw]
    rw [h1]; norm_num
  have hξcont : ∀ᶠ t in 𝓝 ξ, ContDiffAt ℝ 2 G t := by
    filter_upwards [isOpen_Ioo.mem_nhds hξmem] with t ht
    exact (hC2 (γ t) (hγmem t (Set.Ioo_subset_Icc_self ht))).comp t (by rw [hγγ]; fun_prop)
  have hsec : iteratedDerivWithin 2 G (Set.Icc (0 : ℝ) 1) ξ = deriv (deriv G) ξ := by
    have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedDeriv hs hξcont.self_of_nhds (Set.Ioo_subset_Icc_self hξmem),
        iteratedDeriv_eq_iterate]; rfl
  have hTaylor : G 1 = G 0 + deriv G 0 + deriv (deriv G) ξ / 2 := by
    rw [htw, hsec] at hLag; norm_num at hLag; linarith
  have hd2 : deriv (deriv G) ξ = ∑ i, ∑ j, h i * h j * partial2 j i f (γ ξ) := by
    have hev : deriv G =ᶠ[𝓝 ξ] fun t => ∑ i, h i * partial1 i f (γ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hξmem] with t ht
      exact (hG1 t (hγmem t (Set.Ioo_subset_Icc_self ht))).deriv
    rw [hev.deriv_eq]
    have hmem : γ ξ ∈ D := hγmem ξ (Set.Ioo_subset_Icc_self hξmem)
    have hstep : ∀ i, HasDerivAt (fun t => h i * partial1 i f (γ t))
        (h i * ∑ j, h j * partial2 j i f (γ ξ)) ξ := by
      intro i
      have hfD : DifferentiableAt ℝ (fun y => partial1 i f y) (γ ξ) :=
        differentiableAt_partial1 (hC2 (γ ξ) hmem) i
      have hd : HasDerivAt (fun t => partial1 i f (γ t))
          (fderiv ℝ (fun y => partial1 i f y) (γ ξ) h) ξ :=
        hfD.hasFDerivAt.comp_hasDerivAt ξ (hγderiv ξ)
      have hexp : fderiv ℝ (fun y => partial1 i f y) (γ ξ) h = ∑ j, h j * partial2 j i f (γ ξ) :=
        clm_apply_eq_sum_coordN (fderiv ℝ (fun y => partial1 i f y) (γ ξ)) h
      rw [hexp] at hd; exact hd.const_mul (h i)
    have hfun : (fun t => ∑ i, h i * partial1 i f (γ t)) = ∑ i, (fun t => h i * partial1 i f (γ t)) := by
      funext t; simp [Finset.sum_apply]
    have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ => hstep i)
    rw [hfun, hsum.deriv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  refine ⟨γ ξ, hγmem ξ (Set.Ioo_subset_Icc_self hξmem), ?_⟩
  have hG0 : G 0 = f c := by simp only [hG, hγ0]
  have hG1' : G 1 = f x := by simp only [hG, hγ1]
  rw [← hG1', hTaylor, hG0, hd0, hd2]; ring

/-- Soundness of Evaluator 1: standard `pSlackOk`. -/
theorem pSlackOk_pos {b : CBox6} {nodes : List (OxI.NNode 6)} {root : OxI.PJet 6}
    {ff : (Fin 6 → ℝ) → ℝ} (hv : boxValidB b.lo b.hi = true)
    (J : HOL2JetN (mkLpCtx b nodes hv).D (mkLpCtx b nodes hv).c (mkLpCtx b nodes hv).wQ ff)
    (hEq : JetEqN J (tPJet root).toJet) (hwf : wfP (tPJet root))
    (hok : OxI.pSlackOk (wpOfBox b) root = true) :
    ∀ x ∈ (mkLpCtx b nodes hv).D, 0 < ff x := by
  let ctx := mkLpCtx b nodes hv
  have hokL : pSlackOk (tWP (wpOfBox b)) (tPJet root) = true := by
    simpa only [c_pSlackOk] using hok
  have hslack : dSlackOk (tNLICert (mkLpCert b nodes)).wq (tPJet root).toJet = true :=
    pSlackOk_sound _ (tWP (wpOfBox b)) (tPJet root) (lp_wp_le b nodes) (lp_wq_nonneg b nodes hv) hwf hokL
  have hsl : (0 : ℝ) < slackN J :=
    slack_of_checkN (J := J) (X := (tPJet root).toJet) (w := (tNLICert (mkLpCert b nodes)).wq)
      hEq (fun i => ctx.hW i) hslack
  exact pos_of_slackN_margin J ctx.hconv ctx.hw (0 : ℝ) hsl

/-! ### Helper arithmetic for `pCheckQuadCert_pos` -/

private theorem pS_pos_R : (0 : ℝ) < (pS : ℝ) := by norm_num [pS]
private theorem pS_pos_Q : (0 : ℚ) < (pS : ℚ) := by norm_num [pS]
private theorem pD_add_one_eq_pS_R : ((pD : ℝ) + 1) = (pS : ℝ) := by norm_num [pD, pS]
private theorem oxI_pS_eq : (OxI.pS : Int) = (pS : Int) := rfl

private theorem pFloorDiv_le_div (a b : Int) (hb : 0 < b) :
    ((pFloorDiv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold pFloorDiv
  have hmul : b * (a.ediv b) ≤ a := by
    have hrem : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
    have hnn : 0 ≤ a.emod b := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hmulR : ((b : ℝ) * (a.ediv b : ℝ)) ≤ (a : ℝ) := by exact_mod_cast hmul
  linarith

private theorem div_le_pCeilDiv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((pCeilDiv a b : Int) : ℝ) := by
  unfold pCeilDiv
  have hmul : a ≤ b * ((a + b - 1).ediv b) := by
    have hrem : b * ((a + b - 1).ediv b) + (a + b - 1).emod b = a + b - 1 :=
      Int.mul_ediv_add_emod (a + b - 1) b
    have hlt : (a + b - 1).emod b < b := Int.emod_lt_of_pos (a + b - 1) hb
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hmulR : (a : ℝ) ≤ (b : ℝ) * (((a + b - 1).ediv b : Int) : ℝ) := by exact_mod_cast hmul
  linarith

private theorem foldl_int_add_eq_sum {n : Nat} (f : Fin n → Int) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  have hgen : ∀ (l : List (Fin n)) (init : Int),
      l.foldl (fun acc i => acc + f i) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hgen, zero_add, Fin.sum_univ_def]

private theorem pIabsN_bound {I : OxI.PQI} {v : ℝ}
    (hv : (tPQI I).toQI.toQI.mem v) :
    |v| ≤ (pIabsN I : ℝ) / (pS : ℝ) := by
  have hpS : (0 : ℝ) < (pS : ℝ) := pS_pos_R
  have hlo : (I.lo.n : ℝ) / (pS : ℝ) ≤ v := by
    have h1 := hv.1
    simp only [PQI.toQI, QI.toQI, PInt.toQR, tPQI_lo, tPInt_n, QR.toQ, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, pD_add_one_eq_pS_R] at h1
    exact h1
  have hhi : v ≤ (I.hi.n : ℝ) / (pS : ℝ) := by
    have h2 := hv.2
    simp only [PQI.toQI, QI.toQI, PInt.toQR, tPQI_hi, tPInt_n, QR.toQ, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, pD_add_one_eq_pS_R] at h2
    exact h2
  have hm1 : (-I.lo.n : ℝ) ≤ (pIabsN I : ℝ) := by
    unfold pIabsN; exact_mod_cast le_max_left (-I.lo.n) I.hi.n
  have hm2 : (I.hi.n : ℝ) ≤ (pIabsN I : ℝ) := by
    unfold pIabsN; exact_mod_cast le_max_right (-I.lo.n) I.hi.n
  rw [abs_le]
  constructor
  · have : -((pIabsN I : ℝ) / (pS : ℝ)) ≤ (I.lo.n : ℝ) / (pS : ℝ) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpS)
    linarith
  · exact le_trans hhi (div_le_div_of_nonneg_right hm2 (le_of_lt hpS))

private theorem pSymE_mem {D : Set (Fin 6 → ℝ)} {c : Fin 6 → ℝ} {wQ : Fin 6 → ℚ}
    {f : (Fin 6 → ℝ) → ℝ} (J : HOL2JetN D c wQ f) (root : OxI.PJet 6)
    (hEq : JetEqN J (tPJet root).toJet) {ξ : Fin 6 → ℝ} (hξ : ξ ∈ D) (i j : Fin 6) :
    (tPQI (pSymE root i j)).toQI.toQI.mem (partial2 j i f ξ) := by
  have heq : eLN J i j = (tPQI (pSymE root i j)).toQI.toQI := by
    rw [hEq.e i j]
    unfold pSymE Jet.eL PJet.toJet
    by_cases h : j ≤ i
    · simp only [dif_pos h, if_pos h, tPJet_e]
    · simp only [dif_neg h, if_neg h, tPJet_e]
  rw [← heq]
  by_cases h : j ≤ i
  · simp only [eLN, dif_pos h]; exact J.e_mem ξ hξ i j h
  · simp only [eLN, dif_neg h]
    rw [partial2_comm (J.diff2c ξ hξ) j i]
    exact J.e_mem ξ hξ j i (le_of_lt (lt_of_not_ge h))

/-- Soundness of Evaluator 2: pure-`Int` completing-the-square `pCheckQuadCert`. -/
theorem pCheckQuadCert_pos {b : CBox6} {nodes : List (OxI.NNode 6)} {root : OxI.PJet 6}
    {ff : (Fin 6 → ℝ) → ℝ} (hv : boxValidB b.lo b.hi = true)
    (J : HOL2JetN (mkLpCtx b nodes hv).D (mkLpCtx b nodes hv).c (mkLpCtx b nodes hv).wQ ff)
    (hEq : JetEqN J (tPJet root).toJet)
    (hok : pCheckQuadCert (wpOfBox b) root = true) :
    ∀ x ∈ (mkLpCtx b nodes hv).D, 0 < ff x := by
  let ctx := mkLpCtx b nodes hv
  set wp := wpOfBox b
  have hpS_pos_I : (0 : Int) < (pS : Int) := by decide
  have hpS_pos : (0 : ℝ) < (pS : ℝ) := pS_pos_R
  have hwp_bound : ∀ x ∈ ctx.D, ∀ i : Fin 6, |x i - ctx.c i| ≤ ((wp i).n : ℝ) / (pS : ℝ) := by
    intro x hx i
    have h1 := ctx.hw x hx i
    have h2 : (ctx.wQ i : ℝ) ≤ ((tWP wp i).toQ : ℝ) := by
      have hle := lp_wp_le b nodes i
      rw [ctx.hW i] at hle; exact_mod_cast hle
    have h3 : ((tWP wp i).toQ : ℝ) = ((wp i).n : ℝ) / (pS : ℝ) := by
      simp [tWP, PInt.toQ, pS, OxI.pS]
    linarith
  have hwp_nn : ∀ i : Fin 6, (0 : Int) ≤ (wp i).n := by
    intro i
    have h0 := lp_wq_nonneg b nodes hv i
    have hle := lp_wp_le b nodes i
    have hq : (0 : ℚ) ≤ (tWP wp i).toQ := le_trans h0 hle
    simp only [tWP, PInt.toQ, tPInt_n] at hq
    have hpSq : (0 : ℚ) < (pS : ℚ) := pS_pos_Q
    have : (0 : ℚ) ≤ ((wp i).n : ℚ) := by
      have := mul_nonneg hq (le_of_lt hpSq); rwa [div_mul_cancel₀ _ (ne_of_gt hpSq)] at this
    exact_mod_cast this
  intro x hx
  obtain ⟨ξ, hξ, hTay⟩ := taylorN_exact_point J.hc ctx.hconv J.diff2c hx
  set δ : Fin 6 → ℝ := fun i => x i - ctx.c i
  -- If (wp i).n ≤ 0 then δ i = 0
  have hδ0 : ∀ i : Fin 6, (wp i).n ≤ 0 → δ i = 0 := by
    intro i hi
    have hle := hwp_bound x hx i
    have h0 : ((wp i).n : ℝ) / (pS : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hi) (le_of_lt hpS_pos)
    exact abs_eq_zero.mp (le_antisymm (le_trans hle h0) (abs_nonneg _))
  -- Lower bound each off-diagonal term `δ i * δ j * H_ij` by AM-GM
  have hH_sym : ∀ i j : Fin 6,
      |partial2 j i ff ξ| ≤ (pIabsN (pSymE root i j) : ℝ) / (pS : ℝ) :=
    fun i j => pIabsN_bound (pSymE_mem J root hEq hξ i j)
  have hM_comm : ∀ i j : Fin 6, pIabsN (pSymE root i j) = pIabsN (pSymE root j i) := by
    intro i j; unfold pSymE
    by_cases h1 : j ≤ i
    · by_cases h2 : i ≤ j
      · have : i = j := le_antisymm h2 h1; subst this; rfl
      · simp [h1, h2]
    · have h2 : i ≤ j := le_of_lt (lt_of_not_ge h1); simp [h1, h2]
  -- Off-diagonal bound: for all i ≠ j, δ_i δ_j H_ij ≥ -(1/2) M_ij/pS * ((w_j/w_i) δ_i^2 + (w_i/w_j) δ_j^2)
  have hoff_term : ∀ i j : Fin 6, i ≠ j →
      (if (wp i).n ≤ 0 then (0 : ℝ) else
        if (wp j).n ≤ 0 then (0 : ℝ) else
          -((1 / 2 : ℝ) * ((pIabsN (pSymE root i j) : ℝ) / (pS : ℝ)) *
            ((((wp j).n : ℝ) / ((wp i).n : ℝ)) * (δ i) ^ 2 +
             (((wp i).n : ℝ) / ((wp j).n : ℝ)) * (δ j) ^ 2)))
      ≤ δ i * δ j * partial2 j i ff ξ := by
    intro i j _
    by_cases hi : (wp i).n ≤ 0
    · simp only [if_pos hi, hδ0 i hi, zero_mul, le_refl]
    · simp only [if_neg hi]
      by_cases hj : (wp j).n ≤ 0
      · simp only [if_pos hj, hδ0 j hj, mul_zero, zero_mul, le_refl]
      · simp only [if_neg hj]
        have hwi : (0 : ℝ) < ((wp i).n : ℝ) := by exact_mod_cast lt_of_not_ge hi
        have hwj : (0 : ℝ) < ((wp j).n : ℝ) := by exact_mod_cast lt_of_not_ge hj
        have hM : (0 : ℝ) ≤ (pIabsN (pSymE root i j) : ℝ) / (pS : ℝ) :=
          le_trans (abs_nonneg _) (hH_sym i j)
        have hamgm : 2 * |δ i| * |δ j| ≤
            (((wp j).n : ℝ) / ((wp i).n : ℝ)) * (δ i) ^ 2 +
            (((wp i).n : ℝ) / ((wp j).n : ℝ)) * (δ j) ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt (((wp j).n : ℝ) / ((wp i).n : ℝ)) * |δ i| -
              Real.sqrt (((wp i).n : ℝ) / ((wp j).n : ℝ)) * |δ j|) ^ 2 := sq_nonneg _
          have hs1 : (Real.sqrt (((wp j).n : ℝ) / ((wp i).n : ℝ))) ^ 2 =
              ((wp j).n : ℝ) / ((wp i).n : ℝ) := Real.sq_sqrt (le_of_lt (div_pos hwj hwi))
          have hs2 : (Real.sqrt (((wp i).n : ℝ) / ((wp j).n : ℝ))) ^ 2 =
              ((wp i).n : ℝ) / ((wp j).n : ℝ) := Real.sq_sqrt (le_of_lt (div_pos hwi hwj))
          have hprod : Real.sqrt (((wp j).n : ℝ) / ((wp i).n : ℝ)) *
              Real.sqrt (((wp i).n : ℝ) / ((wp j).n : ℝ)) = 1 := by
            rw [← Real.sqrt_mul (le_of_lt (div_pos hwj hwi))]
            have h1 : (((wp j).n : ℝ) / ((wp i).n : ℝ)) * (((wp i).n : ℝ) / ((wp j).n : ℝ)) = 1 := by
              field_simp [ne_of_gt hwi, ne_of_gt hwj]
            rw [h1, Real.sqrt_one]
          have hexp : (Real.sqrt (((wp j).n : ℝ) / ((wp i).n : ℝ)) * |δ i| -
              Real.sqrt (((wp i).n : ℝ) / ((wp j).n : ℝ)) * |δ j|) ^ 2 =
              (((wp j).n : ℝ) / ((wp i).n : ℝ)) * (δ i) ^ 2 +
              (((wp i).n : ℝ) / ((wp j).n : ℝ)) * (δ j) ^ 2 - 2 * |δ i| * |δ j| := by
            calc _ = (Real.sqrt (((wp j).n : ℝ) / ((wp i).n : ℝ))) ^ 2 * |δ i| ^ 2 +
                     (Real.sqrt (((wp i).n : ℝ) / ((wp j).n : ℝ))) ^ 2 * |δ j| ^ 2 -
                     2 * (Real.sqrt (((wp j).n : ℝ) / ((wp i).n : ℝ)) *
                          Real.sqrt (((wp i).n : ℝ) / ((wp j).n : ℝ))) * |δ i| * |δ j| := by ring
              _ = _ := by rw [hs1, hs2, hprod, sq_abs, sq_abs]; ring
          linarith
        have habs : |δ i * δ j * partial2 j i ff ξ| ≤
            ((pIabsN (pSymE root i j) : ℝ) / (pS : ℝ)) * (|δ i| * |δ j|) := by
          rw [abs_mul, abs_mul]
          have := mul_le_mul_of_nonneg_left (hH_sym i j) (mul_nonneg (abs_nonneg (δ i)) (abs_nonneg (δ j)))
          linarith
        have hneg := (abs_le.mp habs).1
        nlinarith
  -- Double sum lower bound separating diagonal and off-diagonal
  set offR : Fin 6 → ℝ := fun i =>
    if (wp i).n ≤ 0 then 0 else
      ∑ j : Fin 6, if j = i then (0 : ℝ) else
        if (wp j).n ≤ 0 then (0 : ℝ) else
          ((pIabsN (pSymE root i j) : ℝ) / (pS : ℝ)) * (((wp j).n : ℝ) / ((wp i).n : ℝ))
  have hquad_lb :
      ∑ i : Fin 6, ((((root.e i i).lo.n : ℝ) / (pS : ℝ)) - offR i) * (δ i) ^ 2
        ≤ ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * partial2 j i ff ξ := by
    -- Split inner sum into j = i and j ≠ i
    have hsplit : ∀ i : Fin 6,
        ∑ j : Fin 6, δ i * δ j * partial2 j i ff ξ =
          (δ i) ^ 2 * partial2 i i ff ξ +
          ∑ j : Fin 6, if j = i then (0 : ℝ) else δ i * δ j * partial2 j i ff ξ := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · ring
      · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp [Finset.mem_erase, Finset.mem_filter]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag : ∑ i : Fin 6, (((root.e i i).lo.n : ℝ) / (pS : ℝ)) * (δ i) ^ 2 ≤
        ∑ i : Fin 6, (δ i) ^ 2 * partial2 i i ff ξ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hmem := pSymE_mem J root hEq hξ i i
      have hlo : (((root.e i i).lo.n : ℝ) / (pS : ℝ)) ≤ partial2 i i ff ξ := by
        have h1 := hmem.1
        simp only [pSymE, le_refl, ↓reduceIte, PQI.toQI, QI.toQI, PInt.toQR, tPQI_lo, tPInt_n,
          QR.toQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
          pD_add_one_eq_pS_R] at h1
        exact h1
      nlinarith [sq_nonneg (δ i)]
    have hoff_sum : -(∑ i : Fin 6, offR i * (δ i) ^ 2) ≤
        ∑ i : Fin 6, ∑ j : Fin 6, if j = i then (0 : ℝ) else δ i * δ j * partial2 j i ff ξ := by
      -- Symmetrize the AM-GM double sum
      set A : Fin 6 → Fin 6 → ℝ := fun i j =>
        if j = i then 0 else if (wp i).n ≤ 0 then 0 else if (wp j).n ≤ 0 then 0 else
          ((pIabsN (pSymE root i j) : ℝ) / (pS : ℝ)) * (((wp j).n : ℝ) / ((wp i).n : ℝ)) * (δ i) ^ 2
      have hsym_eq : ∑ i : Fin 6, ∑ j : Fin 6, A i j = ∑ i : Fin 6, offR i * (δ i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold offR A
        by_cases hi : (wp i).n ≤ 0
        · simp [hi]
        · simp only [if_neg hi, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · simp [hji, A]
          · by_cases hj : (wp j).n ≤ 0 <;> simp [hji, hj, A]
      have hswap : ∑ i : Fin 6, ∑ j : Fin 6, A j i = ∑ i : Fin 6, ∑ j : Fin 6, A i j :=
        Finset.sum_comm
      have hcomb : -(∑ i : Fin 6, offR i * (δ i) ^ 2) =
          ∑ i : Fin 6, ∑ j : Fin 6, (-(1 / 2 : ℝ) * (A i j + A j i)) := by
        rw [← hsym_eq]
        have h1 : ∑ i : Fin 6, ∑ j : Fin 6, (-(1 / 2 : ℝ) * (A i j + A j i)) =
            -(1 / 2 : ℝ) * ((∑ i : Fin 6, ∑ j : Fin 6, A i j) + (∑ i : Fin 6, ∑ j : Fin 6, A j i)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, hswap]; ring
      rw [hcomb]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [A]
      · have hij : i ≠ j := Ne.symm hji
        have ht := hoff_term i j hij
        simp only [if_neg hji]
        have hAeq : -(1 / 2 : ℝ) * (A i j + A j i) =
            (if (wp i).n ≤ 0 then (0 : ℝ) else
              if (wp j).n ≤ 0 then (0 : ℝ) else
                -((1 / 2 : ℝ) * ((pIabsN (pSymE root i j) : ℝ) / (pS : ℝ)) *
                  ((((wp j).n : ℝ) / ((wp i).n : ℝ)) * (δ i) ^ 2 +
                   (((wp i).n : ℝ) / ((wp j).n : ℝ)) * (δ j) ^ 2))) := by
          unfold A
          simp only [if_neg hji, if_neg hij, hM_comm j i]
          by_cases hi : (wp i).n ≤ 0
          · simp [hi]
          · by_cases hj : (wp j).n ≤ 0 <;> simp [hi, hj] <;> ring
        rw [hAeq]; exact ht
    have hsub : ∑ i : Fin 6, ((((root.e i i).lo.n : ℝ) / (pS : ℝ)) - offR i) * (δ i) ^ 2 =
        (∑ i : Fin 6, (((root.e i i).lo.n : ℝ) / (pS : ℝ)) * (δ i) ^ 2) -
        (∑ i : Fin 6, offR i * (δ i) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  -- Per-coordinate completing-the-square lower bound
  have hcoord : ∀ i : Fin 6,
      -((pQuadCostCoord wp root i : ℝ) / (pS : ℝ)) ≤
        δ i * partial1 i ff ctx.c +
        (1 / 2 : ℝ) * ((((root.e i i).lo.n : ℝ) / (pS : ℝ)) - offR i) * (δ i) ^ 2 := by
    intro i
    unfold pQuadCostCoord
    by_cases hi : (wp i).n ≤ 0
    · simp only [if_pos hi, Int.cast_zero, zero_div, neg_zero, hδ0 i hi, zero_mul,
        show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, add_zero, le_refl]
    · simp only [if_neg hi]
      have hwi_pos_I : (0 : Int) < (wp i).n := lt_of_not_ge hi
      have hwi_pos : (0 : ℝ) < ((wp i).n : ℝ) := by exact_mod_cast hwi_pos_I
      set Gi := pIabsN (root.g i)
      set offI := (List.finRange 6).foldl (fun acc j =>
        if j = i then acc
        else
          let wj := (wp j).n
          if wj ≤ 0 then acc
          else
            let Mij := pIabsN (pSymE root i j)
            acc + pCeilDiv (Mij * wj) (wp i).n) 0
      set diI := (root.e i i).lo.n - offI
      -- Show offR i ≤ offI / pS
      have hoff_le : offR i ≤ (offI : ℝ) / (pS : ℝ) := by
        have hoff_eq : offI = ∑ j : Fin 6,
            (if j = i then (0 : Int) else if (wp j).n ≤ 0 then 0 else
              pCeilDiv (pIabsN (pSymE root i j) * (wp j).n) (wp i).n) := by
          have h1 := foldl_int_add_eq_sum (fun j : Fin 6 =>
            if j = i then (0 : Int) else if (wp j).n ≤ 0 then 0 else
              pCeilDiv (pIabsN (pSymE root i j) * (wp j).n) (wp i).n)
          rw [← h1]
          dsimp only [offI]
          congr 1; funext acc j
          by_cases hji : j = i
          · simp [hji]
          · by_cases hj : (wp j).n ≤ 0 <;> simp [hji, hj]
        rw [hoff_eq, Int.cast_sum, Finset.sum_div]
        unfold offR; simp only [if_neg hi]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hji : j = i
        · simp [hji]
        · by_cases hj : (wp j).n ≤ 0
          · simp [hji, hj]
          · simp only [if_neg hji, if_neg hj]
            have hc := div_le_pCeilDiv (pIabsN (pSymE root i j) * (wp j).n) (wp i).n hwi_pos_I
            push_cast at hc
            have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hpS_pos)
            have hrw : ((pIabsN (pSymE root i j) : ℝ) * ((wp j).n : ℝ) / ((wp i).n : ℝ)) / (pS : ℝ) =
                ((pIabsN (pSymE root i j) : ℝ) / (pS : ℝ)) * (((wp j).n : ℝ) / ((wp i).n : ℝ)) := by ring
            linarith
      have hdi_le : (diI : ℝ) / (pS : ℝ) ≤ (((root.e i i).lo.n : ℝ) / (pS : ℝ)) - offR i := by
        have : (diI : ℝ) / (pS : ℝ) = ((root.e i i).lo.n : ℝ) / (pS : ℝ) - (offI : ℝ) / (pS : ℝ) := by
          simp only [diI, Int.cast_sub, sub_div]
        linarith
      have hg_bound : |partial1 i ff ctx.c| ≤ (Gi : ℝ) / (pS : ℝ) := by
        have hgm : (tPQI (root.g i)).toQI.toQI.mem (partial1 i ff ctx.c) := by
          have hg1 := J.g_mem i
          rw [hEq.g i] at hg1
          simpa [PJet.toJet, tPJet_g] using hg1
        exact pIabsN_bound hgm
      have hlin_i : -((Gi : ℝ) / (pS : ℝ)) * |δ i| ≤ δ i * partial1 i ff ctx.c := by
        have habs : |δ i * partial1 i ff ctx.c| ≤ |δ i| * ((Gi : ℝ) / (pS : ℝ)) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg_bound (abs_nonneg _)
        have := (abs_le.mp habs).1; linarith
      set u : ℝ := |δ i|
      have hu_nn : 0 ≤ u := abs_nonneg _
      have hu_le : u ≤ ((wp i).n : ℝ) / (pS : ℝ) := hwp_bound x hx i
      have hu_sq : u ^ 2 = (δ i) ^ 2 := sq_abs _
      have hphi_le : -((Gi : ℝ) / (pS : ℝ)) * u + (1 / 2 : ℝ) * ((diI : ℝ) / (pS : ℝ)) * u ^ 2 ≤
          δ i * partial1 i ff ctx.c +
          (1 / 2 : ℝ) * ((((root.e i i).lo.n : ℝ) / (pS : ℝ)) - offR i) * (δ i) ^ 2 := by
        rw [hu_sq]; nlinarith [sq_nonneg (δ i)]
      -- Split on the two branches of `pQuadCostCoord`
      simp only [oxI_pS_eq]
      split
      · rename_i hbr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨hdi_pos_I, _⟩ := hbr
        have hdi_pos : (0 : ℝ) < (diI : ℝ) := by exact_mod_cast hdi_pos_I
        have h2di_pos_I : (0 : Int) < 2 * diI := by omega
        have hceil := div_le_pCeilDiv (Gi * Gi) (2 * diI) h2di_pos_I
        push_cast at hceil
        have hsq : 0 ≤ (1 / 2 : ℝ) * ((diI : ℝ) / (pS : ℝ)) * (u - (Gi : ℝ) / (diI : ℝ)) ^ 2 := by
          have : (0 : ℝ) < (diI : ℝ) / (pS : ℝ) := div_pos hdi_pos hpS_pos
          positivity
        have hcomp : -((Gi : ℝ) / (pS : ℝ)) * u + (1 / 2 : ℝ) * ((diI : ℝ) / (pS : ℝ)) * u ^ 2 =
            (1 / 2 : ℝ) * ((diI : ℝ) / (pS : ℝ)) * (u - (Gi : ℝ) / (diI : ℝ)) ^ 2 -
            ((Gi : ℝ) * (Gi : ℝ) / (2 * (diI : ℝ))) / (pS : ℝ) := by
          field_simp [ne_of_gt hdi_pos, ne_of_gt hpS_pos]; ring
        have hdiv := div_le_div_of_nonneg_right hceil (le_of_lt hpS_pos)
        linarith
      · rename_i hbr
        have h2pS2_pos_I : (0 : Int) < 2 * (pS : Int) * (pS : Int) := by positivity
        have hc1 := div_le_pCeilDiv (Gi * (wp i).n) (pS : Int) hpS_pos_I
        have hf1 := pFloorDiv_le_div (diI * (wp i).n * (wp i).n) (2 * (pS : Int) * (pS : Int)) h2pS2_pos_I
        push_cast at hc1 hf1
        set wR : ℝ := ((wp i).n : ℝ) / (pS : ℝ)
        have hphi_w : -((Gi : ℝ) / (pS : ℝ)) * wR + (1 / 2 : ℝ) * ((diI : ℝ) / (pS : ℝ)) * wR ^ 2 ≤
            -((Gi : ℝ) / (pS : ℝ)) * u + (1 / 2 : ℝ) * ((diI : ℝ) / (pS : ℝ)) * u ^ 2 := by
          by_cases hdp : (0 : Int) < diI
          · have hnot : ¬ (Gi * (pS : Int) ≤ diI * (wp i).n) := by
              intro hle; apply hbr; simp [hdp, hle]
            have hgtI : diI * (wp i).n < Gi * (pS : Int) := lt_of_not_ge hnot
            have hgtR : (diI : ℝ) * ((wp i).n : ℝ) < (Gi : ℝ) * (pS : ℝ) := by exact_mod_cast hgtI
            have hdw : ((diI : ℝ) / (pS : ℝ)) * wR < (Gi : ℝ) / (pS : ℝ) := by
              simp only [wR]
              rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hpS_pos hpS_pos) hpS_pos]
              nlinarith
            have hdiR : (0 : ℝ) < (diI : ℝ) / (pS : ℝ) := div_pos (by exact_mod_cast hdp) hpS_pos
            have hfac : (-((Gi : ℝ) / (pS : ℝ)) * u + (1 / 2 : ℝ) * ((diI : ℝ) / (pS : ℝ)) * u ^ 2) -
                (-((Gi : ℝ) / (pS : ℝ)) * wR + (1 / 2 : ℝ) * ((diI : ℝ) / (pS : ℝ)) * wR ^ 2) =
                (wR - u) * ((Gi : ℝ) / (pS : ℝ) - (1 / 2 : ℝ) * ((diI : ℝ) / (pS : ℝ)) * (wR + u)) := by ring
            have hpos1 : 0 ≤ wR - u := by linarith
            have hpos2 : 0 ≤ (Gi : ℝ) / (pS : ℝ) - (1 / 2 : ℝ) * ((diI : ℝ) / (pS : ℝ)) * (wR + u) := by
              nlinarith
            have := mul_nonneg hpos1 hpos2; linarith
          · have hdi_np : (diI : ℝ) / (pS : ℝ) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt hdp) (le_of_lt hpS_pos)
            have hGi_nn : (0 : ℝ) ≤ (Gi : ℝ) / (pS : ℝ) := le_trans (abs_nonneg _) hg_bound
            have hu2_le : u ^ 2 ≤ wR ^ 2 := by nlinarith
            nlinarith
        have hcost_eq :
            (((pCeilDiv (Gi * (wp i).n) (pS : Int) -
               pFloorDiv (diI * (wp i).n * (wp i).n) (2 * (pS : Int) * (pS : Int)) : Int) : ℝ) / (pS : ℝ))
            ≥ ((Gi : ℝ) / (pS : ℝ)) * wR - (1 / 2 : ℝ) * ((diI : ℝ) / (pS : ℝ)) * wR ^ 2 := by
          have hr1 : ((Gi : ℝ) / (pS : ℝ)) * wR = ((Gi : ℝ) * ((wp i).n : ℝ) / (pS : ℝ)) / (pS : ℝ) := by
            simp only [wR]; ring
          have hr2 : (1 / 2 : ℝ) * ((diI : ℝ) / (pS : ℝ)) * wR ^ 2 =
              ((diI : ℝ) * ((wp i).n : ℝ) * ((wp i).n : ℝ) / (2 * (pS : ℝ) * (pS : ℝ))) / (pS : ℝ) := by
            simp only [wR]; ring
          rw [hr1, hr2, Int.cast_sub, sub_div]
          have hd1 := div_le_div_of_nonneg_right hc1 (le_of_lt hpS_pos)
          have hd2 := div_le_div_of_nonneg_right hf1 (le_of_lt hpS_pos)
          linarith
        linarith
  -- Sum over all 6 coordinates and compare with root.v.lo.n
  unfold pCheckQuadCert at hok
  simp only [decide_eq_true_eq] at hok
  rw [foldl_int_add_eq_sum] at hok
  have hokR : (∑ i : Fin 6, (pQuadCostCoord wp root i : ℝ) / (pS : ℝ)) < ((root.v.lo.n : ℝ) / (pS : ℝ)) := by
    rw [← Finset.sum_div, ← Int.cast_sum]
    exact div_lt_div_of_pos_right (by exact_mod_cast hok) hpS_pos
  have hv_lo : ((root.v.lo.n : ℝ) / (pS : ℝ)) ≤ ff ctx.c := by
    have hvm := J.v_mem.1
    rw [hEq.v] at hvm
    simp only [PJet.toJet, PQI.toQI, QI.toQI, PInt.toQR, tPJet_v, tPQI_lo, tPInt_n,
      QR.toQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
      pD_add_one_eq_pS_R] at hvm
    exact hvm
  have hsum_coords := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  have hsum_eq : ∑ i : Fin 6, (δ i * partial1 i ff ctx.c +
      (1 / 2 : ℝ) * ((((root.e i i).lo.n : ℝ) / (pS : ℝ)) - offR i) * (δ i) ^ 2) =
      (∑ i : Fin 6, δ i * partial1 i ff ctx.c) +
      (1 / 2 : ℝ) * ∑ i : Fin 6, ((((root.e i i).lo.n : ℝ) / (pS : ℝ)) - offR i) * (δ i) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_neg_distrib, hsum_eq] at hsum_coords
  change ff x = ff ctx.c + (∑ i, δ i * partial1 i ff ctx.c) +
    (1 / 2 : ℝ) * ∑ i, ∑ j, δ i * δ j * partial2 j i ff ξ at hTay
  linarith

/-! ### Soundness of Evaluators 3 & 4 (`pCheckMonoDir` and `pCheckConcave`) -/

private theorem hasDerivAt_update {f : (Fin 6 → ℝ) → ℝ} {D : Set (Fin 6 → ℝ)}
    (hC2 : ∀ y ∈ D, ContDiffAt ℝ 2 f y) (x : Fin 6 → ℝ) (k : Fin 6) (t : ℝ)
    (ht : Function.update x k t ∈ D) :
    HasDerivAt (fun s => f (Function.update x k s)) (partial1 k f (Function.update x k t)) t := by
  have hupd : (fun s => Function.update x k s) =
      (fun s => Function.update x k t + (s - t) • coord k) := by
    funext s i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord]
    by_cases h : i = k
    · subst h; simp [Function.update, Pi.single]
    · simp [Function.update, Pi.single, h]
  have hγ : HasDerivAt (fun s => Function.update x k s) (coord k) t := by
    rw [hupd]
    have h1 : HasDerivAt (fun s : ℝ => (s - t) • coord k) ((1 : ℝ) • coord k) t :=
      ((hasDerivAt_id t).sub_const t).smul_const (coord k)
    exact (h1.const_add (Function.update x k t)).congr_deriv (by simp)
  have hfD : DifferentiableAt ℝ f (Function.update x k t) :=
    (hC2 _ ht).differentiableAt (by norm_num)
  exact hfD.hasFDerivAt.comp_hasDerivAt t hγ

private theorem hasDerivAt_partial1_update {f : (Fin 6 → ℝ) → ℝ} {D : Set (Fin 6 → ℝ)}
    (hC2 : ∀ y ∈ D, ContDiffAt ℝ 2 f y) (x : Fin 6 → ℝ) (k : Fin 6) (t : ℝ)
    (ht : Function.update x k t ∈ D) :
    HasDerivAt (fun s => partial1 k f (Function.update x k s))
      (partial2 k k f (Function.update x k t)) t := by
  have hupd : (fun s => Function.update x k s) =
      (fun s => Function.update x k t + (s - t) • coord k) := by
    funext s i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord]
    by_cases h : i = k
    · subst h; simp [Function.update, Pi.single]
    · simp [Function.update, Pi.single, h]
  have hγ : HasDerivAt (fun s => Function.update x k s) (coord k) t := by
    rw [hupd]
    have h1 : HasDerivAt (fun s : ℝ => (s - t) • coord k) ((1 : ℝ) • coord k) t :=
      ((hasDerivAt_id t).sub_const t).smul_const (coord k)
    exact (h1.const_add (Function.update x k t)).congr_deriv (by simp)
  have hfD : DifferentiableAt ℝ (fun y => partial1 k f y) (Function.update x k t) :=
    differentiableAt_partial1 (hC2 _ ht) k
  exact hfD.hasFDerivAt.comp_hasDerivAt t hγ

private theorem update_mem_tBox {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (k : Fin 6) {t : ℝ} (ht : t ∈ Set.Icc (qrToQ (b.lo k) : ℝ) (qrToQ (b.hi k) : ℝ)) :
    (tBox b).mem (Function.update x k t) := by
  intro i
  by_cases h : i = k
  · subst h; simp only [Function.update_self]; exact ht
  · simp only [Function.update_of_ne h]; exact hx i

private theorem tBox_mem_iff_ctxD (b : CBox6) (nodes : List (OxI.NNode 6))
    (hv : boxValidB b.lo b.hi = true) (x : Fin 6 → ℝ) :
    x ∈ (mkLpCtx b nodes hv).D ↔ (tBox b).mem x := by
  rfl

private theorem covers_mem_lp {A B : QI} (hc : Kepler.Text.TaylorCert.covers A B = true)
    {v : ℝ} (hv : B.toQI.mem v) : A.toQI.mem v := by
  unfold Kepler.Text.TaylorCert.covers at hc
  rw [Bool.and_eq_true] at hc
  have hlo : (A.lo.toQ : ℝ) ≤ (B.lo.toQ : ℝ) := by exact_mod_cast (toQ_le _ _).mp hc.1
  have hhi : (B.hi.toQ : ℝ) ≤ (A.hi.toQ : ℝ) := by exact_mod_cast (toQ_le _ _).mp hc.2
  exact ⟨le_trans hlo hv.1, le_trans hv.2 hhi⟩

/-- Soundness of Evaluator 3: `pCheckMonoDir` reduces `b` to its pinned face `boxPinFace b dim toHi`. -/
theorem pCheckMonoDir_sound {b : CBox6} {nodes : List (OxI.NNode 6)} {root : OxI.PJet 6}
    {ff : (Fin 6 → ℝ) → ℝ} (hv : boxValidB b.lo b.hi = true)
    (J : HOL2JetN (mkLpCtx b nodes hv).D (mkLpCtx b nodes hv).c (mkLpCtx b nodes hv).wQ ff)
    (hEq : JetEqN J (tPJet root).toJet) (hwf : wfP (tPJet root))
    (dim : Fin 6) (toHi : Bool)
    (hok : pCheckMonoDir (wpOfBox b) root dim toHi = true) :
    ∀ x, (tBox b).mem x →
      ff (Function.update x dim (if toHi then (qrToQ (b.hi dim) : ℝ) else (qrToQ (b.lo dim) : ℝ))) ≤ ff x := by
  let ctx := mkLpCtx b nodes hv
  have hcov : Kepler.Text.TaylorCert.covers (pPB (tWP (wpOfBox b)) (tPJet root) dim).toQI
      (NLI6.dPB (tNLICert (mkLpCert b nodes)).wq (tPJet root).toJet dim) = true :=
    covers_pPB_dom _ (tWP (wpOfBox b)) (tPJet root) (lp_wp_le b nodes) (lp_wq_nonneg b nodes hv) hwf dim
  have hpb_mem : ∀ y, (tBox b).mem y →
      (pPB (tWP (wpOfBox b)) (tPJet root) dim).toQI.toQI.mem (partial1 dim ff y) := by
    intro y hy
    have h1 := mem_PBQN J ctx.hconv ctx.hw hy dim
    rw [PBq_eqN hEq (fun i => ctx.hW i) dim] at h1
    exact covers_mem_lp hcov h1
  intro x hx
  set a : ℝ := (qrToQ (b.lo dim) : ℝ)
  set c_hi : ℝ := (qrToQ (b.hi dim) : ℝ)
  set g : ℝ → ℝ := fun t => ff (Function.update x dim t)
  have hg_diff : ∀ t ∈ Set.Icc a c_hi, HasDerivAt g (partial1 dim ff (Function.update x dim t)) t :=
    fun t ht => hasDerivAt_update J.diff2c x dim t (update_mem_tBox hx dim ht)
  have hg_cont : ContinuousOn g (Set.Icc a c_hi) :=
    fun t ht => (hg_diff t ht).continuousAt.continuousWithinAt
  have hg_diffIoo : DifferentiableOn ℝ g (Set.Ioo a c_hi) :=
    fun t ht => (hg_diff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hx_mem : x dim ∈ Set.Icc a c_hi := hx dim
  have hx_upd : Function.update x dim (x dim) = x := Function.update_eq_self dim x
  unfold pCheckMonoDir at hok
  cases toHi
  · -- toHi = false: `0 ≤ pb.lo.n`, so `g` is monotone on `[a, c_hi]`
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok ⊢
    have hderiv_nn : ∀ t ∈ Set.Ioo a c_hi, 0 ≤ deriv g t := by
      intro t ht
      rw [(hg_diff t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hm := (hpb_mem (Function.update x dim t) (update_mem_tBox hx dim (Set.Ioo_subset_Icc_self ht))).1
      have hpb_eq : (pPB (tWP (wpOfBox b)) (tPJet root) dim).lo.n = (OxI.pPB (wpOfBox b) root dim).lo.n := by
        rw [← c_pPB]; rfl
      have h0 : (0 : ℝ) ≤ ((OxI.pPB (wpOfBox b) root dim).lo.n : ℝ) / (pS : ℝ) :=
        div_nonneg (by exact_mod_cast hok) (le_of_lt pS_pos_R)
      simp only [PQI.toQI, QI.toQI, PInt.toQR, QR.toQ, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_add, Rat.cast_natCast, Rat.cast_one, pD_add_one_eq_pS_R, hpb_eq] at hm
      exact le_trans h0 hm
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a c_hi) hg_cont
      (by simpa only [interior_Icc] using hg_diffIoo)
      (by simpa only [interior_Icc] using hderiv_nn)
    have ha_mem : a ∈ Set.Icc a c_hi := ⟨le_rfl, le_trans hx_mem.1 hx_mem.2⟩
    simpa only [g, hx_upd] using hmono ha_mem hx_mem hx_mem.1
  · -- toHi = true: `pb.hi.n ≤ 0`, so `g` is antitone on `[a, c_hi]`
    simp only [↓reduceIte, decide_eq_true_eq] at hok ⊢
    have hderiv_np : ∀ t ∈ Set.Ioo a c_hi, deriv g t ≤ 0 := by
      intro t ht
      rw [(hg_diff t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hm := (hpb_mem (Function.update x dim t) (update_mem_tBox hx dim (Set.Ioo_subset_Icc_self ht))).2
      have hpb_eq : (pPB (tWP (wpOfBox b)) (tPJet root) dim).hi.n = (OxI.pPB (wpOfBox b) root dim).hi.n := by
        rw [← c_pPB]; rfl
      have h0 : ((OxI.pPB (wpOfBox b) root dim).hi.n : ℝ) / (pS : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hok) (le_of_lt pS_pos_R)
      simp only [PQI.toQI, QI.toQI, PInt.toQR, QR.toQ, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_add, Rat.cast_natCast, Rat.cast_one, pD_add_one_eq_pS_R, hpb_eq] at hm
      exact le_trans hm h0
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a c_hi) hg_cont
      (by simpa only [interior_Icc] using hg_diffIoo)
      (by simpa only [interior_Icc] using hderiv_np)
    have hb_mem : c_hi ∈ Set.Icc a c_hi := ⟨le_trans hx_mem.1 hx_mem.2, le_rfl⟩
    simpa only [g, hx_upd] using hanti hx_mem hb_mem hx_mem.2

/-- Elementary 1D concavity endpoint lemma: if `g'` is antitone on `[a, b]`,
then `min (g a) (g b) ≤ g t` for all `t ∈ [a, b]`. -/
private theorem min_endpoints_of_antitone_deriv {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hanti : AntitoneOn g' (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    min (g a) (g b) ≤ g t := by
  by_contra hlt
  push_neg at hlt
  have hta : g t < g a := lt_of_lt_of_le hlt (min_le_left _ _)
  have htb : g t < g b := lt_of_lt_of_le hlt (min_le_right _ _)
  have hat : a < t := lt_of_le_of_ne ht.1 (fun h => by subst h; linarith)
  have htb_lt : t < b := lt_of_le_of_ne ht.2 (fun h => by subst h; linarith)
  have hcont : ContinuousOn g (Set.Icc a b) :=
    fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Icc a b) :=
    fun s hs => (hg s hs).differentiableAt.differentiableWithinAt
  obtain ⟨c1, hc1, hslope1⟩ := exists_deriv_eq_slope g hat
    (hcont.mono (Set.Icc_subset_Icc_right ht.2))
    (hdiff.mono (Set.Subset.trans Set.Ioo_subset_Icc_self (Set.Icc_subset_Icc_right ht.2)))
  obtain ⟨c2, hc2, hslope2⟩ := exists_deriv_eq_slope g htb_lt
    (hcont.mono (Set.Icc_subset_Icc_left ht.1))
    (hdiff.mono (Set.Subset.trans Set.Ioo_subset_Icc_self (Set.Icc_subset_Icc_left ht.1)))
  have hc1_mem : c1 ∈ Set.Icc a b := ⟨le_of_lt hc1.1, le_trans (le_of_lt hc1.2) ht.2⟩
  have hc2_mem : c2 ∈ Set.Icc a b := ⟨le_trans ht.1 (le_of_lt hc2.1), le_of_lt hc2.2⟩
  rw [(hg c1 hc1_mem).deriv] at hslope1
  rw [(hg c2 hc2_mem).deriv] at hslope2
  have hg1_neg : g' c1 < 0 := by rw [hslope1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hg2_pos : 0 < g' c2 := by rw [hslope2]; exact div_pos (by linarith) (by linarith)
  have hle : g' c2 ≤ g' c1 := hanti hc1_mem hc2_mem (le_of_lt (lt_trans hc1.2 hc2.1))
  linarith

/-- Soundness of Evaluator 4: `pCheckConcave` reduces `b` to its two pinned faces `lo` and `hi`. -/
theorem pCheckConcave_sound {b : CBox6} {nodes : List (OxI.NNode 6)} {root : OxI.PJet 6}
    {ff : (Fin 6 → ℝ) → ℝ} (hv : boxValidB b.lo b.hi = true)
    (J : HOL2JetN (mkLpCtx b nodes hv).D (mkLpCtx b nodes hv).c (mkLpCtx b nodes hv).wQ ff)
    (hEq : JetEqN J (tPJet root).toJet)
    (dim : Fin 6) (hok : pCheckConcave root dim = true) :
    ∀ x, (tBox b).mem x →
      min (ff (Function.update x dim (qrToQ (b.lo dim) : ℝ)))
          (ff (Function.update x dim (qrToQ (b.hi dim) : ℝ))) ≤ ff x := by
  unfold pCheckConcave at hok
  simp only [decide_eq_true_eq] at hok
  intro x hx
  set a : ℝ := (qrToQ (b.lo dim) : ℝ)
  set c_hi : ℝ := (qrToQ (b.hi dim) : ℝ)
  set g : ℝ → ℝ := fun t => ff (Function.update x dim t)
  set g' : ℝ → ℝ := fun t => partial1 dim ff (Function.update x dim t)
  have hg : ∀ t ∈ Set.Icc a c_hi, HasDerivAt g (g' t) t :=
    fun t ht => hasDerivAt_update J.diff2c x dim t (update_mem_tBox hx dim ht)
  have hg' : ∀ t ∈ Set.Icc a c_hi, HasDerivAt g' (partial2 dim dim ff (Function.update x dim t)) t :=
    fun t ht => hasDerivAt_partial1_update J.diff2c x dim t (update_mem_tBox hx dim ht)
  have hg'_cont : ContinuousOn g' (Set.Icc a c_hi) :=
    fun t ht => (hg' t ht).continuousAt.continuousWithinAt
  have hg'_diff : DifferentiableOn ℝ g' (Set.Ioo a c_hi) :=
    fun t ht => (hg' t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hg'_np : ∀ t ∈ Set.Ioo a c_hi, deriv g' t ≤ 0 := by
    intro t ht
    rw [(hg' t (Set.Ioo_subset_Icc_self ht)).deriv]
    have hm := (pSymE_mem J root hEq (update_mem_tBox hx dim (Set.Ioo_subset_Icc_self ht)) dim dim).2
    simp only [pSymE, le_refl, ↓reduceIte, PQI.toQI, QI.toQI, PInt.toQR, tPQI_hi, tPInt_n,
      QR.toQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
      pD_add_one_eq_pS_R] at hm
    have h0 : ((root.e dim dim).hi.n : ℝ) / (pS : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hok) (le_of_lt pS_pos_R)
    exact le_trans hm h0
  have hanti : AntitoneOn g' (Set.Icc a c_hi) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a c_hi) hg'_cont
      (by simpa only [interior_Icc] using hg'_diff)
      (by simpa only [interior_Icc] using hg'_np)
  have hx_upd : Function.update x dim (x dim) = x := Function.update_eq_self dim x
  simpa only [g, hx_upd] using min_endpoints_of_antitone_deriv hg hanti (hx dim)

/-! ## 4. Master Recursive `checkLpTree_sound` -/

private theorem boxPinFace_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i
  unfold boxPinFace tBox
  by_cases h : i = d
  · subst h
    cases toHi <;> simp [Function.update_self, qrToQ]
  · simp only [if_neg h, Function.update_of_ne h]
    exact hx i

private theorem boxPinFace_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true) (d : Fin 6) (toHi : Bool) :
    ∀ x, (tBox (boxPinFace b d toHi)).mem x → (tBox b).mem x := by
  intro x hx i
  have hxi := hx i
  dsimp only [boxPinFace, tBox] at hxi
  dsimp only [tBox]
  by_cases h : i = d
  · subst h
    have hle : (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) := by
      exact_mod_cast (toQ_le _ _).mp
        (by simpa only [c_QR_le] using List.all_eq_true.mp hv i (List.mem_finRange i))
    cases toHi
    · simp only [Bool.false_eq_true, ↓reduceIte] at hxi
      exact ⟨hxi.1, le_trans hxi.2 hle⟩
    · simp only [↓reduceIte] at hxi
      exact ⟨le_trans hle hxi.1, hxi.2⟩
  · simp only [if_neg h] at hxi; exact hxi

private theorem boxSplitLeft_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (c : OxI.QR) (hle : x d ≤ (qrToQ c : ℝ)) :
    (tBox (boxSplitLeft b d c)).mem x := by
  intro i; unfold boxSplitLeft tBox
  by_cases h : i = d
  · subst h; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
  · simp only [if_neg h]; exact hx i

private theorem boxSplitRight_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (c : OxI.QR) (hge : (qrToQ c : ℝ) ≤ x d) :
    (tBox (boxSplitRight b d c)).mem x := by
  intro i; unfold boxSplitRight tBox
  by_cases h : i = d
  · subst h; simp only [↓reduceIte]; exact ⟨hge, (hx i).2⟩
  · simp only [if_neg h]; exact hx i

private theorem boxSplitLeft_sub {b : CBox6} (d : Fin 6) (c : OxI.QR) :
    ∀ x, (tBox b).mem x → x d ≤ (qrToQ c : ℝ) → (tBox (boxSplitLeft b d c)).mem x :=
  fun _ hx hle => boxSplitLeft_mem hx d c hle

private theorem symPairs_update_lo {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : v ≤ x d) :
    ∀ p ∈ symPairs.filter (fun p => p.2 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp
  simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1
  rw [Function.update_of_ne hp.2]
  by_cases h1 : p.1 = d
  · subst h1; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h1]; exact hbase

private theorem symPairs_update_hi {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : x d ≤ v) :
    ∀ p ∈ symPairs.filter (fun p => p.1 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp
  simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1
  rw [Function.update_of_ne hp.2]
  by_cases h2 : p.2 = d
  · subst h2; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h2]; exact hbase

/-- **Master generic `checkLpTree` soundness**:
For ANY DAG builder `mkNodes` whose real-function fold matches `F` on `root`,
passing `checkLpTree mkNodes symPairs root tree = true` proves `0 < F x` for
every `x ∈ root` satisfying the WLOG inequalities `symPairs`. -/
theorem checkLpTree_sound
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (root : CBox6)
    (hvocab : ∀ tags sqrts nd, nd ∈ mkNodes tags sqrts → nd.op ≤ 7 ∨ nd.op = 11)
    (heval : ∀ tags sqrts, mkNodes tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = F x)) :
    ∀ (tree : LpTree) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkLpTree mkNodes symPairs cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F x := by
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro symPairs cur hsub hchk x hx _
    unfold checkLpTree at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hv
      split at hchk
      · rename_i r hr
        have hne : mkNodes tags sqrts ≠ [] := by
          intro hemp
          unfold pEvalRoot at hr
          simp [mkLpCert, hemp, OxCompact.SymK2.pFuseNodesSymK2S] at hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        obtain ⟨J, hEq, hwf⟩ := pEvalRoot_sound hv (hvocab tags sqrts) hfold hr
        have hpos := pSlackOk_pos hv J hEq hwf hchk x hx
        rw [← hff x (hsub x hx)]; exact hpos
      · cases hchk
    · cases hchk
  | quad tags sqrts =>
    intro symPairs cur hsub hchk x hx _
    unfold checkLpTree at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hv
      split at hchk
      · rename_i r hr
        have hne : mkNodes tags sqrts ≠ [] := by
          intro hemp
          unfold pEvalRoot at hr
          simp [mkLpCert, hemp, OxCompact.SymK2.pFuseNodesSymK2S] at hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        obtain ⟨J, hEq, _⟩ := pEvalRoot_sound hv (hvocab tags sqrts) hfold hr
        have hpos := pCheckQuadCert_pos hv J hEq hchk x hx
        rw [← hff x (hsub x hx)]; exact hpos
      · cases hchk
    · cases hchk
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub hchk x hx hsym
    unfold checkLpTree at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo_c, hc_hi⟩, hchkL⟩, hchkR⟩ := hchk
    have hlo_cR : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ) :=
      by exact_mod_cast (toQ_le _ _).mp (by simpa only [c_QR_le] using hlo_c)
    have hc_hiR : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) :=
      by exact_mod_cast (toQ_le _ _).mp (by simpa only [c_QR_le] using hc_hi)
    by_cases hle : x dim ≤ (qrToQ cut : ℝ)
    · have hsubL : ∀ y, (tBox (boxSplitLeft cur dim cut)).mem y → (tBox root).mem y := by
        intro y hy; apply hsub; intro i; have hyi := hy i
        dsimp only [boxSplitLeft, tBox] at hyi; dsimp only [tBox]
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2 hc_hiR⟩
        · simp only [if_neg h] at hyi; exact hyi
      exact ihl symPairs (boxSplitLeft cur dim cut) hsubL hchkL x (boxSplitLeft_mem hx dim cut hle) hsym
    · have hge : (qrToQ cut : ℝ) ≤ x dim := le_of_lt (lt_of_not_ge hle)
      have hsubR : ∀ y, (tBox (boxSplitRight cur dim cut)).mem y → (tBox root).mem y := by
        intro y hy; apply hsub; intro i; have hyi := hy i
        dsimp only [boxSplitRight, tBox] at hyi; dsimp only [tBox]
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨le_trans hlo_cR hyi.1, hyi.2⟩
        · simp only [if_neg h] at hyi; exact hyi
      exact ihr symPairs (boxSplitRight cur dim cut) hsubR hchkR x (boxSplitRight_mem hx dim cut hge) hsym
  | monoPin dim toHi tags sqrts child ih =>
    intro symPairs cur hsub hchk x hx hsym
    unfold checkLpTree at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hv
      cases hr : pEvalRoot (wpOfBox cur) (mkLpCert cur (mkNodes tags sqrts)) with
      | none => simp only [hr] at hchk; cases hchk
      | some r =>
        simp only [hr] at hchk
        by_cases hmono : pCheckMonoDir (wpOfBox cur) r dim toHi = true
        · rw [if_pos hmono] at hchk
          have hne : mkNodes tags sqrts ≠ [] := by
            intro hemp
            unfold pEvalRoot at hr
            simp [mkLpCert, hemp, OxCompact.SymK2.pFuseNodesSymK2S] at hr
          obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
          obtain ⟨J, hEq, hwf⟩ := pEvalRoot_sound hv (hvocab tags sqrts) hfold hr
          have hle := pCheckMonoDir_sound hv J hEq hwf dim toHi hmono x hx
          set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
          have hx' : (tBox (boxPinFace cur dim toHi)).mem x' := boxPinFace_mem hx dim toHi
          have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
            fun y hy => hsub y (boxPinFace_sub hv dim toHi y hy)
          have hsym' : ∀ p ∈ symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim),
              x' p.1 ≤ x' p.2 := by
            cases toHi
            · simp only [Bool.false_eq_true, ↓reduceIte] at x' ⊢
              exact symPairs_update_lo hsym dim (hx dim).1
            · simp only [↓reduceIte] at x' ⊢
              exact symPairs_update_hi hsym dim (hx dim).2
          have hpos' := ih _ (boxPinFace cur dim toHi) hsub' hchk x' hx' hsym'
          have hffx' : ff x' = F x' := hff x' (hsub' x' hx')
          have hffx : ff x = F x := hff x (hsub x hx)
          linarith
        · rw [if_neg hmono] at hchk; cases hchk
    · cases hchk
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    intro symPairs cur hsub hchk x hx hsym
    unfold checkLpTree at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hv
      cases hr : pEvalRoot (wpOfBox cur) (mkLpCert cur (mkNodes tags sqrts)) with
      | none => simp only [hr] at hchk; cases hchk
      | some r =>
        simp only [hr] at hchk
        by_cases hconc : pCheckConcave r dim = true
        · rw [if_pos hconc] at hchk
          rw [Bool.and_eq_true] at hchk
          have hne : mkNodes tags sqrts ≠ [] := by
            intro hemp
            unfold pEvalRoot at hr
            simp [mkLpCert, hemp, OxCompact.SymK2.pFuseNodesSymK2S] at hr
          obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
          obtain ⟨J, hEq, _⟩ := pEvalRoot_sound hv (hvocab tags sqrts) hfold hr
          have hmin := pCheckConcave_sound hv J hEq dim hconc x hx
          set xLo := Function.update x dim (qrToQ (cur.lo dim) : ℝ)
          set xHi := Function.update x dim (qrToQ (cur.hi dim) : ℝ)
          have hxLo : (tBox (boxPinFace cur dim false)).mem xLo := by
            simpa only [Bool.false_eq_true, ↓reduceIte] using boxPinFace_mem hx dim false
          have hxHi : (tBox (boxPinFace cur dim true)).mem xHi := by
            simpa only [↓reduceIte] using boxPinFace_mem hx dim true
          have hsubLo : ∀ y, (tBox (boxPinFace cur dim false)).mem y → (tBox root).mem y :=
            fun y hy => hsub y (boxPinFace_sub hv dim false y hy)
          have hsubHi : ∀ y, (tBox (boxPinFace cur dim true)).mem y → (tBox root).mem y :=
            fun y hy => hsub y (boxPinFace_sub hv dim true y hy)
          have hposLo := ihLo _ (boxPinFace cur dim false) hsubLo hchk.1 xLo hxLo
            (symPairs_update_lo hsym dim (hx dim).1)
          have hposHi := ihHi _ (boxPinFace cur dim true) hsubHi hchk.2 xHi hxHi
            (symPairs_update_hi hsym dim (hx dim).2)
          have h1 : ff xLo = F xLo := hff xLo (hsubLo xLo hxLo)
          have h2 : ff xHi = F xHi := hff xHi (hsubHi xHi hxHi)
          have h3 : ff x = F x := hff x (hsub x hx)
          have hmin_pos : 0 < min (ff xLo) (ff xHi) := lt_min (by linarith) (by linarith)
          linarith
        · rw [if_neg hconc] at hchk; cases hchk
    · cases hchk
  | symPrune a b =>
    intro symPairs cur _ hchk x hx hsym
    unfold checkLpTree at hchk
    rw [Bool.and_eq_true] at hchk
    have hmem : (a, b) ∈ symPairs := by
      obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp hchk.1
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hpeq
      rcases p with ⟨p1, p2⟩; simp only at hpeq; rcases hpeq with ⟨rfl, rfl⟩; exact hp
    have hab : x a ≤ x b := hsym (a, b) hmem
    have hlt : (qrToQ (cur.hi b) : ℝ) < (qrToQ (cur.lo a) : ℝ) := by
      exact_mod_cast (toQ_lt _ _).mp (by simpa only [c_QR_lt] using hchk.2)
    have ha := (hx a).1
    have hb := (hx b).2
    dsimp only [tBox, qrToQ] at hlt ha hb
    linarith

end Kepler.Nli.Engines.LpCompact
