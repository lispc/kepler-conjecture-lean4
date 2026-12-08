/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Lit7 — lane `ixpotpa-e1-close-w1` (2026-12-08).

Six tag-7 literal constants (`1/√8`, `2·mm1/π`, `8·mm2/π`, `-mm1/2 - π/500`, `2·mm2`, `√8`),
packed→NLI3 K2 bridge, semantic step `sStepG3`, pure function fold `evalFunG3`, and
one-shot 3D leaf terminal `checkG3_pos`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Base
import Kepler.Text.TaylorSecond.FhbSeamKit6
import Kepler.Text.TaylorCert.PackedToNLI6TermK2
import Kepler.Text.TaylorCert.PackedT11
import Kepler.Text.TaylorCert.PackedToNLI6LeafKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace IxpotpaE1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI QR.toQ toQ_le toQ_mul toQ_add toQ_neg)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace (coversJet coversJet_refl s1TagOK)
open Kepler.Text.TaylorCert.NliKit (litSJet)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. Six exact `2^-96` packed intervals (widening `HOL26` brackets) -/

def pInvSqrt8 : PQI := ⟨⟨28011385487393068945278937560⟩, ⟨28011385487393070925983000417⟩⟩
def pC1 : PQI := ⟨⟨51047551938878752035504160854⟩, ⟨51047552253012476517345145376⟩⟩
def pC2 : PQI := ⟨⟨5127449411169752574924829953⟩, ⟨5127449515880993590762502043⟩⟩
def pShiftC : PQI := ⟨⟨(-40590459012075735796208917990 : Int)⟩, ⟨(-40590458765355685527096998417 : Int)⟩⟩
def pTwoMm2 : PQI := ⟨⟨4027089350446051454629145192⟩, ⟨4027089432686067835522793874⟩⟩
def pSqrt8 : PQI := ⟨⟨224091083899144551941991502485⟩, ⟨224091083899144567787624005339⟩⟩

def qInvSqrt8 : QI := pInvSqrt8.toQI
def qC1 : QI := pC1.toQI
def qC2 : QI := pC2.toQI
def qShiftC : QI := pShiftC.toQI
def qTwoMm2 : QI := pTwoMm2.toQI
def qSqrt8 : QI := pSqrt8.toQI
def litInvSqrt8 : Jet 3 := dCst qInvSqrt8
def litC1 : Jet 3 := dCst qC1
def litC2 : Jet 3 := dCst qC2
def litShiftC : Jet 3 := dCst qShiftC
def litTwoMm2 : Jet 3 := dCst qTwoMm2
def litSqrt8 : Jet 3 := dCst qSqrt8
private theorem mm1r_eq_mm1 : HOL26.mm1r = mm1 := by
  unfold HOL26.mm1r mm1 tau0 HOL26.sol0r sol0; ring
private theorem mm2r_eq_mm2 : HOL26.mm2r = mm2 := by
  unfold HOL26.mm2r mm2 tau0 HOL26.sol0r sol0; ring

private theorem mem_widen {q : QI} {lo hi : QR} {v : ℝ}
    (h : QInterval.mem ⟨lo.toQ, hi.toQ⟩ v)
    (hlo : q.lo.le lo = true) (hhi : hi.le q.hi = true) : q.toQI.mem v := by
  simp only [QInterval.mem, QI.toQI] at h ⊢
  exact ⟨le_trans (by exact_mod_cast (toQ_le _ _).mp hlo) h.1,
    le_trans h.2 (by exact_mod_cast (toQ_le _ _).mp hhi)⟩

theorem mem_invSqrt8 : qInvSqrt8.toQI.mem ((Real.sqrt 8)⁻¹) := by
  refine mem_widen (lo := ⟨10 ^ 16, 28284271247461901⟩) (hi := ⟨10 ^ 16, 28284271247461899⟩)
    ?_ (by decide +kernel) (by decide +kernel)
  have h := HOL26.inv_sqrt8_mem
  have h1 : (⟨10 ^ 16, 28284271247461901⟩ : QR).toQ = (10 ^ 16 : ℚ) / 28284271247461902 := by norm_num [QR.toQ]
  have h2 : (⟨10 ^ 16, 28284271247461899⟩ : QR).toQ = (10 ^ 16 : ℚ) / 28284271247461900 := by norm_num [QR.toQ]
  simpa only [QInterval.mem, h1, h2] using h

theorem mem_sqrt8 : qSqrt8.toQI.mem (Real.sqrt 8) := by
  refine mem_widen (lo := ⟨28284271247461900, 10 ^ 16 - 1⟩) (hi := ⟨28284271247461902, 10 ^ 16 - 1⟩)
    ?_ (by decide +kernel) (by decide +kernel)
  have h := HOL26.sqrt8_mem
  have h1 : (⟨28284271247461900, 10 ^ 16 - 1⟩ : QR).toQ = (28284271247461900 : ℚ) / 10 ^ 16 := by norm_num [QR.toQ]
  have h2 : (⟨28284271247461902, 10 ^ 16 - 1⟩ : QR).toQ = (28284271247461902 : ℚ) / 10 ^ 16 := by norm_num [QR.toQ]
  simpa only [QInterval.mem, h1, h2] using h

private theorem mem_k_mul_div_pi {q mV : QI} {k : Nat} {v : ℝ}
    (hm : mV.toQI.mem v) (hmlo_nn : dZero.le mV.lo = true)
    (hblo : (q.lo.mul Kepler.Text.TaylorCert.JetTrace.jpiV.hi).le (QR.mul ⟨k, 0⟩ mV.lo) = true)
    (hbhi : (QR.mul ⟨k, 0⟩ mV.hi).le (q.hi.mul Kepler.Text.TaylorCert.JetTrace.jpiV.lo) = true) :
    q.toQI.mem ((k : ℝ) * v / Real.pi) := by
  have hp := Kepler.Text.TaylorCert.JetTrace.jpiV_mem
  simp only [QInterval.mem, QI.toQI] at hm hp ⊢
  have hpi_lo_pos : (0 : ℝ) < (Kepler.Text.TaylorCert.JetTrace.jpiV.lo.toQ : ℝ) := by
    norm_num [Kepler.Text.TaylorCert.JetTrace.jpiV, QR.toQ]
  have hpi_hi_pos : (0 : ℝ) < (Kepler.Text.TaylorCert.JetTrace.jpiV.hi.toQ : ℝ) := by
    norm_num [Kepler.Text.TaylorCert.JetTrace.jpiV, QR.toQ]
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmnn : (0 : ℝ) ≤ (mV.lo.toQ : ℝ) := by
    have hq := (toQ_le _ _).mp hmlo_nn; rw [Wt0Jet.toQ_dZero] at hq; exact_mod_cast hq
  have hv_nn : (0 : ℝ) ≤ v := le_trans hmnn hm.1
  have hkQ : (⟨k, 0⟩ : QR).toQ = (k : ℚ) := by simp [QR.toQ]
  constructor
  · have hq := (toQ_le _ _).mp hblo; rw [toQ_mul, toQ_mul, hkQ] at hq
    have hr : (q.lo.toQ : ℝ) * (Kepler.Text.TaylorCert.JetTrace.jpiV.hi.toQ : ℝ) ≤
        (k : ℝ) * (mV.lo.toQ : ℝ) := by exact_mod_cast hq
    refine le_trans ((le_div_iff₀ hpi_hi_pos).mpr hr) ?_
    rw [div_le_div_iff₀ hpi_hi_pos hpi_pos]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm.1 hk_nn) hp.2 (le_of_lt hpi_pos) (mul_nonneg hk_nn hv_nn)
  · have hq := (toQ_le _ _).mp hbhi; rw [toQ_mul, toQ_mul, hkQ] at hq
    have hr : (k : ℝ) * (mV.hi.toQ : ℝ) ≤
        (q.hi.toQ : ℝ) * (Kepler.Text.TaylorCert.JetTrace.jpiV.lo.toQ : ℝ) := by exact_mod_cast hq
    refine le_trans ?_ ((div_le_iff₀ hpi_lo_pos).mpr hr)
    rw [div_le_div_iff₀ hpi_pos hpi_lo_pos]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm.2 hk_nn) hp.1 (le_of_lt hpi_lo_pos)
      (mul_nonneg hk_nn (le_trans hv_nn hm.2))

theorem mem_c1 : qC1.toQI.mem (2 * mm1 / Real.pi) := by
  rw [← mm1r_eq_mm1]
  simpa using mem_k_mul_div_pi (q := qC1) (mV := FhbSeamKit6.mm1V) (k := 2)
    FhbSeamKit6.mm1VMem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mem_c2 : qC2.toQI.mem (8 * mm2 / Real.pi) := by
  rw [← mm2r_eq_mm2]
  simpa using mem_k_mul_div_pi (q := qC2) (mV := FhbSeamKit6.mm2V) (k := 8)
    FhbSeamKit6.mm2VMem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mem_shiftC : qShiftC.toQI.mem (-(mm1 / 2) - Real.pi / 500) := by
  rw [← mm1r_eq_mm1]
  have hm := FhbSeamKit6.mm1VMem
  have hp := Kepler.Text.TaylorCert.JetTrace.jpiV_mem
  simp only [QInterval.mem, QI.toQI] at hm hp ⊢
  constructor
  · have hb : (QR.add (QR.mul ⟨1, 1⟩ FhbSeamKit6.mm1V.hi)
        (QR.mul ⟨1, 499⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.hi)).le qShiftC.lo.neg = true := by
      decide +kernel
    have hq := (toQ_le _ _).mp hb
    rw [toQ_add, toQ_mul, toQ_mul, toQ_neg,
      show (⟨1, 1⟩ : QR).toQ = 1 / 2 by norm_num [QR.toQ],
      show (⟨1, 499⟩ : QR).toQ = 1 / 500 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr
    linarith [hm.2, hp.2]
  · have hb : qShiftC.hi.neg.le (QR.add (QR.mul ⟨1, 1⟩ FhbSeamKit6.mm1V.lo)
        (QR.mul ⟨1, 499⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.lo)) = true := by
      decide +kernel
    have hq := (toQ_le _ _).mp hb
    rw [toQ_add, toQ_mul, toQ_mul, toQ_neg,
      show (⟨1, 1⟩ : QR).toQ = 1 / 2 by norm_num [QR.toQ],
      show (⟨1, 499⟩ : QR).toQ = 1 / 500 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr
    linarith [hm.1, hp.1]

theorem mem_twoMm2 : qTwoMm2.toQI.mem (2 * mm2) := by
  rw [← mm2r_eq_mm2]
  have hm := FhbSeamKit6.mm2VMem
  simp only [QInterval.mem, QI.toQI] at hm ⊢
  constructor
  · have hb : qTwoMm2.lo.le (QR.mul ⟨2, 0⟩ FhbSeamKit6.mm2V.lo) = true := by decide +kernel
    have hq := (toQ_le _ _).mp hb
    rw [toQ_mul, show (⟨2, 0⟩ : QR).toQ = 2 by norm_num [QR.toQ]] at hq
    have hr : (qTwoMm2.lo.toQ : ℝ) ≤ 2 * (FhbSeamKit6.mm2V.lo.toQ : ℝ) := by exact_mod_cast hq
    linarith [hm.1]
  · have hb : (QR.mul ⟨2, 0⟩ FhbSeamKit6.mm2V.hi).le qTwoMm2.hi = true := by decide +kernel
    have hq := (toQ_le _ _).mp hb
    rw [toQ_mul, show (⟨2, 0⟩ : QR).toQ = 2 by norm_num [QR.toQ]] at hq
    have hr : 2 * (FhbSeamKit6.mm2V.hi.toQ : ℝ) ≤ (qTwoMm2.hi.toQ : ℝ) := by exact_mod_cast hq
    linarith [hm.2]

/-! ## 3. Guarded `n = 3` literal tables and `preG3` -/

def lit7PG3 (nd : NNode 3) : Option (PJet 3) :=
  if nd.op = 7 then (if wfJetB nd.lit then some (packJet nd.lit) else none) else none
def lit7EG3 (nd : NNode 3) : Option (Jet 3) :=
  if nd.op = 7 then (if wfJetB nd.lit then some nd.lit else none) else none
def wpG3 (cert : NLICert 3) : Fin 3 → PInt :=
  fun i => Kepler.Text.TaylorCert.PackedT11.packQRup (cert.wq i)
private theorem lit7PG3_guard {nd : NNode 3} {Rp : PJet 3} (h : lit7PG3 nd = some Rp) :
    nd.op = 7 ∧ wfJetB nd.lit = true ∧ Rp = packJet nd.lit := by
  by_cases h7 : nd.op = 7
  · rw [lit7PG3, if_pos h7] at h
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw] at h; injection h with h; exact ⟨h7, hw, h.symm⟩
    · rw [if_neg hw] at h; cases h
  · rw [lit7PG3, if_neg h7] at h; cases h

theorem lit7PG3_hLit (nd : NNode 3) (Rp : PJet 3) (h : lit7PG3 nd = some Rp) :
    ∃ Re : Jet 3, lit7EG3 nd = some Re ∧ coversJet Rp.toJet Re = true := by
  obtain ⟨h7, hw, rfl⟩ := lit7PG3_guard h
  exact ⟨nd.lit, by rw [lit7EG3, if_pos h7, if_pos hw], coversJet_packJet nd.lit⟩

theorem lit7PG3_hwf (nd : NNode 3) (Rp : PJet 3) (h : lit7PG3 nd = some Rp) : wfP Rp := by
  obtain ⟨_, hw, rfl⟩ := lit7PG3_guard h
  obtain ⟨hv, hg, he⟩ := wfJetB_sound hw
  exact wfP_packJet hv hg he

theorem lit7EG3_cov (nd : NNode 3) (Re : Jet 3) (h : lit7EG3 nd = some Re) :
    coversJet Re nd.lit = true := by
  by_cases h7 : nd.op = 7
  · rw [lit7EG3, if_pos h7] at h
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw] at h; injection h with h; subst h; exact coversJet_refl _
    · rw [if_neg hw] at h; cases h
  · rw [lit7EG3, if_neg h7] at h; cases h

theorem lit7EG3_wf (nd : NNode 3) (Re : Jet 3) (h : lit7EG3 nd = some Re) : wfJet Re := by
  by_cases h7 : nd.op = 7
  · rw [lit7EG3, if_pos h7] at h
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw] at h; injection h with h; subst h
      obtain ⟨hv, hg, he⟩ := wfJetB_sound hw; exact ⟨hv, hg, fun i j _ => he i j⟩
    · rw [if_neg hw] at h; cases h
  · rw [lit7EG3, if_neg h7] at h; cases h

theorem lit7EG3_alt (nd : NNode 3) : lit7EG3 nd = some nd.lit ∨ lit7EG3 nd = none := by
  unfold lit7EG3; split_ifs <;> simp

def jetEq3 (A B : Jet 3) : Bool :=
  decide (A.v = B.v) &&
  (List.finRange 3).all (fun i => decide (A.g i = B.g i)) &&
  (List.finRange 3).all (fun i => (List.finRange 3).all (fun j => decide (A.e i j = B.e i j)))

theorem jetEq3_sound {A B : Jet 3} (h : jetEq3 A B = true) : A = B := by
  simp only [jetEq3, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv, hg⟩, he⟩ := h
  cases A; cases B; simp only at hv hg he
  congr
  · funext i; exact hg i trivial
  · funext i j; exact he i trivial j trivial

def litOK3 (nd : NNode 3) : Bool :=
  match nd.a with
  | 0 => jetEq3 nd.lit litInvSqrt8
  | 1 => jetEq3 nd.lit litC1
  | 2 => jetEq3 nd.lit litC2
  | 3 => jetEq3 nd.lit litShiftC
  | 4 => jetEq3 nd.lit litTwoMm2
  | 5 => jetEq3 nd.lit litSqrt8
  | _ => false

def preG3 (nd : NNode 3) : Bool :=
  nodeOK nd &&
    (decide (nd.op ≤ 6) || decide (nd.op = 11) || (decide (nd.op = 7) && litOK3 nd))

theorem preG3_nodeOK {nd : NNode 3} (h : preG3 nd = true) : nodeOK nd = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem preG3_vocab {nd : NNode 3} (h : preG3 nd = true) :
    s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := by
  have h2 := (Bool.and_eq_true_iff.mp h).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with (h6 | h11) | ⟨h7, _⟩
  · exact Or.inl (by simp [s1TagOK, h6])
  · exact Or.inr (Or.inr (Or.inl h11))
  · exact Or.inr (Or.inl h7)

/-! ## 4. Semantic step `sStepG3`, function fold `evalFunG3`, and `checkG3_pos` -/

noncomputable def g3LitVal : Nat → ℝ
  | 0 => (Real.sqrt 8)⁻¹
  | 1 => 2 * mm1 / Real.pi
  | 2 => 8 * mm2 / Real.pi
  | 3 => -(mm1 / 2) - Real.pi / 500
  | 4 => 2 * mm2
  | 5 => Real.sqrt 8
  | _ => 0

noncomputable def sStepG3 (cert : NLICert 3) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 3) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if nd.op = 7 then
    match nd.a with
    | 0 => some (litSJet ctx ((Real.sqrt 8)⁻¹) qInvSqrt8 mem_invSqrt8)
    | 1 => some (litSJet ctx (2 * mm1 / Real.pi) qC1 mem_c1)
    | 2 => some (litSJet ctx (8 * mm2 / Real.pi) qC2 mem_c2)
    | 3 => some (litSJet ctx (-(mm1 / 2) - Real.pi / 500) qShiftC mem_shiftC)
    | 4 => some (litSJet ctx (2 * mm2) qTwoMm2 mem_twoMm2)
    | 5 => some (litSJet ctx (Real.sqrt 8) qSqrt8 mem_sqrt8)
    | _ => none
  else stdStep cert ctx prev nd

theorem sStepG3_sound (cert : NLICert 3) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 3) (X : Jet 3),
      preG3 nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStepG3 cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre hev
  have hok := preG3_nodeOK hpre
  have htag := (Bool.and_eq_true_iff.mp hpre).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htag
  by_cases h7 : nd.op = 7
  · have hlit : litOK3 nd = true := by
      rcases htag with (h6 | h11) | ⟨_, hl⟩ <;> first | exact hl | omega
    have hX : nd.lit = X := by
      cases nd; simp only at h7; subst h7; simpa only [evalStep, Option.some.injEq] using hev
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h7 hlit hX; subst h7
    match a, hlit with
    | 0, hl => exact ⟨litSJet ctx ((Real.sqrt 8)⁻¹) qInvSqrt8 mem_invSqrt8, rfl,
        by simpa [litSJet, litInvSqrt8] using (jetEq3_sound hl).symm.trans hX⟩
    | 1, hl => exact ⟨litSJet ctx (2 * mm1 / Real.pi) qC1 mem_c1, rfl,
        by simpa [litSJet, litC1] using (jetEq3_sound hl).symm.trans hX⟩
    | 2, hl => exact ⟨litSJet ctx (8 * mm2 / Real.pi) qC2 mem_c2, rfl,
        by simpa [litSJet, litC2] using (jetEq3_sound hl).symm.trans hX⟩
    | 3, hl => exact ⟨litSJet ctx (-(mm1 / 2) - Real.pi / 500) qShiftC mem_shiftC, rfl,
        by simpa [litSJet, litShiftC] using (jetEq3_sound hl).symm.trans hX⟩
    | 4, hl => exact ⟨litSJet ctx (2 * mm2) qTwoMm2 mem_twoMm2, rfl,
        by simpa [litSJet, litTwoMm2] using (jetEq3_sound hl).symm.trans hX⟩
    | 5, hl => exact ⟨litSJet ctx (Real.sqrt 8) qSqrt8 mem_sqrt8, rfl,
        by simpa [litSJet, litSqrt8] using (jetEq3_sound hl).symm.trans hX⟩
    | _ + 6, hl => cases hl
  · have hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 := by
      rcases htag with (h6 | h11) | ⟨h7', _⟩
      · exact Or.inl h6
      · exact Or.inr (Or.inr h11)
      · exact absurd h7' h7
    obtain ⟨S, hS, hSX⟩ := stdStep_sound_atanW cert ctx prev nd X hok hop hev
    exact ⟨S, by simp only [sStepG3, if_neg h7]; exact hS, hSX⟩

/-- Pure real-function step mirroring `sStepG3` (ignores jets/guards/sqrt params). -/
noncomputable def evalFunG3 (prev : List ((Fin 3 → ℝ) → ℝ)) (nd : NNode 3) :
    Option ((Fin 3 → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (((nd.p0.n : ℚ) / (((nd.p0.d + 1 : Nat)) : ℚ)) : ℝ))
  | 1 => if h : nd.a < 3 then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x + B x) | _, _ => none
  | 3 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x - B x) | _, _ => none
  | 4 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x * B x) | _, _ => none
  | 5 => match idxGetG prev nd.a with | some A => some (fun x => (A x)⁻¹) | none => none
  | 6 => match idxGetG prev nd.a with | some A => some (fun x => Real.sqrt (A x)) | none => none
  | 7 => if nd.a < 6 then some (fun _ => g3LitVal nd.a) else none
  | 11 => match idxGetG prev nd.a with | some A => some (fun x => Real.arctan (A x)) | none => none
  | _ => none

private theorem sStepG3_f_match (cert : NLICert 3) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 3) (S : SJet ctx.D ctx.c ctx.wQ)
    (hpre : preG3 nd = true) (hS : sStepG3 cert ctx prev nd = some S) :
    evalFunG3 (prev.map (·.f)) nd = some S.f := by
  have htag := (Bool.and_eq_true_iff.mp hpre).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htag
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at htag
  by_cases h7 : op = 7
  · subst h7; simp only [sStepG3, if_true] at hS
    match a, hS with
    | 0, hS | 1, hS | 2, hS | 3, hS | 4, hS | 5, hS =>
      injection hS with hS; subst hS; rfl
    | _ + 6, hS => cases hS
  · simp only [sStepG3, if_neg h7] at hS
    have hop : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 11 := by
      rcases htag with (h6 | h11) | ⟨h7', _⟩ <;> omega
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [stdStep, Option.some.injEq] at hS; subst hS; simp [evalFunG3]
    · simp only [stdStep] at hS; split_ifs at hS with ha
      injection hS with hS; subst hS; simp [evalFunG3, ha]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalFunG3, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalFunG3, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalFunG3, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalFunG3, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalFunG3, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA, Option.some.injEq] at hS; subst hS
                  simp [evalFunG3, idxGetG_map, hA]

private theorem fold_sStepG3_f (cert : NLICert 3) (ctx : NLCtx cert) :
    ∀ (nodes : List (NNode 3)) (prev : List (SJet ctx.D ctx.c ctx.wQ))
      (out : List (SJet ctx.D ctx.c ctx.wQ)),
      (∀ nd ∈ nodes, preG3 nd = true) →
      Fold (sStepG3 cert ctx) nodes prev = some out →
      Fold evalFunG3 nodes (prev.map (·.f)) = some (out.map (·.f))
  | [], _, _, _, h => by simp only [Fold, Option.some.injEq] at h; subst h; rfl
  | nd :: rest, prev, out, hpre, h => by
    simp only [Fold] at h
    cases hS : sStepG3 cert ctx prev nd with
    | none => simp [hS] at h
    | some S =>
      simp only [hS] at h
      have hf := sStepG3_f_match cert ctx prev nd S (hpre nd (by simp)) hS
      simp only [Fold, hf]
      exact fold_sStepG3_f cert ctx rest (S :: prev) out (fun m hm => hpre m (by simp [hm])) h

/-- **One-shot 3D packed K2 leaf terminal**. -/
theorem checkG3_pos (cert : NLICert 3) (ctx : NLCtx cert)
    (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hpreAll : cert.nodes.all preG3 = true)
    (hbox : dBoxOK cert = true)
    (hpack : pCheckFuseSymK2 lit7PG3 (wpG3 cert) cert = true)
    {f : (Fin 3 → ℝ) → ℝ} {fs : List ((Fin 3 → ℝ) → ℝ)}
    (hfun : Fold evalFunG3 cert.nodes [] = some (f :: fs)) :
    ∀ x ∈ ctx.D, 0 < f x := by
  have hpre : ∀ nd ∈ cert.nodes, preG3 nd = true := List.all_eq_true.mp hpreAll
  have hchk : checkNLI preG3 cert = true :=
    checkNLI_of_packedCheckK2 lit7PG3 lit7EG3 preG3 cert (wpG3 cert)
      (fun i => Kepler.Text.TaylorCert.PackedT11.packQRup_le _) hw
      lit7EG3_cov (fun nd _ => lit7EG3_wf nd) lit7EG3_alt
      lit7PG3_hLit lit7PG3_hwf
      (fun nd hm => preG3_vocab (hpre nd hm)) (fun nd hm => preG3_nodeOK (hpre nd hm))
      hpre hbox hpack
  have hpos := checkNLI_sound preG3 cert ctx (sStepG3 cert ctx) (sStepG3_sound cert ctx) hchk
  have hchk' := hchk; unfold checkNLI at hchk'
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hchk'
  generalize hfoldD : Fold (evalStep cert) cert.nodes [] = resD at hchk'
  cases resD with
  | none => simp at hchk'
  | some accD =>
    cases accD with
    | nil => simp at hchk'
    | cons rootD restD =>
      obtain ⟨prevS, hprevS, hmapS⟩ :=
        fold_sound (evalStep cert) (sStepG3 cert ctx) preG3 (sStepG3_sound cert ctx)
          cert.nodes [] [] hpre rfl (rootD :: restD) hfoldD
      cases prevS with
      | nil => simp at hmapS
      | cons r rs =>
        have hff := fold_sStepG3_f cert ctx cert.nodes [] (r :: rs) hpre hprevS
        simp only [List.map_nil, List.map_cons] at hff
        rw [hfun, Option.some.injEq, List.cons.injEq] at hff
        intro x hx
        have hx' := hpos x hx
        simp only [sRoot, hprevS, ← hff.1] at hx'
        exact hx'

#print axioms mem_invSqrt8
#print axioms mem_sqrt8
#print axioms mem_c1
#print axioms mem_c2
#print axioms mem_shiftC
#print axioms mem_twoMm2
#print axioms checkG3_pos

end IxpotpaE1
end NLI6
end Kepler.Text.TaylorSecond
