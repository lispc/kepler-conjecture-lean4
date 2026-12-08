/-
Kepler.Text.TaylorSecond.NLI6.LP829Family.Kit829 — lane `lp-829-wave1-close-w2`
(2026-12-09).

Polymorphic `n`-dimensional packed-K2 certificate kit (`n = 5` for main Branch-S /
x4lb / den2 / den3, `n = 3` for the 8-corner derivative-P prerequisite):

* Seven tag-7 literal constants (`√(1833/1000)`, `2·√(833/1000)`, `arctan(√(833/1000))`,
  `π/2 + arctan(1/2)`, `π/2 - arctan(1/2)`, `const1 * (25/13)`, `(1 + const1) * π - 13/500`)
  and their exact `2^-96` packed enclosures with formal `mem_*` proofs;
* Guarded `lit7P829` / `lit7E829` / `pre829` (tags 0..6, 7, 11, 12);
* Semantic step `sStep829` (via `stdStep_sound_atanW12`), pure real-function fold
  `evalFun829`, and one-shot packed K2 terminal `check829_pos`;
* Generic exact-rational `BoxN n`, `PosTreeN n`, `boxOkBN`, and `leaf829_of_packed`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.SphereKit
import Kepler.Text.TaylorSecond.FhbSeamKit6
import Kepler.Text.TaylorSecond.NLI6.AtanHalf
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common
import Kepler.Text.TaylorCert.PackedToNLI6TermK2
import Kepler.Text.TaylorCert.PackedT11
import Kepler.Text.TaylorCert.PackedToNLI6LeafKit
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI dCst QR.toQ toQ_le toQ_lt
  toQ_mul toQ_add toQ_sub toQ_neg toQ_dZero)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace (coversJet coversJet_refl s1TagOK)
open Kepler.Text.TaylorCert.NliKit (litSJet mkCtx nliBox)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. Seven exact `2^-96` packed literal intervals -/

def pSqrtCp1 : PQI :=
  ⟨⟨107265686409791765430846687531⟩, ⟨107265686409791765430846687532⟩⟩
def pTwoSqrtC : PQI :=
  ⟨⟨144621239734377952486598020568⟩, ⟨144621239734377952486598020572⟩⟩
def pDih1 : PQI :=
  ⟨⟨58611501097961200554675838561⟩, ⟨58611504029403213582456329523⟩⟩
def pPi2PlusAh : PQI :=
  ⟨⟨161185253582895193420406659617⟩, ⟨161185255167458443706089552301⟩⟩
def pPi2MinusAh : PQI :=
  ⟨⟨87717358144772641524619102733⟩, ⟨87717359729335891810301995418⟩⟩
def pCLy : PQI :=
  ⟨⟨26736405194934066541048525517⟩, ⟨26736405215105613907633625110⟩⟩
def pConstSub : PQI :=
  ⟨⟨290520026041638733033143853535⟩, ⟨290520026074591541243366296042⟩⟩

def qSqrtCp1 : QI := pSqrtCp1.toQI
def qTwoSqrtC : QI := pTwoSqrtC.toQI
def qDih1 : QI := pDih1.toQI
def qPi2PlusAh : QI := pPi2PlusAh.toQI
def qPi2MinusAh : QI := pPi2MinusAh.toQI
def qCLy : QI := pCLy.toQI
def qConstSub : QI := pConstSub.toQI

def litSqrtCp1 (n : Nat) : Jet n := dCst qSqrtCp1
def litTwoSqrtC (n : Nat) : Jet n := dCst qTwoSqrtC
def litDih1 (n : Nat) : Jet n := dCst qDih1
def litPi2PlusAh (n : Nat) : Jet n := dCst qPi2PlusAh
def litPi2MinusAh (n : Nat) : Jet n := dCst qPi2MinusAh
def litCLy (n : Nat) : Jet n := dCst qCLy
def litConstSub (n : Nat) : Jet n := dCst qConstSub

/-! ## 2. Formal membership proofs for the seven literal constants -/

private theorem mem_widen {q : QI} {lo hi : QR} {v : ℝ}
    (hlo_v : (lo.toQ : ℝ) ≤ v) (hv_hi : v ≤ (hi.toQ : ℝ))
    (hlo : q.lo.le lo = true) (hhi : hi.le q.hi = true) : q.toQI.mem v := by
  simp only [QInterval.mem, QI.toQI]
  exact ⟨le_trans (by exact_mod_cast (toQ_le _ _).mp hlo) hlo_v,
    le_trans hv_hi (by exact_mod_cast (toQ_le _ _).mp hhi)⟩

private theorem mem_sqrt_qr {q : QI} {r : QR}
    (hr_nn : dZero.le r = true)
    (hlo_nn : dZero.le q.lo = true) (hhi_nn : dZero.le q.hi = true)
    (hlo_sq : (q.lo.mul q.lo).le r = true)
    (hhi_sq : r.le (q.hi.mul q.hi) = true) :
    q.toQI.mem (Real.sqrt (r.toQ : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (r.toQ : ℝ) := by
    have h := (toQ_le _ _).mp hr_nn; rw [toQ_dZero] at h; exact_mod_cast h
  have hlo0 : (0 : ℝ) ≤ (q.lo.toQ : ℝ) := by
    have h := (toQ_le _ _).mp hlo_nn; rw [toQ_dZero] at h; exact_mod_cast h
  have hhi0 : (0 : ℝ) ≤ (q.hi.toQ : ℝ) := by
    have h := (toQ_le _ _).mp hhi_nn; rw [toQ_dZero] at h; exact_mod_cast h
  have h1 : (q.lo.toQ : ℝ) * (q.lo.toQ : ℝ) ≤ (r.toQ : ℝ) := by
    have h := (toQ_le _ _).mp hlo_sq; rw [toQ_mul] at h; exact_mod_cast h
  have h2 : (r.toQ : ℝ) ≤ (q.hi.toQ : ℝ) * (q.hi.toQ : ℝ) := by
    have h := (toQ_le _ _).mp hhi_sq; rw [toQ_mul] at h; exact_mod_cast h
  simp only [QInterval.mem, QI.toQI]
  constructor
  · rw [Real.le_sqrt hlo0 hr0, sq]; exact h1
  · rw [Real.sqrt_le_left hhi0, sq]; exact h2

theorem mem_sqrtCp1 : qSqrtCp1.toQI.mem (Real.sqrt (1833 / 1000 : ℝ)) := by
  have hr : ((⟨1833, 999⟩ : QR).toQ : ℝ) = (1833 / 1000 : ℝ) := by norm_num [QR.toQ]
  rw [← hr]
  exact mem_sqrt_qr (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mem_twoSqrtC : qTwoSqrtC.toQI.mem (2 * Real.sqrt (833 / 1000 : ℝ)) := by
  have heq : 2 * Real.sqrt (833 / 1000 : ℝ) = Real.sqrt ((⟨3332, 999⟩ : QR).toQ : ℝ) := by
    have hr : ((⟨3332, 999⟩ : QR).toQ : ℝ) = 4 * (833 / 1000 : ℝ) := by norm_num [QR.toQ]
    rw [hr, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq]
  exact mem_sqrt_qr (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem atanHalf_bounds :
    ((231823797 / 500000000 : ℚ) : ℝ) ≤ Real.arctan (1 / 2 : ℝ) ∧
    Real.arctan (1 / 2 : ℝ) ≤ ((231823807 / 500000000 : ℚ) : ℝ) := by
  have hs_lo : (111803398 / 10 ^ 8 : ℝ) ≤ Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs_hi : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) ≤ (111803399 / 10 ^ 8 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hden_pos : (0 : ℝ) < Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) + 1 := by linarith
  have hh_lo : (23606797 / 10 ^ 8 : ℝ) ≤ halfatn (1 / 2 : ℝ) := by
    unfold halfatn
    rw [← div_eq_mul_inv, le_div_iff₀ hden_pos]
    nlinarith
  have hh_hi : halfatn (1 / 2 : ℝ) ≤ (23606798 / 10 ^ 8 : ℝ) := by
    unfold halfatn
    rw [← div_eq_mul_inv, div_le_iff₀ hden_pos]
    nlinarith
  have hat_lo : atanNLo (23606797 / 10 ^ 8 : ℝ) ≤ Real.arctan (halfatn (1 / 2 : ℝ)) :=
    atanNLo_le_arctan_of_le (by norm_num) hh_lo
  have hat_hi : Real.arctan (halfatn (1 / 2 : ℝ)) ≤ atanNHi (23606798 / 10 ^ 8 : ℝ) :=
    arctan_le_atanNHi_of_le (by norm_num) hh_hi
  have hnum_lo : (231823797 / 10 ^ 9 : ℝ) ≤ atanNLo (23606797 / 10 ^ 8 : ℝ) := by
    unfold atanNLo; norm_num
  have hnum_hi : atanNHi (23606798 / 10 ^ 8 : ℝ) ≤ (231823807 / 10 ^ 9 : ℝ) := by
    unfold atanNHi; norm_num
  have h2 := arctan_halfatn (1 / 2 : ℝ)
  push_cast
  constructor <;> linarith

theorem mem_dih1 : qDih1.toQI.mem (Real.arctan (Real.sqrt (833 / 1000 : ℝ))) := by
  have hsc_lo : (91268833 / 10 ^ 8 : ℝ) ≤ Real.sqrt (833 / 1000 : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsc_hi : Real.sqrt (833 / 1000 : ℝ) ≤ (91268834 / 10 ^ 8 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq : 1 + Real.sqrt (833 / 1000 : ℝ) ^ 2 = 1833 / 1000 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 833 / 1000)]; norm_num
  have hsp_lo : (135388330 / 10 ^ 8 : ℝ) ≤ Real.sqrt (1 + Real.sqrt (833 / 1000 : ℝ) ^ 2) := by
    rw [hsq, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsp_hi : Real.sqrt (1 + Real.sqrt (833 / 1000 : ℝ) ^ 2) ≤ (135388331 / 10 ^ 8 : ℝ) := by
    rw [hsq, Real.sqrt_le_left (by norm_num)]; norm_num
  have hden_pos : (0 : ℝ) < Real.sqrt (1 + Real.sqrt (833 / 1000 : ℝ) ^ 2) + 1 := by linarith
  have hh_lo : (38773728 / 10 ^ 8 : ℝ) ≤ halfatn (Real.sqrt (833 / 1000 : ℝ)) := by
    unfold halfatn
    rw [← div_eq_mul_inv, le_div_iff₀ hden_pos]
    nlinarith
  have hh_hi : halfatn (Real.sqrt (833 / 1000 : ℝ)) ≤ (38773730 / 10 ^ 8 : ℝ) := by
    unfold halfatn
    rw [← div_eq_mul_inv, div_le_iff₀ hden_pos]
    nlinarith
  have hat_lo : atanNLo (38773728 / 10 ^ 8 : ℝ) ≤
      Real.arctan (halfatn (Real.sqrt (833 / 1000 : ℝ))) :=
    atanNLo_le_arctan_of_le (by norm_num) hh_lo
  have hat_hi : Real.arctan (halfatn (Real.sqrt (833 / 1000 : ℝ))) ≤
      atanNHi (38773730 / 10 ^ 8 : ℝ) :=
    arctan_le_atanNHi_of_le (by norm_num) hh_hi
  have hnum_lo : (739781149 / 2000000000 : ℝ) ≤ atanNLo (38773728 / 10 ^ 8 : ℝ) := by
    unfold atanNLo; norm_num
  have hnum_hi : atanNHi (38773730 / 10 ^ 8 : ℝ) ≤ (369890593 / 1000000000 : ℝ) := by
    unfold atanNHi; norm_num
  have h2 := arctan_halfatn (Real.sqrt (833 / 1000 : ℝ))
  refine mem_widen (lo := ⟨739781149, 999999999⟩) (hi := ⟨369890593, 499999999⟩)
    ?_ ?_ (by decide +kernel) (by decide +kernel)
  · rw [show (⟨739781149, 999999999⟩ : QR).toQ = (739781149 : ℚ) / 1000000000 by norm_num [QR.toQ]]
    push_cast; linarith
  · rw [show (⟨369890593, 499999999⟩ : QR).toQ = (369890593 : ℚ) / 500000000 by norm_num [QR.toQ]]
    push_cast; linarith

theorem mem_pi2PlusAh : qPi2PlusAh.toQI.mem (Real.pi / 2 + Real.arctan (1 / 2 : ℝ)) := by
  have hp := Kepler.Text.TaylorCert.JetTrace.jpiV_mem
  have ha := atanHalf_bounds
  simp only [QInterval.mem, QI.toQI] at hp ⊢
  have hlo : (qPi2PlusAh.lo.le
      (QR.add (QR.mul ⟨1, 1⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.lo) ⟨231823797, 499999999⟩)) = true := by
    decide +kernel
  have hhi : (QR.add (QR.mul ⟨1, 1⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.hi)
      ⟨231823807, 499999999⟩).le qPi2PlusAh.hi = true := by
    decide +kernel
  constructor
  · have hq := (toQ_le _ _).mp hlo
    rw [toQ_add, toQ_mul,
      show (⟨1, 1⟩ : QR).toQ = 1 / 2 by norm_num [QR.toQ],
      show (⟨231823797, 499999999⟩ : QR).toQ = (231823797 : ℚ) / 500000000 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr ha
    linarith [hp.1, ha.1]
  · have hq := (toQ_le _ _).mp hhi
    rw [toQ_add, toQ_mul,
      show (⟨1, 1⟩ : QR).toQ = 1 / 2 by norm_num [QR.toQ],
      show (⟨231823807, 499999999⟩ : QR).toQ = (231823807 : ℚ) / 500000000 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr ha
    linarith [hp.2, ha.2]

theorem mem_pi2MinusAh : qPi2MinusAh.toQI.mem (Real.pi / 2 - Real.arctan (1 / 2 : ℝ)) := by
  have hp := Kepler.Text.TaylorCert.JetTrace.jpiV_mem
  have ha := atanHalf_bounds
  simp only [QInterval.mem, QI.toQI] at hp ⊢
  have hlo : (qPi2MinusAh.lo.le
      (QR.sub (QR.mul ⟨1, 1⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.lo) ⟨231823807, 499999999⟩)) = true := by
    decide +kernel
  have hhi : (QR.sub (QR.mul ⟨1, 1⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.hi)
      ⟨231823797, 499999999⟩).le qPi2MinusAh.hi = true := by
    decide +kernel
  constructor
  · have hq := (toQ_le _ _).mp hlo
    rw [toQ_sub, toQ_mul,
      show (⟨1, 1⟩ : QR).toQ = 1 / 2 by norm_num [QR.toQ],
      show (⟨231823807, 499999999⟩ : QR).toQ = (231823807 : ℚ) / 500000000 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr ha
    linarith [hp.1, ha.2]
  · have hq := (toQ_le _ _).mp hhi
    rw [toQ_sub, toQ_mul,
      show (⟨1, 1⟩ : QR).toQ = 1 / 2 by norm_num [QR.toQ],
      show (⟨231823797, 499999999⟩ : QR).toQ = (231823797 : ℚ) / 500000000 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr ha
    linarith [hp.2, ha.1]

private theorem const1r_eq_const1 : HOL26.const1r = const1 := by
  have hsol := HOL26.sol0r_eq
  have hcon := T11Pilot.const1_eq_arctan
  have hinv : ((Real.sqrt 8)⁻¹ : ℝ) = 1 / Real.sqrt 8 := (one_div _).symm
  unfold HOL26.const1r
  rw [hsol, hinv, hcon]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

theorem mem_cLy : qCLy.toQI.mem (const1 * (25 / 13 : ℝ)) := by
  rw [← const1r_eq_const1]
  have hc := FhbSeamKit6.c1VMem
  simp only [QInterval.mem, QI.toQI] at hc ⊢
  constructor
  · have hb : qCLy.lo.le (QR.mul FhbSeamKit6.c1V.lo ⟨25, 12⟩) = true := by decide +kernel
    have hq := (toQ_le _ _).mp hb
    rw [toQ_mul, show (⟨25, 12⟩ : QR).toQ = 25 / 13 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr
    linarith [hc.1]
  · have hb : (QR.mul FhbSeamKit6.c1V.hi ⟨25, 12⟩).le qCLy.hi = true := by decide +kernel
    have hq := (toQ_le _ _).mp hb
    rw [toQ_mul, show (⟨25, 12⟩ : QR).toQ = 25 / 13 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr
    linarith [hc.2]

theorem mem_constSub : qConstSub.toQI.mem ((1 + const1) * Real.pi - 13 / 500) := by
  have heq : (1 + const1) * Real.pi - 13 / 500 = Real.pi + HOL26.sol0r - 13 / 500 := by
    rw [← const1r_eq_const1]
    unfold HOL26.const1r
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [heq]
  have hp := Kepler.Text.TaylorCert.JetTrace.jpiV_mem
  have hs := FhbSeamKit6.sol0VMem
  simp only [QInterval.mem, QI.toQI] at hp hs ⊢
  constructor
  · have hb : qConstSub.lo.le
        (QR.sub (QR.add Kepler.Text.TaylorCert.JetTrace.jpiV.lo FhbSeamKit6.sol0V.lo) ⟨13, 499⟩) = true := by
      decide +kernel
    have hq := (toQ_le _ _).mp hb
    rw [toQ_sub, toQ_add, show (⟨13, 499⟩ : QR).toQ = 13 / 500 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr
    linarith [hp.1, hs.1]
  · have hb : (QR.sub (QR.add Kepler.Text.TaylorCert.JetTrace.jpiV.hi FhbSeamKit6.sol0V.hi) ⟨13, 499⟩).le
        qConstSub.hi = true := by
      decide +kernel
    have hq := (toQ_le _ _).mp hb
    rw [toQ_sub, toQ_add, show (⟨13, 499⟩ : QR).toQ = 13 / 500 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr
    linarith [hp.2, hs.2]

/-! ## 3. Polymorphic `{n : Nat}` literal tables, `pre829`, `sStep829`, `evalFun829`, `check829_pos` -/

def lit7P829 {n : Nat} (nd : NNode n) : Option (PJet n) :=
  if nd.op = 7 then (if wfJetB nd.lit then some (packJet nd.lit) else none) else none

def lit7E829 {n : Nat} (nd : NNode n) : Option (Jet n) :=
  if nd.op = 7 then (if wfJetB nd.lit then some nd.lit else none) else none

def wp829 {n : Nat} (cert : NLICert n) : Fin n → PInt :=
  fun i => Kepler.Text.TaylorCert.PackedT11.packQRup (cert.wq i)

private theorem lit7P829_guard {n : Nat} {nd : NNode n} {Rp : PJet n}
    (h : lit7P829 nd = some Rp) :
    nd.op = 7 ∧ wfJetB nd.lit = true ∧ Rp = packJet nd.lit := by
  by_cases h7 : nd.op = 7
  · rw [lit7P829, if_pos h7] at h
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw] at h; injection h with h; exact ⟨h7, hw, h.symm⟩
    · rw [if_neg hw] at h; cases h
  · rw [lit7P829, if_neg h7] at h; cases h

theorem lit7P829_hLit {n : Nat} (nd : NNode n) (Rp : PJet n) (h : lit7P829 nd = some Rp) :
    ∃ Re : Jet n, lit7E829 nd = some Re ∧ coversJet Rp.toJet Re = true := by
  obtain ⟨h7, hw, rfl⟩ := lit7P829_guard h
  exact ⟨nd.lit, by rw [lit7E829, if_pos h7, if_pos hw], coversJet_packJet nd.lit⟩

theorem lit7P829_hwf {n : Nat} (nd : NNode n) (Rp : PJet n) (h : lit7P829 nd = some Rp) : wfP Rp := by
  obtain ⟨_, hw, rfl⟩ := lit7P829_guard h
  obtain ⟨hv, hg, he⟩ := wfJetB_sound hw
  exact wfP_packJet hv hg he

theorem lit7E829_cov {n : Nat} (nd : NNode n) (Re : Jet n) (h : lit7E829 nd = some Re) :
    coversJet Re nd.lit = true := by
  by_cases h7 : nd.op = 7
  · rw [lit7E829, if_pos h7] at h
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw] at h; injection h with h; subst h; exact coversJet_refl _
    · rw [if_neg hw] at h; cases h
  · rw [lit7E829, if_neg h7] at h; cases h

theorem lit7E829_wf {n : Nat} (nd : NNode n) (Re : Jet n) (h : lit7E829 nd = some Re) : wfJet Re := by
  by_cases h7 : nd.op = 7
  · rw [lit7E829, if_pos h7] at h
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw] at h; injection h with h; subst h
      obtain ⟨hv, hg, he⟩ := wfJetB_sound hw; exact ⟨hv, hg, fun i j _ => he i j⟩
    · rw [if_neg hw] at h; cases h
  · rw [lit7E829, if_neg h7] at h; cases h

theorem lit7E829_alt {n : Nat} (nd : NNode n) :
    lit7E829 nd = some nd.lit ∨ lit7E829 nd = none := by
  unfold lit7E829; split_ifs <;> simp

def jetEqN {n : Nat} (A B : Jet n) : Bool :=
  decide (A.v = B.v) &&
  (List.finRange n).all (fun i => decide (A.g i = B.g i)) &&
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => decide (A.e i j = B.e i j)))

theorem jetEqN_sound {n : Nat} {A B : Jet n} (h : jetEqN A B = true) : A = B := by
  simp only [jetEqN, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv, hg⟩, he⟩ := h
  cases A; cases B; simp only at hv hg he
  congr
  · funext i; exact hg i trivial
  · funext i j; exact he i trivial j trivial

def litOK829 {n : Nat} (nd : NNode n) : Bool :=
  match nd.a with
  | 0 => jetEqN nd.lit (litSqrtCp1 n)
  | 1 => jetEqN nd.lit (litTwoSqrtC n)
  | 2 => jetEqN nd.lit (litDih1 n)
  | 3 => jetEqN nd.lit (litPi2PlusAh n)
  | 4 => jetEqN nd.lit (litPi2MinusAh n)
  | 5 => jetEqN nd.lit (litCLy n)
  | 6 => jetEqN nd.lit (litConstSub n)
  | _ => false

def pre829 {n : Nat} (nd : NNode n) : Bool :=
  nodeOK nd &&
    (decide (nd.op ≤ 6) || decide (nd.op = 11) || decide (nd.op = 12) ||
      (decide (nd.op = 7) && litOK829 nd))

theorem pre829_nodeOK {n : Nat} {nd : NNode n} (h : pre829 nd = true) : nodeOK nd = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem pre829_vocab {n : Nat} {nd : NNode n} (h : pre829 nd = true) :
    s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := by
  have h2 := (Bool.and_eq_true_iff.mp h).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ((h6 | h11) | h12) | ⟨h7, _⟩
  · exact Or.inl (by simp [s1TagOK, h6])
  · exact Or.inr (Or.inr (Or.inl h11))
  · exact Or.inr (Or.inr (Or.inr h12))
  · exact Or.inr (Or.inl h7)

noncomputable def val829 : Nat → ℝ
  | 0 => Real.sqrt (1833 / 1000 : ℝ)
  | 1 => 2 * Real.sqrt (833 / 1000 : ℝ)
  | 2 => Real.arctan (Real.sqrt (833 / 1000 : ℝ))
  | 3 => Real.pi / 2 + Real.arctan (1 / 2 : ℝ)
  | 4 => Real.pi / 2 - Real.arctan (1 / 2 : ℝ)
  | 5 => const1 * (25 / 13 : ℝ)
  | 6 => (1 + const1) * Real.pi - 13 / 500
  | _ => 0

noncomputable def sStep829 {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if nd.op = 7 then
    match nd.a with
    | 0 => some (litSJet ctx (Real.sqrt (1833 / 1000 : ℝ)) qSqrtCp1 mem_sqrtCp1)
    | 1 => some (litSJet ctx (2 * Real.sqrt (833 / 1000 : ℝ)) qTwoSqrtC mem_twoSqrtC)
    | 2 => some (litSJet ctx (Real.arctan (Real.sqrt (833 / 1000 : ℝ))) qDih1 mem_dih1)
    | 3 => some (litSJet ctx (Real.pi / 2 + Real.arctan (1 / 2 : ℝ)) qPi2PlusAh mem_pi2PlusAh)
    | 4 => some (litSJet ctx (Real.pi / 2 - Real.arctan (1 / 2 : ℝ)) qPi2MinusAh mem_pi2MinusAh)
    | 5 => some (litSJet ctx (const1 * (25 / 13 : ℝ)) qCLy mem_cLy)
    | 6 => some (litSJet ctx ((1 + const1) * Real.pi - 13 / 500) qConstSub mem_constSub)
    | _ => none
  else stdStep cert ctx prev nd

theorem sStep829_sound {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      pre829 nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep829 cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre hev
  have hok := pre829_nodeOK hpre
  have htag := (Bool.and_eq_true_iff.mp hpre).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htag
  by_cases h7 : nd.op = 7
  · have hlit : litOK829 nd = true := by
      rcases htag with ((h6 | h11) | h12) | ⟨_, hl⟩ <;> first | exact hl | omega
    have hX : nd.lit = X := by
      cases nd; simp only at h7; subst h7; simpa only [evalStep, Option.some.injEq] using hev
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h7 hlit hX; subst h7
    match a, hlit with
    | 0, hl => exact ⟨litSJet ctx (Real.sqrt (1833 / 1000 : ℝ)) qSqrtCp1 mem_sqrtCp1, rfl,
        by simpa [litSJet, litSqrtCp1] using (jetEqN_sound hl).symm.trans hX⟩
    | 1, hl => exact ⟨litSJet ctx (2 * Real.sqrt (833 / 1000 : ℝ)) qTwoSqrtC mem_twoSqrtC, rfl,
        by simpa [litSJet, litTwoSqrtC] using (jetEqN_sound hl).symm.trans hX⟩
    | 2, hl => exact ⟨litSJet ctx (Real.arctan (Real.sqrt (833 / 1000 : ℝ))) qDih1 mem_dih1, rfl,
        by simpa [litSJet, litDih1] using (jetEqN_sound hl).symm.trans hX⟩
    | 3, hl => exact ⟨litSJet ctx (Real.pi / 2 + Real.arctan (1 / 2 : ℝ)) qPi2PlusAh mem_pi2PlusAh, rfl,
        by simpa [litSJet, litPi2PlusAh] using (jetEqN_sound hl).symm.trans hX⟩
    | 4, hl => exact ⟨litSJet ctx (Real.pi / 2 - Real.arctan (1 / 2 : ℝ)) qPi2MinusAh mem_pi2MinusAh, rfl,
        by simpa [litSJet, litPi2MinusAh] using (jetEqN_sound hl).symm.trans hX⟩
    | 5, hl => exact ⟨litSJet ctx (const1 * (25 / 13 : ℝ)) qCLy mem_cLy, rfl,
        by simpa [litSJet, litCLy] using (jetEqN_sound hl).symm.trans hX⟩
    | 6, hl => exact ⟨litSJet ctx ((1 + const1) * Real.pi - 13 / 500) qConstSub mem_constSub, rfl,
        by simpa [litSJet, litConstSub] using (jetEqN_sound hl).symm.trans hX⟩
    | _ + 7, hl => cases hl
  · have hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 ∨ nd.op = 12 := by
      rcases htag with ((h6 | h11) | h12) | ⟨h7', _⟩
      · exact Or.inl h6
      · exact Or.inr (Or.inr (Or.inl h11))
      · exact Or.inr (Or.inr (Or.inr h12))
      · exact absurd h7' h7
    obtain ⟨S, hS, hSX⟩ := stdStep_sound_atanW12 cert ctx prev nd X hok hop hev
    exact ⟨S, by simp only [sStep829, if_neg h7]; exact hS, hSX⟩

/-- Pure real-function step mirroring `sStep829` (ignores jets/guards/sqrt params). -/
noncomputable def evalFun829 {n : Nat} (prev : List ((Fin n → ℝ) → ℝ)) (nd : NNode n) :
    Option ((Fin n → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (((nd.p0.n : ℚ) / (((nd.p0.d + 1 : Nat)) : ℚ)) : ℝ))
  | 1 => if h : nd.a < n then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x + B x) | _, _ => none
  | 3 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x - B x) | _, _ => none
  | 4 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x * B x) | _, _ => none
  | 5 => match idxGetG prev nd.a with | some A => some (fun x => (A x)⁻¹) | none => none
  | 6 => match idxGetG prev nd.a with | some A => some (fun x => Real.sqrt (A x)) | none => none
  | 7 => if nd.a < 7 then some (fun _ => val829 nd.a) else none
  | 11 => match idxGetG prev nd.a with | some A => some (fun x => Real.arctan (A x)) | none => none
  | 12 => match idxGetG prev nd.a with | some A => some (fun x => Real.arctan (A x)) | none => none
  | _ => none

private theorem sStep829_f_match {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (S : SJet ctx.D ctx.c ctx.wQ)
    (hpre : pre829 nd = true) (hS : sStep829 cert ctx prev nd = some S) :
    evalFun829 (prev.map (·.f)) nd = some S.f := by
  have htag := (Bool.and_eq_true_iff.mp hpre).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htag
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at htag
  by_cases h7 : op = 7
  · subst h7; simp only [sStep829, if_true] at hS
    match a, hS with
    | 0, hS | 1, hS | 2, hS | 3, hS | 4, hS | 5, hS | 6, hS =>
      injection hS with hS; subst hS; rfl
    | _ + 7, hS => cases hS
  · simp only [sStep829, if_neg h7] at hS
    have hop : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 11 ∨ op = 12 := by
      rcases htag with ((h6 | h11) | h12) | ⟨h7', _⟩ <;> omega
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [stdStep, Option.some.injEq] at hS; subst hS; simp [evalFun829]
    · simp only [stdStep] at hS; split_ifs at hS with ha
      injection hS with hS; subst hS; simp [evalFun829, ha]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalFun829, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalFun829, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalFun829, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalFun829, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalFun829, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA, Option.some.injEq] at hS; subst hS
                  simp [evalFun829, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA, Option.some.injEq] at hS; subst hS
                  simp [evalFun829, idxGetG_map, hA]

private theorem fold_sStep829_f {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (nodes : List (NNode n)) (prev : List (SJet ctx.D ctx.c ctx.wQ))
      (out : List (SJet ctx.D ctx.c ctx.wQ)),
      (∀ nd ∈ nodes, pre829 nd = true) →
      Fold (sStep829 cert ctx) nodes prev = some out →
      Fold evalFun829 nodes (prev.map (·.f)) = some (out.map (·.f))
  | [], _, _, _, h => by simp only [Fold, Option.some.injEq] at h; subst h; rfl
  | nd :: rest, prev, out, hpre, h => by
    simp only [Fold] at h
    cases hS : sStep829 cert ctx prev nd with
    | none => simp [hS] at h
    | some S =>
      simp only [hS] at h
      have hf := sStep829_f_match cert ctx prev nd S (hpre nd (by simp)) hS
      simp only [Fold, hf]
      exact fold_sStep829_f cert ctx rest (S :: prev) out (fun m hm => hpre m (by simp [hm])) h

/-- **One-shot polymorphic `n`-D packed K2 leaf terminal** (supports tags `0..7`, `11`, `12`). -/
theorem check829_pos {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hpreAll : cert.nodes.all pre829 = true)
    (hbox : dBoxOK cert = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 cert) cert = true)
    {f : (Fin n → ℝ) → ℝ} {fs : List ((Fin n → ℝ) → ℝ)}
    (hfun : Fold evalFun829 cert.nodes [] = some (f :: fs)) :
    ∀ x ∈ ctx.D, 0 < f x := by
  have hpre : ∀ nd ∈ cert.nodes, pre829 nd = true := List.all_eq_true.mp hpreAll
  have hchk : checkNLI pre829 cert = true :=
    checkNLI_of_packedCheckK2 lit7P829 lit7E829 pre829 cert (wp829 cert)
      (fun i => Kepler.Text.TaylorCert.PackedT11.packQRup_le _) hw
      lit7E829_cov (fun nd _ => lit7E829_wf nd) lit7E829_alt
      lit7P829_hLit lit7P829_hwf
      (fun nd hm => pre829_vocab (hpre nd hm)) (fun nd hm => pre829_nodeOK (hpre nd hm))
      hpre hbox hpack
  have hpos := checkNLI_sound pre829 cert ctx (sStep829 cert ctx) (sStep829_sound cert ctx) hchk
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
        fold_sound (evalStep cert) (sStep829 cert ctx) pre829 (sStep829_sound cert ctx)
          cert.nodes [] [] hpre rfl (rootD :: restD) hfoldD
      cases prevS with
      | nil => simp at hmapS
      | cons r rs =>
        have hff := fold_sStep829_f cert ctx cert.nodes [] (r :: rs) hpre hprevS
        simp only [List.map_nil, List.map_cons] at hff
        rw [hfun, Option.some.injEq, List.cons.injEq] at hff
        intro x hx
        have hx' := hpos x hx
        simp only [sRoot, hprevS, ← hff.1] at hx'
        exact hx'

/-! ## 4. Polymorphic exact-rational `BoxN n`, `PosTreeN n`, and `boxOkBN` -/

structure BoxN (n : Nat) where
  lo : Fin n → QR
  hi : Fin n → QR

namespace BoxN

def mem {n : Nat} (b : BoxN n) (x : Fin n → ℝ) : Prop :=
  ∀ i, ((b.lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((b.hi i).toQ : ℝ)

end BoxN

def splitOKN {n : Nat} (b bl br : BoxN n) (d : Fin n) (c : QR) : Prop :=
  (∀ i, i ≠ d → bl.lo i = b.lo i ∧ bl.hi i = b.hi i ∧
                br.lo i = b.lo i ∧ br.hi i = b.hi i) ∧
  (bl.lo d = b.lo d ∧ bl.hi d = c ∧ br.lo d = c ∧ br.hi d = b.hi d)

def splitOKNB {n : Nat} (b bl br : BoxN n) (d : Fin n) (c : QR) : Bool :=
  ((List.finRange n).all fun i =>
      decide (i ≠ d → bl.lo i = b.lo i ∧ bl.hi i = b.hi i ∧
                        br.lo i = b.lo i ∧ br.hi i = b.hi i)) &&
    decide (bl.lo d = b.lo d ∧ bl.hi d = c ∧ br.lo d = c ∧ br.hi d = b.hi d)

theorem splitOKNB_sound {n : Nat} {b bl br : BoxN n} {d : Fin n} {c : QR}
    (h : splitOKNB b bl br d c = true) : splitOKN b bl br d c := by
  simp only [splitOKNB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun i hi => of_decide_eq_true (h.1 i (List.mem_finRange i)) hi,
    of_decide_eq_true h.2⟩

inductive PosTreeN (n : Nat) (P : (Fin n → ℝ) → Prop) where
  | leaf (b : BoxN n) (h : ∀ x, b.mem x → P x) : PosTreeN n P
  | node (b : BoxN n) (d : Fin n) (c : QR) (l r : PosTreeN n P) : PosTreeN n P

namespace PosTreeN

def box {n : Nat} {P : (Fin n → ℝ) → Prop} : PosTreeN n P → BoxN n
  | .leaf b _ => b
  | .node b _ _ _ _ => b

def coversB {n : Nat} {P : (Fin n → ℝ) → Prop} : PosTreeN n P → Bool
  | .leaf _ _ => true
  | .node b d c l r =>
      splitOKNB b l.box r.box d c && l.coversB && r.coversB

theorem covers_point {n : Nat} {P : (Fin n → ℝ) → Prop} (t : PosTreeN n P)
    (hcov : t.coversB = true) {x : Fin n → ℝ} (hx : t.box.mem x) : P x := by
  induction t with
  | leaf b hb => exact hb x hx
  | node b d c l r ihl ihr =>
    have h' : (splitOKNB b l.box r.box d c && l.coversB && r.coversB) = true := hcov
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨hs, hl⟩, hr⟩ := h'
    have hs' := splitOKNB_sound hs
    rcases le_total (x d) ((c.toQ : ℚ) : ℝ) with hle | hge
    · refine ihl hl (fun i => ?_)
      by_cases hid : i = d
      · subst hid; rw [hs'.2.1, hs'.2.2.1]; exact ⟨(hx i).1, hle⟩
      · have hi := hs'.1 i hid; rw [hi.1, hi.2.1]; exact hx i
    · refine ihr hr (fun i => ?_)
      by_cases hid : i = d
      · subst hid; rw [hs'.2.2.2.1, hs'.2.2.2.2]; exact ⟨hge, (hx i).2⟩
      · have hi := hs'.1 i hid; rw [hi.2.2.1, hi.2.2.2]; exact hx i

end PosTreeN

def boxOkBN {n : Nat} (lo hi cq wq : Fin n → QR) : Bool :=
  (List.finRange n).all (fun i =>
    (lo i).le (cq i) && (cq i).le (hi i) &&
    ((cq i).sub (lo i)).le (wq i) && ((hi i).sub (cq i)).le (wq i) &&
    dZero.le (wq i))

theorem boxOkBN_all {n : Nat} {lo hi cq wq : Fin n → QR}
    (h : boxOkBN lo hi cq wq = true) (i : Fin n) :
    (lo i).toQ ≤ (cq i).toQ ∧ (cq i).toQ ≤ (hi i).toQ ∧
    (cq i).toQ - (lo i).toQ ≤ (wq i).toQ ∧ (hi i).toQ - (cq i).toQ ≤ (wq i).toQ ∧
    (0 : ℚ) ≤ (wq i).toQ := by
  have hi_b := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at hi_b
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hi_b
  refine ⟨(toQ_le _ _).mp h1, (toQ_le _ _).mp h2, ?_, ?_, ?_⟩
  · have h3' := (toQ_le _ _).mp h3; rwa [toQ_sub] at h3'
  · have h4' := (toQ_le _ _).mp h4; rwa [toQ_sub] at h4'
  · have h5' := (toQ_le _ _).mp h5; rwa [toQ_dZero] at h5'

theorem dBoxOK_of_boxOkBN {n : Nat} (cert : NLICert n)
    (h : boxOkBN cert.lo cert.hi cert.cq cert.wq = true) :
    dBoxOK cert = true := by
  unfold dBoxOK
  apply List.all_eq_true.mpr
  intro i _
  have ha := boxOkBN_all h i
  exact (toQ_le _ _).mpr (le_trans ha.1 ha.2.1)

noncomputable def mkCtxOfN {n : Nat} (cert : NLICert n)
    (h : boxOkBN cert.lo cert.hi cert.cq cert.wq = true) : NLCtx cert :=
  mkCtx cert
    (fun i => by exact_mod_cast (boxOkBN_all h i).1)
    (fun i => by exact_mod_cast (boxOkBN_all h i).2.1)
    (fun i => by exact_mod_cast (boxOkBN_all h i).2.2.1)
    (fun i => by exact_mod_cast (boxOkBN_all h i).2.2.2.1)

/-- Generic leaf terminal: given a pre-proved `pre829` and `evalFun829` fold,
a single `boxOkBN` + `pCheckFuseSymK2` decision proves `∀ x, b.mem x → 0 < f x`. -/
theorem leaf829_of_packed {n : Nat} (lo hi cq wq : Fin n → QR) (nodes : List (NNode n))
    {f : (Fin n → ℝ) → ℝ}
    (hpreAll : nodes.all pre829 = true)
    (hfun : ∃ fs, Fold evalFun829 nodes [] = some (f :: fs))
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, nodes⟩)
      ⟨lo, hi, cq, wq, nodes⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < f x := by
  let cert : NLICert n := ⟨lo, hi, cq, wq, nodes⟩
  obtain ⟨fs, hfs⟩ := hfun
  have hpos := check829_pos cert (mkCtxOfN cert hok)
    (fun i => (boxOkBN_all hok i).2.2.2.2)
    hpreAll (dBoxOK_of_boxOkBN cert hok) hpack hfs
  intro x hx
  exact hpos x hx

#print axioms mem_sqrtCp1
#print axioms mem_twoSqrtC
#print axioms mem_dih1
#print axioms mem_pi2PlusAh
#print axioms mem_pi2MinusAh
#print axioms mem_cLy
#print axioms mem_constSub
#print axioms check829_pos
#print axioms PosTreeN.covers_point
#print axioms leaf829_of_packed

end LP829Family
end NLI6
end Kepler.Text.TaylorSecond
