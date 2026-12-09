/-
Kepler.Text.TaylorSecond.NLI6.LP829Family.KitSib — lane `lp-829-wave23-close-w1`
(2026-12-09).

Shared polymorphic `{n : Nat}` packed-K2 literal kit for the 4 remaining LP 829 siblings
(`6404645741`, `1968758929`, `6723997360`, `2513405547`). Reuses `Kit829` shared constants
(`Pi2PlusAh`, `Pi2MinusAh`, `CLy`), `lit7P829`/`lit7E829`, `BoxN`, `PosTreeN`, `boxOkBN`,
and adds the 16 exact `2^-96` packed intervals + formal `mem_*` proofs, `preSib`/`sStepSib`,
`evalFunSib`, `checkSib_pos`, `leafSib_of_packed`, and `boxSubB`.

Generated whole-file by `emit_wave23.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Kit829
import Kepler.Text.TaylorSecond.NLI6.LP829Family.ArctanShift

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

/-! ## 1. Sibling identifier and 16 exact `2^-96` packed literal intervals -/

inductive SibId where
  | s640
  | s196
  | s672
  | s251
  deriving DecidableEq

def pSqrtCp1_640 : PQI := ⟨⟨135245977599767408926686764104⟩, ⟨135245977599767408926686764105⟩⟩
def pTwoSqrtC_640 : PQI := ⟨⟨219220188135400586166802952221⟩, ⟨219220188135400586166802952222⟩⟩
def pDih1_640 : PQI := ⟨⟨74864257068405683111370436527⟩, ⟨74864257242707640643148120047⟩⟩
def pConstSub_640 : PQI := ⟨⟨304860323456720578137575308545⟩, ⟨304860323489673386347797751053⟩⟩
def qSqrtCp1_640 : QI := pSqrtCp1_640.toQI
def qTwoSqrtC_640 : QI := pTwoSqrtC_640.toQI
def qDih1_640 : QI := pDih1_640.toQI
def qConstSub_640 : QI := pConstSub_640.toQI
def litSqrtCp1_640 (n : Nat) : Jet n := dCst qSqrtCp1_640
def litTwoSqrtC_640 (n : Nat) : Jet n := dCst qTwoSqrtC_640
def litDih1_640 (n : Nat) : Jet n := dCst qDih1_640
def litConstSub_640 (n : Nat) : Jet n := dCst qConstSub_640

def pSqrtCp1_196 : PQI := ⟨⟨156463084361800994693609704731⟩, ⟨156463084361800994693609704732⟩⟩
def pTwoSqrtC_196 : PQI := ⟨⟨269841398103562858153013815397⟩, ⟨269841398103562858153013815398⟩⟩
def pDih1_196 : PQI := ⟨⟨82383560564423330428937045325⟩, ⟨82383560865490347983537668994⟩⟩
def pConstSub_196 : PQI := ⟨⟨309217872395005116705220225814⟩, ⟨309217872427957924915442668321⟩⟩
def qSqrtCp1_196 : QI := pSqrtCp1_196.toQI
def qTwoSqrtC_196 : QI := pTwoSqrtC_196.toQI
def qDih1_196 : QI := pDih1_196.toQI
def qConstSub_196 : QI := pConstSub_196.toQI
def litSqrtCp1_196 (n : Nat) : Jet n := dCst qSqrtCp1_196
def litTwoSqrtC_196 (n : Nat) : Jet n := dCst qTwoSqrtC_196
def litDih1_196 (n : Nat) : Jet n := dCst qDih1_196
def litConstSub_196 (n : Nat) : Jet n := dCst qConstSub_196

def pSqrtCp1_672 : PQI := ⟨⟨178043151409153443622114383269⟩, ⟨178043151409153443622114383270⟩⟩
def pTwoSqrtC_672 : PQI := ⟨⟨318887202805732278532983089089⟩, ⟨318887202805732278532983089090⟩⟩
def pDih1_672 : PQI := ⟨⟨87913834020905172787397422462⟩, ⟨87913834195207130319175105981⟩⟩
def pConstSub_672 : PQI := ⟨⟨312426612976832822377758755802⟩, ⟨312426613009785630587981198310⟩⟩
def qSqrtCp1_672 : QI := pSqrtCp1_672.toQI
def qTwoSqrtC_672 : QI := pTwoSqrtC_672.toQI
def qDih1_672 : QI := pDih1_672.toQI
def qConstSub_672 : QI := pConstSub_672.toQI
def litSqrtCp1_672 (n : Nat) : Jet n := dCst qSqrtCp1_672
def litTwoSqrtC_672 (n : Nat) : Jet n := dCst qTwoSqrtC_672
def litDih1_672 (n : Nat) : Jet n := dCst qDih1_672
def litConstSub_672 (n : Nat) : Jet n := dCst qConstSub_672

def pSqrtCp1_251 : PQI := ⟨⟨221496211578065640544586738315⟩, ⟨221496211578065640544586738316⟩⟩
def pTwoSqrtC_251 : PQI := ⟨⟨413683308863427743445597792951⟩, ⟨413683308863427743445597792952⟩⟩
def pDih1_251 : PQI := ⟨⟨95469741435064650320224009164⟩, ⟨95469741767822932880530367870⟩⟩
def pConstSub_251 : PQI := ⟨⟨317616057621517136490135884549⟩, ⟨317616057654469944700358327057⟩⟩
def qSqrtCp1_251 : QI := pSqrtCp1_251.toQI
def qTwoSqrtC_251 : QI := pTwoSqrtC_251.toQI
def qDih1_251 : QI := pDih1_251.toQI
def qConstSub_251 : QI := pConstSub_251.toQI
def litSqrtCp1_251 (n : Nat) : Jet n := dCst qSqrtCp1_251
def litTwoSqrtC_251 (n : Nat) : Jet n := dCst qTwoSqrtC_251
def litDih1_251 (n : Nat) : Jet n := dCst qDih1_251
def litConstSub_251 (n : Nat) : Jet n := dCst qConstSub_251

/-! ## 2. Formal membership proofs for the 16 sibling literal constants -/

private theorem mem_sqrt_qr_sib {q : QI} {r : QR}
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

private theorem const1r_eq_const1_sib : HOL26.const1r = const1 := by
  have hsol := HOL26.sol0r_eq
  have hcon := T11Pilot.const1_eq_arctan
  have hinv : ((Real.sqrt 8)⁻¹ : ℝ) = 1 / Real.sqrt 8 := (one_div _).symm
  unfold HOL26.const1r
  rw [hsol, hinv, hcon]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private theorem mem_constSub_sib {q : QI} {Tq : QR}
    (hlo : q.lo.le (QR.add (QR.add Kepler.Text.TaylorCert.JetTrace.jpiV.lo FhbSeamKit6.sol0V.lo) Tq) = true)
    (hhi : (QR.add (QR.add Kepler.Text.TaylorCert.JetTrace.jpiV.hi FhbSeamKit6.sol0V.hi) Tq).le q.hi = true) :
    q.toQI.mem ((1 + const1) * Real.pi + (Tq.toQ : ℝ)) := by
  have heq : (1 + const1) * Real.pi + (Tq.toQ : ℝ) = Real.pi + HOL26.sol0r + (Tq.toQ : ℝ) := by
    rw [← const1r_eq_const1_sib]
    unfold HOL26.const1r
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [heq]
  have hp := Kepler.Text.TaylorCert.JetTrace.jpiV_mem
  have hs := FhbSeamKit6.sol0VMem
  simp only [QInterval.mem, QI.toQI] at hp hs ⊢
  constructor
  · have hq := (toQ_le _ _).mp hlo
    rw [toQ_add, toQ_add] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr
    linarith [hp.1, hs.1]
  · have hq := (toQ_le _ _).mp hhi
    rw [toQ_add, toQ_add] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr
    linarith [hp.2, hs.2]

private theorem mem_dih1_gt1 {q : QI} {c : ℝ} (hc : 0 < c)
    {tlo thi slo shi hlo hhi : ℝ} {aloQ ahiQ : QR}
    (htlo0 : 0 ≤ tlo) (hthi0 : 0 ≤ thi) (hslo0 : 0 ≤ slo) (hshi0 : 0 ≤ shi)
    (hhlo0 : 0 ≤ hlo)
    (ht1 : tlo ^ 2 * c ≤ 1) (ht2 : 1 ≤ thi ^ 2 * c)
    (hs1 : slo ^ 2 * c ≤ c + 1) (hs2 : c + 1 ≤ shi ^ 2 * c)
    (hh1 : hlo * (shi + 1) ≤ tlo) (hh2 : thi ≤ hhi * (slo + 1))
    (ha1 : (aloQ.toQ : ℝ) ≤ atanNLo hlo) (ha2 : atanNHi hhi ≤ (ahiQ.toQ : ℝ))
    (hloB : q.lo.le (QR.sub (QR.mul ⟨1, 1⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.lo) (QR.mul ⟨2, 0⟩ ahiQ)) = true)
    (hhiB : (QR.sub (QR.mul ⟨1, 1⟩ Kepler.Text.TaylorCert.JetTrace.jpiV.hi) (QR.mul ⟨2, 0⟩ aloQ)).le q.hi = true) :
    q.toQI.mem (Real.arctan (Real.sqrt c)) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt (le_of_lt hc)
  set t := (Real.sqrt c)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hsc
  have ht2_eq : t ^ 2 = c⁻¹ := by simp only [t, inv_pow, hsc2]
  have ht_lo : tlo ≤ t := by
    have hmul : (tlo * Real.sqrt c) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, hsc2, one_pow]; exact ht1
    have hle : tlo * Real.sqrt c ≤ 1 := by nlinarith [mul_nonneg htlo0 (le_of_lt hsc)]
    rw [show t = 1 / Real.sqrt c from (one_div _).symm, le_div_iff₀ hsc]; exact hle
  have ht_hi : t ≤ thi := by
    have hmul : 1 ^ 2 ≤ (thi * Real.sqrt c) ^ 2 := by
      rw [mul_pow, hsc2, one_pow]; exact ht2
    have hle : 1 ≤ thi * Real.sqrt c := by nlinarith [mul_nonneg hthi0 (le_of_lt hsc)]
    rw [show t = 1 / Real.sqrt c from (one_div _).symm, div_le_iff₀ hsc]; exact hle
  have h1t2 : 1 + t ^ 2 = (c + 1) / c := by
    rw [ht2_eq]; have hcne : c ≠ 0 := ne_of_gt hc; field_simp [hcne]
  have hs_lo : slo ≤ Real.sqrt (1 + t ^ 2) := by
    rw [h1t2, Real.le_sqrt hslo0 (by positivity), le_div_iff₀ hc]; exact hs1
  have hs_hi : Real.sqrt (1 + t ^ 2) ≤ shi := by
    rw [h1t2, Real.sqrt_le_left hshi0, div_le_iff₀ hc]; exact hs2
  have hden_pos : 0 < Real.sqrt (1 + t ^ 2) + 1 := by linarith [Real.sqrt_nonneg (1 + t ^ 2)]
  have hhh_lo : hlo ≤ halfatn t := by
    unfold halfatn; rw [← div_eq_mul_inv, le_div_iff₀ hden_pos]; nlinarith
  have hhh_hi : halfatn t ≤ hhi := by
    unfold halfatn; rw [← div_eq_mul_inv, div_le_iff₀ hden_pos]; nlinarith
  have hat_lo : (aloQ.toQ : ℝ) ≤ Real.arctan (halfatn t) :=
    le_trans ha1 (atanNLo_le_arctan_of_le hhlo0 hhh_lo)
  have hat_hi : Real.arctan (halfatn t) ≤ (ahiQ.toQ : ℝ) :=
    le_trans (arctan_le_atanNHi_of_le (le_trans hhlo0 (le_trans hhh_lo hhh_hi)) hhh_hi) ha2
  have hcomp := arctan_complement hsc
  have hhalf := arctan_halfatn t
  have hpi := Kepler.Text.TaylorCert.JetTrace.jpiV_mem
  simp only [QInterval.mem, QI.toQI] at hpi ⊢
  constructor
  · have hq := (toQ_le _ _).mp hloB
    rw [toQ_sub, toQ_mul, toQ_mul,
      show (⟨1, 1⟩ : QR).toQ = 1 / 2 by norm_num [QR.toQ],
      show (⟨2, 0⟩ : QR).toQ = 2 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr
    linarith [hpi.1, hat_hi, hcomp, hhalf]
  · have hq := (toQ_le _ _).mp hhiB
    rw [toQ_sub, toQ_mul, toQ_mul,
      show (⟨1, 1⟩ : QR).toQ = 1 / 2 by norm_num [QR.toQ],
      show (⟨2, 0⟩ : QR).toQ = 2 by norm_num [QR.toQ]] at hq
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hr
    linarith [hpi.2, hat_lo, hcomp, hhalf]

theorem mem_sqrtCp1_640 : qSqrtCp1_640.toQI.mem (Real.sqrt (1457 / 500 : ℝ)) := by
  have hr : ((⟨(1457 : Int), 499⟩ : QR).toQ : ℝ) = (1457 / 500 : ℝ) := by norm_num [QR.toQ]
  rw [← hr]
  exact mem_sqrt_qr_sib (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mem_twoSqrtC_640 : qTwoSqrtC_640.toQI.mem (2 * Real.sqrt (957 / 500 : ℝ)) := by
  have heq : 2 * Real.sqrt (957 / 500 : ℝ) = Real.sqrt ((⟨(957 : Int), 124⟩ : QR).toQ : ℝ) := by
    have hr : ((⟨(957 : Int), 124⟩ : QR).toQ : ℝ) = 4 * (957 / 500 : ℝ) := by norm_num [QR.toQ]
    rw [hr, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq]
  exact mem_sqrt_qr_sib (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mem_dih1_640 : qDih1_640.toQI.mem (Real.arctan (Real.sqrt (957 / 500 : ℝ))) := by
  refine mem_dih1_gt1 (c := (957 / 500 : ℝ)) (by norm_num)
    (tlo := (722818123 / 10 ^ 9 : ℝ)) (thi := (722818124 / 10 ^ 9 : ℝ))
    (slo := (1233882506 / 10 ^ 9 : ℝ)) (shi := (1233882507 / 10 ^ 9 : ℝ))
    (hlo := (323570340 / 10 ^ 9 : ℝ)) (hhi := (323570341 / 10 ^ 9 : ℝ))
    (aloQ := ⟨(125175311 : Int), 399999999⟩) (ahiQ := ⟨(1564691393 : Int), 4999999999⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanNLo; norm_num [QR.toQ]) (by unfold atanNHi; norm_num [QR.toQ])
    (by decide +kernel) (by decide +kernel)

theorem mem_constSub_640 : qConstSub_640.toQI.mem ((1 + const1) * Real.pi + (31 / 200 : ℝ)) := by
  have hr : ((⟨(31 : Int), 199⟩ : QR).toQ : ℝ) = (31 / 200 : ℝ) := by norm_num [QR.toQ]
  rw [← hr]
  exact mem_constSub_sib (by decide +kernel) (by decide +kernel)

theorem mem_sqrtCp1_196 : qSqrtCp1_196.toQI.mem (Real.sqrt (39 / 10 : ℝ)) := by
  have hr : ((⟨(39 : Int), 9⟩ : QR).toQ : ℝ) = (39 / 10 : ℝ) := by norm_num [QR.toQ]
  rw [← hr]
  exact mem_sqrt_qr_sib (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mem_twoSqrtC_196 : qTwoSqrtC_196.toQI.mem (2 * Real.sqrt (29 / 10 : ℝ)) := by
  have heq : 2 * Real.sqrt (29 / 10 : ℝ) = Real.sqrt ((⟨(58 : Int), 4⟩ : QR).toQ : ℝ) := by
    have hr : ((⟨(58 : Int), 4⟩ : QR).toQ : ℝ) = 4 * (29 / 10 : ℝ) := by norm_num [QR.toQ]
    rw [hr, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq]
  exact mem_sqrt_qr_sib (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mem_dih1_196 : qDih1_196.toQI.mem (Real.arctan (Real.sqrt (29 / 10 : ℝ))) := by
  refine mem_dih1_gt1 (c := (29 / 10 : ℝ)) (by norm_num)
    (tlo := (587220219 / 10 ^ 9 : ℝ)) (thi := (587220220 / 10 ^ 9 : ℝ))
    (slo := (1159667015 / 10 ^ 9 : ℝ)) (shi := (1159667016 / 10 ^ 9 : ℝ))
    (hlo := (271903128 / 10 ^ 9 : ℝ)) (hhi := (271903130 / 10 ^ 9 : ℝ))
    (aloQ := ⟨(1327424001 : Int), 4999999999⟩) (ahiQ := ⟨(2654848021 : Int), 9999999999⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanNLo; norm_num [QR.toQ]) (by unfold atanNHi; norm_num [QR.toQ])
    (by decide +kernel) (by decide +kernel)

theorem mem_constSub_196 : qConstSub_196.toQI.mem ((1 + const1) * Real.pi + (21 / 100 : ℝ)) := by
  have hr : ((⟨(21 : Int), 99⟩ : QR).toQ : ℝ) = (21 / 100 : ℝ) := by norm_num [QR.toQ]
  rw [← hr]
  exact mem_constSub_sib (by decide +kernel) (by decide +kernel)

theorem mem_sqrtCp1_672 : qSqrtCp1_672.toQI.mem (Real.sqrt (101 / 20 : ℝ)) := by
  have hr : ((⟨(101 : Int), 19⟩ : QR).toQ : ℝ) = (101 / 20 : ℝ) := by norm_num [QR.toQ]
  rw [← hr]
  exact mem_sqrt_qr_sib (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mem_twoSqrtC_672 : qTwoSqrtC_672.toQI.mem (2 * Real.sqrt (81 / 20 : ℝ)) := by
  have heq : 2 * Real.sqrt (81 / 20 : ℝ) = Real.sqrt ((⟨(81 : Int), 4⟩ : QR).toQ : ℝ) := by
    have hr : ((⟨(81 : Int), 4⟩ : QR).toQ : ℝ) = 4 * (81 / 20 : ℝ) := by norm_num [QR.toQ]
    rw [hr, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq]
  exact mem_sqrt_qr_sib (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mem_dih1_672 : qDih1_672.toQI.mem (Real.arctan (Real.sqrt (81 / 20 : ℝ))) := by
  refine mem_dih1_gt1 (c := (81 / 20 : ℝ)) (by norm_num)
    (tlo := (496903994 / 10 ^ 9 : ℝ)) (thi := (496903995 / 10 ^ 9 : ℝ))
    (slo := (1116652846 / 10 ^ 9 : ℝ)) (shi := (1116652847 / 10 ^ 9 : ℝ))
    (hlo := (234759325 / 10 ^ 9 : ℝ)) (hhi := (234759326 / 10 ^ 9 : ℝ))
    (aloQ := ⟨(72057459 : Int), 312499999⟩) (ahiQ := ⟨(2305838699 : Int), 9999999999⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanNLo; norm_num [QR.toQ]) (by unfold atanNHi; norm_num [QR.toQ])
    (by decide +kernel) (by decide +kernel)

theorem mem_constSub_672 : qConstSub_672.toQI.mem ((1 + const1) * Real.pi + (501 / 2000 : ℝ)) := by
  have hr : ((⟨(501 : Int), 1999⟩ : QR).toQ : ℝ) = (501 / 2000 : ℝ) := by norm_num [QR.toQ]
  rw [← hr]
  exact mem_constSub_sib (by decide +kernel) (by decide +kernel)

theorem mem_sqrtCp1_251 : qSqrtCp1_251.toQI.mem (Real.sqrt (39079 / 5000 : ℝ)) := by
  have hr : ((⟨(39079 : Int), 4999⟩ : QR).toQ : ℝ) = (39079 / 5000 : ℝ) := by norm_num [QR.toQ]
  rw [← hr]
  exact mem_sqrt_qr_sib (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mem_twoSqrtC_251 : qTwoSqrtC_251.toQI.mem (2 * Real.sqrt (34079 / 5000 : ℝ)) := by
  have heq : 2 * Real.sqrt (34079 / 5000 : ℝ) = Real.sqrt ((⟨(34079 : Int), 1249⟩ : QR).toQ : ℝ) := by
    have hr : ((⟨(34079 : Int), 1249⟩ : QR).toQ : ℝ) = 4 * (34079 / 5000 : ℝ) := by norm_num [QR.toQ]
    rw [hr, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq]
  exact mem_sqrt_qr_sib (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mem_dih1_251 : qDih1_251.toQI.mem (Real.arctan (Real.sqrt (34079 / 5000 : ℝ))) := by
  refine mem_dih1_gt1 (c := (34079 / 5000 : ℝ)) (by norm_num)
    (tlo := (383037752 / 10 ^ 9 : ℝ)) (thi := (383037753 / 10 ^ 9 : ℝ))
    (slo := (1070849158 / 10 ^ 9 : ℝ)) (shi := (1070849159 / 10 ^ 9 : ℝ))
    (hlo := (184966514 / 10 ^ 9 : ℝ)) (hhi := (184966516 / 10 ^ 9 : ℝ))
    (aloQ := ⟨(1828993881 : Int), 9999999999⟩) (ahiQ := ⟨(914496951 : Int), 4999999999⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanNLo; norm_num [QR.toQ]) (by unfold atanNHi; norm_num [QR.toQ])
    (by decide +kernel) (by decide +kernel)

theorem mem_constSub_251 : qConstSub_251.toQI.mem ((1 + const1) * Real.pi + (79 / 250 : ℝ)) := by
  have hr : ((⟨(79 : Int), 249⟩ : QR).toQ : ℝ) = (79 / 250 : ℝ) := by norm_num [QR.toQ]
  rw [← hr]
  exact mem_constSub_sib (by decide +kernel) (by decide +kernel)

/-! ## 3. Polymorphic `{n : Nat}` literal table `litOKSib`, `preSib`, `sStepSib`, `evalFunSib`, `checkSib_pos` -/

def litOKSib {n : Nat} (nd : NNode n) : Bool :=
  match nd.a with
  | 0 => jetEqN nd.lit (litPi2PlusAh n)
  | 1 => jetEqN nd.lit (litPi2MinusAh n)
  | 2 => jetEqN nd.lit (litCLy n)
  | 3 => jetEqN nd.lit (litSqrtCp1_640 n)
  | 4 => jetEqN nd.lit (litTwoSqrtC_640 n)
  | 5 => jetEqN nd.lit (litDih1_640 n)
  | 6 => jetEqN nd.lit (litConstSub_640 n)
  | 7 => jetEqN nd.lit (litSqrtCp1_196 n)
  | 8 => jetEqN nd.lit (litTwoSqrtC_196 n)
  | 9 => jetEqN nd.lit (litDih1_196 n)
  | 10 => jetEqN nd.lit (litConstSub_196 n)
  | 11 => jetEqN nd.lit (litSqrtCp1_672 n)
  | 12 => jetEqN nd.lit (litTwoSqrtC_672 n)
  | 13 => jetEqN nd.lit (litDih1_672 n)
  | 14 => jetEqN nd.lit (litConstSub_672 n)
  | 15 => jetEqN nd.lit (litSqrtCp1_251 n)
  | 16 => jetEqN nd.lit (litTwoSqrtC_251 n)
  | 17 => jetEqN nd.lit (litDih1_251 n)
  | 18 => jetEqN nd.lit (litConstSub_251 n)
  | _ => false

def preSib {n : Nat} (nd : NNode n) : Bool :=
  nodeOK nd &&
    (decide (nd.op ≤ 6) || decide (nd.op = 11) || decide (nd.op = 12) ||
      (decide (nd.op = 7) && litOKSib nd))

theorem preSib_nodeOK {n : Nat} {nd : NNode n} (h : preSib nd = true) : nodeOK nd = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem preSib_vocab {n : Nat} {nd : NNode n} (h : preSib nd = true) :
    s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := by
  have h2 := (Bool.and_eq_true_iff.mp h).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ((h6 | h11) | h12) | ⟨h7, _⟩
  · exact Or.inl (by simp [s1TagOK, h6])
  · exact Or.inr (Or.inr (Or.inl h11))
  · exact Or.inr (Or.inr (Or.inr h12))
  · exact Or.inr (Or.inl h7)

noncomputable def valSib : Nat → ℝ
  | 0 => Real.pi / 2 + Real.arctan (1 / 2 : ℝ)
  | 1 => Real.pi / 2 - Real.arctan (1 / 2 : ℝ)
  | 2 => const1 * (25 / 13 : ℝ)
  | 3 => Real.sqrt (1457 / 500 : ℝ)
  | 4 => 2 * Real.sqrt (957 / 500 : ℝ)
  | 5 => Real.arctan (Real.sqrt (957 / 500 : ℝ))
  | 6 => (1 + const1) * Real.pi + (31 / 200 : ℝ)
  | 7 => Real.sqrt (39 / 10 : ℝ)
  | 8 => 2 * Real.sqrt (29 / 10 : ℝ)
  | 9 => Real.arctan (Real.sqrt (29 / 10 : ℝ))
  | 10 => (1 + const1) * Real.pi + (21 / 100 : ℝ)
  | 11 => Real.sqrt (101 / 20 : ℝ)
  | 12 => 2 * Real.sqrt (81 / 20 : ℝ)
  | 13 => Real.arctan (Real.sqrt (81 / 20 : ℝ))
  | 14 => (1 + const1) * Real.pi + (501 / 2000 : ℝ)
  | 15 => Real.sqrt (39079 / 5000 : ℝ)
  | 16 => 2 * Real.sqrt (34079 / 5000 : ℝ)
  | 17 => Real.arctan (Real.sqrt (34079 / 5000 : ℝ))
  | 18 => (1 + const1) * Real.pi + (79 / 250 : ℝ)
  | _ => 0

noncomputable def sStepSib {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if nd.op = 7 then
    match nd.a with
    | 0 => some (litSJet ctx (Real.pi / 2 + Real.arctan (1 / 2 : ℝ)) qPi2PlusAh mem_pi2PlusAh)
    | 1 => some (litSJet ctx (Real.pi / 2 - Real.arctan (1 / 2 : ℝ)) qPi2MinusAh mem_pi2MinusAh)
    | 2 => some (litSJet ctx (const1 * (25 / 13 : ℝ)) qCLy mem_cLy)
    | 3 => some (litSJet ctx (Real.sqrt (1457 / 500 : ℝ)) qSqrtCp1_640 mem_sqrtCp1_640)
    | 4 => some (litSJet ctx (2 * Real.sqrt (957 / 500 : ℝ)) qTwoSqrtC_640 mem_twoSqrtC_640)
    | 5 => some (litSJet ctx (Real.arctan (Real.sqrt (957 / 500 : ℝ))) qDih1_640 mem_dih1_640)
    | 6 => some (litSJet ctx ((1 + const1) * Real.pi + (31 / 200 : ℝ)) qConstSub_640 mem_constSub_640)
    | 7 => some (litSJet ctx (Real.sqrt (39 / 10 : ℝ)) qSqrtCp1_196 mem_sqrtCp1_196)
    | 8 => some (litSJet ctx (2 * Real.sqrt (29 / 10 : ℝ)) qTwoSqrtC_196 mem_twoSqrtC_196)
    | 9 => some (litSJet ctx (Real.arctan (Real.sqrt (29 / 10 : ℝ))) qDih1_196 mem_dih1_196)
    | 10 => some (litSJet ctx ((1 + const1) * Real.pi + (21 / 100 : ℝ)) qConstSub_196 mem_constSub_196)
    | 11 => some (litSJet ctx (Real.sqrt (101 / 20 : ℝ)) qSqrtCp1_672 mem_sqrtCp1_672)
    | 12 => some (litSJet ctx (2 * Real.sqrt (81 / 20 : ℝ)) qTwoSqrtC_672 mem_twoSqrtC_672)
    | 13 => some (litSJet ctx (Real.arctan (Real.sqrt (81 / 20 : ℝ))) qDih1_672 mem_dih1_672)
    | 14 => some (litSJet ctx ((1 + const1) * Real.pi + (501 / 2000 : ℝ)) qConstSub_672 mem_constSub_672)
    | 15 => some (litSJet ctx (Real.sqrt (39079 / 5000 : ℝ)) qSqrtCp1_251 mem_sqrtCp1_251)
    | 16 => some (litSJet ctx (2 * Real.sqrt (34079 / 5000 : ℝ)) qTwoSqrtC_251 mem_twoSqrtC_251)
    | 17 => some (litSJet ctx (Real.arctan (Real.sqrt (34079 / 5000 : ℝ))) qDih1_251 mem_dih1_251)
    | 18 => some (litSJet ctx ((1 + const1) * Real.pi + (79 / 250 : ℝ)) qConstSub_251 mem_constSub_251)
    | _ => none
  else stdStep cert ctx prev nd

theorem sStepSib_sound {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      preSib nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStepSib cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre hev
  have hok := preSib_nodeOK hpre
  have htag := (Bool.and_eq_true_iff.mp hpre).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htag
  by_cases h7 : nd.op = 7
  · have hlit : litOKSib nd = true := by
      rcases htag with ((h6 | h11) | h12) | ⟨_, hl⟩ <;> first | exact hl | omega
    have hX : nd.lit = X := by
      cases nd; simp only at h7; subst h7; simpa only [evalStep, Option.some.injEq] using hev
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h7 hlit hX; subst h7
    match a, hlit with
    | 0, hl => exact ⟨litSJet ctx (Real.pi / 2 + Real.arctan (1 / 2 : ℝ)) qPi2PlusAh mem_pi2PlusAh, rfl,
        by simpa [litSJet, litPi2PlusAh] using (jetEqN_sound hl).symm.trans hX⟩
    | 1, hl => exact ⟨litSJet ctx (Real.pi / 2 - Real.arctan (1 / 2 : ℝ)) qPi2MinusAh mem_pi2MinusAh, rfl,
        by simpa [litSJet, litPi2MinusAh] using (jetEqN_sound hl).symm.trans hX⟩
    | 2, hl => exact ⟨litSJet ctx (const1 * (25 / 13 : ℝ)) qCLy mem_cLy, rfl,
        by simpa [litSJet, litCLy] using (jetEqN_sound hl).symm.trans hX⟩
    | 3, hl => exact ⟨litSJet ctx (Real.sqrt (1457 / 500 : ℝ)) qSqrtCp1_640 mem_sqrtCp1_640, rfl,
        by simpa [litSJet, litSqrtCp1_640] using (jetEqN_sound hl).symm.trans hX⟩
    | 4, hl => exact ⟨litSJet ctx (2 * Real.sqrt (957 / 500 : ℝ)) qTwoSqrtC_640 mem_twoSqrtC_640, rfl,
        by simpa [litSJet, litTwoSqrtC_640] using (jetEqN_sound hl).symm.trans hX⟩
    | 5, hl => exact ⟨litSJet ctx (Real.arctan (Real.sqrt (957 / 500 : ℝ))) qDih1_640 mem_dih1_640, rfl,
        by simpa [litSJet, litDih1_640] using (jetEqN_sound hl).symm.trans hX⟩
    | 6, hl => exact ⟨litSJet ctx ((1 + const1) * Real.pi + (31 / 200 : ℝ)) qConstSub_640 mem_constSub_640, rfl,
        by simpa [litSJet, litConstSub_640] using (jetEqN_sound hl).symm.trans hX⟩
    | 7, hl => exact ⟨litSJet ctx (Real.sqrt (39 / 10 : ℝ)) qSqrtCp1_196 mem_sqrtCp1_196, rfl,
        by simpa [litSJet, litSqrtCp1_196] using (jetEqN_sound hl).symm.trans hX⟩
    | 8, hl => exact ⟨litSJet ctx (2 * Real.sqrt (29 / 10 : ℝ)) qTwoSqrtC_196 mem_twoSqrtC_196, rfl,
        by simpa [litSJet, litTwoSqrtC_196] using (jetEqN_sound hl).symm.trans hX⟩
    | 9, hl => exact ⟨litSJet ctx (Real.arctan (Real.sqrt (29 / 10 : ℝ))) qDih1_196 mem_dih1_196, rfl,
        by simpa [litSJet, litDih1_196] using (jetEqN_sound hl).symm.trans hX⟩
    | 10, hl => exact ⟨litSJet ctx ((1 + const1) * Real.pi + (21 / 100 : ℝ)) qConstSub_196 mem_constSub_196, rfl,
        by simpa [litSJet, litConstSub_196] using (jetEqN_sound hl).symm.trans hX⟩
    | 11, hl => exact ⟨litSJet ctx (Real.sqrt (101 / 20 : ℝ)) qSqrtCp1_672 mem_sqrtCp1_672, rfl,
        by simpa [litSJet, litSqrtCp1_672] using (jetEqN_sound hl).symm.trans hX⟩
    | 12, hl => exact ⟨litSJet ctx (2 * Real.sqrt (81 / 20 : ℝ)) qTwoSqrtC_672 mem_twoSqrtC_672, rfl,
        by simpa [litSJet, litTwoSqrtC_672] using (jetEqN_sound hl).symm.trans hX⟩
    | 13, hl => exact ⟨litSJet ctx (Real.arctan (Real.sqrt (81 / 20 : ℝ))) qDih1_672 mem_dih1_672, rfl,
        by simpa [litSJet, litDih1_672] using (jetEqN_sound hl).symm.trans hX⟩
    | 14, hl => exact ⟨litSJet ctx ((1 + const1) * Real.pi + (501 / 2000 : ℝ)) qConstSub_672 mem_constSub_672, rfl,
        by simpa [litSJet, litConstSub_672] using (jetEqN_sound hl).symm.trans hX⟩
    | 15, hl => exact ⟨litSJet ctx (Real.sqrt (39079 / 5000 : ℝ)) qSqrtCp1_251 mem_sqrtCp1_251, rfl,
        by simpa [litSJet, litSqrtCp1_251] using (jetEqN_sound hl).symm.trans hX⟩
    | 16, hl => exact ⟨litSJet ctx (2 * Real.sqrt (34079 / 5000 : ℝ)) qTwoSqrtC_251 mem_twoSqrtC_251, rfl,
        by simpa [litSJet, litTwoSqrtC_251] using (jetEqN_sound hl).symm.trans hX⟩
    | 17, hl => exact ⟨litSJet ctx (Real.arctan (Real.sqrt (34079 / 5000 : ℝ))) qDih1_251 mem_dih1_251, rfl,
        by simpa [litSJet, litDih1_251] using (jetEqN_sound hl).symm.trans hX⟩
    | 18, hl => exact ⟨litSJet ctx ((1 + const1) * Real.pi + (79 / 250 : ℝ)) qConstSub_251 mem_constSub_251, rfl,
        by simpa [litSJet, litConstSub_251] using (jetEqN_sound hl).symm.trans hX⟩
    | _ + 19, hl => cases hl
  · have hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 ∨ nd.op = 12 := by
      rcases htag with ((h6 | h11) | h12) | ⟨h7', _⟩
      · exact Or.inl h6
      · exact Or.inr (Or.inr (Or.inl h11))
      · exact Or.inr (Or.inr (Or.inr h12))
      · exact absurd h7' h7
    obtain ⟨S, hS, hSX⟩ := stdStep_sound_atanW12 cert ctx prev nd X hok hop hev
    exact ⟨S, by simp only [sStepSib, if_neg h7]; exact hS, hSX⟩

/-- Pure real-function step mirroring `sStepSib`. -/
noncomputable def evalFunSib {n : Nat} (prev : List ((Fin n → ℝ) → ℝ)) (nd : NNode n) :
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
  | 7 => if nd.a < 19 then some (fun _ => valSib nd.a) else none
  | 11 => match idxGetG prev nd.a with | some A => some (fun x => Real.arctan (A x)) | none => none
  | 12 => match idxGetG prev nd.a with | some A => some (fun x => Real.arctan (A x)) | none => none
  | _ => none

private theorem sStepSib_f_match {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (S : SJet ctx.D ctx.c ctx.wQ)
    (hpre : preSib nd = true) (hS : sStepSib cert ctx prev nd = some S) :
    evalFunSib (prev.map (·.f)) nd = some S.f := by
  have htag := (Bool.and_eq_true_iff.mp hpre).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htag
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at htag
  by_cases h7 : op = 7
  · subst h7; simp only [sStepSib, if_true] at hS
    match a, hS with
    | 0, hS | 1, hS | 2, hS | 3, hS | 4, hS | 5, hS | 6, hS
    | 7, hS | 8, hS | 9, hS | 10, hS | 11, hS | 12, hS
    | 13, hS | 14, hS | 15, hS | 16, hS | 17, hS | 18, hS =>
      injection hS with hS; subst hS; rfl
    | _ + 19, hS => cases hS
  · simp only [sStepSib, if_neg h7] at hS
    have hop : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 11 ∨ op = 12 := by
      rcases htag with ((h6 | h11) | h12) | ⟨h7', _⟩ <;> omega
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [stdStep, Option.some.injEq] at hS; subst hS; simp [evalFunSib]
    · simp only [stdStep] at hS; split_ifs at hS with ha
      injection hS with hS; subst hS; simp [evalFunSib, ha]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalFunSib, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalFunSib, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalFunSib, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalFunSib, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalFunSib, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA, Option.some.injEq] at hS; subst hS
                  simp [evalFunSib, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA, Option.some.injEq] at hS; subst hS
                  simp [evalFunSib, idxGetG_map, hA]

private theorem fold_sStepSib_f {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (nodes : List (NNode n)) (prev : List (SJet ctx.D ctx.c ctx.wQ))
      (out : List (SJet ctx.D ctx.c ctx.wQ)),
      (∀ nd ∈ nodes, preSib nd = true) →
      Fold (sStepSib cert ctx) nodes prev = some out →
      Fold evalFunSib nodes (prev.map (·.f)) = some (out.map (·.f))
  | [], _, _, _, h => by simp only [Fold, Option.some.injEq] at h; subst h; rfl
  | nd :: rest, prev, out, hpre, h => by
    simp only [Fold] at h
    cases hS : sStepSib cert ctx prev nd with
    | none => simp [hS] at h
    | some S =>
      simp only [hS] at h
      have hf := sStepSib_f_match cert ctx prev nd S (hpre nd (by simp)) hS
      simp only [Fold, hf]
      exact fold_sStepSib_f cert ctx rest (S :: prev) out (fun m hm => hpre m (by simp [hm])) h

theorem checkSib_pos {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hpreAll : cert.nodes.all preSib = true)
    (hbox : dBoxOK cert = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 cert) cert = true)
    {f : (Fin n → ℝ) → ℝ} {fs : List ((Fin n → ℝ) → ℝ)}
    (hfun : Fold evalFunSib cert.nodes [] = some (f :: fs)) :
    ∀ x ∈ ctx.D, 0 < f x := by
  have hpre : ∀ nd ∈ cert.nodes, preSib nd = true := List.all_eq_true.mp hpreAll
  have hchk : checkNLI preSib cert = true :=
    checkNLI_of_packedCheckK2 lit7P829 lit7E829 preSib cert (wp829 cert)
      (fun i => Kepler.Text.TaylorCert.PackedT11.packQRup_le _) hw
      lit7E829_cov (fun nd _ => lit7E829_wf nd) lit7E829_alt
      lit7P829_hLit lit7P829_hwf
      (fun nd hm => preSib_vocab (hpre nd hm)) (fun nd hm => preSib_nodeOK (hpre nd hm))
      hpre hbox hpack
  have hpos := checkNLI_sound preSib cert ctx (sStepSib cert ctx) (sStepSib_sound cert ctx) hchk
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
        fold_sound (evalStep cert) (sStepSib cert ctx) preSib (sStepSib_sound cert ctx)
          cert.nodes [] [] hpre rfl (rootD :: restD) hfoldD
      cases prevS with
      | nil => simp at hmapS
      | cons r rs =>
        have hff := fold_sStepSib_f cert ctx cert.nodes [] (r :: rs) hpre hprevS
        simp only [List.map_nil, List.map_cons] at hff
        rw [hfun, Option.some.injEq, List.cons.injEq] at hff
        intro x hx
        have hx' := hpos x hx
        simp only [sRoot, hprevS, ← hff.1] at hx'
        exact hx'

theorem leafSib_of_packed {n : Nat} (lo hi cq wq : Fin n → QR) (nodes : List (NNode n))
    {f : (Fin n → ℝ) → ℝ}
    (hpreAll : nodes.all preSib = true)
    (hfun : ∃ fs, Fold evalFunSib nodes [] = some (f :: fs))
    (hok : boxOkBN lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7P829 (wp829 ⟨lo, hi, cq, wq, nodes⟩)
      ⟨lo, hi, cq, wq, nodes⟩ = true) :
    ∀ x, (BoxN.mk lo hi).mem x → 0 < f x := by
  let cert : NLICert n := ⟨lo, hi, cq, wq, nodes⟩
  obtain ⟨fs, hfs⟩ := hfun
  have hpos := checkSib_pos cert (mkCtxOfN cert hok)
    (fun i => (boxOkBN_all hok i).2.2.2.2)
    hpreAll (dBoxOK_of_boxOkBN cert hok) hpack hfs
  intro x hx
  exact hpos x hx

/-! ## 4. Decidable box inclusion `boxSubB` (for Branch F leaves inside `boxF640`) -/

def boxSubB {n : Nat} (a b : BoxN n) : Bool :=
  (List.finRange n).all (fun i => (b.lo i).le (a.lo i) && (a.hi i).le (b.hi i))

theorem boxSubB_sound {n : Nat} {a b : BoxN n} (h : boxSubB a b = true) :
    ∀ x, a.mem x → b.mem x := by
  intro x hx i
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at hi
  have h1 : ((b.lo i).toQ : ℝ) ≤ ((a.lo i).toQ : ℝ) := by exact_mod_cast (toQ_le _ _).mp hi.1
  have h2 : ((a.hi i).toQ : ℝ) ≤ ((b.hi i).toQ : ℝ) := by exact_mod_cast (toQ_le _ _).mp hi.2
  exact ⟨le_trans h1 (hx i).1, le_trans (hx i).2 h2⟩

#print axioms mem_sqrtCp1_640
#print axioms mem_twoSqrtC_640
#print axioms mem_dih1_640
#print axioms mem_constSub_640
#print axioms mem_sqrtCp1_196
#print axioms mem_twoSqrtC_196
#print axioms mem_dih1_196
#print axioms mem_constSub_196
#print axioms mem_sqrtCp1_672
#print axioms mem_twoSqrtC_672
#print axioms mem_dih1_672
#print axioms mem_constSub_672
#print axioms mem_sqrtCp1_251
#print axioms mem_twoSqrtC_251
#print axioms mem_dih1_251
#print axioms mem_constSub_251
#print axioms checkSib_pos
#print axioms leafSib_of_packed
#print axioms boxSubB_sound

end LP829Family
end NLI6
end Kepler.Text.TaylorSecond

