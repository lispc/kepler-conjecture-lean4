/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgLit7 — lane `tsk-wkguesb-2d-close-w1`
(2026-12-09).

Six exact tag-7 literal constants for the WKGUESB 6D derivative-Q tree and the
2D base-face tree.  Each interval is composed directly from the landed
`FhbSeamKit6.mm1V` / `mm2V` and `JetTrace.jpiV` exact brackets (widths < 1.5e-8,
vs certificate slacks >= 1.3e-3; the packed K2 mirror re-passed all 330 leaves
with exactly these widened brackets):

* selector `0` = C_SOL     = `4*mm1/pi - (8*mm2/pi)*(63/13)`
* selector `1` = C_4MM1_PI = `4*mm1/pi`
* selector `2` = C_25      = `(8*mm2/pi)*(25/13)`
* selector `3` = TWO_MM1   = `2*mm1`
* selector `4` = C_DIH2    = `4*mm1/pi - (8*mm2/pi)*(51/52)`
* selector `5` = C_DIH356  = `4*mm1/pi - 8*mm2/pi`

Also: the declarative value table `wLitVal`, bracket table `wLitQI`, literal
jets `litW`, the guarded literal tables `lit7PW`/`lit7EW` (generic in the
dimension `n`), and the packed width `wpW` used by the per-leaf K2 terminals.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.FhbSeamKit6
import Kepler.Text.TaylorCert.PackedArith
import Kepler.Text.TaylorCert.PackedT11
import Kepler.Text.TaylorCert.NliBridge
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace Wkg2D

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero QR.toQ toQ_le toQ_mul toQ_inv toQ_sub)
open Kepler.Text.TaylorCert.Packed (PQI PInt pS PJet packJet)
open Kepler.Text.TaylorCert.JetTrace (jpiV jpiV_mem)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 0. mm1/mm2 real values and their landed brackets -/

private theorem mm1r_eq_mm1 : HOL26.mm1r = mm1 := by
  unfold HOL26.mm1r mm1 tau0 HOL26.sol0r sol0; ring

private theorem mm2r_eq_mm2 : HOL26.mm2r = mm2 := by
  unfold HOL26.mm2r mm2 tau0 HOL26.sol0r sol0; ring

theorem mm1_mem : FhbSeamKit6.mm1V.toQI.mem mm1 := by
  rw [← mm1r_eq_mm1]; exact FhbSeamKit6.mm1VMem

theorem mm2_mem : FhbSeamKit6.mm2V.toQI.mem mm2 := by
  rw [← mm2r_eq_mm2]; exact FhbSeamKit6.mm2VMem

theorem mm1_mem' : (FhbSeamKit6.mm1V.lo.toQ : ℝ) ≤ mm1 ∧ mm1 ≤ (FhbSeamKit6.mm1V.hi.toQ : ℝ) := by
  simpa [QInterval.mem, QI.toQI] using mm1_mem

theorem mm2_mem' : (FhbSeamKit6.mm2V.lo.toQ : ℝ) ≤ mm2 ∧ mm2 ≤ (FhbSeamKit6.mm2V.hi.toQ : ℝ) := by
  simpa [QInterval.mem, QI.toQI] using mm2_mem

theorem pi_mem' : (jpiV.lo.toQ : ℝ) ≤ Real.pi ∧ Real.pi ≤ (jpiV.hi.toQ : ℝ) := by
  simpa [QInterval.mem, QI.toQI] using jpiV_mem

theorem jpiV_hi_n_pos : (0 : ℤ) < jpiV.hi.n := by simp only [jpiV]; decide
theorem jpiV_lo_n_pos : (0 : ℤ) < jpiV.lo.n := by simp only [jpiV]; decide

theorem pi_lo_pos : (0 : ℝ) < jpiV.lo.toQ := by
  have h : ((jpiV.lo.toQ : ℚ) : ℝ) = ((157079632679489661923 : ℚ) / 50000000000000000000 : ℚ) := by
    simp only [jpiV, QR.toQ]; norm_num
  rw [h]; norm_num

theorem pi_hi_pos : (0 : ℝ) < jpiV.hi.toQ := by
  have h : ((jpiV.hi.toQ : ℚ) : ℝ) = ((314159265358979323847 : ℚ) / 100000000000000000000 : ℚ) := by
    simp only [jpiV, QR.toQ]; norm_num
  rw [h]; norm_num

theorem mm1V_lo_pos : (0 : ℝ) < FhbSeamKit6.mm1V.lo.toQ := by
  unfold FhbSeamKit6.mm1V QR.toQ; norm_num

theorem mm2V_lo_pos : (0 : ℝ) < FhbSeamKit6.mm2V.lo.toQ := by
  unfold FhbSeamKit6.mm2V QR.toQ; norm_num

theorem mm1V_lo_nn : (0 : ℝ) ≤ FhbSeamKit6.mm1V.lo.toQ := le_of_lt mm1V_lo_pos

theorem mm2V_lo_nn : (0 : ℝ) ≤ FhbSeamKit6.mm2V.lo.toQ := le_of_lt mm2V_lo_pos

/-! ## 1. Bound QR builders (w2: `QR.mul`/`QR.inv` compositions over the landed
`toQ_mul`/`toQ_inv` lemmas — zero new fractional identities) -/

/-- `c*q` as an exact `QR` (well-defined since `q.n > 0`). -/
def mkScaledLo (m : QI) (k c : Nat) : QR :=
  QR.mul (QR.mul ⟨(k : Int), 0⟩ m.lo) (QR.inv (QR.mul ⟨(c : Int), 0⟩ jpiV.hi))

/-- `k*m.hi / (pi.lo*c)` as an exact `QR`. -/
def mkScaledHi (m : QI) (k c : Nat) : QR :=
  QR.mul (QR.mul ⟨(k : Int), 0⟩ m.hi) (QR.inv (QR.mul ⟨(c : Int), 0⟩ jpiV.lo))

/-- `(A*m1.lo - B*m2.hi) / (pi.hi*c)` as an exact `QR`. -/
def mkDiffLo (m1V m2V : QI) (A B : Nat) (c : Nat) : QR :=
  QR.mul (QR.sub (QR.mul ⟨(A : Int), 0⟩ m1V.lo) (QR.mul ⟨(B : Int), 0⟩ m2V.hi))
    (QR.inv (QR.mul ⟨(c : Int), 0⟩ jpiV.hi))

/-- `(A*m1.hi - B*m2.lo) / (pi.lo*c)` as an exact `QR`. -/
def mkDiffHi (m1V m2V : QI) (A B : Nat) (c : Nat) : QR :=
  QR.mul (QR.sub (QR.mul ⟨(A : Int), 0⟩ m1V.hi) (QR.mul ⟨(B : Int), 0⟩ m2V.lo))
    (QR.inv (QR.mul ⟨(c : Int), 0⟩ jpiV.lo))

/-- Composition helper: `(c*q)⁻¹` as an exact `QR` (the landed `toQ_inv` handles
the `QR.inv` if-lattice, so no sign facts are needed here). -/
private theorem qrInvC_toQ {c : Nat} (hc : 0 < c) {q : QR} (hq : (0 : Int) < q.n) :
    ((QR.inv (QR.mul ⟨(c : Int), 0⟩ q)).toQ : ℝ) = (((q.toQ : ℝ)) * ((c : ℕ) : ℝ))⁻¹ := by
  have h1 : ((QR.mul ⟨(c : Int), 0⟩ q).toQ : ℝ) = ((q.toQ : ℝ)) * ((c : ℕ) : ℝ) := by
    rw [toQ_mul]
    simp only [QR.toQ]
    norm_num
    ring
  rw [toQ_inv]
  push_cast
  rw [h1]

private theorem mkScaledLo_toQ {m : QI} {k c : Nat} (hc : 0 < (c : ℕ)) :
    ((mkScaledLo m k c).toQ : ℝ) = (k : ℝ) * m.lo.toQ / (jpiV.hi.toQ * (c : ℝ)) := by
  have hkc : ((⟨(k : Int), 0⟩ : QR).toQ : ℝ) = ((k : ℕ) : ℝ) := by
    simp only [QR.toQ]; push_cast; norm_num
  simp only [mkScaledLo, toQ_mul]
  push_cast
  rw [qrInvC_toQ hc jpiV_hi_n_pos, hkc]
  ring

private theorem mkScaledHi_toQ {m : QI} {k c : Nat} (hc : 0 < (c : ℕ)) :
    ((mkScaledHi m k c).toQ : ℝ) = (k : ℝ) * m.hi.toQ / (jpiV.lo.toQ * (c : ℝ)) := by
  have hkc : ((⟨(k : Int), 0⟩ : QR).toQ : ℝ) = ((k : ℕ) : ℝ) := by
    simp only [QR.toQ]; push_cast; norm_num
  simp only [mkScaledHi, toQ_mul]
  push_cast
  rw [qrInvC_toQ hc jpiV_lo_n_pos, hkc]
  ring

private theorem mkDiffLo_toQ {m1V m2V : QI} {A B c : Nat} (hc : 0 < (c : ℕ)) :
    ((mkDiffLo m1V m2V A B c).toQ : ℝ)
      = (((A : ℝ) * m1V.lo.toQ - (B : ℝ) * m2V.hi.toQ) / (jpiV.hi.toQ * (c : ℝ))) := by
  have hAc : ((⟨(A : Int), 0⟩ : QR).toQ : ℝ) = ((A : ℕ) : ℝ) := by
    simp only [QR.toQ]; push_cast; norm_num
  have hBc : ((⟨(B : Int), 0⟩ : QR).toQ : ℝ) = ((B : ℕ) : ℝ) := by
    simp only [QR.toQ]; push_cast; norm_num
  simp only [mkDiffLo, toQ_mul, toQ_sub]
  push_cast
  rw [qrInvC_toQ hc jpiV_hi_n_pos, hAc, hBc]
  ring

private theorem mkDiffHi_toQ {m1V m2V : QI} {A B c : Nat} (hc : 0 < (c : ℕ)) :
    ((mkDiffHi m1V m2V A B c).toQ : ℝ)
      = (((A : ℝ) * m1V.hi.toQ - (B : ℝ) * m2V.lo.toQ) / (jpiV.lo.toQ * (c : ℝ))) := by
  have hAc : ((⟨(A : Int), 0⟩ : QR).toQ : ℝ) = ((A : ℕ) : ℝ) := by
    simp only [QR.toQ]; push_cast; norm_num
  have hBc : ((⟨(B : Int), 0⟩ : QR).toQ : ℝ) = ((B : ℕ) : ℝ) := by
    simp only [QR.toQ]; push_cast; norm_num
  simp only [mkDiffHi, toQ_mul, toQ_sub]
  push_cast
  rw [qrInvC_toQ hc jpiV_lo_n_pos, hAc, hBc]
  ring

/-! ## 2. Generic mem builders -/

private theorem scaled_mem {m : QI} {k c : Nat} {v p : ℝ}
    (hc : 0 < (c : ℕ)) (hmq : m.toQI.mem v) (hpq : jpiV.toQI.mem p)
    (hvpos : (0 : ℝ) ≤ v) :
    (⟨mkScaledLo m k c, mkScaledHi m k c⟩ : QI).toQI.mem ((k : ℝ) * v / ((c : ℝ) * p)) := by
  simp only [QI.toQI, QInterval.mem] at hmq hpq ⊢
  obtain ⟨hlo, hhi⟩ := hmq
  obtain ⟨hpl, hph⟩ := hpq
  have hcr : (0 : ℝ) < ((c : ℕ) : ℝ) := by exact_mod_cast hc
  have hcrle : (0 : ℝ) ≤ ((c : ℕ) : ℝ) := le_of_lt hcr
  have hpc : (0 : ℝ) < jpiV.hi.toQ * (c : ℝ) := mul_pos pi_hi_pos hcr
  have hplc : (0 : ℝ) < jpiV.lo.toQ * (c : ℝ) := mul_pos pi_lo_pos hcr
  have hpp : (0 : ℝ) < p := by linarith [hpl, pi_lo_pos]
  have hvcp : (0 : ℝ) < (c : ℝ) * p := by positivity
  have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hvcpHic : (c : ℝ) * p ≤ jpiV.hi.toQ * (c : ℝ) := by
    have h0 : (c : ℝ) * p ≤ (c : ℝ) * jpiV.hi.toQ := mul_le_mul_of_nonneg_left hph hcrle
    have hcomm : jpiV.hi.toQ * (c : ℝ) = (c : ℝ) * jpiV.hi.toQ := mul_comm _ _
    linarith
  have hloCp : jpiV.lo.toQ * (c : ℝ) ≤ (c : ℝ) * p := by
    have h0 : jpiV.lo.toQ * (c : ℝ) ≤ p * (c : ℝ) :=
      mul_le_mul_of_nonneg_right hpl hcrle
    have hcomm : p * (c : ℝ) = (c : ℝ) * p := mul_comm _ _
    linarith
  have hknnv : (0 : ℝ) ≤ (k : ℝ) * v := mul_nonneg hknn hvpos
  have hknhi : (0 : ℝ) ≤ (k : ℝ) * m.hi.toQ := mul_nonneg hknn (le_trans hvpos hhi)
  constructor
  · rw [mkScaledLo_toQ hc, div_le_div_iff₀ hpc hvcp]
    have h1 : ((k : ℝ) * m.lo.toQ) * ((c : ℝ) * p)
        ≤ ((k : ℝ) * v) * ((c : ℝ) * p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hknn) hvcp.le
    have h2 : ((k : ℝ) * v) * ((c : ℝ) * p)
        ≤ ((k : ℝ) * v) * (jpiV.hi.toQ * (c : ℝ)) :=
      mul_le_mul_of_nonneg_left hvcpHic hknnv
    linarith
  · rw [mkScaledHi_toQ hc, div_le_div_iff₀ hvcp hplc]
    have h1 : ((k : ℝ) * v) * (jpiV.lo.toQ * (c : ℝ))
        ≤ ((k : ℝ) * v) * ((c : ℝ) * p) :=
      mul_le_mul_of_nonneg_left hloCp hknnv
    have h2 : ((k : ℝ) * v) * ((c : ℝ) * p)
        ≤ ((k : ℝ) * m.hi.toQ) * ((c : ℝ) * p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hknn) hvcp.le
    linarith

private theorem diff_mem {m1V m2V : QI} {A B c : Nat} {v1 v2 p : ℝ}
    (hc : 0 < (c : ℕ)) (h1q : m1V.toQI.mem v1) (h2q : m2V.toQI.mem v2) (hpq : jpiV.toQI.mem p)
    (hpos : (0 : ℝ) ≤ (A : ℝ) * m1V.lo.toQ - (B : ℝ) * m2V.hi.toQ) :
    (⟨mkDiffLo m1V m2V A B c, mkDiffHi m1V m2V A B c⟩ : QI).toQI.mem
      (((A : ℝ) * v1 - (B : ℝ) * v2) / ((c : ℝ) * p)) := by
  simp only [QI.toQI, QInterval.mem] at h1q h2q hpq ⊢
  obtain ⟨h1l, h1h⟩ := h1q
  obtain ⟨h2l, h2h⟩ := h2q
  obtain ⟨hpl, hph⟩ := hpq
  have hcr : (0 : ℝ) < ((c : ℕ) : ℝ) := by exact_mod_cast hc
  have hcrle : (0 : ℝ) ≤ ((c : ℕ) : ℝ) := le_of_lt hcr
  have hpc : (0 : ℝ) < jpiV.hi.toQ * (c : ℝ) := mul_pos pi_hi_pos hcr
  have hplc : (0 : ℝ) < jpiV.lo.toQ * (c : ℝ) := mul_pos pi_lo_pos hcr
  have hpp : (0 : ℝ) < p := by linarith [hpl, pi_lo_pos]
  have hvcp : (0 : ℝ) < (c : ℝ) * p := by positivity
  have hAnn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  have hnumL : (A : ℝ) * m1V.lo.toQ - (B : ℝ) * m2V.hi.toQ
      ≤ (A : ℝ) * v1 - (B : ℝ) * v2 := by nlinarith
  have hnumR : (A : ℝ) * v1 - (B : ℝ) * v2
      ≤ (A : ℝ) * m1V.hi.toQ - (B : ℝ) * m2V.lo.toQ := by nlinarith
  have hvnn : (0 : ℝ) ≤ (A : ℝ) * v1 - (B : ℝ) * v2 := by linarith
  have hvcpHic : (c : ℝ) * p ≤ jpiV.hi.toQ * (c : ℝ) := by
    have h0 : (c : ℝ) * p ≤ (c : ℝ) * jpiV.hi.toQ := mul_le_mul_of_nonneg_left hph hcrle
    have hcomm : jpiV.hi.toQ * (c : ℝ) = (c : ℝ) * jpiV.hi.toQ := mul_comm _ _
    linarith
  have hloCp : jpiV.lo.toQ * (c : ℝ) ≤ (c : ℝ) * p := by
    have h0 : jpiV.lo.toQ * (c : ℝ) ≤ p * (c : ℝ) :=
      mul_le_mul_of_nonneg_right hpl hcrle
    have hcomm : p * (c : ℝ) = (c : ℝ) * p := mul_comm _ _
    linarith
  constructor
  · rw [mkDiffLo_toQ hc, div_le_div_iff₀ hpc hvcp]
    have h1 : ((A : ℝ) * m1V.lo.toQ - (B : ℝ) * m2V.hi.toQ) * ((c : ℝ) * p)
        ≤ ((A : ℝ) * v1 - (B : ℝ) * v2) * ((c : ℝ) * p) :=
      mul_le_mul_of_nonneg_right hnumL hvcp.le
    have h2 : ((A : ℝ) * v1 - (B : ℝ) * v2) * ((c : ℝ) * p)
        ≤ ((A : ℝ) * v1 - (B : ℝ) * v2) * (jpiV.hi.toQ * (c : ℝ)) :=
      mul_le_mul_of_nonneg_left hvcpHic hvnn
    linarith
  · rw [mkDiffHi_toQ hc, div_le_div_iff₀ hvcp hplc]
    have h1 : ((A : ℝ) * v1 - (B : ℝ) * v2) * (jpiV.lo.toQ * (c : ℝ))
        ≤ ((A : ℝ) * v1 - (B : ℝ) * v2) * ((c : ℝ) * p) :=
      mul_le_mul_of_nonneg_left hloCp hvnn
    have h2 : ((A : ℝ) * v1 - (B : ℝ) * v2) * ((c : ℝ) * p)
        ≤ ((A : ℝ) * m1V.hi.toQ - (B : ℝ) * m2V.lo.toQ) * ((c : ℝ) * p) :=
      mul_le_mul_of_nonneg_right hnumR hvcp.le
    linarith

private theorem two_mm1_mem {m : QI} {v : ℝ} (hmq : m.toQI.mem v) :
    (⟨QR.mul ⟨2, 0⟩ m.lo, QR.mul ⟨2, 0⟩ m.hi⟩ : QI).toQI.mem ((2 : ℝ) * v) := by
  obtain ⟨hlo, hhi⟩ := hmq
  have e1 : ((QR.mul ⟨2, 0⟩ m.lo).toQ : ℝ) = (2 : ℝ) * m.lo.toQ := by
    rw [toQ_mul]
    simp only [QR.toQ]
    norm_num
  have e2 : ((QR.mul ⟨2, 0⟩ m.hi).toQ : ℝ) = (2 : ℝ) * m.hi.toQ := by
    rw [toQ_mul]
    simp only [QR.toQ]
    norm_num
  simp only [QI.toQI] at *
  simp only [QInterval.mem, e1, e2]
  constructor <;> linarith

/-! ## Numeric endpoint facts (generated from `FhbSeamKit6` literals) -/

private theorem mm1V_lo_val : FhbSeamKit6.mm1V.lo.toQ = ((34339826639113038793282444604470758699720514011668185312335413954892541711783467947742473786804567336577486874705790933853273006734806488728007765029933502509304471734419697995128001915406751320996089269879069257473818471750602230022261744540826721192351912610673269877876165128956363 : ℚ) / (33929923883025311017301699373319585863141618840735944937194547026550622262580705490059778240865859508809472719824776769962150384362466667548595906451207416544766537895889158098786508165051674403964522730496288080324639252431400314341488015107463036633483444119725715587200000000000000 : ℚ)) := by
  simp only [QR.toQ, FhbSeamKit6.mm1V]
  norm_num

private theorem mm2V_hi_val : FhbSeamKit6.mm2V.hi.toQ = ((89868916785034370062931612425852035601126491118633146457264069529313420236213764022023435555666049601438093447930530142663991421645095194734562717771363462325218662753877187115505353379124964386749125376807668634189360663144731084392892135592155188600155370620313674994744421884959026377082956267207532172581162450030373072264001916913393750431 : ℚ) / (3536126655760144453227534252649447855282351536101582790873105759450962551296088094469553414182835127393663334451378872960103480143010947893011196102575816824668964279771791991750332656147776599620632422647467802987255388104847386054024322813870942334334265739325901286102409660213861176077082180520369907851465526826179760763073111000000000000000 : ℚ)) := by
  simp only [QR.toQ, FhbSeamKit6.mm2V]
  norm_num

/-- `52·mm1 ≥ 504·mm2` at the bracket endpoints (C_SOL bound > 0). -/
theorem csol_pos : (0 : ℝ) ≤ (52 : ℝ) * FhbSeamKit6.mm1V.lo.toQ
    - (504 : ℝ) * FhbSeamKit6.mm2V.hi.toQ := by
  rw [mm1V_lo_val, mm2V_hi_val]; norm_num

theorem cdih2_pos : (0 : ℝ) ≤ (52 : ℝ) * FhbSeamKit6.mm1V.lo.toQ
    - (102 : ℝ) * FhbSeamKit6.mm2V.hi.toQ := by
  rw [mm1V_lo_val, mm2V_hi_val]; norm_num

theorem cdih356_pos : (0 : ℝ) ≤ (4 : ℝ) * FhbSeamKit6.mm1V.lo.toQ
    - (8 : ℝ) * FhbSeamKit6.mm2V.hi.toQ := by
  rw [mm1V_lo_val, mm2V_hi_val]; norm_num


/-! ## 3. The six constant intervals and their `mem` theorems -/

def qW4MM1PI : QI := ⟨mkScaledLo FhbSeamKit6.mm1V 4 1, mkScaledHi FhbSeamKit6.mm1V 4 1⟩
def qW25 : QI := ⟨mkScaledLo FhbSeamKit6.mm2V 200 13, mkScaledHi FhbSeamKit6.mm2V 200 13⟩
def qWsOL : QI := ⟨mkDiffLo FhbSeamKit6.mm1V FhbSeamKit6.mm2V 52 504 13,
  mkDiffHi FhbSeamKit6.mm1V FhbSeamKit6.mm2V 52 504 13⟩
def qWtwoMM1 : QI := ⟨QR.mul ⟨2, 0⟩ FhbSeamKit6.mm1V.lo, QR.mul ⟨2, 0⟩ FhbSeamKit6.mm1V.hi⟩
def qWdih2 : QI := ⟨mkDiffLo FhbSeamKit6.mm1V FhbSeamKit6.mm2V 52 102 13,
  mkDiffHi FhbSeamKit6.mm1V FhbSeamKit6.mm2V 52 102 13⟩
def qWdih356 : QI := ⟨mkDiffLo FhbSeamKit6.mm1V FhbSeamKit6.mm2V 4 8 1,
  mkDiffHi FhbSeamKit6.mm1V FhbSeamKit6.mm2V 4 8 1⟩

theorem mem_c4mm1pi : qW4MM1PI.toQI.mem (4 * mm1 / Real.pi) := by
  have hv : (4 : ℝ) * mm1 / Real.pi
      = (((4 : ℕ) : ℝ) * mm1) / (((1 : ℕ) : ℝ) * Real.pi) := by
    simp only [Nat.cast_ofNat]; ring
  rw [hv]
  exact scaled_mem (k := 4) (c := 1) (by norm_num) mm1_mem jpiV_mem
    (le_trans (le_of_lt mm1V_lo_pos) mm1_mem'.1)

theorem mem_c25 : qW25.toQI.mem ((8 * mm2 / Real.pi) * (25 / 13 : ℝ)) := by
  have hv : (8 * mm2 / Real.pi) * (25 / 13 : ℝ)
      = (((200 : ℕ) : ℝ) * mm2) / (((13 : ℕ) : ℝ) * Real.pi) := by
    simp only [Nat.cast_ofNat]; ring
  rw [hv]
  exact scaled_mem (k := 200) (c := 13) (by norm_num) mm2_mem jpiV_mem
    (le_trans (le_of_lt mm2V_lo_pos) mm2_mem'.1)

theorem mem_csol : qWsOL.toQI.mem (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * (63 / 13 : ℝ)) := by
  have hv : 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * (63 / 13 : ℝ)
      = ((((52 : ℕ) : ℝ)) * mm1 - (((504 : ℕ) : ℝ)) * mm2)
        / ((((13 : ℕ) : ℝ)) * Real.pi) := by
    simp only [Nat.cast_ofNat]; ring
  rw [hv]
  exact diff_mem (A := 52) (B := 504) (c := 13) (by norm_num) mm1_mem mm2_mem jpiV_mem csol_pos

theorem mem_ctwomm1 : qWtwoMM1.toQI.mem (2 * mm1) := by
  exact two_mm1_mem mm1_mem

theorem mem_cdih2 : qWdih2.toQI.mem (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * (51 / 52 : ℝ)) := by
  have hv : 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * (51 / 52 : ℝ)
      = ((((52 : ℕ) : ℝ)) * mm1 - (((102 : ℕ) : ℝ)) * mm2)
        / ((((13 : ℕ) : ℝ)) * Real.pi) := by
    simp only [Nat.cast_ofNat]; ring
  rw [hv]
  exact diff_mem (A := 52) (B := 102) (c := 13) (by norm_num) mm1_mem mm2_mem jpiV_mem cdih2_pos

theorem mem_cdih356 : qWdih356.toQI.mem (4 * mm1 / Real.pi - 8 * mm2 / Real.pi) := by
  have hv : 4 * mm1 / Real.pi - 8 * mm2 / Real.pi
      = ((((4 : ℕ) : ℝ)) * mm1 - (((8 : ℕ) : ℝ)) * mm2)
        / ((((1 : ℕ) : ℝ)) * Real.pi) := by
    simp only [Nat.cast_ofNat]; ring
  rw [hv]
  exact diff_mem (A := 4) (B := 8) (c := 1) (by norm_num) mm1_mem mm2_mem jpiV_mem cdih356_pos


/-- The bracket of selector `a`. -/
def wLitQI : Nat → QI
  | 0 => qWsOL
  | 1 => qW4MM1PI
  | 2 => qW25
  | 3 => qWtwoMM1
  | 4 => qWdih2
  | 5 => qWdih356
  | _ => ⟨dZero, dZero⟩

/-- The real value of selector `a`. -/
noncomputable def wLitVal : Nat → ℝ
  | 0 => 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * (63 / 13 : ℝ)
  | 1 => 4 * mm1 / Real.pi
  | 2 => (8 * mm2 / Real.pi) * (25 / 13 : ℝ)
  | 3 => 2 * mm1
  | 4 => 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * (51 / 52 : ℝ)
  | 5 => 4 * mm1 / Real.pi - 8 * mm2 / Real.pi
  | _ => 0

theorem mem_wLitVal : ∀ a : Nat, a < 6 → (wLitQI a).toQI.mem (wLitVal a) := by
  intro a ha
  match a, ha with
  | 0, _ => exact mem_csol
  | 1, _ => exact mem_c4mm1pi
  | 2, _ => exact mem_c25
  | 3, _ => exact mem_ctwomm1
  | 4, _ => exact mem_cdih2
  | 5, _ => exact mem_cdih356

end Wkg2D
end NLI6
end Kepler.Text.TaylorSecond
