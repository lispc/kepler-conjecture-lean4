/-
Kepler.Text.TaylorCert.PackedAtanMono2 — lane `t11-prulex-k2-chain-w1`
(2026-12-07).  **Per-node transposition lemmas for the K2 fold.**

The K2 fold compares `evalStep` on the packed child images with `evalStep` on
the exact child images.  The landed `coversJet_dAtanWide` only covers the
narrow `(-1,1)` value case; this module adds

* endpoint monotonicity of `atanPtLoQR`/`atanPtHiQR` on the regions
  `(-∞,-1)` and `(1,∞)` (the reciprocal branches), and the induced value/jet
  containment for boxes entirely below `-1` or entirely above `1`
  (`coversJet_dAtanWide_neg` / `coversJet_dAtanWide_pos`);
* band-side monotonicity of the tag-12 envelopes `atanPtLoQRT`/`atanPtHiQRT`
  and the induced `coversJet_dAtanT_band` (boxes entirely inside one open
  band side `(-1,-4/5)` or `(4/5,1)`);
* the narrow `atanValue` monotonicity (`covers_atanValue`), the narrow
  `atanSecond` monotonicity (`covers_atanSecond_mono`) and the resulting
  `coversJet_dAtan` / `wfJet_dAtan` for the tag-10 transplant;
* the class guards `pAtanClassOK` (tag 11) / `pAtanBandOK` (tag 12) and their
  `toQ`-level facts.

Every statement is guard-conditioned only by the *class hypotheses* that the
K2 rule checks; nothing here introduces `axiom`/`sorry`/`admit`/`native_decide`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement
or definition is modified.
-/
import Kepler.Text.TaylorCert.PackedAtanValueX
import Kepler.Text.TaylorCert.PackedJetSymX2
import Kepler.Text.TaylorCert.PackedToNLI6Guards

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_neg toQ_add toQ_sub toQ_mul
   dZero dOne dTwo toQ_dOne toQ_dZero dPos dNeg dInvOK dInvOK_sound)
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.S1Trace (coversJet coversJet_fst coversJet_g coversJet_e covers_refl)

set_option autoImplicit false
set_option maxHeartbeats 6000000

/-! ## `atanNLoQ'` is monotone on `[-1, 1]` -/

theorem atanNLoQ'_mono {q q' : ℚ} (h0 : -1 ≤ q) (hqq : q ≤ q') (h1 : q' ≤ 1) :
    atanNLoQ' q ≤ atanNLoQ' q' := by
  by_cases hq : 0 ≤ q
  · exact atanNLoQ'_mono01 hq hqq h1
  · have hq : ¬ 0 ≤ q := hq
    by_cases hq' : 0 ≤ q'
    · have hqneg : atanNLoQ' q = -atanNLoQ' (-q) := by
        rw [show atanNLoQ' q = atanNLoQ' (-(-q)) from by rw [neg_neg], atanNLoQ'_neg]
      have hA : 0 ≤ atanNLoQ' (-q) :=
        atanNLoQ'_nonneg (by linarith) (by linarith)
      have hB : 0 ≤ atanNLoQ' q' := atanNLoQ'_nonneg hq' h1
      rw [hqneg]
      linarith
    · have hqneg : atanNLoQ' q = -atanNLoQ' (-q) := by
        rw [show atanNLoQ' q = atanNLoQ' (-(-q)) from by rw [neg_neg], atanNLoQ'_neg]
      have hq'neg : atanNLoQ' q' = -atanNLoQ' (-q') := by
        rw [show atanNLoQ' q' = atanNLoQ' (-(-q')) from by rw [neg_neg], atanNLoQ'_neg]
      have hmono := atanNLoQ'_mono01 (by linarith : (0 : ℚ) ≤ -q')
        (by linarith : -q' ≤ -q) (by linarith : -q ≤ 1)
      rw [hqneg, hq'neg]
      linarith

/-! ## Endpoint monotonicity on the reciprocal regions -/

theorem atanPtLoQR_mono_below {q q' : QR} (hqq : q.toQ ≤ q'.toQ) (h1 : q'.toQ < -1) :
    (atanPtLoQR q).toQ ≤ (atanPtLoQR q').toQ := by
  have hq1 : q.toQ < -1 := lt_of_le_of_lt hqq h1
  rw [atanPtLoQR_of_below hq1, atanPtLoQR_of_below h1]
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub,
    toQ_atanNLoQR, toQ_atanNLoQR,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_inv, Kepler.Text.TaylorSecond.Wt0Jet.toQ_inv,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]
  have ha0 : (0 : ℚ) ≤ (-(q.toQ))⁻¹ := by
    have hpos : (0 : ℚ) < -(q.toQ) := by linarith
    have := inv_pos.mpr hpos
    linarith
  have hab : (-(q.toQ))⁻¹ ≤ (-(q'.toQ))⁻¹ :=
    inv_anti₀ (by linarith : (0 : ℚ) < -q'.toQ) (by linarith : -q'.toQ ≤ -q.toQ)
  have hb1 : (-(q'.toQ))⁻¹ ≤ 1 := by
    rw [← one_div, div_le_one (by linarith : (0 : ℚ) < -q'.toQ)]
    linarith
  have hmono := atanNLoQ'_mono01 ha0 hab hb1
  linarith

theorem atanPtHiQR_mono_below {q q' : QR} (hqq : q.toQ ≤ q'.toQ) (h1 : q'.toQ < -1) :
    (atanPtHiQR q).toQ ≤ (atanPtHiQR q').toQ := by
  have hq1 : q.toQ < -1 := lt_of_le_of_lt hqq h1
  rw [atanPtHiQR_of_below hq1, atanPtHiQR_of_below h1]
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub,
    toQ_atanNHiQR, toQ_atanNHiQR,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_inv, Kepler.Text.TaylorSecond.Wt0Jet.toQ_inv,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]
  have ha0 : (-1 : ℚ) ≤ (-(q.toQ))⁻¹ := by
    have hpos : (0 : ℚ) < -(q.toQ) := by linarith
    have := inv_pos.mpr hpos
    linarith
  have hab : (-(q.toQ))⁻¹ ≤ (-(q'.toQ))⁻¹ :=
    inv_anti₀ (by linarith : (0 : ℚ) < -q'.toQ) (by linarith : -q'.toQ ≤ -q.toQ)
  have hb1 : (-(q'.toQ))⁻¹ ≤ 1 := by
    rw [← one_div, div_le_one (by linarith : (0 : ℚ) < -q'.toQ)]
    linarith
  have hmono := atanNHiQ'_mono ha0 hab hb1
  linarith

theorem atanPtLoQR_mono_above {q q' : QR} (h0 : 1 < q.toQ) (hqq : q.toQ ≤ q'.toQ) :
    (atanPtLoQR q).toQ ≤ (atanPtLoQR q').toQ := by
  have h1 : dOne.le q = true := (toQ_le dOne q).mpr (by rw [toQ_dOne]; exact le_of_lt h0)
  have h1' : dOne.le q' = true := (toQ_le dOne q').mpr (by rw [toQ_dOne]; exact le_trans (le_of_lt h0) hqq)
  rw [atanPtLoQR, if_pos h1, atanPtLoQR, if_pos h1']
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub,
    toQ_atanNHiQR, toQ_atanNHiQR,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_inv, Kepler.Text.TaylorSecond.Wt0Jet.toQ_inv]
  have hq0 : (0 : ℚ) < q.toQ := by linarith
  have hle : (q'.toQ)⁻¹ ≤ (q.toQ)⁻¹ := inv_anti₀ hq0 hqq
  have hle1 : (q.toQ)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_one hq0]
    linarith
  have hq'0 : (0 : ℚ) < q'.toQ := by linarith
  have h0arg : (-1 : ℚ) ≤ (q'.toQ)⁻¹ := by
    have := inv_pos.mpr hq'0
    linarith
  have hmono := atanNHiQ'_mono h0arg hle hle1
  linarith

theorem atanPtHiQR_mono_above {q q' : QR} (h0 : 1 < q.toQ) (hqq : q.toQ ≤ q'.toQ) :
    (atanPtHiQR q).toQ ≤ (atanPtHiQR q').toQ := by
  have h1 : dOne.le q = true := (toQ_le dOne q).mpr (by rw [toQ_dOne]; exact le_of_lt h0)
  have h1' : dOne.le q' = true := (toQ_le dOne q').mpr (by rw [toQ_dOne]; exact le_trans (le_of_lt h0) hqq)
  rw [atanPtHiQR, if_pos h1, atanPtHiQR, if_pos h1']
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub,
    toQ_atanNLoQR, toQ_atanNLoQR,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_inv, Kepler.Text.TaylorSecond.Wt0Jet.toQ_inv]
  have hq0 : (0 : ℚ) < q.toQ := by linarith
  have hle : (q'.toQ)⁻¹ ≤ (q.toQ)⁻¹ := inv_anti₀ hq0 hqq
  have hle1 : (q.toQ)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_one hq0]
    linarith
  have hq'0 : (0 : ℚ) < q'.toQ := by linarith
  have h0arg : (0 : ℚ) ≤ (q'.toQ)⁻¹ := by
    have := inv_pos.mpr hq'0
    linarith
  have hmono := atanNLoQ'_mono01 h0arg hle hle1
  linarith

/-! ## Wide value-channel containment (neg / pos classes) -/

theorem covers_atanValueWide_neg {I J : QI} (h : covers I J = true)
    (hhi : I.hi.toQ < -1) (hJv : J.lo.toQ ≤ J.hi.toQ) :
    covers (NLI6.atanValueWide I) (NLI6.atanValueWide J) = true := by
  have h1 : I.lo.toQ ≤ J.lo.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).1
  have h2 : J.hi.toQ ≤ I.hi.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).2
  have hJhi : J.hi.toQ < -1 := lt_of_le_of_lt h2 hhi
  have hJlo : J.lo.toQ < -1 := lt_of_le_of_lt hJv hJhi
  have hlo' : (NLI6.atanValueWide I).lo.toQ ≤ (NLI6.atanValueWide J).lo.toQ := by
    show (atanPtLoQR I.lo).toQ ≤ (atanPtLoQR J.lo).toQ
    exact atanPtLoQR_mono_below h1 hJlo
  have hhi' : (NLI6.atanValueWide J).hi.toQ ≤ (NLI6.atanValueWide I).hi.toQ := by
    show (atanPtHiQR J.hi).toQ ≤ (atanPtHiQR I.hi).toQ
    exact atanPtHiQR_mono_below h2 hhi
  rw [covers, Bool.and_eq_true]
  exact ⟨(toQ_le _ _).mpr hlo', (toQ_le _ _).mpr hhi'⟩

theorem covers_atanValueWide_pos {I J : QI} (h : covers I J = true)
    (hlo : 1 < I.lo.toQ) (hJv : J.lo.toQ ≤ J.hi.toQ) :
    covers (NLI6.atanValueWide I) (NLI6.atanValueWide J) = true := by
  have h1 : I.lo.toQ ≤ J.lo.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).1
  have h2 : J.hi.toQ ≤ I.hi.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).2
  have hJlo : 1 < J.lo.toQ := lt_of_lt_of_le hlo h1
  have hlo' : (NLI6.atanValueWide I).lo.toQ ≤ (NLI6.atanValueWide J).lo.toQ := by
    show (atanPtLoQR I.lo).toQ ≤ (atanPtLoQR J.lo).toQ
    exact atanPtLoQR_mono_above hlo h1
  have hhi' : (NLI6.atanValueWide J).hi.toQ ≤ (NLI6.atanValueWide I).hi.toQ := by
    show (atanPtHiQR J.hi).toQ ≤ (atanPtHiQR I.hi).toQ
    exact atanPtHiQR_mono_above (lt_of_lt_of_le hJlo hJv) h2
  rw [covers, Bool.and_eq_true]
  exact ⟨(toQ_le _ _).mpr hlo', (toQ_le _ _).mpr hhi'⟩

/-! ## Jet containment for the wide classes (mirrors `coversJet_dAtanWide`) -/

theorem coversJet_dAtanWide_neg {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') (hwfA : wfJet A) (hwfA' : wfJet A')
    (hhi : A.v.hi.toQ < -1) :
    coversJet (NLI6.dAtanWide w A) (NLI6.dAtanWide w A') = true := by
  have hVB : covers (NLI6.dVB w A) (NLI6.dVB w A') = true := covers_dVB w hw hA
  have hVBv : (NLI6.dVB w A).lo.toQ ≤ (NLI6.dVB w A).hi.toQ := dVB_valid w A hw hwfA
  have hVB'v : (NLI6.dVB w A').lo.toQ ≤ (NLI6.dVB w A').hi.toQ := dVB_valid w A' hw hwfA'
  unfold coversJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_mono
      (covers_atanValueWide_neg (coversJet_fst hA) hhi hwfA'.v)
  · exact List.all_eq_true.mpr fun i _ => covers_roundQI_mono
      (covers_mul_QI (covers_atanFirst_mono (coversJet_fst hA) hwfA.v hwfA'.v)
        (coversJet_g hA i) (QV.atanFirst A'.v) (hwfA'.g i))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        exact covers_atanHess w hw hA hwfA hwfA' i j hij
      · rw [if_neg hij]

theorem coversJet_dAtanWide_pos {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') (hwfA : wfJet A) (hwfA' : wfJet A')
    (hlo : 1 < A.v.lo.toQ) :
    coversJet (NLI6.dAtanWide w A) (NLI6.dAtanWide w A') = true := by
  have hVB : covers (NLI6.dVB w A) (NLI6.dVB w A') = true := covers_dVB w hw hA
  have hVBv : (NLI6.dVB w A).lo.toQ ≤ (NLI6.dVB w A).hi.toQ := dVB_valid w A hw hwfA
  have hVB'v : (NLI6.dVB w A').lo.toQ ≤ (NLI6.dVB w A').hi.toQ := dVB_valid w A' hw hwfA'
  unfold coversJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_mono
      (covers_atanValueWide_pos (coversJet_fst hA) hlo hwfA'.v)
  · exact List.all_eq_true.mpr fun i _ => covers_roundQI_mono
      (covers_mul_QI (covers_atanFirst_mono (coversJet_fst hA) hwfA.v hwfA'.v)
        (coversJet_g hA i) (QV.atanFirst A'.v) (hwfA'.g i))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        exact covers_atanHess w hw hA hwfA hwfA' i j hij
      · rw [if_neg hij]


/-! ## Band-side monotonicity of the tag-12 envelopes -/

theorem atanSubArg_mono {s s' : QR} (h0 : (4 : ℚ) / 5 ≤ s.toQ)
    (hss : s.toQ ≤ s'.toQ) (h1 : s'.toQ ≤ 1) :
    (atanSubArg s).toQ ≤ (atanSubArg s').toQ := by
  rw [atanSubArg_toQ, atanSubArg_toQ]
  have d1 : (0 : ℚ) < s.toQ + 1 := by linarith
  have d2 : (0 : ℚ) < s'.toQ + 1 := by linarith
  rw [le_div_iff₀ d2, div_mul_eq_mul_div, div_le_iff₀ d1]
  nlinarith

theorem zero_le_atanPtLoQRT_negband {q : QR} (h0 : -1 < q.toQ) (h1 : q.toQ < -(4/5)) :
    dZero.le q = false := by
  have hneg : q.toQ < 0 := by linarith
  cases h : dZero.le q with
  | false => rfl
  | true =>
    exfalso
    have := (toQ_le dZero q).mp h
    rw [toQ_dZero] at this
    linarith

theorem band_neg_test {q : QR} (h1 : q.toQ < -(4/5)) (h0 : -1 < q.toQ) :
    (dFourFifths.le (QR.neg q) && (QR.neg q).le dOne) = true := by
  rw [Bool.and_eq_true_iff]
  constructor
  · rw [toQ_le, toQ_dFourFifths, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]
    linarith
  · rw [toQ_le, toQ_dOne, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]
    linarith

theorem band_pos_test {q : QR} (h0 : (4 : ℚ) / 5 < q.toQ) (h1 : q.toQ < 1) :
    (dFourFifths.le q && q.le dOne) = true := by
  rw [Bool.and_eq_true_iff]
  constructor
  · rw [toQ_le, toQ_dFourFifths]
    linarith
  · rw [toQ_le, toQ_dOne]
    linarith

theorem atanSubArg_mem_Icc {s : QR} (h0 : (4 : ℚ) / 5 ≤ s.toQ) (h1 : s.toQ ≤ 1) :
    -1 ≤ (atanSubArg s).toQ ∧ (atanSubArg s).toQ ≤ 0 := by
  rw [atanSubArg_toQ]
  have d : (0 : ℚ) < s.toQ + 1 := by linarith
  constructor
  · rw [le_div_iff₀ d]; linarith
  · rw [div_nonpos_iff]
    right
    exact ⟨by linarith, by linarith⟩

theorem atanPtLoQRT_mono_negband {q q' : QR} (h0 : -1 < q.toQ) (h1 : q'.toQ < -(4/5))
    (hqq : q.toQ ≤ q'.toQ) :
    (atanPtLoQRT q).toQ ≤ (atanPtLoQRT q').toQ := by
  have hqneg : q.toQ < -(4/5) := lt_of_le_of_lt hqq h1
  have hq'pos : -1 < q'.toQ := lt_of_lt_of_le h0 hqq
  have hb := band_neg_test hqneg h0
  have hb' := band_neg_test h1 hq'pos
  have h0f := zero_le_atanPtLoQRT_negband h0 hqneg
  have h0f' := zero_le_atanPtLoQRT_negband hq'pos h1
  rw [atanPtLoQRT, if_neg (by simpa using h0f), atanPtLoQRT, if_neg (by simpa using h0f'),
    atanPosHiQRT, if_pos hb, atanPosHiQRT, if_pos hb']
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_add,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_add]
  have hs : (atanSubArg (QR.neg q')).toQ ≤ (atanSubArg (QR.neg q)).toQ := by
    apply atanSubArg_mono
    · rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith
    · rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]
      linarith
    · rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith
  have harg0 : -1 ≤ (atanSubArg (QR.neg q')).toQ := (atanSubArg_mem_Icc
    (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)
    (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)).1
  have harg1 : (atanSubArg (QR.neg q)).toQ ≤ 1 := le_trans (atanSubArg_mem_Icc
    (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)
    (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)).2 (by norm_num)
  have hmono := atanNLoQ'_mono harg0 hs harg1
  rw [toQ_atanNLoQR, toQ_atanNLoQR]
  linarith

theorem atanPtHiQRT_mono_negband {q q' : QR} (h0 : -1 < q.toQ) (h1 : q'.toQ < -(4/5))
    (hqq : q.toQ ≤ q'.toQ) :
    (atanPtHiQRT q).toQ ≤ (atanPtHiQRT q').toQ := by
  have hqneg : q.toQ < -(4/5) := lt_of_le_of_lt hqq h1
  have hq'pos : -1 < q'.toQ := lt_of_lt_of_le h0 hqq
  have hb := band_neg_test hqneg h0
  have hb' := band_neg_test h1 hq'pos
  have h0f := zero_le_atanPtLoQRT_negband h0 hqneg
  have h0f' := zero_le_atanPtLoQRT_negband hq'pos h1
  rw [atanPtHiQRT, if_neg (by simpa using h0f), atanPtHiQRT, if_neg (by simpa using h0f'),
    atanPosLoQRT, if_pos hb, atanPosLoQRT, if_pos hb']
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_add,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_add]
  have hs : (atanSubArg (QR.neg q')).toQ ≤ (atanSubArg (QR.neg q)).toQ := by
    apply atanSubArg_mono
    · rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith
    · rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]
      linarith
    · rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith
  have harg0 : -1 ≤ (atanSubArg (QR.neg q')).toQ := (atanSubArg_mem_Icc
    (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)
    (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)).1
  have harg1 : (atanSubArg (QR.neg q)).toQ ≤ 1 := le_trans (atanSubArg_mem_Icc
    (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)
    (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)).2 (by norm_num)
  have hmono := atanNHiQ'_mono harg0 hs harg1
  rw [toQ_atanNHiQR, toQ_atanNHiQR]
  linarith

theorem atanPtLoQRT_mono_posband {q q' : QR} (h0 : (4 : ℚ) / 5 < q.toQ) (h1 : q'.toQ < 1)
    (hqq : q.toQ ≤ q'.toQ) :
    (atanPtLoQRT q).toQ ≤ (atanPtLoQRT q').toQ := by
  have hq1 : q.toQ < 1 := lt_of_le_of_lt hqq h1
  have hq'0 : (4 : ℚ) / 5 < q'.toQ := lt_of_lt_of_le h0 hqq
  have hb := band_pos_test h0 hq1
  have hb' := band_pos_test hq'0 h1
  rw [atanPtLoQRT, if_pos (by rw [toQ_le, toQ_dZero]; linarith),
    atanPtLoQRT, if_pos (by rw [toQ_le, toQ_dZero]; linarith),
    atanPosLoQRT, if_pos hb, atanPosLoQRT, if_pos hb']
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_add,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_add]
  have hs : (atanSubArg q).toQ ≤ (atanSubArg q').toQ :=
    atanSubArg_mono (le_of_lt h0) hqq (le_of_lt h1)
  have harg0 : -1 ≤ (atanSubArg q).toQ := (atanSubArg_mem_Icc (le_of_lt h0) (le_of_lt hq1)).1
  have harg1 : (atanSubArg q').toQ ≤ 1 := le_trans
    (atanSubArg_mem_Icc (le_of_lt hq'0) (le_of_lt h1)).2 (by norm_num)
  have hmono := atanNHiQ'_mono harg0 hs harg1
  rw [toQ_atanNHiQR, toQ_atanNHiQR]
  linarith

theorem atanPtHiQRT_mono_posband {q q' : QR} (h0 : (4 : ℚ) / 5 < q.toQ) (h1 : q'.toQ < 1)
    (hqq : q.toQ ≤ q'.toQ) :
    (atanPtHiQRT q).toQ ≤ (atanPtHiQRT q').toQ := by
  have hq1 : q.toQ < 1 := lt_of_le_of_lt hqq h1
  have hq'0 : (4 : ℚ) / 5 < q'.toQ := lt_of_lt_of_le h0 hqq
  have hb := band_pos_test h0 hq1
  have hb' := band_pos_test hq'0 h1
  rw [atanPtHiQRT, if_pos (by rw [toQ_le, toQ_dZero]; linarith),
    atanPtHiQRT, if_pos (by rw [toQ_le, toQ_dZero]; linarith),
    atanPosHiQRT, if_pos hb, atanPosHiQRT, if_pos hb']
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_add,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_add]
  have hs : (atanSubArg q).toQ ≤ (atanSubArg q').toQ :=
    atanSubArg_mono (le_of_lt h0) hqq (le_of_lt h1)
  have harg0 : -1 ≤ (atanSubArg q).toQ := (atanSubArg_mem_Icc (le_of_lt h0) (le_of_lt hq1)).1
  have harg1 : (atanSubArg q').toQ ≤ 1 := le_trans
    (atanSubArg_mem_Icc (le_of_lt hq'0) (le_of_lt h1)).2 (by norm_num)
  have hmono := atanNLoQ'_mono harg0 hs harg1
  rw [toQ_atanNLoQR, toQ_atanNLoQR]
  linarith

theorem covers_atanValueT_negband {I J : QI} (h : covers I J = true)
    (hlo : (-1 : ℚ) < I.lo.toQ) (hhi : I.hi.toQ < -(4/5))
    (hJv : J.lo.toQ ≤ J.hi.toQ) :
    covers (atanValueT I) (atanValueT J) = true := by
  have h1 : I.lo.toQ ≤ J.lo.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).1
  have h2 : J.hi.toQ ≤ I.hi.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).2
  have hJhi : J.hi.toQ < -(4/5) := lt_of_le_of_lt h2 hhi
  have hJlo : J.lo.toQ < -(4/5) := lt_of_le_of_lt hJv hJhi
  have hJlo1 : (-1 : ℚ) < J.lo.toQ := lt_of_lt_of_le hlo h1
  have hJhi1 : (-1 : ℚ) < J.hi.toQ := lt_of_lt_of_le hlo (le_trans h1 hJv)
  have hlo' : (atanValueT I).lo.toQ ≤ (atanValueT J).lo.toQ := by
    show (atanPtLoQRT I.lo).toQ ≤ (atanPtLoQRT J.lo).toQ
    exact atanPtLoQRT_mono_negband hlo hJlo h1
  have hhi' : (atanValueT J).hi.toQ ≤ (atanValueT I).hi.toQ := by
    show (atanPtHiQRT J.hi).toQ ≤ (atanPtHiQRT I.hi).toQ
    exact atanPtHiQRT_mono_negband hJhi1 hhi h2
  rw [covers, Bool.and_eq_true]
  exact ⟨(toQ_le _ _).mpr hlo', (toQ_le _ _).mpr hhi'⟩

theorem covers_atanValueT_posband {I J : QI} (h : covers I J = true)
    (hlo : (4 : ℚ) / 5 < I.lo.toQ) (hhi : I.hi.toQ < 1)
    (hJv : J.lo.toQ ≤ J.hi.toQ) :
    covers (atanValueT I) (atanValueT J) = true := by
  have h1 : I.lo.toQ ≤ J.lo.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).1
  have h2 : J.hi.toQ ≤ I.hi.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).2
  have hJlo : (4 : ℚ) / 5 < J.lo.toQ := lt_of_lt_of_le hlo h1
  have hJhi : (4 : ℚ) / 5 < J.hi.toQ := lt_of_lt_of_le hlo (le_trans h1 hJv)
  have hlo' : (atanValueT I).lo.toQ ≤ (atanValueT J).lo.toQ := by
    show (atanPtLoQRT I.lo).toQ ≤ (atanPtLoQRT J.lo).toQ
    exact atanPtLoQRT_mono_posband (q := I.lo) (q' := J.lo) hlo
      (lt_of_le_of_lt (le_trans hJv h2) hhi) h1
  have hhi' : (atanValueT J).hi.toQ ≤ (atanValueT I).hi.toQ := by
    show (atanPtHiQRT J.hi).toQ ≤ (atanPtHiQRT I.hi).toQ
    exact atanPtHiQRT_mono_posband hJhi hhi h2
  rw [covers, Bool.and_eq_true]
  exact ⟨(toQ_le _ _).mpr hlo', (toQ_le _ _).mpr hhi'⟩

/-! ## `dAtanT` jet containment on a band side -/

theorem coversJet_dAtanT_band {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') (hwfA : wfJet A) (hwfA' : wfJet A')
    (hband : ((-1 : ℚ) < A.v.lo.toQ ∧ A.v.hi.toQ < -(4/5))
      ∨ ((4 : ℚ) / 5 < A.v.lo.toQ ∧ A.v.hi.toQ < 1)) :
    coversJet (NLI6.dAtanT w A) (NLI6.dAtanT w A') = true := by
  have hVB : covers (NLI6.dVB w A) (NLI6.dVB w A') = true := covers_dVB w hw hA
  have hVBv : (NLI6.dVB w A).lo.toQ ≤ (NLI6.dVB w A).hi.toQ := dVB_valid w A hw hwfA
  have hVB'v : (NLI6.dVB w A').lo.toQ ≤ (NLI6.dVB w A').hi.toQ := dVB_valid w A' hw hwfA'
  unfold coversJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine covers_roundQI_mono ?_
    rcases hband with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact covers_atanValueT_negband (coversJet_fst hA) h1 h2 hwfA'.v
    · exact covers_atanValueT_posband (coversJet_fst hA) h1 h2 hwfA'.v
  · exact List.all_eq_true.mpr fun i _ => covers_roundQI_mono
      (covers_mul_QI (covers_atanFirst_mono (coversJet_fst hA) hwfA.v hwfA'.v)
        (coversJet_g hA i) (QV.atanFirst A'.v) (hwfA'.g i))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        exact covers_atanHess w hw hA hwfA hwfA' i j hij
      · rw [if_neg hij]

/-! ## Narrow `atanValue` monotonicity (tag-10 transplant) -/

theorem covers_atanValue {I J : QI} (h : covers I J = true)
    (hsign : (dPos I.lo || dNeg I.hi) = true) (hIv : I.lo.toQ ≤ I.hi.toQ)
    (hJv : J.lo.toQ ≤ J.hi.toQ) (hR : (atanR I).toQ ≤ 1) :
    covers (atanValue I) (atanValue J) = true := by
  have h1 : I.lo.toQ ≤ J.lo.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).1
  have h2 : J.hi.toQ ≤ I.hi.toQ := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).2
  have hRmax := hR
  rw [toQ_atanR] at hRmax
  have hlo_le : I.lo.toQ ≤ 1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRmax
  have hlo_ge : -1 ≤ I.lo.toQ := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRmax
    linarith
  have hhi_le : I.hi.toQ ≤ 1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRmax
  have hhi_ge : -1 ≤ I.hi.toQ := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRmax
    linarith
  have hJhi_ge : -1 ≤ J.hi.toQ := le_trans hlo_ge (le_trans h1 hJv)
  have hJlo_le : J.lo.toQ ≤ 1 := le_trans (le_trans hJv h2) hhi_le
  have hsign' : dInvOK I = true := by rw [dInvOK]; exact hsign
  rw [covers, Bool.and_eq_true]
  rcases dInvOK_sound hsign' with hpos | hneg
  · have hIpos : (0 : ℚ) < I.lo.toQ := hpos
    have hIf : (I.lo.le dZero) = false := by
      have h : ¬ (I.lo.le dZero = true) := fun hh => by
        have := (toQ_le I.lo dZero).mp hh
        rw [toQ_dZero] at this
        linarith
      simpa using h
    have hJpos : (0 : ℚ) < J.lo.toQ := lt_of_lt_of_le hIpos h1
    have hJf : (J.lo.le dZero) = false := by
      have h : ¬ (J.lo.le dZero = true) := fun hh => by
        have := (toQ_le J.lo dZero).mp hh
        rw [toQ_dZero] at this
        linarith
      simpa using h
    rw [atanValue, if_neg (by simpa using hIf), atanValue, if_neg (by simpa using hJf)]
    constructor
    · rw [toQ_le]
      exact atanNLoQR_mono (le_of_lt hIpos) h1 hJlo_le
    · rw [toQ_le]
      exact atanNHiQR_mono (by linarith) h2 hhi_le
  · have hIneg : I.hi.toQ < 0 := hneg
    have hIlo0 : I.lo.toQ ≤ 0 := le_trans hIv (le_of_lt hIneg)
    have hJlo0 : J.lo.toQ ≤ 0 := le_trans hJv (le_trans h2 (le_of_lt hIneg))
    have hIf : (I.lo.le dZero) = true := (toQ_le I.lo dZero).mpr (by rwa [toQ_dZero])
    have hJf : (J.lo.le dZero) = true := (toQ_le J.lo dZero).mpr (by rwa [toQ_dZero])
    rw [atanValue, if_pos (by simpa using hIf), atanValue, if_pos (by simpa using hJf)]
    constructor
    · rw [toQ_le, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg,
        Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, neg_le_neg_iff]
      exact atanNHiQR_mono (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)
        (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg,
          Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)
        (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)
    · rw [toQ_le, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg,
        Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, neg_le_neg_iff]
      exact atanNLoQR_mono (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)
        (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg,
          Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)
        (by rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith)

/-! ## Narrow `atanSecond` monotonicity (tag-10 Hessian channel) -/

theorem covers_atanSecond_mono {I J : QI} (h : covers I J = true)
    (hI : I.lo.toQ ≤ I.hi.toQ) (hJ : J.lo.toQ ≤ J.hi.toQ)
    (hRI : (atanR I).toQ ≤ 1) :
    covers (NLI6.atanSecond I) (NLI6.atanSecond J) = true := by
  have hmin : (atanSqMin I).toQ ≤ (atanSqMin J).toQ := atanSqMin_mono h hI hJ
  have hRIJ : (atanR J).toQ ≤ (atanR I).toQ := atanR_covers_mono h hJ
  have hI0 : 0 ≤ (atanR I).toQ := atanR_nonneg I
  have hJ0 : 0 ≤ (atanR J).toQ := atanR_nonneg J
  have hbmono :
      2 * (atanR J).toQ
        / ((1 + (atanR J).toQ * (atanR J).toQ) * (1 + (atanSqMin J).toQ))
      ≤ 2 * (atanR I).toQ
        / ((1 + (atanR I).toQ * (atanR I).toQ) * (1 + (atanSqMin I).toQ)) :=
    tight_mono hJ0 hRIJ hRI hmin (atanSqMin_nonneg I)
  have hraw : covers (NLI6.atanSecondRaw I) (NLI6.atanSecondRaw J) = true := by
    have hlo : (NLI6.atanSecondRaw I).lo.toQ ≤ (NLI6.atanSecondRaw J).lo.toQ := by
      rw [atanSecondRaw_lo_toQ, atanSecondRaw_lo_toQ]
      linarith
    have hhi : (NLI6.atanSecondRaw J).hi.toQ ≤ (NLI6.atanSecondRaw I).hi.toQ := by
      rw [atanSecondRaw_hi_toQ, atanSecondRaw_hi_toQ]
      exact hbmono
    rw [covers, Bool.and_eq_true]
    exact ⟨(toQ_le _ _).mpr hlo, (toQ_le _ _).mpr hhi⟩
  exact covers_roundQI_mono hraw

/-! ## The narrow `dAtan` Hessian channel (mirror of `covers_atanHess`) -/

/-- The narrow `dAtan` Hessian channel expression. -/
def atanHessExpr {n : Nat} (w : Fin n → QR) (A : Jet n) (i j : Fin n) : QI :=
  roundQI (QI.add
    (QI.mul (QI.mul (NLI6.atanSecond (NLI6.dVB w A)) (NLI6.dPB w A j))
      (NLI6.dPB w A i))
    (QI.mul (NLI6.atanFirst (NLI6.dVB w A)) (A.e i j)))

theorem covers_atanHessN {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') (hwfA : wfJet A) (hwfA' : wfJet A')
    (hRI : (atanR (NLI6.dVB w A)).toQ ≤ 1)
    (i j : Fin n) (hij : j ≤ i) :
    covers (atanHessExpr w A i j) (atanHessExpr w A' i j) = true := by
  unfold atanHessExpr
  have hVB : covers (NLI6.dVB w A) (NLI6.dVB w A') = true := covers_dVB w hw hA
  have hVBv : (NLI6.dVB w A).lo.toQ ≤ (NLI6.dVB w A).hi.toQ := dVB_valid w A hw hwfA
  have hVB'v : (NLI6.dVB w A').lo.toQ ≤ (NLI6.dVB w A').hi.toQ := dVB_valid w A' hw hwfA'
  have hUS := covers_atanSecond_mono hVB hVBv hVB'v hRI
  have hUF := covers_atanFirst_mono hVB hVBv hVB'v
  have hPBv : QV (NLI6.dPB w A j) := dPB_valid w A hw hwfA j
  have hPBv' : QV (NLI6.dPB w A' j) := dPB_valid w A' hw hwfA' j
  have hPBiv : QV (NLI6.dPB w A i) := dPB_valid w A hw hwfA i
  have hPBiv' : QV (NLI6.dPB w A' i) := dPB_valid w A' hw hwfA' i
  have hinner : covers (QI.mul (NLI6.atanSecond (NLI6.dVB w A)) (NLI6.dPB w A j))
      (QI.mul (NLI6.atanSecond (NLI6.dVB w A')) (NLI6.dPB w A' j)) = true :=
    covers_mul_QI hUS (covers_dPB w hw hA j)
      (validQI_atanSecond (NLI6.dVB w A')) hPBv'
  have hinnerV : QV (QI.mul (NLI6.atanSecond (NLI6.dVB w A')) (NLI6.dPB w A' j)) :=
    QV.mul (NLI6.atanSecond (NLI6.dVB w A')) (NLI6.dPB w A' j)
  have hleft : covers (QI.mul (QI.mul (NLI6.atanSecond (NLI6.dVB w A)) (NLI6.dPB w A j))
        (NLI6.dPB w A i))
      (QI.mul (QI.mul (NLI6.atanSecond (NLI6.dVB w A')) (NLI6.dPB w A' j))
        (NLI6.dPB w A' i)) = true :=
    covers_mul_QI hinner (covers_dPB w hw hA i) hinnerV hPBiv'
  have hright : covers (QI.mul (NLI6.atanFirst (NLI6.dVB w A)) (A.e i j))
      (QI.mul (NLI6.atanFirst (NLI6.dVB w A')) (A'.e i j)) = true :=
    covers_mul_QI hUF (coversJet_e hA i j hij) (QV.atanFirst (NLI6.dVB w A'))
      (hwfA'.e i j hij)
  exact covers_roundQI_mono (covers_add_QI hleft hright)

/-! ## `dAtan` jet containment (tag-10 transplant) -/

theorem coversJet_dAtan {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {A A' : Jet n} (hA : coversJet A A') (hwfA : wfJet A) (hwfA' : wfJet A')
    (hsign : (dPos A.v.lo || dNeg A.v.hi) = true)
    (hRv : (atanR A.v).toQ ≤ 1)
    (hRI : (atanR (NLI6.dVB w A)).toQ ≤ 1) :
    coversJet (NLI6.dAtan w A) (NLI6.dAtan w A') = true := by
  unfold coversJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine covers_roundQI_mono ?_
    exact covers_atanValue (coversJet_fst hA) hsign hwfA.v hwfA'.v hRv
  · exact List.all_eq_true.mpr fun i _ => covers_roundQI_mono
      (covers_mul_QI (covers_atanFirst_mono (coversJet_fst hA) hwfA.v hwfA'.v)
        (coversJet_g hA i) (QV.atanFirst A'.v) (hwfA'.g i))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        exact covers_atanHessN w hw hA hwfA hwfA' hRI i j hij
      · rw [if_neg hij]

/-! ## Validity helpers for the transposed outputs -/

theorem wfJet_dAtan {n : Nat} (w : Fin n → QR) (A : Jet n) (hV : QV A.v)
    (hsign : (dPos A.v.lo || dNeg A.v.hi) = true) : wfJet (NLI6.dAtan w A) where
  v := QV.round (validQI_atanValue hsign hV)
  g := fun i => QV.round (QV.mul _ _)
  e := fun i j _ => QV.round (QV.add (QV.mul _ _) (QV.mul _ _))

theorem wfJet_dAtanT {n : Nat} (w : Fin n → QR) (A : Jet n) (hA : QV A.v) :
    wfJet (NLI6.dAtanT w A) where
  v := QV.round (validQI_atanValueT A.v hA)
  g := fun i => QV.round (QV.mul _ _)
  e := fun i j _ => QV.round (QV.add (QV.mul _ _) (QV.mul _ _))

/-! ## The class guards -/

/-- `4/5` rounded up on the packed grid. -/
def pFourFifthsC : PInt := ⟨((4 * pS + 5 - 1) / 5 : ℕ)⟩

theorem toQ_pFourFifthsC : ((4 : ℚ) / 5) ≤ pFourFifthsC.toQ := by
  have hp : (0 : ℚ) < (pS : ℚ) := pS_pos
  have hmod : (4 * pS + 5 - 1) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hdec : 5 * ((4 * pS + 5 - 1) / 5) + (4 * pS + 5 - 1) % 5 = 4 * pS + 5 - 1 :=
    Nat.div_add_mod _ _
  have hkey : 4 * pS ≤ 5 * ((4 * pS + 5 - 1) / 5) := by omega
  rw [pFourFifthsC, PInt.toQ, le_div_iff₀ hp]
  have hL : ((4 : ℚ) / 5) * (pS : ℚ) = (4 * (pS : ℚ)) / 5 := by ring
  rw [hL]
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 5)]
  have h5 : (((4 * pS : ℕ)) : ℚ) ≤ (((5 * ((4 * pS + 5 - 1) / 5) : ℕ)) : ℚ) := by
    exact_mod_cast hkey
  have hcast : ((((↑((4 * pS + 5 - 1) / 5) : ℤ)) : ℚ))
      = (((4 * pS + 5 - 1) / 5 : ℕ) : ℚ) := by
    rw [Int.cast_natCast]
  rw [hcast]
  have h5' : ((((4 * pS + 5 - 1) / 5 : ℕ)) : ℚ) * 5
      = (((5 * ((4 * pS + 5 - 1) / 5) : ℕ)) : ℚ) := by
    push_cast
    ring
  rw [h5', Nat.cast_mul]
  rw [Nat.cast_mul] at h5
  norm_num at h5 ⊢
  exact h5

def pNegFourFifthsC : PInt := pFourFifthsC.neg

theorem toQ_pNegFourFifthsC : pNegFourFifthsC.toQ ≤ -((4 : ℚ) / 5) := by
  rw [pNegFourFifthsC, PInt.toQ_neg]
  linarith [toQ_pFourFifthsC]

/-- Tag-11 value-class guard: narrow (`pAtanValOK`), entirely below `-1`, or
entirely above `1`. -/
def pAtanClassOK (V : PQI) : Bool :=
  pAtanValOK V || PInt.lt V.hi pNegOne || PInt.lt pOne V.lo

theorem pAtanClassOK_facts {V : PQI} (hOK : pAtanClassOK V = true) :
    ((-1 : ℚ) < V.lo.toQ ∧ V.hi.toQ < 1) ∨ V.hi.toQ < -1 ∨ 1 < V.lo.toQ := by
  by_cases hN : pAtanValOK V = true
  · exact Or.inl ⟨pAtanValOK_lo hN, pAtanValOK_hi hN⟩
  · by_cases hneg : PInt.lt V.hi pNegOne = true
    · exact Or.inr (Or.inl (pInt_lt_pNegOne' hneg))
    · have hpos : PInt.lt pOne V.lo = true := by
        have hNf : pAtanValOK V = false := by simpa using hN
        have hnegf : PInt.lt V.hi pNegOne = false := by simpa using hneg
        rw [pAtanClassOK, hNf, hnegf] at hOK
        simpa using hOK
      have h1 := (PInt.toQ_lt pOne V.lo).mp hpos
      exact Or.inr (Or.inr (by rwa [pOne_toQ] at h1))

/-- Tag-12 band-class guard: the value box lies entirely inside one open band
side `(-1, -4/5)` or `(4/5, 1)`. -/
def pAtanBandOK (V : PQI) : Bool :=
  (PInt.lt pNegOne V.lo && PInt.lt V.hi pNegFourFifthsC) ||
    (PInt.lt pFourFifthsC V.lo && PInt.lt V.hi pOne)

theorem pAtanBandOK_facts {V : PQI} (hOK : pAtanBandOK V = true) :
    ((-1 : ℚ) < V.lo.toQ ∧ V.hi.toQ < -((4 : ℚ) / 5))
      ∨ (((4 : ℚ) / 5) < V.lo.toQ ∧ V.hi.toQ < 1) := by
  by_cases h1 : (PInt.lt pNegOne V.lo && PInt.lt V.hi pNegFourFifthsC) = true
  · rw [Bool.and_eq_true] at h1
    exact Or.inl ⟨pInt_lt_pNegOne h1.1,
      lt_of_lt_of_le ((PInt.toQ_lt V.hi pNegFourFifthsC).mp h1.2) toQ_pNegFourFifthsC⟩
  · have h1f : (PInt.lt pNegOne V.lo && PInt.lt V.hi pNegFourFifthsC) = false := by
      simpa using h1
    have h2 : (PInt.lt pFourFifthsC V.lo && PInt.lt V.hi pOne) = true := by
      rw [pAtanBandOK, h1f] at hOK
      simpa using hOK
    rw [Bool.and_eq_true] at h2
    refine Or.inr ⟨lt_of_le_of_lt toQ_pFourFifthsC
      ((PInt.toQ_lt pFourFifthsC V.lo).mp h2.1), ?_⟩
    have h3 := (PInt.toQ_lt V.hi pOne).mp h2.2
    rwa [pOne_toQ] at h3

end Packed
end Kepler.Text.TaylorCert
