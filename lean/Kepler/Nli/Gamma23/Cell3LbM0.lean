/-
Kepler.Nli.Gamma23.Cell3LbM0 — the **`m = 0` half of the pocket assembly**, which is
missing in `Pocket.pocket_g23_of_data` (lane `gamma23-solidangle-w1`, landed
`cba1c50d` as part of the gamma23 Phase 1 batch).

`Pocket.pocket_g23_of_data` takes, unconditionally,

    `(lU : ℝ) (hlU : lU ≤ lfun (√(y1²)/2)) (hU0 : 0 ≤ lU)`.

For `y1 > 2·h0 = 2.52` — the `h0cut` value `m = 0`, i.e. `57 %` of the pocket's
`y1`-range `[2.4635, 2.6508]` — one has `lfun (√(y1²)/2) = (1.26 − y1/2)/0.26 < 0`,
so those two hypotheses are contradictory: the assembly is **not instantiable**
there.  On that slice the `λ_U` term carries the factor `m = 0` and vanishes, so
no `lU` is needed at all.

* `not_exists_lU` — the obstruction, kernel-checked;
* `gamma3X_000_lb_m0` — `gamma3X 0 0 0 0 U V W` bounded below by the five
  remaining enclosures (no `lU`);
* `pocket_g23_of_data_m0` — the two-cell assembly for `m = 0` (same shape as
  `Pocket.pocket_g23_of_data`, with the `lU`/`lU'` hypotheses removed).

This does not change any landed statement; it adds the missing case.

## ERRATA (2026-12-01, comment-only; lane `repo-hygiene-exec-w1`)

The original header note "unlanded" was a lane-side snapshot remark and is
stale: this file landed with the gamma23 Phase 1 batch (`cba1c50d`).  Any
quantitative figure for the pocket assembly follows pq §1
(`gamma23-solidangle-w1`, then `gamma23-quartic-w1` ERRATA ×4), not older
docstring drafts.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Gamma23.Pocket


namespace Kepler.Nli.Gamma23

open Kepler.Text

lemma h0_num : h0 = 1.26 := rfl

/-- **The obstruction**: for `y1 > 2·h0` the `lU`-hypotheses of
`Pocket.pocket_g23_of_data` are contradictory. -/
lemma not_exists_lU {y1 : ℝ} (hy : 2 * h0 < y1) :
    ¬ ∃ lU : ℝ, lU ≤ lfun (Real.sqrt (y1 * y1) / 2) ∧ 0 ≤ lU := by
  rintro ⟨lU, hlU, h0l⟩
  rw [h0_num] at hy
  have hpos : 0 ≤ y1 := by linarith
  have hs : Real.sqrt (y1 * y1) = y1 := by
    rw [Real.sqrt_mul_self hpos]
  rw [hs] at hlU
  unfold lfun at hlU
  rw [h0_num] at hlU
  have hn : (1.26 - y1 / 2) / (1.26 - 1) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by norm_num)
  linarith

/-- **`gamma3X 0 0 0 0 U V W` lower bound from five `dihXf` enclosures** — the
`m = 0` twin of `Cell3.gamma3X_000_lb`; the `λ_U` term vanishes, so no `lU`. -/
theorem gamma3X_000_lb_m0 {U V W dlo hiA loA hiB loB hiC loC
    hia1 loa1 hia2 loa2 hia3 loa3 lV lW : ℝ}
    (hmm1 : 0 ≤ mm1) (hmm2 : 0 ≤ mm2)
    (hpi : 0 < Real.pi)
    (hDlo : 0 ≤ dlo) (hD : dlo ≤ D6 U V W)
    (hAlo : loA ≤ dihXf U 2 W 2 V 2) (hAhi : dihXf U 2 W 2 V 2 ≤ hiA)
    (hBlo : loB ≤ dihXf V 2 U 2 W 2) (hBhi : dihXf V 2 U 2 W 2 ≤ hiB)
    (hClo : loC ≤ dihXf W 2 V 2 U 2) (hChi : dihXf W 2 V 2 U 2 ≤ hiC)
    (ha1lo : loa1 ≤ dihXf 2 U V W 2 2) (ha1hi : dihXf 2 U V W 2 2 ≤ hia1)
    (ha2lo : loa2 ≤ dihXf 2 V W U 2 2) (ha2hi : dihXf 2 V W U 2 2 ≤ hia2)
    (ha3lo : loa3 ≤ dihXf 2 W U V 2 2) (ha3hi : dihXf 2 W U V 2 2 ≤ hia3)
    (hlV : lV ≤ lfun (Real.sqrt V / 2)) (hlW : lW ≤ lfun (Real.sqrt W / 2))
    (hV0 : 0 ≤ lV) (hW0 : 0 ≤ lW)
    (hAlo0 : 0 ≤ loA) (hBlo0 : 0 ≤ loB) (hClo0 : 0 ≤ loC) :
    Real.sqrt dlo / 12 + 6 * mm1
        - (4 * mm1 / Real.pi) * (hiA + hiB + hiC)
        - (2 * mm1 / Real.pi) * (hia1 + hia2 + hia3)
        + (8 * mm2 / Real.pi) * (lV * loB + lW * loC)
      ≤ gamma3X 0 0 0 0 U V W := by
  rw [gamma3X_000_eq]
  simp only [mul_zero, zero_add]
  have hsq : Real.sqrt dlo ≤ Real.sqrt (D6 U V W) := Real.sqrt_le_sqrt hD
  have hc1 : 0 ≤ 4 * mm1 / Real.pi := div_nonneg (by linarith) hpi.le
  have hc2 : 0 ≤ 2 * mm1 / Real.pi := div_nonneg (by linarith) hpi.le
  have hc3 : 0 ≤ 8 * mm2 / Real.pi := div_nonneg (by linarith) hpi.le
  have hlB : lV * loB ≤ lfun (Real.sqrt V / 2) * dihXf V 2 U 2 W 2 :=
    mul_le_mul hlV hBlo hBlo0 (le_trans hV0 hlV)
  have hlC : lW * loC ≤ lfun (Real.sqrt W / 2) * dihXf W 2 V 2 U 2 :=
    mul_le_mul hlW hClo hClo0 (le_trans hW0 hlW)
  have h4 : (4 * mm1 / Real.pi) * (dihXf U 2 W 2 V 2 + dihXf V 2 U 2 W 2
      + dihXf W 2 V 2 U 2) ≤ (4 * mm1 / Real.pi) * (hiA + hiB + hiC) := by
    apply mul_le_mul_of_nonneg_left _ hc1
    linarith
  have h5 : (2 * mm1 / Real.pi) * (dihXf 2 U V W 2 2 + dihXf 2 V W U 2 2
      + dihXf 2 W U V 2 2) ≤ (2 * mm1 / Real.pi) * (hia1 + hia2 + hia3) := by
    apply mul_le_mul_of_nonneg_left _ hc2
    linarith
  have h6 : (8 * mm2 / Real.pi) * (lV * loB + lW * loC)
      ≤ (8 * mm2 / Real.pi) * (lfun (Real.sqrt V / 2) * dihXf V 2 U 2 W 2
          + lfun (Real.sqrt W / 2) * dihXf W 2 V 2 U 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hc3
  nlinarith [hsq, h4, h5, h6]

/-- **Pocket leaf from the `m = 0` enclosure data** — the twin of
`Pocket.pocket_g23_of_data` for `h0cut y1 = 0`, without the unsatisfiable
`lU`/`lU'` hypotheses. -/
theorem pocket_g23_of_data_m0 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hmm1 : 0 ≤ mm1) (hmm2 : 0 ≤ mm2) (hpi : 0 < Real.pi)
    (d126lo d135lo : ℝ) (h126lo0 : 0 ≤ d126lo) (h135lo0 : 0 ≤ d135lo)
    (hD126 : d126lo ≤ D6 (y1 * y1) (y2 * y2) (y6 * y6))
    (hD135 : d135lo ≤ D6 (y1 * y1) (y3 * y3) (y5 * y5))
    (loA hiA loB hiB loC hiC loa1 hia1 loa2 hia2 loa3 hia3 : ℝ)
    (hAlo : loA ≤ dihXf (y1 * y1) 2 (y6 * y6) 2 (y2 * y2) 2)
    (hAhi : dihXf (y1 * y1) 2 (y6 * y6) 2 (y2 * y2) 2 ≤ hiA)
    (hBlo : loB ≤ dihXf (y2 * y2) 2 (y1 * y1) 2 (y6 * y6) 2)
    (hBhi : dihXf (y2 * y2) 2 (y1 * y1) 2 (y6 * y6) 2 ≤ hiB)
    (hClo : loC ≤ dihXf (y6 * y6) 2 (y2 * y2) 2 (y1 * y1) 2)
    (hChi : dihXf (y6 * y6) 2 (y2 * y2) 2 (y1 * y1) 2 ≤ hiC)
    (ha1lo : loa1 ≤ dihXf 2 (y1 * y1) (y2 * y2) (y6 * y6) 2 2)
    (ha1hi : dihXf 2 (y1 * y1) (y2 * y2) (y6 * y6) 2 2 ≤ hia1)
    (ha2lo : loa2 ≤ dihXf 2 (y2 * y2) (y6 * y6) (y1 * y1) 2 2)
    (ha2hi : dihXf 2 (y2 * y2) (y6 * y6) (y1 * y1) 2 2 ≤ hia2)
    (ha3lo : loa3 ≤ dihXf 2 (y6 * y6) (y1 * y1) (y2 * y2) 2 2)
    (ha3hi : dihXf 2 (y6 * y6) (y1 * y1) (y2 * y2) 2 2 ≤ hia3)
    (lV lW : ℝ) (hlV : lV ≤ lfun (Real.sqrt (y2 * y2) / 2))
    (hlW : lW ≤ lfun (Real.sqrt (y6 * y6) / 2))
    (hV0 : 0 ≤ lV) (hW0 : 0 ≤ lW)
    (hAlo0 : 0 ≤ loA) (hBlo0 : 0 ≤ loB) (hClo0 : 0 ≤ loC)
    (loA' hiA' loB' hiB' loC' hiC' loa1' hia1' loa2' hia2' loa3' hia3' : ℝ)
    (hAlo' : loA' ≤ dihXf (y1 * y1) 2 (y5 * y5) 2 (y3 * y3) 2)
    (hAhi' : dihXf (y1 * y1) 2 (y5 * y5) 2 (y3 * y3) 2 ≤ hiA')
    (hBlo' : loB' ≤ dihXf (y3 * y3) 2 (y1 * y1) 2 (y5 * y5) 2)
    (hBhi' : dihXf (y3 * y3) 2 (y1 * y1) 2 (y5 * y5) 2 ≤ hiB')
    (hClo' : loC' ≤ dihXf (y5 * y5) 2 (y3 * y3) 2 (y1 * y1) 2)
    (hChi' : dihXf (y5 * y5) 2 (y3 * y3) 2 (y1 * y1) 2 ≤ hiC')
    (ha1lo' : loa1' ≤ dihXf 2 (y1 * y1) (y3 * y3) (y5 * y5) 2 2)
    (ha1hi' : dihXf 2 (y1 * y1) (y3 * y3) (y5 * y5) 2 2 ≤ hia1')
    (ha2lo' : loa2' ≤ dihXf 2 (y3 * y3) (y5 * y5) (y1 * y1) 2 2)
    (ha2hi' : dihXf 2 (y3 * y3) (y5 * y5) (y1 * y1) 2 2 ≤ hia2')
    (ha3lo' : loa3' ≤ dihXf 2 (y5 * y5) (y1 * y1) (y3 * y3) 2 2)
    (ha3hi' : dihXf 2 (y5 * y5) (y1 * y1) (y3 * y3) 2 2 ≤ hia3')
    (lV' lW' : ℝ) (hlV' : lV' ≤ lfun (Real.sqrt (y3 * y3) / 2))
    (hlW' : lW' ≤ lfun (Real.sqrt (y5 * y5) / 2))
    (hV0' : 0 ≤ lV') (hW0' : 0 ≤ lW')
    (hAlo0' : 0 ≤ loA') (hBlo0' : 0 ≤ loB') (hClo0' : 0 ≤ loC')
    (hwin1 : 1.946 ≤ dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hi126 hi135 : ℝ)
    (h126 : dihXf (y1 * y1) (y2 * y2) 2 2 2 (y6 * y6) ≤ hi126)
    (h135 : dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2 ≤ hi135)
    (hL : 3 * 0.0057 <
      (Real.sqrt d126lo / 12 + 6 * mm1
          - (4 * mm1 / Real.pi) * (hiA + hiB + hiC)
          - (2 * mm1 / Real.pi) * (hia1 + hia2 + hia3)
          + (8 * mm2 / Real.pi) * (lV * loB + lW * loC))
        + (Real.sqrt d135lo / 12 + 6 * mm1
          - (4 * mm1 / Real.pi) * (hiA' + hiB' + hiC')
          - (2 * mm1 / Real.pi) * (hia1' + hia2' + hia3')
          + (8 * mm2 / Real.pi) * (lV' * loB' + lW' * loC'))
        + 0.008 * (1.946 - hi126 - hi135)) :
    3 * 0.0057 < yOfX (gamma23Full8X 0) y1 y2 y3 y4 y5 y6 := by
  show 3 * 0.0057 < gamma23Full8X 0 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
    (y5 * y5) (y6 * y6)
  have h1 := gamma3X_000_lb_m0 (U := y1 * y1) (V := y2 * y2) (W := y6 * y6)
    (dlo := d126lo) (hiA := hiA) (hiB := hiB) (hiC := hiC) (hia1 := hia1)
    (hia2 := hia2) (hia3 := hia3) (loA := loA) (loB := loB) (loC := loC)
    (loa1 := loa1) (loa2 := loa2) (loa3 := loa3) (lV := lV) (lW := lW)
    hmm1 hmm2 hpi h126lo0 hD126 hAlo hAhi hBlo hBhi hClo hChi ha1lo ha1hi ha2lo ha2hi
    ha3lo ha3hi hlV hlW hV0 hW0 hAlo0 hBlo0 hClo0
  have h2 := gamma3X_000_lb_m0 (U := y1 * y1) (V := y3 * y3) (W := y5 * y5)
    (dlo := d135lo) (hiA := hiA') (hiB := hiB') (hiC := hiC') (hia1 := hia1')
    (hia2 := hia2') (hia3 := hia3') (loA := loA') (loB := loB') (loC := loC')
    (loa1 := loa1') (loa2 := loa2') (loa3 := loa3') (lV := lV') (lW := lW')
    hmm1 hmm2 hpi h135lo0 hD135 hAlo' hAhi' hBlo' hBhi' hClo' hChi' ha1lo' ha1hi'
    ha2lo' ha2hi' ha3lo' ha3hi' hlV' hlW' hV0' hW0' hAlo0' hBlo0' hClo0'
  have h3 := gamma23X_lb (m := 0) (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3)
    (x4 := y4 * y4) (x5 := y5 * y5) (x6 := y6 * y6)
    (L1 := Real.sqrt d126lo / 12 + 6 * mm1
      - (4 * mm1 / Real.pi) * (hiA + hiB + hiC)
      - (2 * mm1 / Real.pi) * (hia1 + hia2 + hia3)
      + (8 * mm2 / Real.pi) * (lV * loB + lW * loC))
    (L2 := Real.sqrt d135lo / 12 + 6 * mm1
      - (4 * mm1 / Real.pi) * (hiA' + hiB' + hiC')
      - (2 * mm1 / Real.pi) * (hia1' + hia2' + hia3')
      + (8 * mm2 / Real.pi) * (lV' * loB' + lW' * loC'))
    (hi126 := hi126) (hi135 := hi135) h1 h2 hwin1 h126 h135
  linarith

/-! ## Axiom audit -/

#print axioms Kepler.Nli.Gamma23.not_exists_lU
#print axioms Kepler.Nli.Gamma23.gamma3X_000_lb_m0
#print axioms Kepler.Nli.Gamma23.pocket_g23_of_data_m0

end Kepler.Nli.Gamma23
