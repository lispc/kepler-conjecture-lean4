/-
Kepler.Nli.Gamma23.GateWitness — the **decisive gate of lane `gamma23-quartic-w1`
in kernel-checked form**.

The gate asks whether `Pocket.pocket_g23_of_data` can be instantiated with
per-slot `dihXf` enclosures (the workorder's route: univariate-quartic
extremes of `R = -Δ4/√(4·x1·D6)`) so that its arithmetic hypothesis `hL` holds.

`hL` is `3·0.0057 < asmCell(data₁₂₆) + asmCell(data₁₃₅) + 0.008·(1.946 − hi126 − hi135)`,
where `asmCell` (below) is exactly the per-cell expression of `hL`.  The
assembly consumes **independent** per-slot enclosures, so a valid `hi_X` must
dominate the supremum of the slot dihedral over the admissible set.  Hence:

* `asmCell_le` — the bound is monotone in its data, and with the
  `lo`/`dlo`/`λ`/`m` slack maximised it is at most
  `asmUB D hA hB hC ha1 ha2 ha3`, where the `h*` are any lower bounds of the
  slot suprema and `D` any upper bound of `D6` on the admissible set;
* `asmUB_le` — under rational enclosures of the constants, `asmUB` is at most
  an explicit rational expression in the `h*`;
* `asmC_le_levels` — on the `h0cut` slice `m = 1` the per-cell bound is at most
  `-0.489`, under the witness levels found by `gen/p0_gate.py` §1/§3 (feasible
  rational points, re-verified at 50 digits);
* `hL_false` — therefore **no valid data can satisfy `hL`** on that slice.

## What is proved and what is not

Proved (standard three): the *logic* — monotonicity of the assembly, the slack
maximisation, and the rational arithmetic.  Not proved (explicit hypotheses):
  (i) the constant enclosures `mm1 ∈ [1.0120, 1.0121]`, `mm2 ≤ 0.0255`,
      `π ≤ 3.14160` (true: `mm1 = 1.01208086…`, `mm2 = 0.025414507…`), and
  (ii) the witness levels `hA ≤ hiA`, …, i.e. `1.1445 ≤ sup dih_A`, … over the
      admissible set — each is an evaluation of `dihXf` at an explicit feasible
      rational point (`gen/p0_gate.py`), not yet discharged in Lean.
  (`CellData` also carries `lo ≤ π` and `0 ≤ λ ≤ 1`: validity conditions of the
  data that the assembly needs and that cannot be derived — the kernel caught a
  version of this file that tried to.)
So this module pins the NO-GO to (i) + twelve numeric evaluations; it does not
by itself prove the NO-GO.  The `m = 0` slice is strictly worse for the method
(`gen/p0_gate.py`: per-cell bound `≤ -1.78`), so one slice suffices.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Gamma23.Pocket


namespace Kepler.Nli.Gamma23

open Kepler.Text

/-! ## 1. The assembly expression and its monotonicity -/

/-- The per-cell assembly bound — the per-cell expression of the `hL` hypothesis
of `Pocket.pocket_g23_of_data`. -/
noncomputable def asmCell (dlo hiA hiB hiC hia1 hia2 hia3 loA loB loC lU lV lW m : ℝ) : ℝ :=
  Real.sqrt dlo / 12 + 6 * mm1
    - (4 * mm1 / Real.pi) * (hiA + hiB + hiC)
    - (2 * mm1 / Real.pi) * (hia1 + hia2 + hia3)
    + (8 * mm2 / Real.pi) * (m * (lU * loA) + lV * loB + lW * loC)

/-- The data-independent upper bound of `asmCell`: `D` dominates `dlo`, the
`h*` are dominated by the `hi*`. -/
noncomputable def asmUB (D hA hB hC ha1 ha2 ha3 : ℝ) : ℝ :=
  Real.sqrt D / 12 + 6 * mm1
    - (4 * mm1 / Real.pi) * (hA + hB + hC)
    - (2 * mm1 / Real.pi) * (ha1 + ha2 + ha3) + 24 * mm2

/-- **Monotonicity of the assembly in its data**, with the `lo`/`dlo`/`λ`/`m`
slack maximised (`0 ≤ lo ≤ π`, `0 ≤ λ ≤ 1`, `0 ≤ m ≤ 1` give
`(8·mm2/π)·(m(λ_U lo_A) + λ_V lo_B + λ_W lo_C) ≤ 24·mm2`). -/
theorem asmCell_le {dlo hiA hiB hiC hia1 hia2 hia3 loA loB loC lU lV lW m
    D hA hB hC ha1 ha2 ha3 : ℝ}
    (hmm1 : 0 ≤ mm1) (hmm2 : 0 ≤ mm2) (hpi : 0 < Real.pi)
    (hdD : dlo ≤ D)
    (hAh : hA ≤ hiA) (hBh : hB ≤ hiB) (hCh : hC ≤ hiC)
    (ha1h : ha1 ≤ hia1) (ha2h : ha2 ≤ hia2) (ha3h : ha3 ≤ hia3)
    (hloA : 0 ≤ loA) (hloB : 0 ≤ loB) (hloC : 0 ≤ loC)
    (hpiA : loA ≤ Real.pi) (hpiB : loB ≤ Real.pi) (hpiC : loC ≤ Real.pi)
    (hlU : 0 ≤ lU) (hlU1 : lU ≤ 1) (hlV : 0 ≤ lV) (hlV1 : lV ≤ 1)
    (hlW : 0 ≤ lW) (hlW1 : lW ≤ 1) (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    asmCell dlo hiA hiB hiC hia1 hia2 hia3 loA loB loC lU lV lW m ≤
      asmUB D hA hB hC ha1 ha2 ha3 := by
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc1 : 0 ≤ 4 * mm1 / Real.pi := div_nonneg (by linarith) hpi.le
  have hc2 : 0 ≤ 2 * mm1 / Real.pi := div_nonneg (by linarith) hpi.le
  have hc3 : 0 ≤ 8 * mm2 / Real.pi := div_nonneg (by linarith) hpi.le
  have hsq : Real.sqrt dlo ≤ Real.sqrt D := Real.sqrt_le_sqrt hdD
  have hE : hA + hB + hC ≤ hiA + hiB + hiC := by linarith
  have hS : ha1 + ha2 + ha3 ≤ hia1 + hia2 + hia3 := by linarith
  have hE' := mul_le_mul_of_nonneg_left hE hc1
  have hS' := mul_le_mul_of_nonneg_left hS hc2
  have hU1 : 0 ≤ 1 - lU := by linarith
  have hV1 : 0 ≤ 1 - lV := by linarith
  have hW1 : 0 ≤ 1 - lW := by linarith
  have h1 : m * lU ≤ 1 := by nlinarith [mul_nonneg hm hU1]
  have h1' : m * (lU * loA) ≤ Real.pi := by
    have h := mul_le_mul_of_nonneg_left h1 hloA
    nlinarith
  have h2 : lV * loB ≤ Real.pi := by nlinarith [mul_nonneg hV1 hloB]
  have h3 : lW * loC ≤ Real.pi := by nlinarith [mul_nonneg hW1 hloC]
  have hprod : m * (lU * loA) + lV * loB + lW * loC ≤ 3 * Real.pi := by
    calc m * (lU * loA) + lV * loB + lW * loC
        = (m * lU) * loA + lV * loB + lW * loC := by ring
      _ ≤ 1 * Real.pi + Real.pi + Real.pi := by linarith
      _ = 3 * Real.pi := by ring
  have hlast : (8 * mm2 / Real.pi) * (m * (lU * loA) + lV * loB + lW * loC) ≤ 24 * mm2 := by
    have hmul := mul_le_mul_of_nonneg_left hprod hc3
    have heq : (8 * mm2 / Real.pi) * (3 * Real.pi) = 24 * mm2 := by
      field_simp
      ring
    rw [heq] at hmul
    linarith
  unfold asmCell asmUB
  linarith

/-! ## 2. The rational upper bound of `asmUB` -/

theorem asmUB_le {D hA hB hC ha1 ha2 ha3 : ℝ}
    (hmm1lo : 1.0120 ≤ mm1) (hmm1hi : mm1 ≤ 1.0121) (hmm2hi : mm2 ≤ 0.0255)
    (hpihi : Real.pi ≤ 3.14160) (hsq : Real.sqrt D ≤ 4.8415)
    (hS0 : 0 ≤ hA + hB + hC) (hT0 : 0 ≤ ha1 + ha2 + ha3) :
    asmUB D hA hB hC ha1 ha2 ha3 ≤
      4.8415 / 12 + 6 * 1.0121 + 24 * 0.0255
        - (4 * 1.0120 / 3.14160) * (hA + hB + hC)
        - (2 * 1.0120 / 3.14160) * (ha1 + ha2 + ha3) := by
  have hinv : 3.14160⁻¹ ≤ Real.pi⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le Real.pi_pos hpihi
  have hs : (0:ℝ) ≤ 3.14160⁻¹ := by positivity
  have h4 : 4 * 1.0120 ≤ 4 * mm1 := by linarith
  have h2 : 2 * 1.0120 ≤ 2 * mm1 := by linarith
  have h4m : 0 ≤ 4 * mm1 := by linarith
  have h2m : 0 ≤ 2 * mm1 := by linarith
  have k4 : 4 * 1.0120 / 3.14160 ≤ 4 * mm1 / Real.pi := by
    have e1 : (4:ℝ) * 1.0120 / 3.14160 = 4 * 1.0120 * 3.14160⁻¹ := rfl
    have e2 : (4:ℝ) * mm1 / Real.pi = 4 * mm1 * Real.pi⁻¹ := rfl
    rw [e1, e2]
    exact le_trans (mul_le_mul_of_nonneg_right h4 hs) (mul_le_mul_of_nonneg_left hinv h4m)
  have k2 : 2 * 1.0120 / 3.14160 ≤ 2 * mm1 / Real.pi := by
    have e1 : (2:ℝ) * 1.0120 / 3.14160 = 2 * 1.0120 * 3.14160⁻¹ := rfl
    have e2 : (2:ℝ) * mm1 / Real.pi = 2 * mm1 * Real.pi⁻¹ := rfl
    rw [e1, e2]
    exact le_trans (mul_le_mul_of_nonneg_right h2 hs) (mul_le_mul_of_nonneg_left hinv h2m)
  have kS := mul_le_mul_of_nonneg_right k4 hS0
  have kT := mul_le_mul_of_nonneg_right k2 hT0
  have ksqrt : Real.sqrt D / 12 ≤ 4.8415 / 12 := div_le_div_of_nonneg_right hsq (by norm_num)
  have k6 : 6 * mm1 ≤ 6 * 1.0121 := by linarith
  have k24 : 24 * mm2 ≤ 24 * 0.0255 := by linarith
  unfold asmUB
  linarith

/-! ## 3. The per-cell NO-GO on the witness levels -/

/-- One cell's enclosure data with the validity side conditions of
`Cell3.gamma3X_000_lb`. -/
structure CellData : Type where
  /-- the `D6` lower bound -/
  dlo : ℝ
  /-- upper bounds of the edge dihedrals A, B, C -/
  hiA : ℝ
  hiB : ℝ
  hiC : ℝ
  /-- upper bounds of the spoke dihedrals a1, a2, a3 -/
  hia1 : ℝ
  hia2 : ℝ
  hia3 : ℝ
  /-- lower bounds of the edge dihedrals -/
  loA : ℝ
  loB : ℝ
  loC : ℝ
  /-- the `lfun` lower bounds -/
  lU : ℝ
  lV : ℝ
  lW : ℝ
  hdlo0 : 0 ≤ dlo
  hlo0 : 0 ≤ loA ∧ 0 ≤ loB ∧ 0 ≤ loC
  /-- the lower bounds do not exceed `π` (valid data: `lo ≤ dihXf ≤ π`) -/
  hlopi : loA ≤ Real.pi ∧ loB ≤ Real.pi ∧ loC ≤ Real.pi
  hl0 : 0 ≤ lU ∧ lU ≤ 1 ∧ 0 ≤ lV ∧ lV ≤ 1 ∧ 0 ≤ lW ∧ lW ≤ 1

/-- The assembly bound of one cell. -/
noncomputable def asmC (c : CellData) (m : ℝ) : ℝ :=
  asmCell c.dlo c.hiA c.hiB c.hiC c.hia1 c.hia2 c.hia3 c.loA c.loB c.loC c.lU c.lV c.lW m

/-- **Per-cell NO-GO** (slice `m = 1`): if the slot suprema over the admissible
set dominate the witness levels `1.1445, 0.6851, 0.6851, 2.2083, 2.3322, 2.1920`
and `D6 ≤ 23.44` there, then every valid data set gives a per-cell bound
`≤ -0.489`. -/
theorem asmC_le_levels (c : CellData) {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hmm1lo : 1.0120 ≤ mm1) (hmm1hi : mm1 ≤ 1.0121) (hmm2lo : 0 ≤ mm2) (hmm2hi : mm2 ≤ 0.0255)
    (hpihi : Real.pi ≤ 3.14160)
    (hD : c.dlo ≤ 23.44)
    (hA : 1.1445 ≤ c.hiA) (hB : 0.6851 ≤ c.hiB) (hC : 0.6851 ≤ c.hiC)
    (ha1 : 2.2083 ≤ c.hia1) (ha2 : 2.3322 ≤ c.hia2) (ha3 : 2.1920 ≤ c.hia3) :
    asmC c m ≤ -0.489 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (23.44:ℝ) ≤ 4.8415 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hS0 : (0:ℝ) ≤ 1.1445 + 0.6851 + 0.6851 := by norm_num
  have hT0 : (0:ℝ) ≤ 2.2083 + 2.3322 + 2.1920 := by norm_num
  have hstep := le_trans
    (asmCell_le (D := 23.44) (hA := 1.1445) (hB := 0.6851) (hC := 0.6851)
      (ha1 := 2.2083) (ha2 := 2.3322) (ha3 := 2.1920)
      (by linarith) hmm2lo hpi hD hA hB hC ha1 ha2 ha3 c.hlo0.1 c.hlo0.2.1
      c.hlo0.2.2 c.hlopi.1 c.hlopi.2.1 c.hlopi.2.2
      c.hl0.1 c.hl0.2.1 c.hl0.2.2.1 c.hl0.2.2.2.1 c.hl0.2.2.2.2.1 c.hl0.2.2.2.2.2 hm hm1)
    (asmUB_le hmm1lo hmm1hi hmm2hi hpihi hsq hS0 hT0)
  -- the rational arithmetic, cross-multiplied (no division of numerals is left to `norm_num`)
  have h12 : (0:ℝ) < 12 := by norm_num
  have hk : (0:ℝ) < 3.14160 := by norm_num
  have ks : (4.8415 / 12 : ℝ) ≤ 0.4035 := (div_le_iff₀ h12).2 (by norm_num)
  have k6 : (6 * 1.0121 : ℝ) ≤ 6.0726 := by norm_num
  have k24 : (24 * 0.0255 : ℝ) ≤ 0.612 := by norm_num
  have k4n : (1.2885:ℝ) ≤ 4 * 1.0120 / 3.14160 := (le_div_iff₀ hk).2 (by norm_num)
  have k2n : (0.6442:ℝ) ≤ 2 * 1.0120 / 3.14160 := (le_div_iff₀ hk).2 (by norm_num)
  have p1 := mul_le_mul_of_nonneg_right k4n hS0
  have p2 := mul_le_mul_of_nonneg_right k2n hT0
  unfold asmC
  nlinarith

/-! ## 4. The gate -/

/-- **The decisive gate, kernel-checked**: on the `h0cut` slice `m = 1`, under
the rational enclosures of the constants and the witness levels, **no valid
data can satisfy the `hL` hypothesis of `Pocket.pocket_g23_of_data`** on the
admissible set (the correction term is at most `0.008·1.946`: `dihXf ≥ 0`). -/
theorem hL_false (c₁₂₆ c₁₃₅ : CellData) {m hi126 hi135 : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hmm1lo : 1.0120 ≤ mm1) (hmm1hi : mm1 ≤ 1.0121) (hmm2lo : 0 ≤ mm2) (hmm2hi : mm2 ≤ 0.0255)
    (hpihi : Real.pi ≤ 3.14160)
    (hD126 : c₁₂₆.dlo ≤ 23.44) (hD135 : c₁₃₅.dlo ≤ 23.44)
    (hA126 : 1.1445 ≤ c₁₂₆.hiA) (hB126 : 0.6851 ≤ c₁₂₆.hiB) (hC126 : 0.6851 ≤ c₁₂₆.hiC)
    (ha1126 : 2.2083 ≤ c₁₂₆.hia1) (ha2126 : 2.3322 ≤ c₁₂₆.hia2) (ha3126 : 2.1920 ≤ c₁₂₆.hia3)
    (hA135 : 1.1445 ≤ c₁₃₅.hiA) (hB135 : 0.6851 ≤ c₁₃₅.hiB) (hC135 : 0.6851 ≤ c₁₃₅.hiC)
    (ha1135 : 2.2083 ≤ c₁₃₅.hia1) (ha2135 : 2.3322 ≤ c₁₃₅.hia2) (ha3135 : 2.1920 ≤ c₁₃₅.hia3)
    (h0a : 0 ≤ hi126) (h0b : 0 ≤ hi135) :
    ¬ (3 * 0.0057 < asmC c₁₂₆ m + asmC c₁₃₅ m + 0.008 * (1.946 - hi126 - hi135)) := by
  intro h
  have e126 := asmC_le_levels c₁₂₆ hm hm1 hmm1lo hmm1hi hmm2lo hmm2hi hpihi hD126
    hA126 hB126 hC126 ha1126 ha2126 ha3126
  have e135 := asmC_le_levels c₁₃₅ hm hm1 hmm1lo hmm1hi hmm2lo hmm2hi hpihi hD135
    hA135 hB135 hC135 ha1135 ha2135 ha3135
  linarith

/-! ## 5. Axiom audit -/

#print axioms Kepler.Nli.Gamma23.asmCell_le
#print axioms Kepler.Nli.Gamma23.asmUB_le
#print axioms Kepler.Nli.Gamma23.asmC_le_levels
#print axioms Kepler.Nli.Gamma23.hL_false

end Kepler.Nli.Gamma23
