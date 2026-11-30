/-
  Design P **Fixed-Grid point-dual soundness** (S1 closure).

  Lane `tsk-s1-close-w1` (2026-11-30).  This file is *pure addition* next to
  `Kepler.Interval.PointTMFG` (the checker file is byte-identical to the
  `tsk-opt-b-realize-w1` delivery): every statement here is NEW; no existing
  definition or theorem is modified.

  Contents (m2b WORKORDER T0/T1a/T1b decomposition):

  - **T0** grid rounding: `FG.mem_recip`, `FG.mem_recip_nonzero`,
    `FG.mem_sqrtC`, `FG.fgCeilD_e` / `FG.le_fgCeilD` / `FG.fgCeilD_u_le` /
    `FG.fgFloorD_e` / `FG.fgFloorD_le` / `FG.fgFloorD_ge`,
    `FG.mem_ofInterval`, `hwFG_spec` (grid-coarseness side condition, see
    below), `linTerm_spec`, `curvTerm_spec`.
  - **T1a** guard layer and `.trans`: `evalGuard_sound`, `transFG_sound`.
  - **T1b** chain rule + dual induction: `PtDom` (differentiability domain),
    `gd_spec`, `evalPtDual_sound`.
  - **Final gate**: `checkPosTMFG_sound` — `checkPosPt_sound` with the three
    rounding hypotheses (`hDual`, `hHW`, `hLin`) discharged; the remaining
    assumptions are the M2-level named `Prop` `CurvTab.Valid` (S2, kept as a
    named `Prop` per the m2b workorder §0 kernel-cost measurement) plus the
    honest side conditions listed below (`0 < P.scale`, box `wf`, grid
    coarseness, `PtDom`).

  ## Honest side conditions on the final theorem

  - `0 < P.scale`: the `sqrtC` certificate stores `1/(2√x)·2^S` bounds against
    `2 ^ (2 * S - 1)` in `ℕ`; at `S = 0` the truncated exponent makes the
    certificate semantics wrong (counterexample `x = 1, slo = shi = qD = 1,
    rD = 0` passes the `Int` checks but `1/(2√1) = 1/2 ∉ [1,1]`).  Every
    generated leaf has `S = -min_e(box) + 128 ≥ 128`, vacuous in production.
  - `PtDom e (ptOf box)`: `gd` differentiates through `.abs` / `.ite` as if the
    branch choice were locally constant; that is false at a zero crossing
    (`|t|` at 0), and the `.abs` grid branch `c + r ≤ 0` admits `x = 0` where
    the real `if 0 ≤ x` picks the other branch, so the enclosure claim needs
    `x ≠ 0`.  `PtDom` states the domain conditions.  This is the m2b WORKORDER
    T1b "守卫可判" fallback: decidable leaves have strictly-signed guard
    intervals and satisfy `PtDom`; the discharge is a per-leaf kernel check
    left to the production lane.
  - box well-formedness (`∀ i, (box i).wf = true`): `mem_ptOf` needs
    `lo ≤ hi` to place the exact dyadic midpoint inside the box (malformed
    boxes make the gate conclusion vacuous anyway; generated leaves are
    well-formed by construction).

  ## hwFG side condition (ERRATA against m2b/b-realize)

  `hwFG` rounds the box half-width with raw `chopCeilTo (-(S:ℤ))`.  When the
  dyadic half-width already sits at a *finer-or-equal* exponent than `-S`
  (`e ≥ -S`), `chopCeilTo` is a no-op returning the original mantissa at the
  original exponent, and `hwFG S box i * u S` then *underestimates* the true
  half-width, so the bound is false without a side condition.  For every
  generator-produced leaf (`S = -min_e(box) + 128`) the half-width exponent is
  `min(lo.e, hi.e) - 1 > -S`, so the chop branch always fires and the bound
  holds; `hwFG_spec` carries exactly that coarseness hypothesis.

  No `axiom`, no `sorry`, no `native_decide`.
-/
import Kepler.Interval.PointTMFG

set_option maxHeartbeats 0

namespace Kepler.Interval

namespace FG

/-! ### shared real-side unfolding of `mem` -/

/-- `a.mem S x` split into the two grid-unit endpoint inequalities. -/
theorem mem_bounds {S : ℕ} {a : FG} {x : ℝ} (hx : a.mem S x) :
    ((a.c : ℝ) - (a.r : ℝ)) ≤ x * (2 : ℝ) ^ ((S : ℤ)) ∧
    x * (2 : ℝ) ^ ((S : ℤ)) ≤ ((a.c : ℝ) + (a.r : ℝ)) := by
  have h1 := le_of_mem hx
  have h2 := ge_of_mem hx
  have hP : (0 : ℝ) < (2 : ℝ) ^ ((S : ℤ)) := zpow_pos (by norm_num) _
  constructor
  · have h := mul_le_mul_of_nonneg_right h1 (le_of_lt hP)
    rw [mul_u_pow] at h
    exact h
  · have h := mul_le_mul_of_nonneg_right h2 (le_of_lt hP)
    rw [mul_u_pow] at h
    exact h

/-- The integer `2^(2S)` casts to `P²` with `P = 2^S`. -/
theorem two_pow_two_S {S : ℕ} {P : ℝ} (hP : P = (2 : ℝ) ^ ((S : ℤ))) :
    (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) = P * P := by
  have h2 : (2 * S : ℕ) = S + S := two_mul S
  have h1 : (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ)
      = (((2 ^ S : ℕ) : ℤ) : ℝ) * (((2 ^ S : ℕ) : ℤ) : ℝ) := by
    rw [h2, Nat.pow_add]
    push_cast
    ring
  have h3 : (((2 ^ S : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ ((S : ℤ)) := by
    push_cast; rfl
  rw [h1, h3, hP]

/-- The integer `2^S` casts to `P = 2^S`. -/
theorem nat_pow_S {S : ℕ} {P : ℝ} (hP : P = (2 : ℝ) ^ ((S : ℤ))) :
    (((2 ^ S : ℕ) : ℤ) : ℝ) = P := by
  rw [hP, zpow_natCast]
  push_cast
  rfl

/-! ### T0 item 1 — `mem_recip` -/

/-- **Soundness of the grid reciprocal certificate.**  If the certificate
passes, `⟨q, rc⟩` encloses `1/x` on the grid.  Unconditional: the certificate's
`a.r < iabs a.c` excludes `x = 0` (see `mem_recip_nonzero`). -/
theorem mem_recip {S : ℕ} {a : FG} {x : ℝ} {q rc : Int} {V : FG}
    (hx : a.mem S x) (h : FG.recip S a q rc = some V) : V.mem S (x⁻¹) := by
  unfold FG.recip at h
  split at h
  · next hc =>
    obtain rfl : V = ⟨q, rc⟩ := (Option.some.inj h).symm
    obtain ⟨hdom, hsign, hlo, hhi⟩ := hc
    obtain ⟨hy1, hy2⟩ := mem_bounds hx
    have hr0 : (0 : ℝ) ≤ (a.r : ℝ) := by
      have hh := hx
      simp only [FG.mem] at hh
      linarith [abs_nonneg (x * (2 : ℝ) ^ ((S : ℤ)) - (a.c : ℝ))]
    have hdomR : (a.r : ℝ) < ((iabs a.c : ℤ) : ℝ) := by exact_mod_cast hdom
    have habs_pos : (0 : ℝ) < ((iabs a.c : ℤ) : ℝ) := by linarith
    set P : ℝ := (2 : ℝ) ^ ((S : ℤ)) with hPdef
    have hPpos : (0 : ℝ) < P := zpow_pos (by norm_num) _
    have hP2 := two_pow_two_S hPdef
    have hloR : (((iabs q - rc : ℤ) : ℝ)) * (((iabs a.c + a.r : ℤ) : ℝ)) ≤ P * P := by
      have hh := hlo
      calc (((iabs q - rc : ℤ) : ℝ)) * (((iabs a.c + a.r : ℤ) : ℝ))
          ≤ (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) := by exact_mod_cast hh
        _ = P * P := hP2
    have hhiR : P * P ≤ (((iabs q + rc : ℤ) : ℝ)) * (((iabs a.c - a.r : ℤ) : ℝ)) := by
      have hh := hhi
      calc P * P = (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) := hP2.symm
        _ ≤ (((iabs q + rc : ℤ) : ℝ)) * (((iabs a.c - a.r : ℤ) : ℝ)) := by exact_mod_cast hh
    have hsignR : (0 : ℝ) ≤ ((q : ℝ)) * (a.c : ℝ) := by exact_mod_cast hsign
    push_cast at hloR hhiR
    have hx0 : x ≠ 0 := by
      intro hcon
      rw [hcon, zero_mul] at hy1 hy2
      by_cases hcp : 0 ≤ (a.c : ℝ)
      · rw [show ((iabs a.c : ℤ) : ℝ) = (a.c : ℝ) from by
          rw [iabs_cast, abs_of_nonneg hcp]] at hdomR
        linarith
      · rw [show ((iabs a.c : ℤ) : ℝ) = -(a.c : ℝ) from by
          rw [iabs_cast, abs_of_neg (by linarith : (a.c : ℝ) < 0)]] at hdomR
        linarith
    have hinv : x⁻¹ * P = P * P / (x * P) := by field_simp
    show |x⁻¹ * (2 : ℝ) ^ ((S : ℤ)) - (q : ℝ)| ≤ (rc : ℝ)
    rw [← hPdef, hinv, abs_le]
    constructor
    · -- q − rc ≤ P²/(x·P)
      by_cases hcp : 0 ≤ (a.c : ℝ)
      · -- c > 0: |c| = c, |q| = q ≥ 0, x·P > 0
        have hcabs : ((iabs a.c : ℤ) : ℝ) = (a.c : ℝ) := by
          rw [iabs_cast, abs_of_nonneg hcp]
        have hcpos : (0 : ℝ) < (a.c : ℝ) := by rw [hcabs] at hdomR; linarith
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := by
          by_contra hcon
          push_neg at hcon
          have := mul_neg_of_neg_of_pos hcon hcpos
          linarith [hsignR]
        have hqabs : ((iabs q : ℤ) : ℝ) = (q : ℝ) := by
          rw [iabs_cast, abs_of_nonneg hq0]
        have hxpos : (0 : ℝ) < x * P := by linarith [hy1, hdomR, hcpos]
        rw [hcabs, hqabs] at hloR hhiR
        have key : ((q : ℝ) - (rc : ℝ)) * (x * P) ≤ P * P := by
          by_cases hqr : (q : ℝ) - (rc : ℝ) < 0
          · have hprod : ((q : ℝ) - (rc : ℝ)) * (x * P) < 0 :=
              mul_neg_of_neg_of_pos hqr hxpos
            linarith [hprod, sq_nonneg P]
          · have hqr0 : (0 : ℝ) ≤ (q : ℝ) - (rc : ℝ) := by linarith
            have hmono : ((q : ℝ) - (rc : ℝ)) * (x * P)
                ≤ ((q : ℝ) - (rc : ℝ)) * ((a.c : ℝ) + (a.r : ℝ)) :=
              mul_le_mul_of_nonneg_left hy2 hqr0
            linarith [hmono, hloR]
        rw [← le_div_iff₀ hxpos] at key
        linarith
      · -- c < 0: |c| = −c, |q| = −q ≤ 0, z := −x·P ∈ [−c−r, −c+r]
        have hcn : (a.c : ℝ) < 0 := lt_of_not_ge hcp
        have hcabs : ((iabs a.c : ℤ) : ℝ) = -(a.c : ℝ) := by
          rw [iabs_cast, abs_of_neg hcn]
        have hq0 : (q : ℝ) ≤ 0 := by
          by_contra hcon
          push_neg at hcon
          have := mul_neg_of_pos_of_neg hcon hcn
          linarith [hsignR]
        have hqabs : ((iabs q : ℤ) : ℝ) = -(q : ℝ) := by
          rw [iabs_cast, abs_of_nonpos hq0]
        have hzpos : (0 : ℝ) < -(x * P) := by
          rw [hcabs] at hdomR
          linarith [hy2, hdomR]
        have hz1 : (-(a.c : ℝ)) - (a.r : ℝ) ≤ -(x * P) := by linarith
        rw [hcabs, hqabs] at hloR hhiR
        -- hhiR : P² ≤ (−q+rc)·(−c−r); −q+rc ≥ 0; z ≥ −c−r ⇒ P² ≤ (−q+rc)·z
        have hqadd0 : (0 : ℝ) ≤ -(q : ℝ) + (rc : ℝ) := by
          by_contra hcon
          push_neg at hcon
          have hnegprod : (-(q : ℝ) + (rc : ℝ)) * (-(a.c : ℝ) - (a.r : ℝ)) < 0 :=
            mul_neg_of_neg_of_pos hcon (by linarith : (0 : ℝ) < -(a.c : ℝ) - (a.r : ℝ))
          linarith [hhiR, hnegprod, sq_nonneg P]
        have hkey : P * P ≤ (-(q : ℝ) + (rc : ℝ)) * (-(x * P)) := by
          have hmono : (-(q : ℝ) + (rc : ℝ)) * (-(a.c : ℝ) - (a.r : ℝ))
              ≤ (-(q : ℝ) + (rc : ℝ)) * (-(x * P)) :=
            mul_le_mul_of_nonneg_left hz1 hqadd0
          linarith [hhiR, hmono]
        have hdiv : P * P / (-(x * P)) ≤ -(q : ℝ) + (rc : ℝ) :=
          (div_le_iff₀ hzpos).mpr hkey
        have hxPz : (x * P) = -(-(x * P)) := by ring
        rw [hxPz, div_neg]
        linarith
    · -- P²/(x·P) ≤ q + rc
      by_cases hcp : 0 ≤ (a.c : ℝ)
      · have hcabs : ((iabs a.c : ℤ) : ℝ) = (a.c : ℝ) := by
          rw [iabs_cast, abs_of_nonneg hcp]
        have hcpos : (0 : ℝ) < (a.c : ℝ) := by rw [hcabs] at hdomR; linarith
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := by
          by_contra hcon
          push_neg at hcon
          have := mul_neg_of_neg_of_pos hcon hcpos
          linarith [hsignR]
        have hqabs : ((iabs q : ℤ) : ℝ) = (q : ℝ) := by
          rw [iabs_cast, abs_of_nonneg hq0]
        have hxpos : (0 : ℝ) < x * P := by linarith [hy1, hdomR, hcpos]
        rw [hcabs, hqabs] at hloR hhiR
        have hqadd0 : (0 : ℝ) ≤ (q : ℝ) + (rc : ℝ) := by
          by_contra hcon
          push_neg at hcon
          have hnegprod : ((q : ℝ) + (rc : ℝ)) * ((a.c : ℝ) - (a.r : ℝ)) < 0 :=
            mul_neg_of_neg_of_pos hcon (by linarith : (0 : ℝ) < (a.c : ℝ) - (a.r : ℝ))
          linarith [hhiR, hnegprod, sq_nonneg P]
        have hmono : ((q : ℝ) + (rc : ℝ)) * ((a.c : ℝ) - (a.r : ℝ))
            ≤ ((q : ℝ) + (rc : ℝ)) * (x * P) :=
          mul_le_mul_of_nonneg_left hy1 hqadd0
        have key : P * P ≤ ((q : ℝ) + (rc : ℝ)) * (x * P) := by linarith [hhiR, hmono]
        rw [← div_le_iff₀ hxpos] at key
        linarith
      · -- c < 0: goal P² ≤ (q+rc)·(x·P) ⟺ (−q−rc)·z ≤ P² with z = −x·P ≤ −c+r
        have hcn : (a.c : ℝ) < 0 := lt_of_not_ge hcp
        have hq0 : (q : ℝ) ≤ 0 := by
          by_contra hcon
          push_neg at hcon
          have := mul_neg_of_pos_of_neg hcon hcn
          linarith [hsignR]
        have hqabs : ((iabs q : ℤ) : ℝ) = -(q : ℝ) := by
          rw [iabs_cast, abs_of_nonpos hq0]
        have hcabs : ((iabs a.c : ℤ) : ℝ) = -(a.c : ℝ) := by
          rw [iabs_cast, abs_of_neg hcn]
        have hzpos : (0 : ℝ) < -(x * P) := by
          rw [hcabs] at hdomR
          linarith [hy2, hdomR]
        have hz2 : -(x * P) ≤ -(a.c : ℝ) + (a.r : ℝ) := by linarith
        rw [hcabs, hqabs] at hloR hhiR
        by_cases hqrneg : (-(q : ℝ) - (rc : ℝ)) < 0
        · have hkey : (-(q : ℝ) - (rc : ℝ)) * (-(x * P)) ≤ P * P := by
            have hprod : (-(q : ℝ) - (rc : ℝ)) * (-(x * P)) < 0 :=
              mul_neg_of_neg_of_pos hqrneg hzpos
            linarith [hprod, sq_nonneg P]
          have hd1 : -(q : ℝ) - (rc : ℝ) ≤ P * P / (-(x * P)) :=
            (le_div_iff₀ hzpos).mpr hkey
          have hxPz : (x * P) = -(-(x * P)) := by ring
          rw [hxPz, div_neg]
          linarith
        · have hqr0 : (0 : ℝ) ≤ -(q : ℝ) - (rc : ℝ) := by linarith
          have hmono : (-(q : ℝ) - (rc : ℝ)) * (-(x * P))
              ≤ (-(q : ℝ) - (rc : ℝ)) * (-(a.c : ℝ) + (a.r : ℝ)) :=
            mul_le_mul_of_nonneg_left hz2 hqr0
          have hkey : (-(q : ℝ) - (rc : ℝ)) * (-(x * P)) ≤ P * P := by
            linarith [hmono, hloR]
          have hd1 : -(q : ℝ) - (rc : ℝ) ≤ P * P / (-(x * P)) :=
            (le_div_iff₀ hzpos).mpr hkey
          have hxPz : (x * P) = -(-(x * P)) := by ring
          rw [hxPz, div_neg]
          linarith
  · exact absurd h (by simp)

/-- A passing reciprocal certificate certifies `x ≠ 0`. -/
theorem mem_recip_nonzero {S : ℕ} {a : FG} {x : ℝ} {q rc : Int} {V : FG}
    (hx : a.mem S x) (h : FG.recip S a q rc = some V) : x ≠ 0 := by
  obtain ⟨hy1, hy2⟩ := mem_bounds hx
  have hr0 : (0 : ℝ) ≤ (a.r : ℝ) := by
    have hh := hx
    simp only [FG.mem] at hh
    linarith [abs_nonneg (x * (2 : ℝ) ^ ((S : ℤ)) - (a.c : ℝ))]
  unfold FG.recip at h
  split at h
  · next hc =>
    obtain ⟨hdom, _, _, _⟩ := hc
    have hdomR : (a.r : ℝ) < ((iabs a.c : ℤ) : ℝ) := by exact_mod_cast hdom
    intro hx0
    rw [hx0, zero_mul] at hy1 hy2
    by_cases hcp : 0 ≤ (a.c : ℝ)
    · rw [show ((iabs a.c : ℤ) : ℝ) = (a.c : ℝ) from by
        rw [iabs_cast, abs_of_nonneg hcp]] at hdomR
      linarith
    · rw [show ((iabs a.c : ℤ) : ℝ) = -(a.c : ℝ) from by
        rw [iabs_cast, abs_of_neg (by linarith : (a.c : ℝ) < 0)]] at hdomR
      linarith
  · exact absurd h (by simp)

/-! ### T0 item 2 — `mem_sqrtC` -/

/-- **Soundness of the grid square-root certificate** (`0 < S` side condition:
the certificate compares against `2 ^ (2 * S - 1)` in `ℕ`, which is the
correct `2^(2S)/2` only for `S ≥ 1`).  `V` encloses `√x` and `D` encloses
`1/(2√x)` on the grid. -/
theorem mem_sqrtC {S : ℕ} {a : FG} {x : ℝ} {slo shi qD rD : Int} {V D : FG}
    (hS : 0 < S) (hx : a.mem S x) (h : FG.sqrtC S a slo shi qD rD = some (V, D)) :
    V.mem S (Real.sqrt x) ∧ D.mem S (1 / (2 * Real.sqrt x)) := by
  unfold FG.sqrtC at h
  split at h
  · next hc =>
    obtain ⟨hnn, hslo0, hsloshi, hslo2, hshi2, hqlo, hqhi⟩ := hc
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    obtain ⟨hy1, hy2⟩ := mem_bounds hx
    set P : ℝ := (2 : ℝ) ^ ((S : ℤ)) with hPdef
    have hPpos : (0 : ℝ) < P := zpow_pos (by norm_num) _
    have hPnat := nat_pow_S hPdef
    have hN : (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) = P * P / 2 := by
      have h2 : (2 * S : ℕ) = (2 * S - 1) + 1 := by omega
      have h1 : (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ)
          = (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) / 2 := by
        rw [h2, Nat.pow_succ]
        push_cast
        ring
      rw [h1, two_pow_two_S hPdef]
    -- casts of the certificate
    have hsloR : (0 : ℝ) < ((slo : ℤ) : ℝ) := by exact_mod_cast hslo0
    have hsloshiR : ((slo : ℤ) : ℝ) ≤ ((shi : ℤ) : ℝ) := by exact_mod_cast hsloshi
    have hslo2R : ((slo : ℤ) : ℝ) * ((slo : ℤ) : ℝ) ≤ ((a.c : ℝ) - (a.r : ℝ)) * P := by
      have hh : ((slo : ℤ) : ℝ) * ((slo : ℤ) : ℝ)
          ≤ ((a.c : ℝ) - (a.r : ℝ)) * (((2 ^ S : ℕ) : ℤ) : ℝ) := by
        have hh2 := hslo2
        exact_mod_cast hh2
      rwa [hPnat] at hh
    have hshi2R : ((a.c : ℝ) + (a.r : ℝ)) * P
        ≤ ((shi : ℤ) : ℝ) * ((shi : ℤ) : ℝ) := by
      have hh : ((a.c : ℝ) + (a.r : ℝ)) * (((2 ^ S : ℕ) : ℤ) : ℝ)
          ≤ ((shi : ℤ) : ℝ) * ((shi : ℤ) : ℝ) := by
        have hh2 := hshi2
        exact_mod_cast hh2
      rwa [hPnat] at hh
    have hqloR : (((qD : ℤ) : ℝ) - ((rD : ℤ) : ℝ)) * ((shi : ℤ) : ℝ)
        ≤ (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) := by
      have hh2 := hqlo
      exact_mod_cast hh2
    have hqhiR : (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ)
        ≤ (((qD : ℤ) : ℝ) + ((rD : ℤ) : ℝ)) * ((slo : ℤ) : ℝ) := by
      have hh2 := hqhi
      exact_mod_cast hh2
    -- x > 0 (the radicand is strictly positive)
    have hxpos : (0 : ℝ) < x := by
      have hstep : ((slo : ℤ) : ℝ) * ((slo : ℤ) : ℝ) ≤ x * (P * P) := by
        have h1 : ((a.c : ℝ) - (a.r : ℝ)) * P ≤ x * (P * P) := by
          nlinarith [hy1, hPpos]
        linarith [hslo2R, h1]
      have hslo2pos : (0 : ℝ) < ((slo : ℤ) : ℝ) * ((slo : ℤ) : ℝ) :=
        mul_pos hsloR hsloR
      by_contra hcon
      push_neg at hcon
      have hxPP : x * (P * P) ≤ 0 := by
        have h := mul_le_mul_of_nonneg_right hcon (mul_pos hPpos hPpos).le
        linarith
      linarith [hstep, hslo2pos, hxPP]
    have hsqx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hsqrt0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
    -- t := √x·P, t² = x·P²
    have ht2 : (Real.sqrt x * P) * (Real.sqrt x * P) = x * (P * P) := by
      have h1 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      calc (Real.sqrt x * P) * (Real.sqrt x * P)
          = (Real.sqrt x * Real.sqrt x) * (P * P) := by ring
        _ = x * (P * P) := by rw [h1]
    have ht0 : 0 ≤ Real.sqrt x * P := mul_nonneg hsqx (le_of_lt hPpos)
    have ht0pos : (0 : ℝ) < Real.sqrt x * P := mul_pos (Real.sqrt_pos.mpr hxpos) hPpos
    -- slo² ≤ t² ≤ shi²
    have htlo : ((slo : ℤ) : ℝ) * ((slo : ℤ) : ℝ)
        ≤ (Real.sqrt x * P) * (Real.sqrt x * P) := by
      have h1 : ((a.c : ℝ) - (a.r : ℝ)) * P ≤ (Real.sqrt x * P) * (Real.sqrt x * P) := by
        rw [ht2]
        nlinarith [hy1, hPpos]
      linarith [hslo2R, h1]
    have hthi : (Real.sqrt x * P) * (Real.sqrt x * P)
        ≤ ((shi : ℤ) : ℝ) * ((shi : ℤ) : ℝ) := by
      have h1 : (Real.sqrt x * P) * (Real.sqrt x * P)
          ≤ ((a.c : ℝ) + (a.r : ℝ)) * P := by
        rw [ht2]
        nlinarith [hy2, hPpos]
      linarith [hshi2R, h1]
    -- t ∈ [slo, shi]
    have htlo2 : ((slo : ℤ) : ℝ) ≤ Real.sqrt x * P := by
      have h1 : Real.sqrt (((slo : ℤ) : ℝ) * ((slo : ℤ) : ℝ))
          ≤ Real.sqrt ((Real.sqrt x * P) * (Real.sqrt x * P)) := Real.sqrt_le_sqrt htlo
      rw [Real.sqrt_mul_self (show 0 ≤ ((slo : ℤ) : ℝ) from le_of_lt hsloR),
        Real.sqrt_mul_self ht0] at h1
      exact h1
    have hthi2 : Real.sqrt x * P ≤ ((shi : ℤ) : ℝ) := by
      have h1 : Real.sqrt ((Real.sqrt x * P) * (Real.sqrt x * P))
          ≤ Real.sqrt (((shi : ℤ) : ℝ) * ((shi : ℤ) : ℝ)) := Real.sqrt_le_sqrt hthi
      rw [Real.sqrt_mul_self ht0,
        Real.sqrt_mul_self (show 0 ≤ ((shi : ℤ) : ℝ) from le_trans (le_of_lt hsloR) hsloshiR)] at h1
      exact h1
    -- V encloses √x: |t − slo| ≤ shi − slo + 1
    have hV : |Real.sqrt x * P - ((slo : ℤ) : ℝ)| ≤ ((shi - slo + 1 : ℤ) : ℝ) := by
      rw [abs_le]
      constructor <;> (push_cast; linarith [htlo2, hthi2, hsloshiR])
    -- D encloses 1/(2√x): d := N/t
    have hNNpos : (0 : ℝ) < (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) := by rw [hN]; positivity
    have hNN0 : (0 : ℝ) ≤ (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) := le_of_lt hNNpos
    have hshiRpos : (0 : ℝ) < ((shi : ℤ) : ℝ) := lt_of_lt_of_le hsloR hsloshiR
    have hstep1 : (((qD : ℤ) : ℝ) - ((rD : ℤ) : ℝ))
        ≤ (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) / ((shi : ℤ) : ℝ) :=
      (le_div_iff₀ hshiRpos).mpr hqloR
    have hstep2 : (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) / ((shi : ℤ) : ℝ)
        ≤ (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) / (Real.sqrt x * P) := by
      rw [div_le_div_iff₀ hshiRpos ht0pos]
      exact mul_le_mul_of_nonneg_left hthi2 hNN0
    have hstep3 : (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) / (Real.sqrt x * P)
        ≤ ((qD : ℤ) : ℝ) + ((rD : ℤ) : ℝ) := by
      have h2 : (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) / ((slo : ℤ) : ℝ)
          ≤ ((qD : ℤ) : ℝ) + ((rD : ℤ) : ℝ) := by
        rw [div_le_iff₀ hsloR]
        exact hqhiR
      have h3 : (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) / (Real.sqrt x * P)
          ≤ (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) / ((slo : ℤ) : ℝ) := by
        rw [div_le_div_iff₀ ht0pos hsloR]
        exact mul_le_mul_of_nonneg_left htlo2 hNN0
      exact le_trans h3 h2
    have htd : 1 / (2 * Real.sqrt x) * P
        = (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) / (Real.sqrt x * P) := by
      have h1 : (1 / (2 * Real.sqrt x) * P) * (Real.sqrt x * P)
          = (((2 ^ (2 * S - 1) : ℕ) : ℤ) : ℝ) := by
        rw [hN]
        field_simp
      exact eq_div_of_mul_eq (ne_of_gt ht0pos) h1
    have hD : |1 / (2 * Real.sqrt x) * P - ((qD : ℤ) : ℝ)| ≤ ((rD : ℤ) : ℝ) := by
      rw [htd, abs_le]
      constructor <;> linarith [hstep1, hstep2, hstep3]
    exact ⟨hV, hD⟩
  · exact absurd h (by simp)

/-! ### T0 item 3 — `fgCeilD` / `fgFloorD` -/

/-- `fgCeilD` always lands on exponent `-S`. -/
theorem fgCeilD_e (S : ℕ) (d : Dyadic) : (fgCeilD S d).e = -(S : ℤ) := by
  unfold fgCeilD
  split
  · rfl
  · next h =>
    simp only [Dyadic.chopCeilTo, if_neg h]

/-- `fgCeilD` dominates the value. -/
theorem le_fgCeilD (S : ℕ) (d : Dyadic) : d.toReal ≤ (fgCeilD S d).toReal := by
  unfold fgCeilD
  split
  · next h =>
    have hh := Dyadic.toReal_align' d (-(S : ℤ)) h
    simpa [sub_neg_eq_add] using hh.symm.le
  · exact Dyadic.toReal_le_chopCeilTo d (-(S : ℤ))

/-- `fgCeilD` overshoots by at most one grid unit. -/
theorem fgCeilD_u_le (S : ℕ) (d : Dyadic) : (fgCeilD S d).toReal ≤ d.toReal + u S := by
  by_cases hcoarse : (-(S : ℤ)) ≤ d.e
  · -- no-op branch: exact round trip
    have hh := Dyadic.toReal_align' d (-(S : ℤ)) hcoarse
    have hEq : d.toReal = (⟨d.m * 2 ^ (d.e + (S : ℕ)).toNat, -(S : ℤ)⟩ : Dyadic).toReal := by
      simpa [sub_neg_eq_add] using hh.symm
    have hl : (fgCeilD S d).toReal
        = (⟨d.m * 2 ^ (d.e + (S : ℕ)).toNat, -(S : ℤ)⟩ : Dyadic).toReal := by
      simp only [fgCeilD, if_pos hcoarse]
    rw [hl, hEq]
    exact le_add_of_nonneg_right (le_of_lt (u_pos S))
  · -- chop branch: ⌈m/2^k⌉·2^(−S) ≤ (m/2^k + 1)·2^(−S) = d.toReal + u S
    have hchop : (fgCeilD S d).toReal
        = (((d.m + 2 ^ (((-(S : ℤ)) - d.e).toNat) - 1)
            / 2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ) : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by
      simp only [fgCeilD, Dyadic.chopCeilTo, if_neg hcoarse, Dyadic.toReal_def]
    have hknz : (0 : ℤ) < 2 ^ (((-(S : ℤ)) - d.e).toNat) := by positivity
    have hkZ : (((( -(S : ℤ)) - d.e).toNat : ℕ) : ℤ) = -(S : ℤ) - d.e :=
      Int.toNat_of_nonneg (by omega)
    have hke : ((-(S : ℤ)) - (((-(S : ℤ)) - d.e).toNat : ℤ)) = d.e := by rw [hkZ]; ring
    have hcastk : ((2 ^ (((-(S : ℤ)) - d.e).toNat : ℤ) : ℝ))
        = (2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ) := by
      push_cast; rfl
    have hqR : (0 : ℝ) < (2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ) :=
      zpow_pos (by norm_num) _
    have hqR : (0 : ℝ) < (2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ) :=
      zpow_pos (by norm_num) _
    have h1 : (((d.m + 2 ^ (((-(S : ℤ)) - d.e).toNat) - 1)
            / 2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ) : ℝ)
        ≤ ((d.m : ℝ)) / ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ)) + 1 := by
      have hh := le_ediv
        (show (0 : ℤ) < ((2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ)) by positivity)
        (d.m + 2 ^ (((-(S : ℤ)) - d.e).toNat) - 1)
      have hcden : ((2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ) : ℝ)
          = (2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ) := by
        push_cast
        rw [zpow_natCast]
      rw [hcden] at hh
      have hnum : ((d.m + 2 ^ (((-(S : ℤ)) - d.e).toNat) - 1 : ℤ) : ℝ)
          = ((d.m : ℝ)) + ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ) - 1) := by
        push_cast
        rw [zpow_natCast]
        ring
      rw [hnum, add_div] at hh
      have hle : ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ) - 1)
          / ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ)) ≤ 1 :=
        (div_le_one hqR).mpr (by linarith)
      linarith
    have h2 : ((d.m : ℝ)) / ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ)) * (2 : ℝ) ^ (-(S : ℤ))
        = d.toReal := by
      have hU : (2 : ℝ) ^ (-(S : ℤ)) / (2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ)
          = (2 : ℝ) ^ (d.e) := by
        rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), hke]
      rw [div_mul_eq_mul_div, mul_div_assoc, hU, Dyadic.toReal_def]
    calc (fgCeilD S d).toReal
        = (((d.m + 2 ^ (((-(S : ℤ)) - d.e).toNat) - 1)
            / 2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ) : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := hchop
      _ ≤ (((d.m : ℝ)) / ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ)) + 1)
            * (2 : ℝ) ^ (-(S : ℤ)) := by
          exact mul_le_mul_of_nonneg_right h1
            (le_of_lt (zpow_pos (by norm_num) (-(S : ℤ))))
      _ = ((d.m : ℝ)) / ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ)) * (2 : ℝ) ^ (-(S : ℤ))
            + (2 : ℝ) ^ (-(S : ℤ)) := by ring
      _ = d.toReal + u S := by rw [h2]; rfl

/-- `fgFloorD` always lands on exponent `-S`. -/
theorem fgFloorD_e (S : ℕ) (d : Dyadic) : (fgFloorD S d).e = -(S : ℤ) := by
  show (fgCeilD S (-d)).e = -(S : ℤ)
  exact fgCeilD_e S (-d)

/-- `fgFloorD` is below the value. -/
theorem fgFloorD_le (S : ℕ) (d : Dyadic) : (fgFloorD S d).toReal ≤ d.toReal := by
  have h1 := le_fgCeilD S (-d)
  have hneg : Dyadic.toReal (-d) = -d.toReal := Dyadic.toReal_neg d
  unfold fgFloorD
  rw [Dyadic.toReal_neg]
  linarith

/-- `fgFloorD` undershoots by at most one grid unit. -/
theorem fgFloorD_ge (S : ℕ) (d : Dyadic) : d.toReal ≤ (fgFloorD S d).toReal + u S := by
  have h2 := fgCeilD_u_le S (-d)
  have hneg : Dyadic.toReal (-d) = -d.toReal := Dyadic.toReal_neg d
  unfold fgFloorD
  rw [Dyadic.toReal_neg]
  linarith

/-! ### T0 item 4 — `mem_ofInterval` -/

/-- **Soundness of the grid outward rounding of a `DInterval`:** every real
member `x` of `J` is enclosed by the grid ball `ofInterval S J`. -/
theorem mem_ofInterval (S : ℕ) (J : DInterval) (x : ℝ) (hJ : J.mem x) :
    (ofInterval S J).mem S x := by
  have hLval : (((fgFloorD S J.lo).m : ℤ) : ℝ) * u S = (fgFloorD S J.lo).toReal := by
    rw [Dyadic.toReal_def]
    try rw [fgFloorD_e]
    rfl
  have hHval : (((fgCeilD S J.hi).m : ℤ) : ℝ) * u S = (fgCeilD S J.hi).toReal := by
    rw [Dyadic.toReal_def]
    try rw [fgCeilD_e]
    rfl
  have hlo1 : (((fgFloorD S J.lo).m : ℤ) : ℝ) * u S ≤ J.lo.toReal := by
    rw [hLval]; exact fgFloorD_le S J.lo
  have hhi1 : J.hi.toReal ≤ (((fgCeilD S J.hi).m : ℤ) : ℝ) * u S := by
    rw [hHval]; exact le_fgCeilD S J.hi
  set L : Int := (fgFloorD S J.lo).m with hLdef
  set H : Int := (fgCeilD S J.hi).m with hHdef
  have hP : (0 : ℝ) < (2 : ℝ) ^ ((S : ℤ)) := zpow_pos (by norm_num) _
  have hxL : ((L : ℤ) : ℝ) ≤ x * (2 : ℝ) ^ ((S : ℤ)) := by
    have h3 : ((L : ℤ) : ℝ) * u S * (2 : ℝ) ^ ((S : ℤ)) ≤ x * (2 : ℝ) ^ ((S : ℤ)) :=
      mul_le_mul_of_nonneg_right (le_trans hlo1 hJ.1) (le_of_lt hP)
    rw [mul_u_pow] at h3
    exact h3
  have hxH : x * (2 : ℝ) ^ ((S : ℤ)) ≤ ((H : ℤ) : ℝ) := by
    have h3 : x * (2 : ℝ) ^ ((S : ℤ)) ≤ ((H : ℤ) : ℝ) * u S * (2 : ℝ) ^ ((S : ℤ)) :=
      mul_le_mul_of_nonneg_right (le_trans hJ.2 hhi1) (le_of_lt hP)
    rw [mul_u_pow] at h3
    exact h3
  simp only [ofInterval, FG.mem, ← hLdef, ← hHdef]
  by_cases hHL : H = L
  · rw [if_pos hHL]
    have hxe : x * (2 : ℝ) ^ ((S : ℤ)) = ((L : ℤ) : ℝ) := by
      have hHeq : ((H : ℤ) : ℝ) = ((L : ℤ) : ℝ) := by rw [hHL]
      have h1 := hxH
      rw [hHeq] at h1
      exact le_antisymm h1 hxL
    rw [hxe, hHL,
      show ((L + L) / 2 : Int) = L from by omega,
      show ((L - L) / 2 + 0 : Int) = 0 from by omega]
    push_cast
    simp
  · rw [if_neg hHL]
    by_cases hform : J.lo.toReal ≤ J.hi.toReal
    · have hLH : ((L : ℤ) : ℝ) ≤ ((H : ℤ) : ℝ) := by
        have h3 : ((L : ℤ) : ℝ) * u S ≤ ((H : ℤ) : ℝ) * u S :=
          le_trans (le_trans hlo1 hform) hhi1
        nlinarith [hP]
      have hc1a : ((2 : ℤ)) * ((L + H) / 2) ≤ L + H := by
        have hh := Int.mul_ediv_add_emod (L + H) 2
        have h0 : (0 : ℤ) ≤ (L + H) % 2 := Int.emod_nonneg _ two_ne_zero
        have h2t : (L + H) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num : (0 : ℤ) < 2)
        omega
      have hc1b : L + H ≤ ((2 : ℤ)) * ((L + H) / 2) + 1 := by
        have hh := Int.mul_ediv_add_emod (L + H) 2
        have h0 : (0 : ℤ) ≤ (L + H) % 2 := Int.emod_nonneg _ two_ne_zero
        have h2t : (L + H) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num : (0 : ℤ) < 2)
        omega
      have hc2a : ((2 : ℤ)) * ((H - L) / 2) ≤ H - L := by
        have hh := Int.mul_ediv_add_emod (H - L) 2
        have h0 : (0 : ℤ) ≤ (H - L) % 2 := Int.emod_nonneg _ two_ne_zero
        have h2t : (H - L) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num : (0 : ℤ) < 2)
        omega
      have hc2b : H - L ≤ ((2 : ℤ)) * ((H - L) / 2) + 1 := by
        have hh := Int.mul_ediv_add_emod (H - L) 2
        have h0 : (0 : ℤ) ≤ (H - L) % 2 := Int.emod_nonneg _ two_ne_zero
        have h2t : (H - L) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num : (0 : ℤ) < 2)
        omega
      have hc1aR : (2 : ℝ) * (((L + H) / 2 : ℤ) : ℝ) ≤ ((L : ℤ) : ℝ) + ((H : ℤ) : ℝ) := by
        exact_mod_cast hc1a
      have hc1bR : ((L : ℤ) : ℝ) + ((H : ℤ) : ℝ)
          ≤ (2 : ℝ) * (((L + H) / 2 : ℤ) : ℝ) + 1 := by
        exact_mod_cast hc1b
      have hc2aR : (2 : ℝ) * (((H - L) / 2 : ℤ) : ℝ) ≤ ((H : ℤ) : ℝ) - ((L : ℤ) : ℝ) := by
        exact_mod_cast hc2a
      have hc2bR : ((H : ℤ) : ℝ) - ((L : ℤ) : ℝ)
          ≤ (2 : ℝ) * (((H - L) / 2 : ℤ) : ℝ) + 1 := by
        exact_mod_cast hc2b
      rw [abs_le]
      push_cast
      constructor
      · linarith
      · linarith
    · exact absurd (le_trans hJ.1 hJ.2) hform

/-! ### T0 item 5 — `hwFG_spec` -/

/-- **The half-width bound** (with the grid-coarseness side condition — see
the file header ERRATA: `hwFG` uses raw `chopCeilTo`, whose no-op branch at
`e ≥ -S` would underestimate the half-width; generated leaves satisfy
`e < -S` because `S = -min_e(box) + 128`). -/
theorem hwFG_spec (S : ℕ) {n : ℕ} (box : Fin n → DInterval)
    (hgrid : ∀ i, ((box i).midRadius.r.e : ℤ) < -(S : ℤ)) (i : Fin n) :
    (box i).midRadius.r.toReal ≤ (((hwFG S box i : ℤ) : ℝ)) * u S := by
  set d : Dyadic := (box i).midRadius.r with hdd
  have hcoarse : ¬ ((-(S : ℤ)) ≤ d.e) := by
    intro hcon
    exact absurd (hgrid i) (not_lt.mpr hcon)
  have hexpl : hwFG S box i
      = ((d.m + 2 ^ ((-(S : ℤ)) - d.e).toNat - 1)
        / 2 ^ ((-(S : ℤ)) - d.e).toNat : ℤ) := by
    simp only [hwFG, ← hdd, Dyadic.chopCeilTo, if_neg hcoarse]
  rw [hexpl]
  have hkpos : (0 : ℤ) < -(S : ℤ) - d.e := by omega
  have hknz : (0 : ℤ) < ((2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ)) := by positivity
  have hkZ : (((( -(S : ℤ)) - d.e).toNat : ℕ) : ℤ) = -(S : ℤ) - d.e :=
    Int.toNat_of_nonneg (by omega)
  -- q·⌊p/q⌋ ≥ p − (q−1) = m (exact ceiling identity; integrality used here)
  have hkey : (((d.m + 2 ^ ((-(S : ℤ)) - d.e).toNat - 1)
      / ((2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ)) : ℤ))
      * ((2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ)) ≥ d.m := by
    have hh := Int.mul_ediv_add_emod (d.m + 2 ^ ((-(S : ℤ)) - d.e).toNat - 1)
      ((2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ))
    have h0 : (0 : ℤ) ≤ (d.m + 2 ^ ((-(S : ℤ)) - d.e).toNat - 1)
        % ((2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ)) :=
      Int.emod_nonneg _ (ne_of_gt hknz)
    have h2t : (d.m + 2 ^ ((-(S : ℤ)) - d.e).toNat - 1)
        % ((2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ))
        ≤ ((2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ)) - 1 := by
      have h := Int.emod_lt_of_pos
        (d.m + 2 ^ ((-(S : ℤ)) - d.e).toNat - 1) hknz
      omega
    linarith
  have hcastk : ((2 ^ (((-(S : ℤ)) - d.e).toNat) : ℤ) : ℝ)
      = (2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ) := by
    push_cast
    rw [zpow_natCast]
  have hke : ((-(S : ℤ)) - (((-(S : ℤ)) - d.e).toNat : ℤ)) = d.e := by rw [hkZ]; ring
  have hde : (d.m : ℝ) * (2 : ℝ) ^ (d.e)
      = (d.m : ℝ) * (2 : ℝ) ^ (-(S : ℤ))
        / ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ)) := by
    rw [mul_div_assoc, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), hke]
  have hkeyR : ((d.m : ℝ)) / ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ))
      ≤ (((d.m + 2 ^ ((-(S : ℤ)) - d.e).toNat - 1)
        / 2 ^ ((-(S : ℤ)) - d.e).toNat : ℤ) : ℝ) := by
    have hqR : (0 : ℝ) < ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ)) :=
      zpow_pos (by norm_num) _
    have hh0 : ((d.m : ℝ)) ≤ (((d.m + 2 ^ ((-(S : ℤ)) - d.e).toNat - 1)
          / 2 ^ ((-(S : ℤ)) - d.e).toNat : ℤ) : ℝ)
        * ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ)) := by
      rw [← hcastk]
      exact_mod_cast hkey
    rw [div_le_iff₀ hqR, mul_comm]
    linarith
  rw [Dyadic.toReal_def, hde]
  calc ((d.m : ℝ)) * (2 : ℝ) ^ (-(S : ℤ)) / ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ))
      = ((d.m : ℝ)) / ((2 : ℝ) ^ (((-(S : ℤ)) - d.e).toNat : ℤ)) * (2 : ℝ) ^ (-(S : ℤ)) := by
        ring
    _ ≤ (((d.m + 2 ^ ((-(S : ℤ)) - d.e).toNat - 1) / 2 ^ ((-(S : ℤ)) - d.e).toNat : ℤ) : ℝ)
          * (2 : ℝ) ^ (-(S : ℤ)) := by
        exact mul_le_mul_of_nonneg_right hkeyR (le_of_lt (zpow_pos (by norm_num) _))

/-! ### T0 item 6 — `linTerm_spec` / `curvTerm_spec` -/

/-- The linear term (grid units) dominates the real first-order form times one
grid unit.  Unconditional (no sign hypotheses). -/
theorem linTerm_spec (S : ℕ) {n : ℕ} (M : PtDual n) (hw : Fin n → Int) :
    (∑ i, ((((iabs (M.g i).c : ℤ) : ℝ) + ((M.g i).r : ℝ)) * ((hw i : ℤ) : ℝ))) * u S
      ≤ ((linTerm S M hw : ℤ) : ℝ) := by
  set A : Int := isum fun i => (iabs (M.g i).c + (M.g i).r) * hw i with hAd
  have hsumR : ((A : ℤ) : ℝ)
      = ∑ i, ((((iabs (M.g i).c : ℤ) : ℝ) + ((M.g i).r : ℝ)) * ((hw i : ℤ) : ℝ)) := by
    rw [hAd, isum_spec]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  -- P·L + r = A + P − 1 with 0 ≤ r < P (integer fact, cast to ℝ)
  have hhR : ((2 ^ S : ℤ) : ℝ) * (((linTerm S M hw : ℤ) : ℝ))
      + ((((A + 2 ^ S - 1) % 2 ^ S : ℤ) : ℝ))
      = ((A : ℤ) : ℝ) + ((2 ^ S : ℤ) : ℝ) - 1 := by
    have hh := Int.mul_ediv_add_emod (A + 2 ^ S - 1) (2 ^ S)
    have hlin : linTerm S M hw = (A + 2 ^ S - 1) / 2 ^ S := by
      unfold linTerm
      rw [← hAd]
    rw [hlin]
    exact_mod_cast hh
  have hP2 : ((2 ^ S : ℤ) : ℝ) = (2 : ℝ) ^ ((S : ℤ)) := by
    push_cast
    rw [zpow_natCast]
  have hr0 : (0 : ℝ) ≤ ((((A + 2 ^ S - 1) % 2 ^ S : ℤ) : ℝ)) := by
    exact_mod_cast Int.emod_nonneg (A + 2 ^ S - 1)
      (ne_of_gt (show (0 : ℤ) < ((2 ^ S : ℤ)) by positivity))
  have hr1 : ((((A + 2 ^ S - 1) % 2 ^ S : ℤ) : ℝ)) ≤ ((2 ^ S : ℤ) : ℝ) - 1 := by
    have h := Int.emod_lt_of_pos (A + 2 ^ S - 1)
      (show (0 : ℤ) < ((2 ^ S : ℤ)) by positivity)
    have h2 : ((A + 2 ^ S - 1) % 2 ^ S : ℤ) ≤ ((2 ^ S : ℤ)) - 1 := by omega
    exact_mod_cast h2
  have hPL : ((A : ℤ) : ℝ) ≤ ((2 ^ S : ℤ) : ℝ) * (((linTerm S M hw : ℤ) : ℝ)) := by
    linarith
  have hfin : (∑ i, ((((iabs (M.g i).c : ℤ) : ℝ) + ((M.g i).r : ℝ)) * ((hw i : ℤ) : ℝ)))
      * u S ≤ ((linTerm S M hw : ℤ) : ℝ) := by
    rw [← hsumR]
    have h1 : ((A : ℤ) : ℝ) * u S
        ≤ ((2 ^ S : ℤ) : ℝ) * (((linTerm S M hw : ℤ) : ℝ)) * u S :=
      mul_le_mul_of_nonneg_right hPL (le_of_lt (u_pos S))
    have h2 : ((2 ^ S : ℤ) : ℝ) * (((linTerm S M hw : ℤ) : ℝ)) * u S
        = (((linTerm S M hw : ℤ) : ℝ)) * (((2 ^ S : ℤ) : ℝ) * u S) := by ring
    rw [h2] at h1
    have h3 : (((2 ^ S : ℤ) : ℝ) * u S) = 1 := by
      rw [mul_comm, hP2, u_mul_pow]
    rw [h3, mul_one] at h1
    exact h1
  exact hfin

/-- The curvature term (grid units, table entries at scale `2^S`) dominates
the real quadratic form scaled by `u`: `Σ₂·u³ ≤ 2·curvTerm·u`.  Unconditional. -/
theorem curvTerm_spec (S : ℕ) {n : ℕ} (T : Fin n → Fin n → Int) (hw : Fin n → Int) :
    (∑ i, ∑ j, ((((T i j : ℤ) : ℝ)) * ((hw i : ℤ) : ℝ) * ((hw j : ℤ) : ℝ)))
        * (u S * u S * u S)
      ≤ (2 : ℝ) * ((((curvTerm S T hw : ℤ) : ℝ)) * u S) := by
  set A : Int := isum fun i => isum fun j => T i j * hw i * hw j with hAd
  set X : Int := (A + 2 ^ (2 * S) - 1) / 2 ^ (2 * S) with hXd
  set Y : Int := (X + 1) / 2 with hYd
  have hY : ((curvTerm S T hw : ℤ) : ℝ) = ((Y : ℤ) : ℝ) := by
    unfold curvTerm
    rw [← hAd, ← hXd, ← hYd]
  -- integer facts cast to ℝ
  have hhR : (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) * (((X : ℤ) : ℝ))
      + ((((A + 2 ^ (2 * S) - 1) % 2 ^ (2 * S) : ℤ) : ℝ))
      = ((A : ℤ) : ℝ) + (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) - 1 := by
    have hh := Int.mul_ediv_add_emod (A + 2 ^ (2 * S) - 1) (2 ^ (2 * S))
    rw [← hXd] at hh
    exact_mod_cast hh
  have hr0 : (0 : ℝ) ≤ ((((A + 2 ^ (2 * S) - 1) % 2 ^ (2 * S) : ℤ) : ℝ)) := by
    exact_mod_cast Int.emod_nonneg (A + 2 ^ (2 * S) - 1)
      (ne_of_gt (show (0 : ℤ) < ((2 ^ (2 * S)) : ℤ) by positivity))
  have hr1 : ((((A + 2 ^ (2 * S) - 1) % 2 ^ (2 * S) : ℤ) : ℝ))
      ≤ (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) - 1 := by
    have h := Int.emod_lt_of_pos (A + 2 ^ (2 * S) - 1)
      (show (0 : ℤ) < ((2 ^ (2 * S)) : ℤ) by positivity)
    have h2 : ((A + 2 ^ (2 * S) - 1) % 2 ^ (2 * S) : ℤ)
        ≤ ((2 ^ (2 * S)) : ℤ) - 1 := by omega
    exact_mod_cast h2
  have hhR2 : ((2 : ℝ)) * (((Y : ℤ) : ℝ)) + ((((X + 1) % 2 : ℤ) : ℝ))
      = (((X : ℤ) : ℝ)) + 1 := by
    have hh := Int.mul_ediv_add_emod (X + 1) 2
    rw [← hYd] at hh
    exact_mod_cast hh
  have hr20 : (0 : ℝ) ≤ ((((X + 1) % 2 : ℤ) : ℝ)) := by
    exact_mod_cast Int.emod_nonneg (X + 1) (by norm_num : (2 : ℤ) ≠ 0)
  have hr21 : ((((X + 1) % 2 : ℤ) : ℝ)) ≤ 1 := by
    have h := Int.emod_lt_of_pos (X + 1) (by norm_num : (0 : ℤ) < 2)
    have h2 : ((X + 1) % 2 : ℤ) ≤ 1 := by omega
    exact_mod_cast h2
  have hsumR : ((A : ℤ) : ℝ)
      = ∑ i, ∑ j, ((((T i j : ℤ) : ℝ)) * ((hw i : ℤ) : ℝ) * ((hw j : ℤ) : ℝ)) := by
    rw [hAd, isum_spec (f := fun i => isum fun j => T i j * hw i * hw j)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [isum_spec (f := fun j => T i j * hw i * hw j)]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  -- A ≤ Q·X ≤ Q·2·Y  ⇒  Σ₂·u² ≤ 2·Y  ⇒  Σ₂·u³ ≤ 2·Y·u
  have hAX : ((A : ℝ)) ≤ (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) * (((X : ℤ) : ℝ)) := by
    linarith
  have hXY : (((X : ℤ) : ℝ)) ≤ ((2 : ℝ)) * (((Y : ℤ) : ℝ)) := by
    linarith
  have hPP : (0 : ℝ) < (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) := by
    have : (0 : ℤ) < 2 ^ (2 * S) := by positivity
    exact_mod_cast this
  have hQX : (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) * (((X : ℤ) : ℝ))
      ≤ (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) * (((2 : ℝ)) * (((Y : ℤ) : ℝ))) :=
    mul_le_mul_of_nonneg_left hXY (le_of_lt hPP)
  have hA2Y : ((A : ℝ)) ≤ (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) * (((2 : ℝ)) * (((Y : ℤ) : ℝ))) := by
    linarith
  have hPu : (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) * (u S * u S) = 1 := by
    exact_mod_cast pow2_mul_u_sq S
  have hstep : (∑ i, ∑ j, ((((T i j : ℤ) : ℝ)) * ((hw i : ℤ) : ℝ) * ((hw j : ℤ) : ℝ)))
      * (u S * u S) ≤ ((2 : ℝ)) * (((Y : ℤ) : ℝ)) := by
    rw [← hsumR]
    calc ((A : ℝ)) * (u S * u S)
        ≤ (((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) * (((2 : ℝ)) * (((Y : ℤ) : ℝ))) * (u S * u S) := by
          exact mul_le_mul_of_nonneg_right hA2Y
            (mul_nonneg (le_of_lt (u_pos S)) (le_of_lt (u_pos S)))
      _ = ((2 : ℝ)) * (((Y : ℤ) : ℝ)) * ((((2 ^ (2 * S) : ℕ) : ℤ) : ℝ) * (u S * u S)) := by
          ring
      _ = ((2 : ℝ)) * (((Y : ℤ) : ℝ)) := by rw [hPu, mul_one]
  calc (∑ i, ∑ j, ((((T i j : ℤ) : ℝ)) * ((hw i : ℤ) : ℝ) * ((hw j : ℤ) : ℝ)))
      * (u S * u S * u S)
      = (∑ i, ∑ j, ((((T i j : ℤ) : ℝ)) * ((hw i : ℤ) : ℝ) * ((hw j : ℤ) : ℝ)))
          * (u S * u S) * u S := by ring
    _ ≤ ((2 : ℝ)) * (((Y : ℤ) : ℝ)) * u S := by
        exact mul_le_mul_of_nonneg_right hstep (le_of_lt (u_pos S))
    _ = (2 : ℝ) * ((((curvTerm S T hw : ℤ) : ℝ)) * u S) := by rw [hY]; ring

end FG

/-! ## T1a — the guard layer and `.trans` -/

/-- **Soundness of the guard pass** (`evalGuard` is `IExpr.eval` with
certificate-carried `.sqrt` mantissas): every successful guard interval
contains the real value of the guard subtree for every assignment inside the
box.  Mirrors `IExpr.eval_mem`. -/
theorem evalGuard_sound {n : ℕ} (box : Fin n → DInterval) (ρ : Fin n → ℝ)
    (hρ : ∀ i, (box i).mem (ρ i)) :
    ∀ (e : IExpr n) (cs cs' : List (Int × Int)) (I : DInterval),
      evalGuard box e cs = some (I, cs') → I.mem (e.evalReal ρ) := by
  intro e
  induction e with
  | const d =>
      intro cs cs' I h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
      exact ⟨le_rfl, le_rfl⟩
  | var k =>
      intro cs cs' I h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
      exact hρ k
  | neg e ih =>
      intro cs cs' I h
      simp only [evalGuard] at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨J, cs₀⟩, he, hI⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
      exact DInterval.mem_neg (ih cs cs₀ J he)
  | abs e ih =>
      intro cs cs' I h
      simp only [evalGuard] at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨J, cs₀⟩, he, hI⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
      exact DInterval.mem_abs (ih cs cs₀ J he)
  | ite c t e ihc iht ihe =>
      intro cs cs' I h
      simp only [evalGuard] at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨C, cs₀⟩, hc, h⟩ := h
      dsimp only at h
      by_cases hneg : C.hi.isNeg = true
      · rw [if_pos hneg] at h
        have hC := ihc cs cs₀ C hc
        have hlt : c.evalReal ρ < 0 :=
          lt_of_le_of_lt hC.2 ((Dyadic.isNeg_iff C.hi).mp hneg)
        show I.mem (if c.evalReal ρ < 0 then t.evalReal ρ else e.evalReal ρ)
        rw [if_pos hlt]
        exact iht cs₀ cs' I h
      · rw [if_neg hneg] at h
        by_cases hnn : C.lo.isNN = true
        · rw [if_pos hnn] at h
          have hC := ihc cs cs₀ C hc
          have hge : 0 ≤ c.evalReal ρ :=
            le_trans ((Dyadic.isNN_iff C.lo).mp hnn) hC.1
          have hnot : ¬ c.evalReal ρ < 0 := not_lt.mpr hge
          show I.mem (if c.evalReal ρ < 0 then t.evalReal ρ else e.evalReal ρ)
          rw [if_neg hnot]
          exact ihe cs₀ cs' I h
        · rw [if_neg hnn] at h
          rw [Option.bind_eq_some_iff] at h
          obtain ⟨⟨T, cs₁⟩, ht, h⟩ := h
          dsimp only at h
          rw [Option.map_eq_some_iff] at h
          obtain ⟨⟨E, cs₂⟩, he', hI⟩ := h
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
          show (T.hull E).mem (if c.evalReal ρ < 0 then t.evalReal ρ else e.evalReal ρ)
          by_cases hlt : c.evalReal ρ < 0
          · rw [if_pos hlt]
            exact DInterval.mem_hull_left (iht cs₀ cs₁ T ht)
          · rw [if_neg hlt]
            exact DInterval.mem_hull_right (ihe cs₁ cs₂ E he')
  | add a b ih₁ ih₂ =>
      intro cs cs' I h
      simp only [evalGuard] at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨I₁, cs₁⟩, h₁, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨I₂, cs₂⟩, h₂, hI⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
      exact DInterval.mem_add (ih₁ cs cs₁ I₁ h₁) (ih₂ cs₁ cs₂ I₂ h₂)
  | sub a b ih₁ ih₂ =>
      intro cs cs' I h
      simp only [evalGuard] at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨I₁, cs₁⟩, h₁, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨I₂, cs₂⟩, h₂, hI⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
      exact DInterval.mem_sub (ih₁ cs cs₁ I₁ h₁) (ih₂ cs₁ cs₂ I₂ h₂)
  | mul a b ih₁ ih₂ =>
      intro cs cs' I h
      simp only [evalGuard] at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨I₁, cs₁⟩, h₁, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨I₂, cs₂⟩, h₂, hI⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
      exact DInterval.mem_mul (ih₁ cs cs₁ I₁ h₁) (ih₂ cs₁ cs₂ I₂ h₂)
  | div a b out ih₁ ih₂ =>
      intro cs cs' I h
      simp only [evalGuard] at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨I₁, cs₁⟩, h₁, h⟩ := h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨I₂, cs₂⟩, h₂, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨K, hK, hI⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
      exact DInterval.div_sound hK (ih₁ cs cs₁ I₁ h₁) (ih₂ cs₁ cs₂ I₂ h₂)
  | sqrt e _ _ ih =>
      intro cs cs' I h
      simp only [evalGuard] at h
      cases cs with
      | nil => simp at h
      | cons cert rest =>
        obtain ⟨s₁, s₂⟩ := cert
        simp only [] at h
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨⟨J, cs₀⟩, he, h⟩ := h
        dsimp only at h
        by_cases hneg : J.hi.isNeg = true
        · rw [if_pos hneg] at h; simp at h
        · rw [if_neg hneg] at h
          rw [Option.bind_eq_some_iff] at h
          obtain ⟨Jh, hh, h⟩ := h
          rw [Option.map_eq_some_iff] at h
          obtain ⟨L, hl, hI⟩ := h
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
          obtain ⟨hy1, hy2⟩ := ih rest cs₀ J he
          have hhi0 : ¬ (J.hi.toReal < 0) := fun hlt0 =>
            hneg ((Dyadic.isNeg_iff J.hi).mpr hlt0)
          obtain ⟨_, hh2⟩ := Dyadic.sqrtI_sound hh
          have hJh0 : 0 ≤ Jh.hi.toReal :=
            le_trans (Real.sqrt_nonneg _) hh2
          constructor
          · show L.toReal ≤ Real.sqrt (e.evalReal ρ)
            by_cases hnn : J.lo.isNN = true
            · rw [if_pos hnn, Option.map_eq_some_iff] at hl
              obtain ⟨Jl, hJl, hL⟩ := hl
              subst hL
              have hnn0 : 0 ≤ J.lo.toReal := Dyadic.sqrtI_nonneg hJl
              have hy0 : 0 ≤ e.evalReal ρ := le_trans hnn0 hy1
              obtain ⟨hl1, _⟩ := Dyadic.sqrtI_sound hJl
              exact le_trans hl1 (Real.sqrt_le_sqrt hy1)
            · rw [if_neg hnn] at hl
              obtain rfl : L = ⟨0, 0⟩ := (Option.some.inj hl).symm
              rw [Dyadic.toReal_zero]
              exact Real.sqrt_nonneg _
          · show Real.sqrt (e.evalReal ρ) ≤ Jh.hi.toReal
            exact le_trans (Real.sqrt_le_sqrt hy2) hh2
  | trans k e N out ih =>
      intro cs cs' I h
      simp only [evalGuard] at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨J, cs₀⟩, he, h⟩ := h
      dsimp only at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨K, hK, hI⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
      exact IExpr.transOn_sound k (ih cs cs₀ J he) hK

/-- **Soundness of the grid `.trans` node**: a successful `transFG` encloses
`transReal k x` on the grid. -/
theorem transFG_sound {S : ℕ} {k : TKind} {a : FG} {x : ℝ} {N : ℕ} {out : Int} {V : FG}
    (hx : a.mem S x) (h : transFG S k a N out = some V) : V.mem S (transReal k x) := by
  unfold transFG at h
  by_cases hfast : k = TKind.atan1K ∧ a.c = 2 ^ S ∧ a.r = 0
  · rw [if_pos hfast] at h
    obtain ⟨hk, hcx, hrz⟩ := hfast
    obtain ⟨hy1, hy2⟩ := FG.mem_bounds hx
    rw [hcx, hrz] at hy1 hy2
    rw [Int.cast_pow, zpow_natCast] at hy1 hy2
    norm_num at hy1 hy2
    have hx1 : x = 1 := le_antisymm hy2 hy1
    rw [hx1, hk]
    cases ht : transOn TKind.atan1K ⟨⟨1, 0⟩, ⟨1, 0⟩⟩ N out with
    | none => rw [ht] at h; simp at h
    | some J =>
      rw [ht] at h
      simp only [Option.map_some] at h
      obtain rfl : V = ofInterval S J := (Option.some.inj h).symm
      have hxmem : (⟨⟨1, 0⟩, ⟨1, 0⟩⟩ : DInterval).mem 1 := by
        constructor
        · show Dyadic.toReal ⟨1, 0⟩ ≤ 1
          simp
        · show 1 ≤ Dyadic.toReal ⟨1, 0⟩
          simp
      exact FG.mem_ofInterval S J (transReal TKind.atan1K 1)
        (IExpr.transOn_sound TKind.atan1K hxmem ht)
  · rw [if_neg hfast] at h
    cases ht : transOn k ⟨⟨a.c - a.r, -(S : ℤ)⟩, ⟨a.c + a.r, -(S : ℤ)⟩⟩ N out with
    | none => rw [ht] at h; simp at h
    | some J =>
      rw [ht] at h
      simp only [Option.map_some] at h
      obtain rfl : V = ofInterval S J := (Option.some.inj h).symm
      have hxmem : (⟨⟨a.c - a.r, -(S : ℤ)⟩, ⟨a.c + a.r, -(S : ℤ)⟩⟩ : DInterval).mem x := by
        constructor
        · show Dyadic.toReal ⟨a.c - a.r, -(S : ℤ)⟩ ≤ x
          rw [Dyadic.toReal_def]
          push_cast
          exact FG.le_of_mem hx
        · show x ≤ Dyadic.toReal ⟨a.c + a.r, -(S : ℤ)⟩
          rw [Dyadic.toReal_def]
          push_cast
          exact FG.ge_of_mem hx
      exact FG.mem_ofInterval S J (transReal k x) (IExpr.transOn_sound k hxmem ht)

/-! ## T1b — the chain rule and the point-dual induction -/

/-- Differentiability domain of `gd`: the side conditions under which
`gd_spec` delivers the `HasDerivAt` chain rule.  This is the m2b WORKORDER
T1b "守卫可判" fallback: decidable leaves satisfy it (strictly-signed guard
intervals), the discharge is a per-leaf kernel check. -/
def PtDom {n : ℕ} : IExpr n → (Fin n → ℝ) → Prop
  | .const _, _ => True
  | .var _, _ => True
  | .neg e, ρ => PtDom e ρ
  | .abs e, ρ => e.evalReal ρ ≠ 0 ∧ PtDom e ρ
  | .ite c t e, ρ => PtDom c ρ ∧ c.evalReal ρ ≠ 0 ∧ PtDom t ρ ∧ PtDom e ρ
  | .add a b, ρ => PtDom a ρ ∧ PtDom b ρ
  | .sub a b, ρ => PtDom a ρ ∧ PtDom b ρ
  | .mul a b, ρ => PtDom a ρ ∧ PtDom b ρ
  | .div a b _, ρ => b.evalReal ρ ≠ 0 ∧ PtDom a ρ ∧ PtDom b ρ
  | .sqrt e _ _, ρ => e.evalReal ρ ≠ 0 ∧ PtDom e ρ
  | .trans k e _ _, ρ => (k = TKind.lnK → e.evalReal ρ ≠ 0) ∧ PtDom e ρ

/-- **The `gd` chain rule**: on the domain `PtDom e ρ`, `gd e ρ j` is the
`j`-th partial derivative of `e.evalReal` at `ρ`. -/
theorem gd_spec {n : ℕ} (e : IExpr n) (ρ : Fin n → ℝ) (j : Fin n) :
    ∀ h : PtDom e ρ,
    HasDerivAt (fun t => e.evalReal (Function.update ρ j t)) (gd e ρ j) (ρ j) := by
  induction e with
  | const d =>
      intro _
      simp only [gd, IExpr.evalReal]
      exact hasDerivAt_const _ _
  | var i =>
      intro _
      simp only [gd, IExpr.evalReal, Function.update_apply, Pi.single_apply]
      split_ifs with h1 h2
      · exact hasDerivAt_id' _
      · omega
      · omega
      · exact hasDerivAt_const _ _
  | neg e ih =>
      intro h
      simp only [gd, IExpr.evalReal]
      exact (ih h).neg
  | abs e ih =>
      intro h
      obtain ⟨hne, ih'⟩ := h
      simp only [gd, IExpr.evalReal]
      have hd : HasDerivAt (fun t => e.evalReal (Function.update ρ j t)) (gd e ρ j) (ρ j) :=
        ih ih'
      have hc : ContinuousAt (fun t => e.evalReal (Function.update ρ j t)) (ρ j) :=
        hd.continuousAt
      have hfe : Function.update ρ j (ρ j) = ρ := by
        funext i
        simp
      have hxu : e.evalReal (Function.update ρ j (ρ j)) = e.evalReal ρ := by rw [hfe]
      by_cases hpos : 0 < e.evalReal ρ
      · rw [if_pos (le_of_lt hpos)]
        have hEv : (fun y => |e.evalReal (Function.update ρ j y)|)
            =ᶠ[nhds (ρ j)] (fun y => e.evalReal (Function.update ρ j y)) := by
          filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds (by rw [hxu]; exact hpos))] with y hy
          have hy' : 0 < e.evalReal (Function.update ρ j y) := hy
          rw [abs_of_pos hy']
        exact hd.congr_of_eventuallyEq hEv
      · have hlt : e.evalReal ρ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
        rw [if_neg (not_le.mpr hlt)]
        have hEv : (fun y => |e.evalReal (Function.update ρ j y)|)
            =ᶠ[nhds (ρ j)] (fun y => -e.evalReal (Function.update ρ j y)) := by
          filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds (by rw [hxu]; exact hlt))] with y hy
          have hy' : 0 > e.evalReal (Function.update ρ j y) := hy
          rw [abs_of_neg hy']
        exact hd.neg.congr_of_eventuallyEq hEv
  | ite c t e ihc iht ihe =>
      intro h
      obtain ⟨hcP, hne, ihT, ihE⟩ := h
      simp only [gd, IExpr.evalReal]
      have hcc := ihc hcP
      have hc : ContinuousAt (fun t => c.evalReal (Function.update ρ j t)) (ρ j) :=
        hcc.continuousAt
      have hfe : Function.update ρ j (ρ j) = ρ := by
        funext i
        simp
      have hxu : c.evalReal (Function.update ρ j (ρ j)) = c.evalReal ρ := by rw [hfe]
      by_cases hlt : c.evalReal ρ < 0
      · rw [if_pos hlt]
        have hEv : (fun y => if c.evalReal (Function.update ρ j y) < 0 then
                  t.evalReal (Function.update ρ j y)
                else e.evalReal (Function.update ρ j y))
            =ᶠ[nhds (ρ j)] (fun y => t.evalReal (Function.update ρ j y)) := by
          filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds (by rw [hxu]; exact hlt))] with y hy
          have hy' : c.evalReal (Function.update ρ j y) < 0 := hy
          rw [if_pos hy']
        exact (iht ihT).congr_of_eventuallyEq hEv
      · have hgt : 0 < c.evalReal ρ :=
          lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
        rw [if_neg (not_lt.mpr (le_of_lt hgt))]
        have hEv : (fun y => if c.evalReal (Function.update ρ j y) < 0 then
                  t.evalReal (Function.update ρ j y)
                else e.evalReal (Function.update ρ j y))
            =ᶠ[nhds (ρ j)] (fun y => e.evalReal (Function.update ρ j y)) := by
          filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds (by rw [hxu]; exact hgt))] with y hy
          have hy' : 0 < c.evalReal (Function.update ρ j y) := hy
          rw [if_neg (not_lt.mpr (le_of_lt hy'))]
        exact (ihe ihE).congr_of_eventuallyEq hEv
  | add a b ih₁ ih₂ =>
      intro h
      obtain ⟨hA, hB⟩ := h
      simp only [gd, IExpr.evalReal]
      exact (ih₁ hA).add (ih₂ hB)
  | sub a b ih₁ ih₂ =>
      intro h
      obtain ⟨hA, hB⟩ := h
      simp only [gd, IExpr.evalReal]
      exact (ih₁ hA).sub (ih₂ hB)
  | mul a b ih₁ ih₂ =>
      intro h
      obtain ⟨hA, hB⟩ := h
      simp only [gd, IExpr.evalReal]
      have hfe : Function.update ρ j (ρ j) = ρ := by
        funext i
        simp
      have hm := (ih₁ hA).mul (ih₂ hB)
      rw [hfe] at hm
      exact hm
  | div a b out ih₁ ih₂ =>
      intro h
      obtain ⟨hbne, hA, hB⟩ := h
      simp only [gd, IExpr.evalReal]
      have hfe : Function.update ρ j (ρ j) = ρ := by
        funext i
        simp
      have hbne' : b.evalReal (Function.update ρ j (ρ j)) ≠ 0 := by
        rw [hfe]
        exact hbne
      have hm := (ih₁ hA).div (ih₂ hB) hbne'
      rw [hfe] at hm
      rw [show (gd a ρ j / (b.evalReal ρ) - a.evalReal ρ * gd b ρ j / ((b.evalReal ρ) ^ 2))
          = ((gd a ρ j * (b.evalReal ρ) - gd b ρ j * (a.evalReal ρ)) / ((b.evalReal ρ) ^ 2)) from by
        field_simp]
      rw [mul_comm (gd b ρ j) (a.evalReal ρ)]
      exact hm
  | sqrt e s₁ s₂ ih =>
      intro h
      obtain ⟨hne, ih'⟩ := h
      simp only [gd, IExpr.evalReal]
      have hfe : Function.update ρ j (ρ j) = ρ := by
        funext i
        simp
      have hne' : e.evalReal (Function.update ρ j (ρ j)) ≠ 0 := by
        rw [hfe]
        exact hne
      have hs := (ih ih').sqrt hne'
      rw [hfe] at hs
      exact hs
  | trans k e N out ih =>
      intro h
      obtain ⟨hne, ih'⟩ := h
      simp only [gd, IExpr.evalReal, transDeriv]
      have hfe : Function.update ρ j (ρ j) = ρ := by
        funext i
        simp
      have hxu : e.evalReal (Function.update ρ j (ρ j)) = e.evalReal ρ := by rw [hfe]
      rcases k with _ | _ | _ | _ | _
      · simp only [transDeriv]
        have hs := (ih ih').sin
        rw [hxu] at hs
        exact hs
      · simp only [transDeriv]
        have hs := (ih ih').cos
        rw [hxu] at hs
        exact hs
      · simp only [transDeriv]
        have hs := (ih ih').arctan
        rw [hxu] at hs
        exact hs
      · simp only [transDeriv]
        have hxu' : e.evalReal (Function.update ρ j (ρ j)) ≠ 0 := by
          rw [hxu]
          exact hne rfl
        rw [show (1 / (e.evalReal ρ) * gd e ρ j) = gd e ρ j / (e.evalReal ρ) from by ring]
        have hs := (ih ih').log hxu'
        rw [hxu] at hs
        exact hs
      · simp only [transDeriv]
        have hs := (ih ih').arctan
        rw [hxu] at hs
        exact hs

/-! ### T1b item 2 — the point-dual induction

`evalPtDual_sound` is the S1 core: every successful dual pass returns grid
enclosures of the real value and of the junk-tolerant gradient `gd` at the
box midpoint.  Side condition `PtDom e (ptOf box)`: the `.abs` arm compares
the *grid* sign against the *real* `if 0 ≤ x` in `gd`; at a zero crossing
(`x = 0` with the grid ball sitting on `(-∞, 0]`) the two branch choices
disagree, so the enclosure claim needs `x ≠ 0`.  This is the m2b WORKORDER
T1b "守卫可判" fallback (decidable leaves have strictly signed guard
intervals); `PtDom` also carries the `.ite`/`.sqrt`/`.lnK` domain facts. -/

/-- The grid-unit ball at 1: `⟨2^S, 0⟩` encloses `1`. -/
theorem mem_oneFG (S : ℕ) : (⟨(2 : ℤ) ^ S, 0⟩ : FG).mem S 1 := by
  have hc : (((2 : ℤ) ^ S : ℤ) : ℝ) = (2 : ℝ) ^ ((S : ℤ)) := by
    rw [Int.cast_pow]
    simp
  simp only [FG.mem, hc, mul_one, sub_self, abs_zero]
  simp

/-- The zero ball: `⟨0, 0⟩` encloses `0`. -/
theorem mem_zeroFG (S : ℕ) : (⟨0, 0⟩ : FG).mem S 0 := by
  simp [FG.mem]

/-- `recipCert` (the shared `1/(1+x²)` / `1/x` factor consumer) is sound. -/
theorem recipCert_mem {S : ℕ} {a : FG} {x : ℝ} {st st'' : PtSt} {F : FG}
    (hx : a.mem S x) (h : evalPtDual.recipCert S a st = some (F, st'')) :
    F.mem S x⁻¹ := by
  unfold evalPtDual.recipCert at h
  split at h
  · simp at h
  · next q rc rest =>
    rw [Option.map_eq_some_iff] at h
    obtain ⟨R, hR, hI⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
    exact FG.mem_recip hx hR

/-- **S1 point-dual soundness**: a successful dual pass on the fixed grid
returns grid enclosures of the real value and the `gd` gradient at the box
midpoint.  `PtDom e (ptOf box)` is required at `.abs` zero crossings (see
above) and threads the sub-expression domain facts through the recursion. -/
theorem evalPtDual_sound {n : ℕ} (S : ℕ) (box : Fin n → DInterval)
    (hS : 0 < S) (hmid : ∀ i, (box i).mem (ptOf box i)) (e : IExpr n) :
    ∀ (_hdom : PtDom e (ptOf box)) (st : PtSt) (M : PtDual n) (st' : PtSt),
      evalPtDual S box e st = some (M, st') → PtDual.Sound S e box M := by
  induction e with
  | const d =>
      intro _ st M st' h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
      exact ⟨FG.mem_ofInterval S ⟨d, d⟩ _ ⟨le_rfl, le_rfl⟩, fun _ => mem_zeroFG S⟩
  | var i =>
      intro _ st M st' h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
      refine ⟨FG.mem_ofInterval S ⟨(box i).mid, (box i).mid⟩ _ ⟨le_rfl, le_rfl⟩, fun j => ?_⟩
      simp only [gd, Pi.single_apply]
      split
      · exact mem_oneFG S
      · exact mem_zeroFG S
  | neg e ih =>
      intro hdom st M st' h
      simp only [evalPtDual] at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨N, st''⟩, he, hI⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
      have hsnd := ih hdom st N st'' he
      exact ⟨FG.mem_neg hsnd.1, fun j => FG.mem_neg (hsnd.2 j)⟩
  | abs e ih =>
      intro hdom st M st' h
      obtain ⟨hxne, ih'⟩ := hdom
      simp only [evalPtDual] at h
      split at h
      · simp at h
      · next A st₁ heq =>
        split_ifs at h with hlo hhi
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
          have hsnd := ih ih' st A st₁ heq
          obtain ⟨hb1, _⟩ := FG.mem_bounds hsnd.1
          have hP : (0 : ℝ) < (2 : ℝ) ^ ((S : ℤ)) := zpow_pos (by norm_num) _
          have h0 : ((0 : ℤ) : ℝ) ≤ ((A.v.c : ℝ)) - ((A.v.r : ℝ)) := by exact_mod_cast hlo
          have hx2 : 0 ≤ (2 : ℝ) ^ ((S : ℤ)) * e.evalReal (ptOf box) := by
            rw [mul_comm]
            exact le_trans h0 hb1
          have hx0 : 0 ≤ e.evalReal (ptOf box) :=
            nonneg_of_mul_nonneg_right hx2 hP
          simp only [PtDual.Sound, IExpr.evalReal, gd, if_pos hx0, abs_of_nonneg hx0]
          exact hsnd
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
          have hsnd := ih ih' st A st₁ heq
          obtain ⟨_, hb2⟩ := FG.mem_bounds hsnd.1
          have hP : (0 : ℝ) < (2 : ℝ) ^ ((S : ℤ)) := zpow_pos (by norm_num) _
          have h0 : ((A.v.c : ℝ)) + ((A.v.r : ℝ)) ≤ ((0 : ℤ) : ℝ) := by exact_mod_cast hhi
          have hx2 : (2 : ℝ) ^ ((S : ℤ)) * e.evalReal (ptOf box) ≤ 0 := by
            rw [mul_comm]
            exact le_trans hb2 h0
          have hx0 : e.evalReal (ptOf box) ≤ 0 :=
            nonpos_of_mul_nonpos_right hx2 hP
          simp only [PtDual.Sound, IExpr.evalReal, gd,
            if_neg (fun hcon : 0 ≤ e.evalReal (ptOf box) => hxne (le_antisymm hx0 hcon)),
            abs_of_nonpos hx0]
          exact ⟨FG.mem_neg hsnd.1, fun j => FG.mem_neg (hsnd.2 j)⟩
  | ite c t e ihc iht ihe =>
      intro hdom st M st' h
      obtain ⟨_, _, hdt, hde⟩ := hdom
      simp only [evalPtDual] at h
      split at h
      · next C gcs' heqC =>
        have hC := evalGuard_sound box (ptOf box) hmid c st.gcs gcs' C heqC
        split_ifs at h with hneg hnn
        · have hy : c.evalReal (ptOf box) < 0 :=
            lt_of_le_of_lt hC.2 ((Dyadic.isNeg_iff C.hi).mp hneg)
          simp only [PtDual.Sound, IExpr.evalReal, gd, if_pos hy]
          exact iht hdt ⟨st.certs, st.rcs, gcs'⟩ _ _ h
        · have hy : 0 ≤ c.evalReal (ptOf box) :=
            le_trans ((Dyadic.isNN_iff C.lo).mp hnn) hC.1
          simp only [PtDual.Sound, IExpr.evalReal, gd, if_neg (not_lt.mpr hy)]
          exact ihe hde ⟨st.certs, st.rcs, gcs'⟩ _ _ h
      · simp at h
  | add a b iha ihb =>
      intro hdom st M st' h
      obtain ⟨hda, hdb⟩ := hdom
      simp only [evalPtDual] at h
      split at h
      · simp at h
      · next A st₁ heqA =>
        rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨B, st₂⟩, heB, hI⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
        have hA := iha hda st A st₁ heqA
        have hB := ihb hdb st₁ B st₂ heB
        exact ⟨FG.mem_add hA.1 hB.1, fun j => FG.mem_add (hA.2 j) (hB.2 j)⟩
  | sub a b iha ihb =>
      intro hdom st M st' h
      obtain ⟨hda, hdb⟩ := hdom
      simp only [evalPtDual] at h
      split at h
      · simp at h
      · next A st₁ heqA =>
        rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨B, st₂⟩, heB, hI⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
        have hA := iha hda st A st₁ heqA
        have hB := ihb hdb st₁ B st₂ heB
        exact ⟨FG.mem_sub hA.1 hB.1, fun j => FG.mem_sub (hA.2 j) (hB.2 j)⟩
  | mul a b iha ihb =>
      intro hdom st M st' h
      obtain ⟨hda, hdb⟩ := hdom
      simp only [evalPtDual] at h
      split at h
      · simp at h
      · next A st₁ heqA =>
        rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨B, st₂⟩, heB, hI⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hI
        have hA := iha hda st A st₁ heqA
        have hB := ihb hdb st₁ B st₂ heB
        exact ⟨FG.mem_mul hA.1 hB.1,
          fun j => FG.mem_add (FG.mem_mul (hA.2 j) hB.1) (FG.mem_mul hA.1 (hB.2 j))⟩
  | div a b out iha ihb =>
      intro hdom st M st' h
      obtain ⟨_, hda, hdb⟩ := hdom
      simp only [evalPtDual] at h
      split at h
      · simp at h
      · next A st₁ heqA =>
        split at h
        · simp at h
        · next B st₂ heqB =>
          split at h
          · simp at h
          · next q rc rest heqR =>
            split at h
            · simp at h
            · next R heqRecip =>
              obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
              have hA := iha hda st A st₁ heqA
              have hB := ihb hdb st₁ B st₂ heqB
              have hR := FG.mem_recip hB.1 heqRecip
              have hR2 := FG.mem_mul hR hR
              refine ⟨?_, fun j => ?_⟩
              · simp only [PtDual.Sound, IExpr.evalReal, div_eq_mul_inv]
                exact FG.mem_mul hA.1 hR
              · have h1 := FG.mem_mul (hA.2 j) hR
                have h4 := FG.mem_mul hA.1 (FG.mem_neg (FG.mem_mul (hB.2 j) hR2))
                have hsum := FG.mem_add h1 h4
                simp only [PtDual.Sound, gd]
                rw [show (gd a (ptOf box) j / b.evalReal (ptOf box)
                    - a.evalReal (ptOf box) * gd b (ptOf box) j
                      / (b.evalReal (ptOf box)) ^ 2)
                    = (gd a (ptOf box) j * (b.evalReal (ptOf box))⁻¹
                      + a.evalReal (ptOf box)
                        * -(gd b (ptOf box) j
                          * ((b.evalReal (ptOf box))⁻¹ * (b.evalReal (ptOf box))⁻¹))) from by
                  ring]
                exact hsum
  | sqrt e s₁ s₂ ih =>
      intro hdom st M st' h
      obtain ⟨_, ih'⟩ := hdom
      simp only [evalPtDual] at h
      split at h
      · simp at h
      · next A st₁ heqA =>
        split at h
        · simp at h
        · next slo shi qD rD rest heqCert =>
          split at h
          · simp at h
          · next V D heqS =>
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
            have hA := ih ih' st A st₁ heqA
            obtain ⟨hV, hD⟩ := FG.mem_sqrtC hS hA.1 heqS
            refine ⟨hV, fun j => ?_⟩
            simp only [gd]
            rw [show (gd e (ptOf box) j / (2 * Real.sqrt (e.evalReal (ptOf box))))
                = gd e (ptOf box) j * (1 / (2 * Real.sqrt (e.evalReal (ptOf box)))) from by
              ring]
            exact FG.mem_mul (hA.2 j) hD
  | trans k e N out ih =>
      intro hdom st M st' h
      obtain ⟨_, ih'⟩ := hdom
      rcases k with _ | _ | _ | _ | _
      · simp only [evalPtDual] at h
        split at h
        · simp at h
        · next A st₁ heqA =>
          split at h
          · simp at h
          · next V heqV =>
            split at h
            · simp at h
            · next W st'' heqF =>
              rw [Option.map_eq_some_iff] at heqF
              obtain ⟨W₀, hW, hWI⟩ := heqF
              obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hWI
              obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
              have hA := ih ih' st A st₁ heqA
              have hV := transFG_sound hA.1 heqV
              have hF := transFG_sound hA.1 hW
              simp only [transReal] at hF
              refine ⟨hV, fun j => ?_⟩
              simp only [gd, transDeriv]
              rw [mul_comm (Real.cos (e.evalReal (ptOf box))) (gd e (ptOf box) j)]
              exact FG.mem_mul (hA.2 j) hF
      · simp only [evalPtDual] at h
        split at h
        · simp at h
        · next A st₁ heqA =>
          split at h
          · simp at h
          · next V heqV =>
            split at h
            · simp at h
            · next T st'' heqF =>
              rw [Option.map_eq_some_iff] at heqF
              obtain ⟨T₀, hT, hTI⟩ := heqF
              obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hTI
              obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
              have hA := ih ih' st A st₁ heqA
              have hV := transFG_sound hA.1 heqV
              have hF := transFG_sound hA.1 hT
              simp only [transReal] at hF
              refine ⟨hV, fun j => ?_⟩
              simp only [gd, transDeriv]
              rw [mul_comm (-Real.sin (e.evalReal (ptOf box))) (gd e (ptOf box) j)]
              exact FG.mem_mul (hA.2 j) (FG.mem_neg hF)
      · simp only [evalPtDual] at h
        split at h
        · simp at h
        · next A st₁ heqA =>
          split at h
          · simp at h
          · next V heqV =>
            split at h
            · simp at h
            · next F st'' heqF =>
              obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
              have hA := ih ih' st A st₁ heqA
              have hV := transFG_sound hA.1 heqV
              have hone := mem_oneFG S
              have hx2 := FG.mem_mul hA.1 hA.1
              have hadd := FG.mem_add hone hx2
              have hFac := recipCert_mem hadd heqF
              have hFac2 : FG.mem S F (1 / (1 + (e.evalReal (ptOf box)) ^ 2)) := by
                rw [show (1 / (1 + (e.evalReal (ptOf box)) ^ 2))
                    = (1 + e.evalReal (ptOf box) * e.evalReal (ptOf box))⁻¹ from by ring]
                exact hFac
              refine ⟨hV, fun j => ?_⟩
              simp only [gd, transDeriv]
              rw [mul_comm (1 / (1 + (e.evalReal (ptOf box)) ^ 2)) (gd e (ptOf box) j)]
              exact FG.mem_mul (hA.2 j) hFac2
      · simp only [evalPtDual] at h
        split at h
        · simp at h
        · next A st₁ heqA =>
          split at h
          · simp at h
          · next V heqV =>
            split at h
            · simp at h
            · next F st'' heqF =>
              obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
              have hA := ih ih' st A st₁ heqA
              have hV := transFG_sound hA.1 heqV
              have hFac := recipCert_mem hA.1 heqF
              have hFac2 : FG.mem S F (1 / (e.evalReal (ptOf box))) := by
                rw [show (1 / (e.evalReal (ptOf box)))
                    = (e.evalReal (ptOf box))⁻¹ from by ring]
                exact hFac
              refine ⟨hV, fun j => ?_⟩
              simp only [gd, transDeriv]
              rw [mul_comm (1 / (e.evalReal (ptOf box))) (gd e (ptOf box) j)]
              exact FG.mem_mul (hA.2 j) hFac2
      · simp only [evalPtDual] at h
        split at h
        · simp at h
        · next A st₁ heqA =>
          split at h
          · simp at h
          · next V heqV =>
            split at h
            · simp at h
            · next F st'' heqF =>
              obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
              have hA := ih ih' st A st₁ heqA
              have hV := transFG_sound hA.1 heqV
              have hone := mem_oneFG S
              have hx2 := FG.mem_mul hA.1 hA.1
              have hadd := FG.mem_add hone hx2
              have hFac := recipCert_mem hadd heqF
              have hFac2 : FG.mem S F (1 / (1 + (e.evalReal (ptOf box)) ^ 2)) := by
                rw [show (1 / (1 + (e.evalReal (ptOf box)) ^ 2))
                    = (1 + e.evalReal (ptOf box) * e.evalReal (ptOf box))⁻¹ from by ring]
                exact hFac
              refine ⟨hV, fun j => ?_⟩
              simp only [gd, transDeriv]
              rw [mul_comm (1 / (1 + (e.evalReal (ptOf box)) ^ 2)) (gd e (ptOf box) j)]
              exact FG.mem_mul (hA.2 j) hFac2


/-! ### Final gate — the S1-closed leaf check

`checkPosPt_sound` (delivered by `tsk-opt-b-realize-w1`) carried three
rounding hypotheses (`hDual`, `hHW`, `hLin`).  All three are now discharged
from this file's fixed-grid layer:

- `hDual` ← `evalPtDual_sound` (S1, with the honest `PtDom` side condition);
- `hHW`   ← `FG.hwFG_spec` (grid-coarseness side condition, see ERRATA above);
- `hLin`  ← `FG.linTerm_spec` (unconditional).

The remaining assumptions are exactly the analytic interfaces: `CurvTab.Valid`
(S2, kept as a named `Prop` per the m2b workorder) plus the honest side
conditions `0 < P.scale` (sqrtC certificate semantics at `S = 0`), box
well-formedness, leaf half-width grid coarseness, and `PtDom e (ptOf box)`. -/

/-- The exact dyadic midpoint lies in the (well-formed) interval. -/
theorem mem_ptOf {n : ℕ} (box : Fin n → DInterval)
    (hwf : ∀ i, (box i).wf = true) : ∀ i, (box i).mem (ptOf box i) := by
  intro i
  have hl := DInterval.le_toReal_of_wf (hwf i)
  have h2 := DInterval.toReal_mid (box i)
  show (box i).lo.toReal ≤ (box i).mid.toReal ∧ (box i).mid.toReal ≤ (box i).hi.toReal
  constructor <;> linarith

/-- **`checkPosTMFG_sound`** — the Design-P point-dual leaf gate, S1-closed:
a passing `checkPosPt` with a valid curvature table gives positivity of `e`
over the leaf box. -/
theorem checkPosTMFG_sound {n : ℕ} (P : PtParams n) (e : IExpr n)
    (box : Fin n → DInterval)
    (hS : 0 < P.scale)
    (hwf : ∀ i, (box i).wf = true)
    (hgrid : ∀ i, ((box i).midRadius.r.e : ℤ) < -((P.scale : ℤ)))
    (hdom : PtDom e (ptOf box))
    (hM : CurvTab.Valid P.scale P.tab e box)
    (h : checkPosPt P e box = true) :
    ∀ ρ, (∀ i, (box i).mem (ρ i)) → 0 < e.evalReal ρ :=
  checkPosPt_sound P e box hM
    (fun M st hE =>
      evalPtDual_sound P.scale box hS (mem_ptOf box hwf) e hdom
        ⟨P.sqrtCerts, P.rcCerts, P.guardCerts⟩ M st hE)
    (fun i => FG.hwFG_spec P.scale box hgrid i)
    (fun M => FG.linTerm_spec P.scale M (hwFG P.scale box))
    h

end Kepler.Interval
