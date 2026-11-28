/-
Kepler.Nli.Kernels.Ztg.Trio.ZTGTrioConcave — lane `ztg-joint6-trio-w2`: the
**conditional** slice-concavity / mono-up bridges of the ZTG trio.

Each theorem below turns a *pointwise sign obligation*

* `ztgDTrioSecond_yi ≤ 0` on an open piece (`y1`, `y3`: two pieces each, kink at
  `2.52`; `y5`, `y6`: one piece `[2, 2·hminus]`), or
* `0 ≤ ztgDTrioFirst_yi` on `(2, 2·hminus)` (`y2`, `y4`, mono-up)

into exactly one hypothesis of `ZTGTrioBank.ztg_main_1000_pos_of_slice`.  The
analytic identity layer is `ZTGTrioSecond` (`HasDerivAt` / `HasDerivAt2` /
continuity of the slices); this module only assembles
`ztg_concaveOn_of_hasDerivAt2_open` (`ZTGJoint0000Concave`) resp.
`monotoneOn_of_hasDerivWithinAt_nonneg`.

**The eight sign obligations are not proved here** (see `DELIVERY.md` /
`Evidence.md` of lane `ztg-joint6-trio-w2`: the closed forms are
`ztgDTrioSecond_y*` / `ztgDTrioFirst_y*`, the measured margins are
`-0.118 ... -0.171` (f'') and `+0.0180 / +0.0305` (f'), and naive interval
arithmetic is 20-30x off - a Bernstein/monotonicity certificate kit is
required).

No `sorry`/`axiom`/`native_decide`; audited at the tail.
-/
import Kepler.Nli.Kernels.Ztg.Trio.ZTGTrioBank
import Kepler.Nli.Kernels.Ztg.ZTGJoint0000Concave

set_option maxHeartbeats 8000000

namespace Kepler.Text

open Kepler.NliBanksZTGIJCF4Route

/-! ## 0. `lmfun` derivative helpers on the two branches -/

theorem ztgTrio_lmfun_deriv_lt {t : ℝ} (ht : t < 2.52) :
    HasDerivAt lmfun (-1 / (h0 - 1)) (t / 2) := by
  apply g4d_lmfun_hasDerivAt_of_lt
  rw [show h0 = 1.26 from rfl]
  linarith

theorem ztgTrio_lmfun_deriv_gt {t : ℝ} (ht : 2.52 < t) :
    HasDerivAt lmfun 0 (t / 2) := by
  apply g4d_lmfun_hasDerivAt_of_gt
  rw [show h0 = 1.26 from rfl]
  linarith

/-! ## 1. Box conversion helpers -/

theorem ztgTrio_box_of_mem {y : Fin 6 → ℝ}
    (hy : ∀ j, y j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) :
    ztgBox 1 0 0 0 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have h3 := hy 3
  have h4 := hy 4
  have h5 := hy 5
  simp only [ztgTrioLo, ztgTrioHi, Set.mem_Icc] at h0 h1 h2 h3 h4 h5
  refine ⟨h0.1, h0.2, h1.1, h1.2, ?_, ?_, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2⟩
  · simpa [bank_ZTGIJCF4lo] using h2.1
  · simpa [bank_ZTGIJCF4hi] using h2.2

theorem ztgTrio_box_update {x : Fin 6 → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) (i : Fin 6)
    {t : ℝ} (ht : t ∈ Set.Icc (ztgTrioLo i) (ztgTrioHi i)) :
    ztgBox 1 0 0 0 ((Function.update x i t) 0) ((Function.update x i t) 1)
      ((Function.update x i t) 2) ((Function.update x i t) 3)
      ((Function.update x i t) 4) ((Function.update x i t) 5) := by
  apply ztgTrio_box_of_mem
  intro j
  by_cases hji : j = i
  · subst j
    simpa using ht
  · rw [Function.update_apply, if_neg hji]
    exact hx j

theorem ztgTrio_box_slice_1 {x : Fin 6 → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) {t : ℝ}
    (ht : t ∈ Set.Icc (ztgTrioLo 0) (ztgTrioHi 0)) :
    ztgBox 1 0 0 0 t (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have h := ztgTrio_box_update hx 0 ht
  simpa [Function.update] using h

theorem ztgTrio_box_slice_2 {x : Fin 6 → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) {t : ℝ}
    (ht : t ∈ Set.Icc (ztgTrioLo 1) (ztgTrioHi 1)) :
    ztgBox 1 0 0 0 (x 0) t (x 2) (x 3) (x 4) (x 5) := by
  have h := ztgTrio_box_update hx 1 ht
  simpa [Function.update] using h

theorem ztgTrio_box_slice_3 {x : Fin 6 → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) {t : ℝ}
    (ht : t ∈ Set.Icc (ztgTrioLo 2) (ztgTrioHi 2)) :
    ztgBox 1 0 0 0 (x 0) (x 1) t (x 3) (x 4) (x 5) := by
  have h := ztgTrio_box_update hx 2 ht
  simpa [Function.update] using h

theorem ztgTrio_box_slice_4 {x : Fin 6 → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) {t : ℝ}
    (ht : t ∈ Set.Icc (ztgTrioLo 3) (ztgTrioHi 3)) :
    ztgBox 1 0 0 0 (x 0) (x 1) (x 2) t (x 4) (x 5) := by
  have h := ztgTrio_box_update hx 3 ht
  simpa [Function.update] using h

theorem ztgTrio_box_slice_5 {x : Fin 6 → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) {t : ℝ}
    (ht : t ∈ Set.Icc (ztgTrioLo 4) (ztgTrioHi 4)) :
    ztgBox 1 0 0 0 (x 0) (x 1) (x 2) (x 3) t (x 5) := by
  have h := ztgTrio_box_update hx 4 ht
  simpa [Function.update] using h

theorem ztgTrio_box_slice_6 {x : Fin 6 → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) {t : ℝ}
    (ht : t ∈ Set.Icc (ztgTrioLo 5) (ztgTrioHi 5)) :
    ztgBox 1 0 0 0 (x 0) (x 1) (x 2) (x 3) (x 4) t := by
  have h := ztgTrio_box_update hx 5 ht
  simpa [Function.update] using h

/-! ## 2. Concavity bridges (six pieces) -/

/-- `y1` slice concave on `[2 * hminus, 2.52]` (`L = -1 / (h0 - 1)`). -/
theorem ztgTrio_concave_y1_left_of_nonpos
    (hsign : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
      y1 ∈ Set.Ioo (2 * hminus) (2.52) →
        ztgDTrioSecond_y1 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) ≤ 0) :
    ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2 * hminus) (2.52))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 0 t)) := by
  intro x hx
  have hdirect : ConcaveOn ℝ (Set.Icc (2 * hminus) (2.52))
      (fun t => ztgMain 1 0 0 0 t (x 1) (x 2) (x 3) (x 4) (x 5)) := by
    apply ztg_concaveOn_of_hasDerivAt2_open
      (f' := fun t => ztgDTrioFirst_y1 t (x 1) (x 2) (x 3) (x 4) (x 5) (-1 / (h0 - 1)))
      (f'' := fun t => ztgDTrioSecond_y1 t (x 1) (x 2) (x 3) (x 4) (x 5) (-1 / (h0 - 1)))
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 0) (ztgTrioHi 0) := by
        have h := ht
        simp only [Set.mem_Icc] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact h.1
        · show t ≤ (2 * hplus)
          exact h.2.trans ztg_kink_le_two_hplus
      have hy := ztgTrio_box_slice_1 hx htfull
      exact ztg_mainTrio_continuousAt_y1 hy
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 0) (ztgTrioHi 0) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact h.1.le
        · show t ≤ (2 * hplus)
          exact h.2.le.trans ztg_kink_le_two_hplus
      have hy := ztgTrio_box_slice_1 hx htfull
      have hf : HasDerivAt lmfun (-1 / (h0 - 1)) (t / 2) :=
        ztgTrio_lmfun_deriv_lt (by linarith [ht.2, ztg_two_hminus_le_kink])
      exact ztg_mainTrio_hasDerivAt_y1 hy hf
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 0) (ztgTrioHi 0) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact h.1.le
        · show t ≤ (2 * hplus)
          exact h.2.le.trans ztg_kink_le_two_hplus
      have hy := ztgTrio_box_slice_1 hx htfull
      have hf : HasDerivAt lmfun (-1 / (h0 - 1)) (t / 2) :=
        ztgTrio_lmfun_deriv_lt (by linarith [ht.2, ztg_two_hminus_le_kink])
      exact ztg_mainTrio_hasDerivAt2_y1 hy hf
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 0) (ztgTrioHi 0) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact h.1.le
        · show t ≤ (2 * hplus)
          exact h.2.le.trans ztg_kink_le_two_hplus
      have hy := ztgTrio_box_slice_1 hx htfull
      exact hsign _ _ _ _ _ _ hy ht
  rw [show (fun t => ztg_main_fun 1 0 0 0 (Function.update x 0 t)) =
      fun t => ztgMain 1 0 0 0 t (x 1) (x 2) (x 3) (x 4) (x 5) from by
    funext s; simp [ztg_main_fun, Function.update]]
  exact hdirect

/-- `y1` slice concave on `[2.52, 2 * hplus]` (`L = 0`). -/
theorem ztgTrio_concave_y1_right_of_nonpos
    (hsign : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
      y1 ∈ Set.Ioo (2.52) (2 * hplus) →
        ztgDTrioSecond_y1 y1 y2 y3 y4 y5 y6 (0) ≤ 0) :
    ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2.52) (2 * hplus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 0 t)) := by
  intro x hx
  have hdirect : ConcaveOn ℝ (Set.Icc (2.52) (2 * hplus))
      (fun t => ztgMain 1 0 0 0 t (x 1) (x 2) (x 3) (x 4) (x 5)) := by
    apply ztg_concaveOn_of_hasDerivAt2_open
      (f' := fun t => ztgDTrioFirst_y1 t (x 1) (x 2) (x 3) (x 4) (x 5) (0))
      (f'' := fun t => ztgDTrioSecond_y1 t (x 1) (x 2) (x 3) (x 4) (x 5) (0))
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 0) (ztgTrioHi 0) := by
        have h := ht
        simp only [Set.mem_Icc] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact (ztg_two_hminus_le_kink.trans h.1)
        · show t ≤ (2 * hplus)
          exact h.2
      have hy := ztgTrio_box_slice_1 hx htfull
      exact ztg_mainTrio_continuousAt_y1 hy
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 0) (ztgTrioHi 0) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact (ztg_two_hminus_le_kink.trans h.1.le)
        · show t ≤ (2 * hplus)
          exact h.2.le
      have hy := ztgTrio_box_slice_1 hx htfull
      have hf : HasDerivAt lmfun 0 (t / 2) :=
        ztgTrio_lmfun_deriv_gt (by linarith [ht.1])
      exact ztg_mainTrio_hasDerivAt_y1 hy hf
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 0) (ztgTrioHi 0) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact (ztg_two_hminus_le_kink.trans h.1.le)
        · show t ≤ (2 * hplus)
          exact h.2.le
      have hy := ztgTrio_box_slice_1 hx htfull
      have hf : HasDerivAt lmfun 0 (t / 2) :=
        ztgTrio_lmfun_deriv_gt (by linarith [ht.1])
      exact ztg_mainTrio_hasDerivAt2_y1 hy hf
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 0) (ztgTrioHi 0) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact (ztg_two_hminus_le_kink.trans h.1.le)
        · show t ≤ (2 * hplus)
          exact h.2.le
      have hy := ztgTrio_box_slice_1 hx htfull
      exact hsign _ _ _ _ _ _ hy ht
  rw [show (fun t => ztg_main_fun 1 0 0 0 (Function.update x 0 t)) =
      fun t => ztgMain 1 0 0 0 t (x 1) (x 2) (x 3) (x 4) (x 5) from by
    funext s; simp [ztg_main_fun, Function.update]]
  exact hdirect

/-- `y3` slice concave on `[2 * hminus, 2.52]` (`L = -1 / (h0 - 1)`). -/
theorem ztgTrio_concave_y3_left_of_nonpos
    (hsign : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
      y3 ∈ Set.Ioo (2 * hminus) (2.52) →
        ztgDTrioSecond_y3 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) ≤ 0) :
    ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2 * hminus) (2.52))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 2 t)) := by
  intro x hx
  have hdirect : ConcaveOn ℝ (Set.Icc (2 * hminus) (2.52))
      (fun t => ztgMain 1 0 0 0 (x 0) (x 1) t (x 3) (x 4) (x 5)) := by
    apply ztg_concaveOn_of_hasDerivAt2_open
      (f' := fun t => ztgDTrioFirst_y3 (x 0) (x 1) t (x 3) (x 4) (x 5) (-1 / (h0 - 1)))
      (f'' := fun t => ztgDTrioSecond_y3 (x 0) (x 1) t (x 3) (x 4) (x 5) (-1 / (h0 - 1)))
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 2) (ztgTrioHi 2) := by
        have h := ht
        simp only [Set.mem_Icc] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact h.1
        · show t ≤ (Real.sqrt 8)
          exact h.2.trans ztg_kink_le_sqrt8
      have hy := ztgTrio_box_slice_3 hx htfull
      exact ztg_mainTrio_continuousAt_y3 hy
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 2) (ztgTrioHi 2) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact h.1.le
        · show t ≤ (Real.sqrt 8)
          exact h.2.le.trans ztg_kink_le_sqrt8
      have hy := ztgTrio_box_slice_3 hx htfull
      have hf : HasDerivAt lmfun (-1 / (h0 - 1)) (t / 2) :=
        ztgTrio_lmfun_deriv_lt (by linarith [ht.2, ztg_two_hminus_le_kink])
      exact ztg_mainTrio_hasDerivAt_y3 hy hf
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 2) (ztgTrioHi 2) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact h.1.le
        · show t ≤ (Real.sqrt 8)
          exact h.2.le.trans ztg_kink_le_sqrt8
      have hy := ztgTrio_box_slice_3 hx htfull
      have hf : HasDerivAt lmfun (-1 / (h0 - 1)) (t / 2) :=
        ztgTrio_lmfun_deriv_lt (by linarith [ht.2, ztg_two_hminus_le_kink])
      exact ztg_mainTrio_hasDerivAt2_y3 hy hf
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 2) (ztgTrioHi 2) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact h.1.le
        · show t ≤ (Real.sqrt 8)
          exact h.2.le.trans ztg_kink_le_sqrt8
      have hy := ztgTrio_box_slice_3 hx htfull
      exact hsign _ _ _ _ _ _ hy ht
  rw [show (fun t => ztg_main_fun 1 0 0 0 (Function.update x 2 t)) =
      fun t => ztgMain 1 0 0 0 (x 0) (x 1) t (x 3) (x 4) (x 5) from by
    funext s; simp [ztg_main_fun, Function.update]]
  exact hdirect

/-- `y3` slice concave on `[2.52, Real.sqrt 8]` (`L = 0`). -/
theorem ztgTrio_concave_y3_right_of_nonpos
    (hsign : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
      y3 ∈ Set.Ioo (2.52) (Real.sqrt 8) →
        ztgDTrioSecond_y3 y1 y2 y3 y4 y5 y6 (0) ≤ 0) :
    ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2.52) (Real.sqrt 8))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 2 t)) := by
  intro x hx
  have hdirect : ConcaveOn ℝ (Set.Icc (2.52) (Real.sqrt 8))
      (fun t => ztgMain 1 0 0 0 (x 0) (x 1) t (x 3) (x 4) (x 5)) := by
    apply ztg_concaveOn_of_hasDerivAt2_open
      (f' := fun t => ztgDTrioFirst_y3 (x 0) (x 1) t (x 3) (x 4) (x 5) (0))
      (f'' := fun t => ztgDTrioSecond_y3 (x 0) (x 1) t (x 3) (x 4) (x 5) (0))
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 2) (ztgTrioHi 2) := by
        have h := ht
        simp only [Set.mem_Icc] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact (ztg_two_hminus_le_kink.trans h.1)
        · show t ≤ (Real.sqrt 8)
          exact h.2
      have hy := ztgTrio_box_slice_3 hx htfull
      exact ztg_mainTrio_continuousAt_y3 hy
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 2) (ztgTrioHi 2) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact (ztg_two_hminus_le_kink.trans h.1.le)
        · show t ≤ (Real.sqrt 8)
          exact h.2.le
      have hy := ztgTrio_box_slice_3 hx htfull
      have hf : HasDerivAt lmfun 0 (t / 2) :=
        ztgTrio_lmfun_deriv_gt (by linarith [ht.1])
      exact ztg_mainTrio_hasDerivAt_y3 hy hf
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 2) (ztgTrioHi 2) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact (ztg_two_hminus_le_kink.trans h.1.le)
        · show t ≤ (Real.sqrt 8)
          exact h.2.le
      have hy := ztgTrio_box_slice_3 hx htfull
      have hf : HasDerivAt lmfun 0 (t / 2) :=
        ztgTrio_lmfun_deriv_gt (by linarith [ht.1])
      exact ztg_mainTrio_hasDerivAt2_y3 hy hf
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 2) (ztgTrioHi 2) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2 * hminus) ≤ t
          exact (ztg_two_hminus_le_kink.trans h.1.le)
        · show t ≤ (Real.sqrt 8)
          exact h.2.le
      have hy := ztgTrio_box_slice_3 hx htfull
      exact hsign _ _ _ _ _ _ hy ht
  rw [show (fun t => ztg_main_fun 1 0 0 0 (Function.update x 2 t)) =
      fun t => ztgMain 1 0 0 0 (x 0) (x 1) t (x 3) (x 4) (x 5) from by
    funext s; simp [ztg_main_fun, Function.update]]
  exact hdirect

/-- `y5` slice concave on `[2, 2 * hminus]` (`L = -1 / (h0 - 1)`). -/
theorem ztgTrio_concave_y5_whole_of_nonpos
    (hsign : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
      y5 ∈ Set.Ioo (2) (2 * hminus) →
        ztgDTrioSecond_y5 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) ≤ 0) :
    ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2) (2 * hminus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 4 t)) := by
  intro x hx
  have hdirect : ConcaveOn ℝ (Set.Icc (2) (2 * hminus))
      (fun t => ztgMain 1 0 0 0 (x 0) (x 1) (x 2) (x 3) t (x 5)) := by
    apply ztg_concaveOn_of_hasDerivAt2_open
      (f' := fun t => ztgDTrioFirst_y5 (x 0) (x 1) (x 2) (x 3) t (x 5) (-1 / (h0 - 1)))
      (f'' := fun t => ztgDTrioSecond_y5 (x 0) (x 1) (x 2) (x 3) t (x 5) (-1 / (h0 - 1)))
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 4) (ztgTrioHi 4) := by
        have h := ht
        simp only [Set.mem_Icc] at h
        refine ⟨?_, ?_⟩
        · show (2) ≤ t
          exact h.1
        · show t ≤ (2 * hminus)
          exact h.2
      have hy := ztgTrio_box_slice_5 hx htfull
      exact ztg_mainTrio_continuousAt_y5 hy
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 4) (ztgTrioHi 4) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2) ≤ t
          exact h.1.le
        · show t ≤ (2 * hminus)
          exact h.2.le
      have hy := ztgTrio_box_slice_5 hx htfull
      have hf : HasDerivAt lmfun (-1 / (h0 - 1)) (t / 2) :=
        ztgTrio_lmfun_deriv_lt (by linarith [ht.2, ztg_two_hminus_le_kink])
      exact ztg_mainTrio_hasDerivAt_y5 hy hf
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 4) (ztgTrioHi 4) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2) ≤ t
          exact h.1.le
        · show t ≤ (2 * hminus)
          exact h.2.le
      have hy := ztgTrio_box_slice_5 hx htfull
      have hf : HasDerivAt lmfun (-1 / (h0 - 1)) (t / 2) :=
        ztgTrio_lmfun_deriv_lt (by linarith [ht.2, ztg_two_hminus_le_kink])
      exact ztg_mainTrio_hasDerivAt2_y5 hy hf
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 4) (ztgTrioHi 4) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2) ≤ t
          exact h.1.le
        · show t ≤ (2 * hminus)
          exact h.2.le
      have hy := ztgTrio_box_slice_5 hx htfull
      exact hsign _ _ _ _ _ _ hy ht
  rw [show (fun t => ztg_main_fun 1 0 0 0 (Function.update x 4 t)) =
      fun t => ztgMain 1 0 0 0 (x 0) (x 1) (x 2) (x 3) t (x 5) from by
    funext s; simp [ztg_main_fun, Function.update]]
  exact hdirect

/-- `y6` slice concave on `[2, 2 * hminus]` (`L = -1 / (h0 - 1)`). -/
theorem ztgTrio_concave_y6_whole_of_nonpos
    (hsign : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
      y6 ∈ Set.Ioo (2) (2 * hminus) →
        ztgDTrioSecond_y6 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) ≤ 0) :
    ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2) (2 * hminus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 5 t)) := by
  intro x hx
  have hdirect : ConcaveOn ℝ (Set.Icc (2) (2 * hminus))
      (fun t => ztgMain 1 0 0 0 (x 0) (x 1) (x 2) (x 3) (x 4) t) := by
    apply ztg_concaveOn_of_hasDerivAt2_open
      (f' := fun t => ztgDTrioFirst_y6 (x 0) (x 1) (x 2) (x 3) (x 4) t (-1 / (h0 - 1)))
      (f'' := fun t => ztgDTrioSecond_y6 (x 0) (x 1) (x 2) (x 3) (x 4) t (-1 / (h0 - 1)))
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 5) (ztgTrioHi 5) := by
        have h := ht
        simp only [Set.mem_Icc] at h
        refine ⟨?_, ?_⟩
        · show (2) ≤ t
          exact h.1
        · show t ≤ (2 * hminus)
          exact h.2
      have hy := ztgTrio_box_slice_6 hx htfull
      exact ztg_mainTrio_continuousAt_y6 hy
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 5) (ztgTrioHi 5) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2) ≤ t
          exact h.1.le
        · show t ≤ (2 * hminus)
          exact h.2.le
      have hy := ztgTrio_box_slice_6 hx htfull
      have hf : HasDerivAt lmfun (-1 / (h0 - 1)) (t / 2) :=
        ztgTrio_lmfun_deriv_lt (by linarith [ht.2, ztg_two_hminus_le_kink])
      exact ztg_mainTrio_hasDerivAt_y6 hy hf
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 5) (ztgTrioHi 5) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2) ≤ t
          exact h.1.le
        · show t ≤ (2 * hminus)
          exact h.2.le
      have hy := ztgTrio_box_slice_6 hx htfull
      have hf : HasDerivAt lmfun (-1 / (h0 - 1)) (t / 2) :=
        ztgTrio_lmfun_deriv_lt (by linarith [ht.2, ztg_two_hminus_le_kink])
      exact ztg_mainTrio_hasDerivAt2_y6 hy hf
    · intro t ht
      have htfull : t ∈ Set.Icc (ztgTrioLo 5) (ztgTrioHi 5) := by
        have h := ht
        simp only [Set.mem_Ioo] at h
        refine ⟨?_, ?_⟩
        · show (2) ≤ t
          exact h.1.le
        · show t ≤ (2 * hminus)
          exact h.2.le
      have hy := ztgTrio_box_slice_6 hx htfull
      exact hsign _ _ _ _ _ _ hy ht
  rw [show (fun t => ztg_main_fun 1 0 0 0 (Function.update x 5 t)) =
      fun t => ztgMain 1 0 0 0 (x 0) (x 1) (x 2) (x 3) (x 4) t from by
    funext s; simp [ztg_main_fun, Function.update]]
  exact hdirect

/-! ## 3. Mono-up bridges (two pieces) -/

/-- `y2` mono-up on `[2, 2·hminus]` (the value form the slice kit consumes). -/
theorem ztgTrio_mono_y2_of_nonneg
    (hsign : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
      y2 ∈ Set.Ioo (2 : ℝ) (2 * hminus) →
        0 ≤ ztgDTrioFirst_y2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))) :
    ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ∀ t ∈ Set.Icc (2 : ℝ) (2 * hminus),
        ztg_main_fun 1 0 0 0 (Function.update x 1 2) ≤
          ztg_main_fun 1 0 0 0 (Function.update x 1 t) := by
  intro x hx t ht
  have hmono : MonotoneOn (fun s => ztg_main_fun 1 0 0 0 (Function.update x 1 s))
      (Set.Icc (2 : ℝ) (2 * hminus)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => ztgDTrioFirst_y2 (x 0) s (x 2) (x 3) (x 4) (x 5) (-1 / (h0 - 1))) (convex_Icc _ _) ?_ ?_ ?_
    · intro s hs
      have hs' : s ∈ Set.Icc (ztgTrioLo 1) (ztgTrioHi 1) := by
        have h := hs
        simp only [ztgTrioLo, ztgTrioHi, Set.mem_Icc] at h ⊢
        simpa using h
      have hy := ztgTrio_box_slice_2 hx hs'
      exact (ztg_mainTrio_continuousAt_y2 hy).continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc (ztgTrioLo 1) (ztgTrioHi 1) := by
        have h := hs
        simp only [ztgTrioLo, ztgTrioHi, Set.mem_Icc] at h ⊢
        exact ⟨h.1.le, h.2.le⟩
      have hy := ztgTrio_box_slice_2 hx hs'
      have hf : HasDerivAt lmfun (-1 / (h0 - 1)) (s / 2) :=
        ztgTrio_lmfun_deriv_lt (by linarith [hs.2, ztg_two_hminus_le_kink])
      exact (ztg_mainTrio_hasDerivAt_y2 hy hf).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc (ztgTrioLo 1) (ztgTrioHi 1) := by
        have h := hs
        simp only [ztgTrioLo, ztgTrioHi, Set.mem_Icc] at h ⊢
        exact ⟨h.1.le, h.2.le⟩
      have hy := ztgTrio_box_slice_2 hx hs'
      exact hsign _ _ _ _ _ _ hy hs
  have h2mem : (2 : ℝ) ∈ Set.Icc (2 : ℝ) (2 * hminus) :=
    ⟨le_rfl, Kepler.NliBanksZTGIJCF4Route.two_le_two_hminus⟩
  exact hmono h2mem ht ht.1

/-- `y4` mono-up on `[2, 2·hminus]` (the value form the slice kit consumes). -/
theorem ztgTrio_mono_y4_of_nonneg
    (hsign : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
      y4 ∈ Set.Ioo (2 : ℝ) (2 * hminus) →
        0 ≤ ztgDTrioFirst_y4 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))) :
    ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ∀ t ∈ Set.Icc (2 : ℝ) (2 * hminus),
        ztg_main_fun 1 0 0 0 (Function.update x 3 2) ≤
          ztg_main_fun 1 0 0 0 (Function.update x 3 t) := by
  intro x hx t ht
  have hmono : MonotoneOn (fun s => ztg_main_fun 1 0 0 0 (Function.update x 3 s))
      (Set.Icc (2 : ℝ) (2 * hminus)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => ztgDTrioFirst_y4 (x 0) (x 1) (x 2) s (x 4) (x 5) (-1 / (h0 - 1))) (convex_Icc _ _) ?_ ?_ ?_
    · intro s hs
      have hs' : s ∈ Set.Icc (ztgTrioLo 3) (ztgTrioHi 3) := by
        have h := hs
        simp only [ztgTrioLo, ztgTrioHi, Set.mem_Icc] at h ⊢
        simpa using h
      have hy := ztgTrio_box_slice_4 hx hs'
      exact (ztg_mainTrio_continuousAt_y4 hy).continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc (ztgTrioLo 3) (ztgTrioHi 3) := by
        have h := hs
        simp only [ztgTrioLo, ztgTrioHi, Set.mem_Icc] at h ⊢
        exact ⟨h.1.le, h.2.le⟩
      have hy := ztgTrio_box_slice_4 hx hs'
      have hf : HasDerivAt lmfun (-1 / (h0 - 1)) (s / 2) :=
        ztgTrio_lmfun_deriv_lt (by linarith [hs.2, ztg_two_hminus_le_kink])
      exact (ztg_mainTrio_hasDerivAt_y4 hy hf).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc (ztgTrioLo 3) (ztgTrioHi 3) := by
        have h := hs
        simp only [ztgTrioLo, ztgTrioHi, Set.mem_Icc] at h ⊢
        exact ⟨h.1.le, h.2.le⟩
      have hy := ztgTrio_box_slice_4 hx hs'
      exact hsign _ _ _ _ _ _ hy hs
  have h2mem : (2 : ℝ) ∈ Set.Icc (2 : ℝ) (2 * hminus) :=
    ⟨le_rfl, Kepler.NliBanksZTGIJCF4Route.two_le_two_hminus⟩
  exact hmono h2mem ht ht.1

/-! ## 4. The bundled sign obligation and the three debt-level closures -/

/-- **The eight residual sign obligations of the trio** (all that is left of
the three `bank_ZTGIJCF4` debts once the analysis is in place).

Each field is a *pointwise* inequality on the `1_0_0_0` box; the six `Second`
fields are `f'' <= 0` on one kink piece (concavity), the two `mono` fields are
`f' >= 0` on `(2, 2*hminus)` (mono-up).  Proving this structure closes all
three debts. -/
structure ZtgTrioSigns : Prop where
  /-- `y1` in `(2hm, 2.52)`: `f'' <= 0`. -/
  y1left : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y1 ∈ Set.Ioo (2 * hminus) 2.52 → ztgDTrioSecond_y1 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) ≤ 0
  /-- `y1` in `(2.52, 2*hplus)`: `f'' <= 0`. -/
  y1right : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y1 ∈ Set.Ioo 2.52 (2 * hplus) → ztgDTrioSecond_y1 y1 y2 y3 y4 y5 y6 0 ≤ 0
  /-- `y2` in `(2, 2hm)`: `f' >= 0` (mono-up). -/
  y2mono : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y2 ∈ Set.Ioo (2 : ℝ) (2 * hminus) → 0 ≤ ztgDTrioFirst_y2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))
  /-- `y3` in `(2hm, 2.52)`: `f'' <= 0`. -/
  y3left : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y3 ∈ Set.Ioo (2 * hminus) 2.52 → ztgDTrioSecond_y3 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) ≤ 0
  /-- `y3` in `(2.52, sqrt 8)`: `f'' <= 0`. -/
  y3right : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y3 ∈ Set.Ioo 2.52 (Real.sqrt 8) → ztgDTrioSecond_y3 y1 y2 y3 y4 y5 y6 0 ≤ 0
  /-- `y4` in `(2, 2hm)`: `f' >= 0` (mono-up). -/
  y4mono : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y4 ∈ Set.Ioo (2 : ℝ) (2 * hminus) → 0 ≤ ztgDTrioFirst_y4 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))
  /-- `y5` in `(2, 2hm)`: `f'' <= 0`. -/
  y5whole : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y5 ∈ Set.Ioo (2 : ℝ) (2 * hminus) → ztgDTrioSecond_y5 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) ≤ 0
  /-- `y6` in `(2, 2hm)`: `f'' <= 0`. -/
  y6whole : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y6 ∈ Set.Ioo (2 : ℝ) (2 * hminus) → ztgDTrioSecond_y6 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) ≤ 0

/-- The eight sign obligations give the `1_0_0_0` main positivity. -/
theorem ztg_main_1000_pos_of_signs (S : ZtgTrioSigns) :
    ∀ y1 y2 y3 y4 y5 y6, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
      0 < ztgMain 1 0 0 0 y1 y2 y3 y4 y5 y6 :=
  ztg_main_1000_pos_of_slice
    (ztgTrio_concave_y1_left_of_nonpos S.y1left)
    (ztgTrio_concave_y1_right_of_nonpos S.y1right)
    (ztgTrio_mono_y2_of_nonneg S.y2mono)
    (ztgTrio_concave_y3_left_of_nonpos S.y3left)
    (ztgTrio_concave_y3_right_of_nonpos S.y3right)
    (ztgTrio_mono_y4_of_nonneg S.y4mono)
    (ztgTrio_concave_y5_whole_of_nonpos S.y5whole)
    (ztgTrio_concave_y6_whole_of_nonpos S.y6whole)

/-- **`1_0_0_0` debt**, conditional on the eight sign obligations. -/
theorem nliRestZTGIJCF4_1_0_0_0_of_signs (S : ZtgTrioSigns) :
    bank_ZTGIJCF4_1_0_0_0 :=
  ztg_of_main 1 0 0 0 (ztg_main_1000_pos_of_signs S)

/-- **`0_0_1_0` debt**, conditional on the eight sign obligations (`s26`). -/
theorem nliRestZTGIJCF4_0_0_1_0_of_signs (S : ZtgTrioSigns) :
    bank_ZTGIJCF4_0_0_1_0 :=
  ztg_of_main 0 0 1 0 (ztg_main_0010_of_1000 (ztg_main_1000_pos_of_signs S))

/-- **`0_0_0_1` debt**, conditional on the eight sign obligations (`psi`). -/
theorem nliRestZTGIJCF4_0_0_0_1_of_signs (S : ZtgTrioSigns) :
    bank_ZTGIJCF4_0_0_0_1 :=
  ztg_of_main 0 0 0 1 (ztg_main_0001_of_1000 (ztg_main_1000_pos_of_signs S))

/-! ## 5. Axiom audit -/

#print axioms ztgTrio_lmfun_deriv_lt
#print axioms ztgTrio_lmfun_deriv_gt
#print axioms ztgTrio_box_of_mem
#print axioms ztgTrio_box_update
#print axioms ztgTrio_box_slice_1
#print axioms ztgTrio_box_slice_2
#print axioms ztgTrio_box_slice_3
#print axioms ztgTrio_box_slice_4
#print axioms ztgTrio_box_slice_5
#print axioms ztgTrio_box_slice_6
#print axioms ztgTrio_concave_y1_left_of_nonpos
#print axioms ztgTrio_concave_y1_right_of_nonpos
#print axioms ztgTrio_concave_y3_left_of_nonpos
#print axioms ztgTrio_concave_y3_right_of_nonpos
#print axioms ztgTrio_concave_y5_whole_of_nonpos
#print axioms ztgTrio_concave_y6_whole_of_nonpos
#print axioms ztgTrio_mono_y2_of_nonneg
#print axioms ztgTrio_mono_y4_of_nonneg
#print axioms ztg_main_1000_pos_of_signs
#print axioms nliRestZTGIJCF4_1_0_0_0_of_signs
#print axioms nliRestZTGIJCF4_0_0_1_0_of_signs
#print axioms nliRestZTGIJCF4_0_0_0_1_of_signs

end Kepler.Text
