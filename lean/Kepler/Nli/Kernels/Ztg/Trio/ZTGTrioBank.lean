/-
Kepler.Text.ZTGTrioBank — lane `ztg-joint6-trio-w2`, D1: the trio bank assembly.

The `ZTGIJCF4 1 0 0 0` debt's box (`ztgBox 1 0 0 0`) has the slot hull

  y1 ∈ [2·hminus, 2·hplus], y2 ∈ [2, 2·hminus], y3 ∈ [2·hminus, √8],
  y4, y5, y6 ∈ [2, 2·hminus],

so the slice alphabet is `y1 ∈ {2hm, 2.52, 2hp}`, `y3 ∈ {2hm, 2.52, √8}`,
`y5, y6 ∈ {2, 2hm}` and `y2 = y4 = 2` (mono-up collapse) — the 36 corners of
`ZTGTrioCorners` (`ztgcTrio_c0 … c35`).

This module is the exact analogue of `ZTGJoint0000Bank.ztg_main_0000_pos_of_concave`
for the trio: `ztg_main_pos_of_slice_corners` (`ZTGJointKit`) turns the eight
per-slice certificates plus the 36 corner values into `0 < ztgMain 1 0 0 0` on
the whole box.  The **eight slice certificates are hypotheses here** (`h0l`,
`h0r`, `h1`, `h2l`, `h2r`, `h3`, `h4`, `h5`): they are the pointwise curvature
/ mono obligations (`ztgDTrioSecond_yi ≤ 0` on the open pieces and
`ztgDTrioFirst_y2/y4 ≥ 0`), which are *not* proved in this lane (see
`DELIVERY.md` of `ztg-joint6-trio-w2`).  No statement is weakened: the eight
hypotheses are exactly the per-slice statements the slice kit consumes.

The two transports (`0_0_1_0` / `0_0_0_1`) are instantiated from the landed
`ZTGTrioSym` reductions.

No `sorry`/`axiom`/`native_decide`; audited at the tail.
-/
import Kepler.Nli.Kernels.Ztg.Trio.ZTGTrioSecond
import Kepler.Nli.Kernels.Ztg.Trio.ZTGTrioCorners
import Kepler.Nli.Kernels.Ztg.Trio.ZTGTrioSym

set_option maxHeartbeats 8000000

namespace Kepler.Text

open Kepler.NliBanksZTGIJCF4Route

/-! ## 1. The trio slice alphabet -/

noncomputable def ztgTrioLo : Fin 6 → ℝ :=
  ![2 * hminus, 2, 2 * hminus, 2, 2, 2]

noncomputable def ztgTrioHi : Fin 6 → ℝ :=
  ![2 * hplus, 2 * hminus, Real.sqrt 8, 2 * hminus, 2 * hminus, 2 * hminus]

noncomputable def ztgTrioCands : Fin 6 → Finset ℝ :=
  ![{2 * hminus, 2.52, 2 * hplus}, {2}, {2 * hminus, 2.52, Real.sqrt 8}, {2},
    {2, 2 * hminus}, {2, 2 * hminus}]

theorem ztgTrio_cands_ne : ∀ i, (ztgTrioCands i).Nonempty := by
  intro i
  fin_cases i <;> simp [ztgTrioCands]

theorem ztgTrio_cands_sub : ∀ i, ∀ c ∈ ztgTrioCands i,
    c ∈ Set.Icc (ztgTrioLo i) (ztgTrioHi i) := by
  intro i c hc
  have h2hm : (2 : ℝ) ≤ 2 * hminus := Kepler.NliBanksZTGIJCF4Route.two_le_two_hminus
  have hk1 : 2 * hminus ≤ 2.52 := ztg_two_hminus_le_kink
  have hk2 : (2.52 : ℝ) ≤ 2 * hplus := ztg_kink_le_two_hplus
  have hs8 : 2 * hminus ≤ Real.sqrt 8 := hk1.trans ztg_kink_le_sqrt8
  have hhm8 : 2 * hminus ≤ 2.8285 := ztgTrio_bracket_two_hminus
  have hs88 : Real.sqrt 8 ≤ 2.8285 := ztgTrio_bracket_sqrt8
  fin_cases i
  · change c ∈ Set.Icc (2 * hminus) (2 * hplus)
    change c ∈ ({2 * hminus, 2.52, 2 * hplus} : Finset ℝ) at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨le_rfl, hk1.trans hk2⟩
    · exact ⟨hk1, hk2⟩
    · exact ⟨hk1.trans hk2, le_rfl⟩
  · change c ∈ Set.Icc (2 : ℝ) (2 * hminus)
    change c ∈ ({2} : Finset ℝ) at hc
    simp only [Finset.mem_singleton] at hc
    rw [hc]
    exact ⟨le_rfl, h2hm⟩
  · change c ∈ Set.Icc (2 * hminus) (Real.sqrt 8)
    change c ∈ ({2 * hminus, 2.52, Real.sqrt 8} : Finset ℝ) at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨le_rfl, hs8⟩
    · exact ⟨hk1, ztg_kink_le_sqrt8⟩
    · exact ⟨hs8, le_rfl⟩
  · change c ∈ Set.Icc (2 : ℝ) (2 * hminus)
    change c ∈ ({2} : Finset ℝ) at hc
    simp only [Finset.mem_singleton] at hc
    rw [hc]
    exact ⟨le_rfl, h2hm⟩
  · change c ∈ Set.Icc (2 : ℝ) (2 * hminus)
    change c ∈ ({2, 2 * hminus} : Finset ℝ) at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, h2hm⟩
    · exact ⟨h2hm, le_rfl⟩
  · change c ∈ Set.Icc (2 : ℝ) (2 * hminus)
    change c ∈ ({2, 2 * hminus} : Finset ℝ) at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, h2hm⟩
    · exact ⟨h2hm, le_rfl⟩

/-! ## 2. The bank assembly (conditional on the eight slice certificates) -/

/-- **Trio `1_0_0_0` main positivity**, from the eight per-slice certificates
and the landed 36 corner values.

`h0l`/`h0r`: `y1` concave on `[2hm, 2.52]` / `[2.52, 2hp]`;
`h1`: `y2` mono-up on `[2, 2hm]` (value form `f 2 ≤ f t`);
`h2l`/`h2r`: `y3` concave on `[2hm, 2.52]` / `[2.52, √8]`;
`h3`: `y4` mono-up on `[2, 2hm]`;
`h4`/`h5`: `y5`/`y6` concave on `[2, 2hm]`. -/
theorem ztg_main_1000_pos_of_slice
    (h0l : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2 * hminus) 2.52)
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 0 t)))
    (h0r : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc 2.52 (2 * hplus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 0 t)))
    (h1 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ∀ t ∈ Set.Icc (2:ℝ) (2 * hminus),
        ztg_main_fun 1 0 0 0 (Function.update x 1 2) ≤
          ztg_main_fun 1 0 0 0 (Function.update x 1 t))
    (h2l : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2 * hminus) 2.52)
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 2 t)))
    (h2r : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc 2.52 (Real.sqrt 8))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 2 t)))
    (h3 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ∀ t ∈ Set.Icc (2:ℝ) (2 * hminus),
        ztg_main_fun 1 0 0 0 (Function.update x 3 2) ≤
          ztg_main_fun 1 0 0 0 (Function.update x 3 t))
    (h4 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2:ℝ) (2 * hminus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 4 t)))
    (h5 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2:ℝ) (2 * hminus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 5 t))) :
    ∀ y1 y2 y3 y4 y5 y6, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
      0 < ztgMain 1 0 0 0 y1 y2 y3 y4 y5 y6 := by
  have hne : ∀ i, (ztgTrioCands i).Nonempty := ztgTrio_cands_ne
  have hsub : ∀ i, ∀ c ∈ ztgTrioCands i,
      c ∈ Set.Icc (ztgTrioLo i) (ztgTrioHi i) := ztgTrio_cands_sub
  have hstep : ∀ (i : Fin 6) (x : Fin 6 → ℝ),
      (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ∃ c ∈ ztgTrioCands i, ztg_main_fun 1 0 0 0 (Function.update x i c) ≤
        ztg_main_fun 1 0 0 0 x := by
    intro i x hx
    fin_cases i
    · simpa [ztgTrioCands] using
        ztg_step_of_concave_pair 1 0 0 0 0 x ztg_two_hminus_le_kink
          ztg_kink_le_two_hplus (hx 0) (h0l x hx) (h0r x hx)
    · refine ⟨2, by simp [ztgTrioCands], ?_⟩
      have ht := h1 x hx (x 1) (by
        have := hx 1; simpa [ztgTrioLo, ztgTrioHi] using this)
      rwa [Function.update_eq_self] at ht
    · simpa [ztgTrioCands] using
        ztg_step_of_concave_pair 1 0 0 0 2 x ztg_two_hminus_le_kink
          ztg_kink_le_sqrt8 (by have := hx 2; simpa [ztgTrioLo, ztgTrioHi] using this)
          (h2l x hx) (h2r x hx)
    · refine ⟨2, by simp [ztgTrioCands], ?_⟩
      have ht := h3 x hx (x 3) (by
        have := hx 3; simpa [ztgTrioLo, ztgTrioHi] using this)
      rwa [Function.update_eq_self] at ht
    · simpa [ztgTrioCands] using ztg_step_of_concave 1 0 0 0 4 x
        (lo := 2) (hi := 2 * hminus)
        (by have := hx 4; simpa [ztgTrioLo, ztgTrioHi] using this) (h4 x hx)
    · simpa [ztgTrioCands] using ztg_step_of_concave 1 0 0 0 5 x
        (lo := 2) (hi := 2 * hminus)
        (by have := hx 5; simpa [ztgTrioLo, ztgTrioHi] using this) (h5 x hx)
  have hcorner : ∀ c0 ∈ ztgTrioCands 0, ∀ c1 ∈ ztgTrioCands 1,
      ∀ c2 ∈ ztgTrioCands 2, ∀ c3 ∈ ztgTrioCands 3,
      ∀ c4 ∈ ztgTrioCands 4, ∀ c5 ∈ ztgTrioCands 5,
      0 < ztgMain 1 0 0 0 c0 c1 c2 c3 c4 c5 := by
    intro c0 hc0 c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5
    change c0 ∈ ({2 * hminus, 2.52, 2 * hplus} : Finset ℝ) at hc0
    change c1 ∈ ({2} : Finset ℝ) at hc1
    change c2 ∈ ({2 * hminus, 2.52, Real.sqrt 8} : Finset ℝ) at hc2
    change c3 ∈ ({2} : Finset ℝ) at hc3
    change c4 ∈ ({2, 2 * hminus} : Finset ℝ) at hc4
    change c5 ∈ ({2, 2 * hminus} : Finset ℝ) at hc5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc0 hc1 hc2 hc3 hc4 hc5
    rcases hc1 with rfl
    rcases hc3 with rfl
    rcases hc0 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;>
      rcases hc4 with rfl | rfl <;> rcases hc5 with rfl | rfl
    all_goals
      first
      | exact ztgcTrio_c0
      | exact ztgcTrio_c1
      | exact ztgcTrio_c2
      | exact ztgcTrio_c3
      | exact ztgcTrio_c4
      | exact ztgcTrio_c5
      | exact ztgcTrio_c6
      | exact ztgcTrio_c7
      | exact ztgcTrio_c8
      | exact ztgcTrio_c9
      | exact ztgcTrio_c10
      | exact ztgcTrio_c11
      | exact ztgcTrio_c12
      | exact ztgcTrio_c13
      | exact ztgcTrio_c14
      | exact ztgcTrio_c15
      | exact ztgcTrio_c16
      | exact ztgcTrio_c17
      | exact ztgcTrio_c18
      | exact ztgcTrio_c19
      | exact ztgcTrio_c20
      | exact ztgcTrio_c21
      | exact ztgcTrio_c22
      | exact ztgcTrio_c23
      | exact ztgcTrio_c24
      | exact ztgcTrio_c25
      | exact ztgcTrio_c26
      | exact ztgcTrio_c27
      | exact ztgcTrio_c28
      | exact ztgcTrio_c29
      | exact ztgcTrio_c30
      | exact ztgcTrio_c31
      | exact ztgcTrio_c32
      | exact ztgcTrio_c33
      | exact ztgcTrio_c34
      | exact ztgcTrio_c35
  intro y1 y2 y3 y4 y5 y6 hy
  rcases hy with ⟨h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h⟩
  have hx : ∀ j, (![y1, y2, y3, y4, y5, y6] : Fin 6 → ℝ) j ∈
      Set.Icc (ztgTrioLo j) (ztgTrioHi j) := by
    intro j
    have h3l' : 2 * hminus ≤ y3 := by
      have h := h3l; simp [bank_ZTGIJCF4lo] at h; exact h
    have h3h' : y3 ≤ Real.sqrt 8 := by
      have h := h3h; simp [bank_ZTGIJCF4hi] at h; exact h
    fin_cases j <;>
      simp [ztgTrioLo, ztgTrioHi, Set.mem_Icc] <;>
      exact ⟨by assumption, by assumption⟩
  have hpos := ztg_main_pos_of_slice_corners 1 0 0 0 ztgTrioLo ztgTrioHi
    ztgTrioCands hne hsub hstep hcorner ![y1, y2, y3, y4, y5, y6] hx
  simpa [ztg_main_fun] using hpos

/-! ## 3. The two transports (`0_0_1_0`, `0_0_0_1`) -/

/-- `0_0_1_0` main positivity, transported from the `1_0_0_0` assembly. -/
theorem ztg_main_0010_pos_of_slice
    (h0l : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2 * hminus) 2.52)
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 0 t)))
    (h0r : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc 2.52 (2 * hplus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 0 t)))
    (h1 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ∀ t ∈ Set.Icc (2:ℝ) (2 * hminus),
        ztg_main_fun 1 0 0 0 (Function.update x 1 2) ≤
          ztg_main_fun 1 0 0 0 (Function.update x 1 t))
    (h2l : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2 * hminus) 2.52)
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 2 t)))
    (h2r : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc 2.52 (Real.sqrt 8))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 2 t)))
    (h3 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ∀ t ∈ Set.Icc (2:ℝ) (2 * hminus),
        ztg_main_fun 1 0 0 0 (Function.update x 3 2) ≤
          ztg_main_fun 1 0 0 0 (Function.update x 3 t))
    (h4 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2:ℝ) (2 * hminus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 4 t)))
    (h5 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2:ℝ) (2 * hminus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 5 t))) :
    ∀ y1 y2 y3 y4 y5 y6, ztgBox 0 0 1 0 y1 y2 y3 y4 y5 y6 →
      0 < ztgMain 0 0 1 0 y1 y2 y3 y4 y5 y6 :=
  ztg_main_0010_of_1000 (ztg_main_1000_pos_of_slice h0l h0r h1 h2l h2r h3 h4 h5)

/-- `0_0_0_1` main positivity, transported from the `1_0_0_0` assembly. -/
theorem ztg_main_0001_pos_of_slice
    (h0l : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2 * hminus) 2.52)
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 0 t)))
    (h0r : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc 2.52 (2 * hplus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 0 t)))
    (h1 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ∀ t ∈ Set.Icc (2:ℝ) (2 * hminus),
        ztg_main_fun 1 0 0 0 (Function.update x 1 2) ≤
          ztg_main_fun 1 0 0 0 (Function.update x 1 t))
    (h2l : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2 * hminus) 2.52)
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 2 t)))
    (h2r : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc 2.52 (Real.sqrt 8))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 2 t)))
    (h3 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ∀ t ∈ Set.Icc (2:ℝ) (2 * hminus),
        ztg_main_fun 1 0 0 0 (Function.update x 3 2) ≤
          ztg_main_fun 1 0 0 0 (Function.update x 3 t))
    (h4 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2:ℝ) (2 * hminus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 4 t)))
    (h5 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2:ℝ) (2 * hminus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 5 t))) :
    ∀ y1 y2 y3 y4 y5 y6, ztgBox 0 0 0 1 y1 y2 y3 y4 y5 y6 →
      0 < ztgMain 0 0 0 1 y1 y2 y3 y4 y5 y6 :=
  ztg_main_0001_of_1000 (ztg_main_1000_pos_of_slice h0l h0r h1 h2l h2r h3 h4 h5)

/-! ## 4. Debt-level closures (conditional) -/

theorem nliRestZTGIJCF4_1_0_0_0_of_slice
    (h0l : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2 * hminus) 2.52)
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 0 t)))
    (h0r : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc 2.52 (2 * hplus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 0 t)))
    (h1 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ∀ t ∈ Set.Icc (2:ℝ) (2 * hminus),
        ztg_main_fun 1 0 0 0 (Function.update x 1 2) ≤
          ztg_main_fun 1 0 0 0 (Function.update x 1 t))
    (h2l : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2 * hminus) 2.52)
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 2 t)))
    (h2r : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc 2.52 (Real.sqrt 8))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 2 t)))
    (h3 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ∀ t ∈ Set.Icc (2:ℝ) (2 * hminus),
        ztg_main_fun 1 0 0 0 (Function.update x 3 2) ≤
          ztg_main_fun 1 0 0 0 (Function.update x 3 t))
    (h4 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2:ℝ) (2 * hminus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 4 t)))
    (h5 : ∀ x : Fin 6 → ℝ, (∀ j, x j ∈ Set.Icc (ztgTrioLo j) (ztgTrioHi j)) →
      ConcaveOn ℝ (Set.Icc (2:ℝ) (2 * hminus))
        (fun t => ztg_main_fun 1 0 0 0 (Function.update x 5 t))) :
    bank_ZTGIJCF4_1_0_0_0 :=
  ztg_of_main 1 0 0 0 (ztg_main_1000_pos_of_slice h0l h0r h1 h2l h2r h3 h4 h5)

/-! ## 5. Axiom audit -/

#print axioms ztgTrio_cands_ne
#print axioms ztgTrio_cands_sub
#print axioms ztg_main_1000_pos_of_slice
#print axioms ztg_main_0010_pos_of_slice
#print axioms ztg_main_0001_pos_of_slice
#print axioms nliRestZTGIJCF4_1_0_0_0_of_slice

end Kepler.Text
