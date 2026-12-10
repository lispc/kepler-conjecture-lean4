/-
  Kepler.Text.LP.GeoCore.LpGeoD2Chi - S4c of the split-face cure:
  the chi-sign side condition of `fs_enclosed_of_chi` discharged from the
  split fan (HOL `fully_surrounded_enclosed`, tame_lemmas-compiled.hl:678).

  The geometric input is exactly the HOL tail: `0 < (v × w) · σ_v w` and
  `0 < (w1 × w) · u` for `w1 = σ_v w`, with `u = σ_{w1}^{E2} w` by
  `n_split_fan_face` and the second positivity by `fs_dot_cross` on the split
  fan (`E2 = splitFanEdge V E v w`).  In the `card = 3` branch `u = w`
  (`wk_fan3`) and the second factor vanishes because `(w1 × w) · w = 0`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.LP.GeoCore.LpGeoSplitFace
import Kepler.Text.LP.GeoCore.LpGeoSplitFanAzim
import Kepler.Text.LP.GeoCore.LpGeoQuadDict

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.SplitFace

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Text.LP.GeoCore.SplitFan

/-! ## §0 Normal forms for the chi functional -/

/-- `chiMsb [0, a, b] p = (a × b) · p`. -/
theorem chiMsb_zero_zero {a b p : V3} :
    chiMsb [0, a, b] p = (crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)) ⬝ᵥ
      (p : Fin 3 → ℝ) := by
  rw [chiMsb.eq_1]
  simp

/-- Cyclic-anticommutative scalar triple product: `(a × b) · c = -((c × b) · a)`. -/
theorem cross_dot_anticomm (a b c : Fin 3 → ℝ) :
    (crossProduct a b) ⬝ᵥ c = -((crossProduct c b) ⬝ᵥ a) := by
  have h1 : (crossProduct a b) ⬝ᵥ c = (crossProduct b c) ⬝ᵥ a := by
    calc (crossProduct a b) ⬝ᵥ c = c ⬝ᵥ (crossProduct a b) := dotProduct_comm _ _
      _ = a ⬝ᵥ (crossProduct b c) := triple_product_permutation c a b
      _ = (crossProduct b c) ⬝ᵥ a := dotProduct_comm _ _
  have h2 : (crossProduct c b) ⬝ᵥ a = -((crossProduct b c) ⬝ᵥ a) := by
    have h : crossProduct c b = -crossProduct b c := (cross_anticomm b c).symm
    rw [h, neg_dotProduct]
  rw [h1, h2, neg_neg]

/-- The scalar triple product with the third vector: `(a × b) · b = 0`. -/
theorem cross_dot_right (a b : Fin 3 → ℝ) : (crossProduct a b) ⬝ᵥ b = 0 := by
  rw [dotProduct_comm, triple_product_permutation]
  simp [cross_self]

/-! ## §1 The chi-sign from the split fan -/

/-- The chi-sign used by `fs_enclosed_of_chi`, discharged from the split fan. -/
theorem fs_chi_sign {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E) :
    chiMsb [0, sigmaFan 0 V E v w, w] v *
      chiMsb [0, sigmaFan 0 V E v w, w]
        (sigmaFan 0 V E (sigmaFan 0 V E v w) v) ≤ 0 := by
  set w1 := sigmaFan 0 V E v w with hw1
  set u := sigmaFan 0 V E w1 v with hu
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  by_cases h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard
  · -- ---- card > 3: split and read `u` off the split fan ----
    have hsplit := fan_split_fan_face hfan hfs hd0
    have hFAN2 : FAN 0 V (splitFanEdge V E v w) := hsplit.1
    have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
    -- `(w1,w)` is the inserted dart of the split fan
    have hw1wD1 : (w1, w) ∈ dartOfFan V (splitFanEdge V E v w) := Or.inr (by
      show ({w1, w} : Set V3) ∈ splitFanEdge V E v w
      rw [Set.pair_comm w1 w]
      unfold splitFanEdge
      exact Set.mem_insert _ _)
    -- `u = σ^{E2}_{w1} w` (HOL `n_split_fan_face` first clause)
    have hu_eq : sigmaFan 0 V (splitFanEdge V E v w) w1 w = u := by
      have hn := n_split_fan_face hfan hfs hd0 h3
      have h1 := congrArg Prod.snd hn.1
      simp only [nFanPair] at h1
      exact h1
    -- `χ v = -(v × w) · w1 < 0`
    have hv_neg : chiMsb [0, w1, w] v < 0 := by
      rw [chiMsb_zero_zero]
      rw [cross_dot_anticomm ((w1 : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)
        ((v : V3) : Fin 3 → ℝ)]
      have hdc := fs_dot_cross hfan hfs hd0
      linarith
    -- `χ u = (w1 × w) · u > 0` by `fs_dot_cross` on the inserted dart
    have hu_pos : 0 < chiMsb [0, w1, w] u := by
      rw [chiMsb_zero_zero]
      have hdc := fs_dot_cross hFAN2 hFS2 hw1wD1
      rwa [hu_eq] at hdc
    have hneg : chiMsb [0, w1, w] v * chiMsb [0, w1, w] u < 0 :=
      mul_neg_of_neg_of_pos hv_neg hu_pos
    linarith [le_of_lt hneg]
  · -- ---- card = 3: the face is triangular and `u = w`, so `χ u = 0` ----
    have h3eq : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3 := by
      rcases fs_face_card_alt hfan hfs hd0 with h | h
      · exact h
      · omega
    obtain ⟨-, -, -, -, -, huw, -, -⟩ := wk_fan3 hfan hd1 h3eq
    have hu_eq_w : u = w := huw
    have hzu : chiMsb [0, w1, w] u = 0 := by
      rw [hu_eq_w, chiMsb_zero_zero]
      rw [cross_dot_right ((w1 : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)]
    rw [hzu, mul_zero]

/-- HOL `fully_surrounded_enclosed` (`tame_lemmas-compiled.hl:678`), now
unconditional (the `hchi` side condition is `fs_chi_sign`). -/
theorem fs_enclosed {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E) :
    dist v (sigmaFan 0 V E (sigmaFan 0 V E v w) v)
      = enclosed ‖v‖ (dist v (sigmaFan 0 V E v w)) (dist v w)
          (dist w (sigmaFan 0 V E v w)) ‖w‖ ‖sigmaFan 0 V E v w‖
          ‖sigmaFan 0 V E (sigmaFan 0 V E v w) v‖
          (dist (sigmaFan 0 V E v w) (sigmaFan 0 V E (sigmaFan 0 V E v w) v))
          (dist w (sigmaFan 0 V E (sigmaFan 0 V E v w) v)) :=
  fs_enclosed_of_chi hfan hfs hd (fs_chi_sign hfan hfs hd)

#print axioms chiMsb_zero_zero
#print axioms cross_dot_anticomm
#print axioms cross_dot_right
#print axioms fs_chi_sign
#print axioms fs_enclosed

end Kepler.Text.LP.GeoCore.SplitFace
