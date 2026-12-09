/-
  Kepler.Text.LP.GeoCore.LpGeoSplitFace — public geometric bricks for the
  split-face cure (lane `hlp-splitface-cure-w1`, D1/D2 root cure).

  D1/D2's unconditional forms need the HOL `add_triangle` split-fan package
  (see REPORT / DEBT-SPLITFACE).  This module ports the *self-contained*
  fully-surrounded bricks on the critical path, so that the remaining gap is
  exactly the split-fan construction:

  * `fs_not_coplanar` — HOL `fully_surrounded_not_coplanar`
    (`tame_lemmas.hl:385`);
  * `fs_dot_cross`   — HOL `fully_surrounded_dot_cross`
    (`tame_lemmas.hl:545`) in mixed-product form;
  * `fs_delta_pos`   — HOL `fully_surrounded_delta_pos`
    (`tame_lemmas.hl:405`);
  * `enclosedP38_eq_enclosed` — `enclosed`/`enclosedP38` are the same body;
  * `fs_enclosed_of_chi` — D2 (`fully_surrounded_enclosed`,
    `tame_lemmas.hl:678`) reduced to the single missing geometric input:
    the chi-sign (side) condition, with `enclosed4_lemma` (`LocalAuto38:3047`)
    doing the analytic work.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.Planarity
import Kepler.Text.LocalAuto7W22b
import Kepler.Text.LocalAuto21
import Kepler.Text.LocalFanStepW6K5
import Kepler.Text.LocalAuto38
import Kepler.Text.IneqClosureDefs

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.GeoCore.SplitFace

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §1 HOL `fully_surrounded_not_coplanar` -/

/-- `(σ_v w, v) ∈ E` for a fan dart `(v,w)` (pair-swapped `sigma_in_dart1`). -/
private theorem sigma_edge {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    ({sigmaFan 0 V E v w, v} : Set V3) ∈ E := by
  have hwS : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan 0 V E v w hfan).mp hd
  have hsS : sigmaFan 0 V E v w ∈ setOfEdge v V E := sigma_fan_in_setOfEdge hfan hwS
  have hvs : ({v, sigmaFan 0 V E v w} : Set V3) ∈ E :=
    (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr hsS
  rwa [show ({sigmaFan 0 V E v w, v} : Set V3) = {v, sigmaFan 0 V E v w} from by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]

/-- HOL `fully_surrounded_not_coplanar` (`tame_lemmas-compiled.hl:385`):
for a fan dart `(v,w)` the quadruple `{0, v, w, σ_v w}` is not coplanar. -/
theorem fs_not_coplanar {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E) :
    ¬ Coplanar ({0, v, w, sigmaFan 0 V E v w} : Set V3) := by
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hsv : ({sigmaFan 0 V E v w, v} : Set V3) ∈ E := sigma_edge hfan hd1
  have h80 : fan80 0 V E := p22b_fully_surrounded_imp_fan80 hfan hfs
  have hθ := h80 v w hd1
  have hcop' : ¬ Coplanar ({0, sigmaFan 0 V E v w, v, w} : Set V3) :=
    properties_fully_surrounded (v := sigmaFan 0 V E v w) (u := v) (w := w)
      hfan hsv hd1 hθ.1 hθ.2
  rwa [show ({0, sigmaFan 0 V E v w, v, w} : Set V3)
      = {0, v, w, sigmaFan 0 V E v w} from by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] at hcop'

/-! ## §2 HOL `fully_surrounded_dot_cross` -/

/-- HOL `fully_surrounded_dot_cross` (`tame_lemmas-compiled.hl:545`):
`0 < (v × w) · σ_v w` (the mixed product `v · (w × σ_v w)` of the HOL
statement, by the scalar-triple cyclic identity). -/
theorem fs_dot_cross {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E) :
    0 < (crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ
      ((sigmaFan 0 V E v w : V3) : Fin 3 → ℝ) := by
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hvs : ({v, sigmaFan 0 V E v w} : Set V3) ∈ E := by
    have h := sigma_edge hfan hd1
    rwa [show ({sigmaFan 0 V E v w, v} : Set V3) = {v, sigmaFan 0 V E v w} from by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] at h
  have h1 : ¬ Collinear3 0 v (sigmaFan 0 V E v w) := fan_not_collinear hfan hvs
  have h2 : ¬ Collinear3 0 v w := fan_not_collinear hfan hd1
  have h80 : fan80 0 V E := p22b_fully_surrounded_imp_fan80 hfan hfs
  have hθ := h80 v w hd1
  simpa only [sub_zero] using
    cross_dot_fully_surrounded_fan (x := (0 : V3)) (v1 := v) (v := w)
      (u1 := sigmaFan 0 V E v w) h1 h2 hθ.1 hθ.2

/-! ## §3 HOL `fully_surrounded_delta_pos` -/

/-- HOL `fully_surrounded_delta_pos` (`tame_lemmas-compiled.hl:405`):
the `delta_y` of a fan dart is strictly positive (no box needed). -/
theorem fs_delta_pos {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E) :
    0 < deltaY ‖v‖ ‖w‖ ‖sigmaFan 0 V E v w‖
      (dist w (sigmaFan 0 V E v w)) (dist v (sigmaFan 0 V E v w)) (dist v w) := by
  have hcop := fs_not_coplanar hfan hfs hd
  have h := g482w3_deltaY_pos (u0 := (0 : V3)) (u1 := v) (u2 := w)
    (u3 := sigmaFan 0 V E v w) hcop
  simpa only [dist_zero_left, dist_zero_right] using h

/-! ## §4 `enclosed` / `enclosedP38` bridge -/

/-- `enclosedP38` (`LocalAuto38.lean:229`) and canonical `enclosed`
(`IneqClosureDefs.lean:866`, HOL `Enclosed.enclosed`) are the same body
(`muRP38`/`muR`, `abcOfQuadraticP38`/`abcOfQuadratic` differ only by their
definitional twins). -/
theorem enclosedP38_eq_enclosed (y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ) :
    enclosedP38 y1 y2 y3 y4 y5 y6 y7 y8 y9 = enclosed y1 y2 y3 y4 y5 y6 y7 y8 y9 :=
  rfl

/-! ## §5 D2 reduced to the chi-sign condition (HOL `fully_surrounded_enclosed`) -/

/-- HOL `fully_surrounded_enclosed` (`tame_lemmas-compiled.hl:678`), reduced
to the single geometric side condition: if the diagonal `w σ_v w` separates
`v` from `u = σ_{σ_v w} v` (`chiMsb [0, σ_v w, w]` signs opposite), then
`dist (v,u) = enclosed y1 y5 y6 y4 y2 y3 y7 y8 y9`.

The analytic content (Cayley–Menger `enclosed`) is `enclosed4_lemma`
(`LocalAuto38.lean:3047`); `upsX > 0` is discharged here from
`fs_not_coplanar` + `g482w3_upsX_pos_of_not_col`.  The remaining input
`hchi` is exactly the side fact that the HOL proof extracts from the split
fan (`fan_split_fan_face` / `n_split_fan_face`, missing in Lean). -/
theorem fs_enclosed_of_chi {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (hchi : chiMsb [0, sigmaFan 0 V E v w, w] v *
      chiMsb [0, sigmaFan 0 V E v w, w] (sigmaFan 0 V E (sigmaFan 0 V E v w) v)
      ≤ 0) :
    dist v (sigmaFan 0 V E (sigmaFan 0 V E v w) v)
      = enclosed ‖v‖ (dist v (sigmaFan 0 V E v w)) (dist v w)
          (dist w (sigmaFan 0 V E v w)) ‖w‖ ‖sigmaFan 0 V E v w‖
          ‖sigmaFan 0 V E (sigmaFan 0 V E v w) v‖
          (dist (sigmaFan 0 V E v w) (sigmaFan 0 V E (sigmaFan 0 V E v w) v))
          (dist w (sigmaFan 0 V E (sigmaFan 0 V E v w) v)) := by
  have hup : 0 < upsX (‖sigmaFan 0 V E v w‖ * ‖sigmaFan 0 V E v w‖)
      (‖w‖ * ‖w‖) (dist (sigmaFan 0 V E v w) w * dist (sigmaFan 0 V E v w) w) := by
    have hcop := fs_not_coplanar hfan hfs hd
    have hcop2 : ¬ Coplanar ({0, sigmaFan 0 V E v w, w, v} : Set V3) :=
      pW6k5_notCoplanar_congr (p := sigmaFan 0 V E v w) (q := w) (r := v)
        (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hcop
    have hnc := pW6k5_notCollinear3_0_of_notCoplanar4 hcop2
    have h := g482w3_upsX_pos_of_not_col (a := (0 : V3)) (b := sigmaFan 0 V E v w)
      (c := w) hnc
    simpa only [dist_zero_left] using h
  have hmain := enclosed4_lemma (v0 := sigmaFan 0 V E v w) (v1 := v) (v2 := w)
    (v3 := sigmaFan 0 V E (sigmaFan 0 V E v w) v) hup hchi
  rw [show dist (sigmaFan 0 V E v w) v = dist v (sigmaFan 0 V E v w) from
      dist_comm _ _,
    show dist (sigmaFan 0 V E v w) w = dist w (sigmaFan 0 V E v w) from
      dist_comm _ _] at hmain
  rw [← enclosedP38_eq_enclosed]
  exact hmain

#print axioms fs_not_coplanar
#print axioms fs_dot_cross
#print axioms fs_delta_pos
#print axioms enclosedP38_eq_enclosed
#print axioms fs_enclosed_of_chi

end Kepler.Text.LP.GeoCore.SplitFace
