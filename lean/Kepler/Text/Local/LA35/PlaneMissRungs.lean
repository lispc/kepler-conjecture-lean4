/-
Kepler.Text.Local.LA35.PlaneMissRungs — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.SectorTri

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## rung 5: the k = 6 diagonal-2 squeeze package -/

/-- Right-smul for the file's dot product (twin of `pmDotSmulL_p35`). -/
theorem pmDotSmulR_p35 (t : ℝ) (p r : Fin 3 → ℝ) :
    p ⬝ᵥ (t • r) = t * (r ⬝ᵥ p) := by
  rw [dotProduct_comm, pmDotSmulL_p35]


/-- Unordered collinearity swap (second and third point commute). -/
theorem coll3swap_p35 {v w1 w2 : V3} : Collinear3 v w1 w2 ↔ Collinear3 v w2 w1 := by
  show Collinear ℝ ({v, w1, w2} : Set V3) ↔ Collinear ℝ ({v, w2, w1} : Set V3)
  rw [show ({v, w1, w2} : Set V3) = ({v, w2, w1} : Set V3) from by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]

/-- In-plane azimuth placement (new kit item, lkgrqui-sectortri-asm-w3): a
point of the plane through `0`, `a`, `b` lies at azimuth `0` (positive
`b`-side, including the axis) or `π` (negative `b`-side). -/
theorem azimPlanePlace_p35 {a b x : V3} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hnc : ¬ Collinear3 0 a b) (hx : ∃ s t : ℝ, x - 0 = s • (a - 0) + t • (b - 0)) :
    azim 0 a b x = 0 ∨ azim 0 a b x = Real.pi := by
  obtain ⟨s, t, hx'⟩ := hx
  by_cases hcolx : Collinear3 0 a x
  · exact Or.inl (by rw [azim, if_pos (Or.inr hcolx)])
  rcases lt_trichotomy t 0 with ht0 | ht00 | ht1
  · -- negative side: azimuth π (frame computation)
    have hge : (0:ℝ) ≤ azim 0 a b x := azim_nonneg 0 a b x
    have hlt : azim 0 a b x < 2 * Real.pi := azim_lt_two_pi 0 a b x
    obtain ⟨e1, e2, e3, hon, hal⟩ := exists_on3_eq_smul (a - 0) (sub_ne_zero.mpr ha0)
    have hax : (a - 0 : V3) = dist a 0 • e3 := by rw [dist_eq_norm]; exact hal
    obtain ⟨ψ, r1, r2, hr1, hr2, hzb, hzx⟩ := azim_frame_spec hnc hcolx hon hax
      (by simpa using ha0)
    have hza : zOf e1 e2 (a - 0) = 0 := zOf_axis hax hon
    have hlin : zOf e1 e2 (x - 0) = (t:ℂ) * zOf e1 e2 (b - 0) := by
      rw [hx', zOf_add, zOf_smul, zOf_smul, hza, mul_zero, zero_add]
    have hexp : Complex.exp (((Real.pi:ℝ):ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
    have hkey : (r2:ℂ) * Complex.exp (((ψ + azim 0 a b x : ℝ):ℂ) * Complex.I)
        = (((-t) * r1 : ℝ):ℂ) * Complex.exp (((ψ + Real.pi : ℝ):ℂ) * Complex.I) := by
      have hex : Complex.exp (((ψ + Real.pi : ℝ):ℂ) * Complex.I)
          = Complex.exp (((ψ:ℝ):ℂ) * Complex.I) * (-1) := by
        have hsplit : ((ψ + Real.pi : ℝ):ℂ) * Complex.I
            = ((ψ:ℝ):ℂ) * Complex.I + ((Real.pi:ℝ):ℂ) * Complex.I := by
          rw [Complex.ofReal_add]
          ring
        rw [hsplit, Complex.exp_add, hexp]
      rw [← hzx, hlin, hzb, hex]
      push_cast
      ring
    have hexeq : Complex.exp (((ψ + azim 0 a b x : ℝ):ℂ) * Complex.I)
        = Complex.exp (((ψ + Real.pi : ℝ):ℂ) * Complex.I) :=
      exp_pos_mul_eq hr2 (mul_pos (by linarith : (0:ℝ) < -t) hr1) hkey
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexeq
    -- hn : (ψ + θ) * I = (ψ + π) * I + n * (2 * π * I)
    have hθ : azim 0 a b x = Real.pi + (n:ℝ) * (2 * Real.pi) := by
      have h4 := hn
      push_cast at h4
      rw [add_mul, add_mul] at h4
      have h5 : ((azim 0 a b x : ℝ):ℂ) * Complex.I
          = ((Real.pi:ℝ):ℂ) * Complex.I
            + ((n:ℂ) * (2 * ((Real.pi:ℝ):ℂ) * Complex.I)) := by
        linear_combination h4
      have h6 : (((azim 0 a b x : ℝ) - Real.pi : ℝ):ℂ) * Complex.I
          = ((n:ℂ) * (2 * ((Real.pi:ℝ):ℂ))) * Complex.I := by
        rw [Complex.ofReal_sub]
        linear_combination h5
      have h10 := mul_right_cancel₀ Complex.I_ne_zero h6
      have h11 := congrArg Complex.re h10
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero] at h11
      norm_num at h11
      linarith
    have hπ0 : (0:ℝ) < Real.pi := Real.pi_pos
    have h2π : (0:ℝ) < 2 * Real.pi := by linarith
    rcases Int.lt_trichotomy n 0 with hn0 | hn00 | hn1
    · exfalso
      have hnle : ((n:ℤ):ℝ) ≤ ((-1:ℤ):ℝ) := Int.cast_le.mpr (by omega)
      simp only [Int.cast_neg, Int.cast_one] at hnle
      have hmul : (2:ℝ) * Real.pi * ((n:ℤ):ℝ) ≤ (2:ℝ) * Real.pi * (-1) :=
        mul_le_mul_of_nonneg_left hnle h2π.le
      rw [hθ] at hge
      nlinarith [hmul, hπ0]
    · refine Or.inr ?_
      rw [hθ, hn00]
      push_cast
      ring
    · exfalso
      have hnge : ((1:ℤ):ℝ) ≤ ((n:ℤ):ℝ) := Int.cast_le.mpr (by omega)
      simp only [Int.cast_one] at hnge
      have hmul : (2:ℝ) * Real.pi * 1 ≤ (2:ℝ) * Real.pi * ((n:ℤ):ℝ) :=
        mul_le_mul_of_nonneg_left hnge h2π.le
      rw [hθ] at hlt
      nlinarith [hmul, hπ0]
  · -- t = 0: x on the axis
    exfalso
    simp only [ht00, zero_smul, add_zero] at hx'
    exact hcolx ((collinear3_iff_smul ha0).mpr ⟨s, hx'⟩)
  · -- positive side: azimuth 0
    refine Or.inl ((azim_eq_zero_iff_alt hnc hcolx).mpr ?_)
    refine (affGt_pair_iff (v0 := (0:V3)) (v1 := a) (x := b) (y := x)
      (Ne.symm ha0) hb0 (fun he => hnc (by rw [he]; exact collinear3_pair_right rfl))).mpr
      ⟨t, ht1, s, by rw [hx']; module⟩

/-! ## planemiss5 rungs (lkgrqui-planemiss5-w3, 2026-10-28)

The (A)-winding ladder pieces, all conditional (private, `_p35` new names):
the in-plane azimuth sign bridge, the double-face cone packaging, the
below-π sector collapse, the axis-line pair kill, and the flat-run normal
parallelism.  Insertion point: after `azimPlanePlace_p35`. -/

/-- Plane-coordinate uniqueness: the `(a, b)`-coordinates of a plane vector
are unique (`a`, `b` independent at `0`). -/
private theorem pmPlaneCoordUnique_p35 {a b : V3} (ha0 : a ≠ 0)
    (hnc : ¬ Collinear3 0 a b) {s1 t1 s2 t2 : ℝ}
    (h : s1 • (a - 0) + t1 • (b - 0) = s2 • (a - 0) + t2 • (b - 0)) :
    s1 = s2 ∧ t1 = t2 := by
  have hz : (s1 - s2) • (a - 0) + (t1 - t2) • (b - 0) = (0:V3) := by
    have e : (s1 • (a - 0) + t1 • (b - 0)) - (s2 • (a - 0) + t2 • (b - 0))
        = (s1 - s2) • (a - 0) + (t1 - t2) • (b - 0) := by
      rw [sub_smul, sub_smul]
      module
    rw [← e, h]
    simp
  rcases eq_or_ne (t1 - t2) 0 with h0 | h0
  · rw [h0, zero_smul, add_zero] at hz
    have hs : s1 - s2 = 0 := by
      by_contra hc
      refine ha0 ?_
      apply smul_right_injective V3 hc
      show (s1 - s2) • (a:V3) = (s1 - s2) • (0:V3)
      rw [show (s1 - s2) • (a:V3) = (s1 - s2) • (a - 0) from by rw [sub_zero],
        hz, smul_zero]
    exact ⟨by linarith, by linarith⟩
  · exfalso
    refine hnc ((collinear3_iff_smul (v := (0:V3)) (w := a) (w1 := b) ha0).mpr
      ⟨-(s1 - s2) / (t1 - t2), ?_⟩)
    apply smul_right_injective V3 h0
    show (t1 - t2) • (b - 0) = (t1 - t2) • ((-(s1 - s2) / (t1 - t2)) • (a - 0))
    rw [smul_smul, mul_comm, div_mul_cancel₀ _ h0, neg_smul]
    exact (neg_eq_of_add_eq_zero_right hz).symm

/-- Plane-coordinate vanishing: `(s, t) = (0, 0)` is the only vanishing
combination of two independent plane vectors. -/
theorem pmPlaneCoordZero_p35 {a b : V3} (ha0 : a ≠ 0)
    (hnc : ¬ Collinear3 0 a b) {s t : ℝ} (h : s • (a - 0) + t • (b - 0) = (0:V3)) :
    s = 0 ∧ t = 0 := by
  rcases eq_or_ne t 0 with ht | ht
  · rw [ht, zero_smul, add_zero] at h
    have hs : s = 0 := by
      by_contra hc
      refine ha0 ?_
      apply smul_right_injective V3 hc
      show s • (a:V3) = s • (0:V3)
      rw [show s • (a:V3) = s • (a - 0) from by rw [sub_zero], h, smul_zero]
    exact ⟨hs, ht⟩
  · exfalso
    refine hnc ((collinear3_iff_smul (v := (0:V3)) (w := a) (w1 := b) ha0).mpr
      ⟨-s / t, ?_⟩)
    apply smul_right_injective V3 ht
    show t • (b - 0) = t • ((-s / t) • (a - 0))
    rw [smul_smul, mul_comm, div_mul_cancel₀ _ ht, neg_smul]
    exact (neg_eq_of_add_eq_zero_right h).symm

/-- **(A)-rung A1 (pm5)**: in-plane azimuth sign bridge, positive side — a
plane point `x = s•a + t•b` with `t ≥ 0` sits at azimuth `0`. -/
private theorem pmAzimPlanePos_p35 {a b x : V3} {s t : ℝ} (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (hnc : ¬ Collinear3 0 a b)
    (hx : x - 0 = s • (a - 0) + t • (b - 0)) (ht : 0 ≤ t) :
    azim 0 a b x = 0 := by
  by_cases hcolx : Collinear3 0 a x
  · exact azimAxis_p35 hcolx
  · have htp : 0 < t := by
      rcases lt_trichotomy t 0 with htn | ht00 | htp
      · exact absurd htn (not_lt.mpr ht)
      · refine absurd ((collinear3_iff_smul
          (v := (0:V3)) (w := a) (w1 := x) ha0).mpr ⟨s, ?_⟩) hcolx
        rw [ht00, zero_smul, add_zero] at hx
        exact hx
      · exact htp
    exact (azim_eq_zero_iff_alt hnc hcolx).mpr
      ((affGt_pair_iff (v0 := (0:V3)) (v1 := a) (x := b) (y := x)
        (Ne.symm ha0) hb0 (fun he => hnc (by rw [he]; exact collinear3_pair_right rfl))).mpr
        ⟨t, htp, s, by rw [hx, add_comm]⟩)

/-- **(A)-rung A2 (pm5)**: in-plane azimuth sign bridge, negative side — a
plane point `x = s•a + t•b` with `t < 0` sits at azimuth `π`. -/
private theorem pmAzimPlaneNeg_p35 {a b x : V3} {s t : ℝ} (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (hnc : ¬ Collinear3 0 a b)
    (hx : x - 0 = s • (a - 0) + t • (b - 0)) (ht : t < 0) :
    azim 0 a b x = Real.pi := by
  have hcolx : ¬ Collinear3 0 a x := by
    intro hcol
    obtain ⟨lam, hlam⟩ := (collinear3_iff_smul
      (v := (0:V3)) (w := a) (w1 := x) ha0).mp hcol
    have h2 : t • (b - 0) + s • (a - 0) = lam • (a - 0) := by
      rw [add_comm, ← hx, hlam]
    have htb : t • (b - 0) = (lam - s) • (a - 0) := by
      rw [sub_smul, ← h2]
      module
    have ht0 : t ≠ 0 := ne_of_lt ht
    refine hnc ((collinear3_iff_smul (v := (0:V3)) (w := a) (w1 := b) ha0).mpr
      ⟨(lam - s) / t, ?_⟩)
    apply smul_right_injective V3 ht0
    show t • (b - 0) = t • (((lam - s) / t) • (a - 0))
    rw [smul_smul, mul_comm, div_mul_cancel₀ _ ht0]
    exact htb
  rcases azimPlanePlace_p35 ha0 hb0 hnc ⟨s, t, hx⟩ with h0 | hpi
  · exfalso
    obtain ⟨c, hc, e, he⟩ :=
      (affGt_pair_iff (v0 := (0:V3)) (v1 := a) (x := b) (y := x)
        (Ne.symm ha0) hb0 (fun heq => hnc (by rw [heq]; exact collinear3_pair_right rfl))).mp
        ((azim_eq_zero_iff_alt hnc hcolx).mp h0)
    have hcoord : e • (a - 0) + c • (b - 0) = s • (a - 0) + t • (b - 0) := by
      rw [add_comm (e • (a - 0)) (c • (b - 0)), ← he, ← hx]
    have hct : c = t := (pmPlaneCoordUnique_p35 ha0 hnc hcoord).2
    linarith
  · exact hpi


/-! ## planemiss6 rungs (lkgrqui-planemiss6-w3, 2026-10-28)

The (A)-winding Fork-2 package: with `e := vv (j+2)` strictly off the dart
face plane `P := {x | ∃ s t, x - 0 = s • (vv j - 0) + t • (vv (j + 1) - 0)}`
and the sector span at dart `j` strictly below `π`, the two diagonal
endpoints `u`, `w` (which sit in `P`) are trapped in the closed positive cone
`affGe {0} {vv j, vv (j+1)}` (the b-coefficient bound from the dart-`(j+1)`
half-space and the c-coefficient bound from the dart-`(j+k-1)` half-space),
so the `fan7` cone-disjointness (`affGe` half-space distributivity, part of
`FAN 0 (Set.range vv) E`) forces each endpoint into the cone of its own
dart; the residue bookkeeping then contradicts `scsDiag` (distinct
non-adjacent residues) or the annulus (a cone point would be `0`).
Insertion point: after `pmAzimPlaneNeg_p35`, before `pmTwoFaceCone_p35`. -/

/-- Successor residues lift through the mod. -/
private theorem pmSuccMod_p35 {k : ℕ} (hk0 : 0 < k) (a : ℕ) :
    (a + 1) % k = (a % k + 1) % k := by
  by_cases hk1 : k = 1
  · subst hk1; simp
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (show (1:ℕ) < k by omega)]

/-- Scalar triple product, cyclic invariance. -/
theorem pmDetCyc_p35 (p q r : Fin 3 → ℝ) :
    (crossProduct p q) ⬝ᵥ r = (crossProduct q r) ⬝ᵥ p := by
  rw [dotProduct_comm (crossProduct p q) r, dotProduct_comm (crossProduct q r) p]
  exact triple_product_permutation r p q

/-- The closed `{0}`-cone over a pair: membership from nonnegative plane
coordinates (via the `Affsign.of_triple` witness). -/
private theorem pmConeMem_p35 {b c x : V3} (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hbc : b ≠ c) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hx : x - 0 = α • (b - 0) + β • (c - 0)) :
    x ∈ affGe ({0} : Set V3) {b, c} := by
  simp only [sub_zero] at hx
  exact Affsign.of_triple (sgn := fun r => 0 ≤ r) α β hα hβ
    (by rw [hx]; simp) (Ne.symm hb0) (Ne.symm hc0) hbc

/-- Self-cone membership: `x` sits in the closed cone over its own dart. -/
private theorem pmSelfCone_p35 {x y : V3} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) :
    x ∈ affGe ({0} : Set V3) {x, y} :=
  Affsign.of_triple (sgn := fun r => 0 ≤ r) 1 0 (by norm_num) (by norm_num)
    (by simp) (Ne.symm hx0) (Ne.symm hy0) hxy

/-- **(A)-rung B1 (pm6)**: the b-coefficient bound — a plane point `y =
α•b + β•c` with the dart-`(j+1)` half-space against a strictly positive
`(b × c) ⬝ᵥ e` has `0 ≤ α`. -/
private theorem pmAlphaGe_p35 {b c e y : V3} {α β : ℝ}
    (hhs : 0 ≤ (crossProduct (c : Fin 3 → ℝ) (e : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ))
    (hy : y - 0 = α • (b - 0) + β • (c - 0))
    (heh : 0 < (crossProduct (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)) ⬝ᵥ (e : Fin 3 → ℝ)) :
    0 ≤ α := by
  simp only [sub_zero] at hy
  have hycoe : (y : Fin 3 → ℝ) = α • (b : Fin 3 → ℝ) + β • (c : Fin 3 → ℝ) :=
    congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hy
  have hsplit : (crossProduct (c : Fin 3 → ℝ) (e : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ)
      = α * ((crossProduct (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)) ⬝ᵥ (e : Fin 3 → ℝ)) := by
    rw [hycoe, pmDotAddR_p35, pmDotSmulR_p35, pmDotSmulR_p35,
      dot_self_cross c e, mul_zero, add_zero,
      dotProduct_comm b (crossProduct c e), pmDetCyc_p35 c e b, pmDetCyc_p35 e b c]
  rw [hsplit] at hhs
  by_cases hα0 : 0 ≤ α
  · exact hα0
  · exfalso
    exact absurd (mul_neg_of_neg_of_pos (lt_of_not_ge hα0) heh) (not_lt.mpr hhs)

/-- **(A)-rung B2 (pm6)**: the c-coefficient bound — a plane point `y =
α•b + β•c` with the dart-`(j+k-1)` half-space against a strictly positive
`(b × c) ⬝ᵥ d` has `0 ≤ β`. -/
private theorem pmBetaGe_p35 {b c d y : V3} {α β : ℝ}
    (hhs : 0 ≤ (crossProduct (d : Fin 3 → ℝ) (b : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ))
    (hy : y - 0 = α • (b - 0) + β • (c - 0))
    (hdh : 0 < (crossProduct (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)) ⬝ᵥ (d : Fin 3 → ℝ)) :
    0 ≤ β := by
  simp only [sub_zero] at hy
  have hycoe : (y : Fin 3 → ℝ) = α • (b : Fin 3 → ℝ) + β • (c : Fin 3 → ℝ) :=
    congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hy
  have hsplit : (crossProduct (d : Fin 3 → ℝ) (b : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ)
      = β * ((crossProduct (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)) ⬝ᵥ (d : Fin 3 → ℝ)) := by
    rw [hycoe, pmDotAddR_p35, pmDotSmulR_p35, pmDotSmulR_p35,
      dot_cross_self d b, mul_zero, zero_add,
      dotProduct_comm c (crossProduct d b), pmDetCyc_p35 d b c]
  rw [hsplit] at hhs
  by_cases hβ0 : 0 ≤ β
  · exact hβ0
  · exfalso
    exact absurd (mul_neg_of_neg_of_pos (lt_of_not_ge hβ0) hdh) (not_lt.mpr hhs)

/-- **(A)-rung B3 (pm6): the Fork-2 kill** — with `vv (j+2)` strictly off
the dart-`j` face plane and the sector span at dart `j` strictly below `π`,
the two plane-trapped diagonal endpoints die. -/
theorem pmFork2Kill_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (j : ℕ)
    (hu : ∃ c d : ℝ, u - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hw : ∃ c d : ℝ, w - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (heP : ¬ ∃ c d : ℝ, vv (j + 1 + 1) - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hθlt : azim 0 (vv j) (vv (j + 1)) (vv (j + s.k - 1)) < Real.pi) : False := by
  have hk4 : 4 ≤ s.k := diagKGe4_p35 hscs hdiag
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := fanOfBB_p35 hk4 hBB hE hFF
  have hf7 := hfan'.2.2.2.2.2
  have hvne : ∀ i : ℕ, vv i ≠ (0:V3) := by
    intro i hi
    exact hfan'.2.2.2.1 (hi ▸ (Set.mem_range.mpr ⟨i, rfl⟩ : vv i ∈ Set.range vv))
  have hncbc : ¬ Collinear3 0 (vv j) (vv (j + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨j, rfl⟩)
  have hb0 : vv j ≠ (0:V3) := hvne j
  have hc0 : vv (j + 1) ≠ (0:V3) := hvne (j + 1)
  have hbc : vv j ≠ vv (j + 1) := by
    intro he
    exact hncbc (by rw [he]; exact collinear3_pair_right rfl)
  have hθne : azim 0 (vv j) (vv (j + 1)) (vv (j + s.k - 1)) ≠ 0 :=
    dartSpanNeCyc_p35 hk3 hper hinj hE j hfan'
  have hdP : ¬ ∃ c₁ d₁ : ℝ, vv (j + s.k - 1) - 0
        = c₁ • (vv j - 0) + d₁ • (vv (j + 1) - 0) := by
    rintro ⟨c₁, d₁, hco⟩
    rcases azimPlanePlace_p35 hb0 hc0 hncbc ⟨c₁, d₁, hco⟩ with h0 | hπ
    · exact hθne h0
    · rw [hπ] at hθlt
      exact lt_irrefl _ hθlt
  obtain ⟨hsand, hθle⟩ := wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan j
  obtain ⟨h0e, hle⟩ := hsand (vv (j + 1 + 1))
    (Set.mem_range.mpr ⟨j + 1 + 1, rfl⟩)
  have hncbe : ¬ Collinear3 0 (vv j) (vv (j + 1 + 1)) := by
    intro hcol
    obtain ⟨t, ht⟩ := (collinear3_iff_smul (v := (0:V3)) (w := vv j)
      (w1 := vv (j + 1 + 1)) hb0).mp hcol
    exact heP ⟨t, 0, by rw [ht]; simp⟩
  have h0ne : azim 0 (vv j) (vv (j + 1)) (vv (j + 1 + 1)) ≠ 0 := by
    intro h0
    obtain ⟨c₁, hc1, d₁, hd1⟩ :=
      (affGt_pair_iff (v0 := (0:V3)) (v1 := vv j) (x := vv (j + 1))
        (y := vv (j + 1 + 1)) (Ne.symm hb0) hc0
        (fun heq => hbc heq.symm)).mp
        ((azim_eq_zero_iff_alt (v0 := (0:V3)) (v1 := vv j)
          (w := vv (j + 1)) hncbc hncbe).mp h0)
    exact heP ⟨d₁, c₁, by rw [hd1]; exact add_comm _ _⟩
  have hbed : (0:ℝ) < (crossProduct (vv j : Fin 3 → ℝ) (vv (j + 1) : Fin 3 → ℝ)) ⬝ᵥ
      (vv (j + 1 + 1) : Fin 3 → ℝ) := by
    simpa [sub_zero] using cross_dot_fully_surrounded_fan (x := 0)
      (v1 := vv j) (v := vv (j + 1)) (u1 := vv (j + 1 + 1)) hncbe hncbc
      (lt_of_le_of_ne h0e (Ne.symm h0ne)) (lt_of_le_of_lt hle hθlt)
  obtain ⟨h0d, -⟩ := hsand (vv (j + s.k - 1))
    (Set.mem_range.mpr ⟨j + s.k - 1, rfl⟩)
  have hncbd : ¬ Collinear3 0 (vv j) (vv (j + s.k - 1)) := by
    intro hcol
    exact hθne (azimAxis_p35 (a := vv j) (b := vv (j + 1))
      (x := vv (j + s.k - 1)) hcol)
  have h0d' : 0 < azim 0 (vv j) (vv (j + 1)) (vv (j + s.k - 1)) :=
    lt_of_le_of_ne h0d (fun hh => hθne hh.symm)
  have hbcd : (0:ℝ) < (crossProduct (vv j : Fin 3 → ℝ) (vv (j + 1) : Fin 3 → ℝ)) ⬝ᵥ
      (vv (j + s.k - 1) : Fin 3 → ℝ) := by
    simpa [sub_zero] using cross_dot_fully_surrounded_fan (x := 0) (v1 := vv j)
      (v := vv (j + 1)) (u1 := vv (j + s.k - 1)) hncbd hncbc h0d' hθlt
  have hhse : ∀ y ∈ Set.range vv,
      0 ≤ (crossProduct (vv (j + 1) : Fin 3 → ℝ) (vv (j + 1 + 1) : Fin 3 → ℝ)) ⬝ᵥ
        (y : Fin 3 → ℝ) := fun y hy =>
    pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan (j + 1) y hy
  have hhsd : ∀ y ∈ Set.range vv,
      0 ≤ (crossProduct (vv (j + s.k - 1) : Fin 3 → ℝ) (vv j : Fin 3 → ℝ)) ⬝ᵥ
        (y : Fin 3 → ℝ) := by
    intro y hy
    have h1 := pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan (j + s.k - 1) y hy
    have hvsi : vv ((j + s.k - 1) + 1) = vv j := by
      rw [show (j + s.k - 1) + 1 = j + s.k from by omega]
      exact wedgeVvAddK_p35 hper j
    rw [hvsi] at h1
    exact h1
  obtain ⟨αu, βu, hucoe⟩ := hu
  obtain ⟨αw, βw, hwcoe⟩ := hw
  have hαu : 0 ≤ αu := pmAlphaGe_p35
    (hhse u (Set.mem_range.mpr ⟨p % s.k, hp⟩)) hucoe hbed
  have hαw : 0 ≤ αw := pmAlphaGe_p35
    (hhse w (Set.mem_range.mpr ⟨q % s.k, hq⟩)) hwcoe hbed
  have hβu : 0 ≤ βu := pmBetaGe_p35 (hhsd u (Set.mem_range.mpr ⟨p % s.k, hp⟩)) hucoe hbcd
  have hβw : 0 ≤ βw := pmBetaGe_p35 (hhsd w (Set.mem_range.mpr ⟨q % s.k, hq⟩)) hwcoe hbcd
  have huCone : u ∈ affGe ({0} : Set V3) {vv j, vv (j + 1)} :=
    pmConeMem_p35 hb0 hc0 hbc hαu hβu hucoe
  have hwCone : w ∈ affGe ({0} : Set V3) {vv j, vv (j + 1)} :=
    pmConeMem_p35 hb0 hc0 hbc hαw hβw hwcoe
  have hpm : vv p = u := by rw [← hp]; exact (periodic_mod_eq_p23 hper p).symm
  have hqm : vv q = w := by rw [← hq]; exact (periodic_mod_eq_p23 hper q).symm
  have hEj : ({vv j, vv (j + 1)} : Set V3) ∈ E := (dartEdgeMems_p35 hk3 hper hE j).1
  have hdisj : ∀ (i : ℕ), vv i ∈ affGe ({0} : Set V3) {vv j, vv (j + 1)} →
      vv i ≠ vv j → vv i ≠ vv (j + 1) →
      vv (i + 1) ≠ vv j → vv (i + 1) ≠ vv (j + 1) → False := by
    intro i hzC h1 h2 h3 h4
    have hncdi : ¬ Collinear3 0 (vv i) (vv (i + 1)) :=
      Kepler.Text.Fan.fan_not_collinear hfan'
        (by rw [← hE]; exact Set.mem_range.mpr ⟨i, rfl⟩)
    have hz2 : vv i ∈ affGe ({0} : Set V3) {vv i, vv (i + 1)} :=
      pmSelfCone_p35 (hvne i) (hvne (i + 1)) (fun he =>
        hncdi (by rw [he]; exact collinear3_pair_right rfl))
    have hEi : ({vv i, vv (i + 1)} : Set V3) ∈ E := (dartEdgeMems_p35 hk3 hper hE i).1
    have hempty : ({vv j, vv (j + 1)} ∩ {vv i, vv (i + 1)} : Set V3) = ∅ := by
      ext z'
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.notMem_empty, iff_false]
      intro hcon
      obtain ⟨hA, hB⟩ := hcon
      rcases hA with hA' | hA' <;> rcases hB with hB' | hB'
      · exact h1 (hB'.symm.trans hA')
      · exact h3 (hB'.symm.trans hA')
      · exact h2 (hB'.symm.trans hA')
      · exact h4 (hB'.symm.trans hA')
    have hz0 := hf7 {vv j, vv (j + 1)}
      (Set.mem_union_left {s | ∃ v ∈ Set.range vv, s = {v}} hEj) {vv i, vv (i + 1)}
      (Set.mem_union_left {s | ∃ v ∈ Set.range vv, s = {v}} hEi)
    rw [hempty] at hz0
    have hmem : vv i ∈ (affGe ({0} : Set V3) (∅ : Set V3)) := by
      rw [← hz0]
      exact Set.mem_inter hzC hz2
    have hmem' : vv i ∈ affGe ({0} : Set V3) (∅ : Set V3) := hmem
    simp only [affGe, Affsign, Set.mem_setOf_eq] at hmem'
    rw [Set.union_empty] at hmem'
    obtain ⟨f, hf, hz, -, -⟩ := hmem'
    have hto : hf.toFinset = {0} := Set.Finite.toFinset_singleton
    rw [hto] at hz
    simp at hz
    exact hvne i hz
  -- successor = vv m transport: from `vv (i + 1) = vv m` get `vv i = vv (m + s.k - 1)`
  have hsuccpred : ∀ (i m : ℕ), vv (i + 1) = vv m → vv i = vv (m + s.k - 1) := by
    intro i m hiz
    have hstep := vvModEq_p35 hk0 hper hinj hiz
    have hsk1 : 1 ≤ s.k := by omega
    have h1 : (i + 1) + (s.k - 1) = i + s.k := by omega
    have e1 : ((i + 1) + (s.k - 1)) % s.k = (m + (s.k - 1)) % s.k :=
      Nat.ModEq.add_right (s.k - 1) hstep
    rw [h1, show (i:ℕ) + s.k = i + s.k * 1 from by rw [Nat.mul_one],
      Nat.add_mul_mod_self_left, ← Nat.add_sub_assoc hsk1 m] at e1
    have key : i % s.k = (m + s.k - 1) % s.k := e1
    rw [← periodic_mod_eq_p23 hper i, key, periodic_mod_eq_p23 hper (m + s.k - 1)]
  -- successor-on-d killer: x's successor is d and x carries plane coords
  have hsuccd : ∀ (i : ℕ) (x : V3), vv (i + 1) = vv j →
      (∃ c₁ d₁ : ℝ, x - 0 = c₁ • (vv j - 0) + d₁ • (vv (j + 1) - 0)) →
      vv i = x → False := by
    intro i x hiz hco hix
    have htr := hsuccpred i j hiz
    obtain ⟨c₁, d₁, hco'⟩ := hco
    rw [← hix, htr] at hco'
    exact hdP ⟨c₁, d₁, hco'⟩
  by_cases hu1 : u = vv j
  · have hpj : p % s.k = j % s.k :=
      vvModEq_p35 hk0 hper hinj (by rw [hpm, hu1])
    by_cases hw1 : w = vv j
    · exact hdiag.1 (by
        rw [hpj, vvModEq_p35 hk0 hper hinj (by rw [hqm, hw1])])
    by_cases hw2 : w = vv (j + 1)
    · refine hdiag.2.1 ?_
      have hqj : q % s.k = (j + 1) % s.k :=
        vvModEq_p35 hk0 hper hinj (by rw [hqm, hw2])
      rw [pmSuccMod_p35 hk0 p, hpj, hqj, ← pmSuccMod_p35 hk0 j]
    by_cases hw3 : vv (q % s.k + 1) = vv j
    · exact hsuccd (q % s.k) w hw3 ⟨αw, βw, hwcoe⟩ hq
    by_cases hw4 : vv (q % s.k + 1) = vv (j + 1)
    · have hqj : q % s.k = j % s.k := by
        have heq := vvModPred_p35 hk0 (vvModEq_p35 hk0 hper hinj hw4)
        rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hk0)] at heq
        exact heq
      exact hw1 (by rw [← hq, hqj, ← periodic_mod_eq_p23 hper j])
    · exact hdisj (q % s.k) (by rw [hq]; exact hwCone)
        (by rw [hq]; exact hw1) (by rw [hq]; exact hw2) hw3 hw4
  by_cases hu2 : u = vv (j + 1)
  · have hpj : p % s.k = (j + 1) % s.k :=
      vvModEq_p35 hk0 hper hinj (by rw [hpm, hu2])
    by_cases hw1 : w = vv j
    · refine hdiag.2.2 ?_
      have hqj : q % s.k = j % s.k :=
        vvModEq_p35 hk0 hper hinj (by rw [hqm, hw1])
      rw [hpj, pmSuccMod_p35 hk0 q, hqj, pmSuccMod_p35 hk0 j]
    by_cases hw2 : w = vv (j + 1)
    · exact hdiag.1 (by
        rw [hpj, vvModEq_p35 hk0 hper hinj (by rw [hqm, hw2])])
    by_cases hw3 : vv (q % s.k + 1) = vv j
    · exact hsuccd (q % s.k) w hw3 ⟨αw, βw, hwcoe⟩ hq
    by_cases hw4 : vv (q % s.k + 1) = vv (j + 1)
    · have hqj : q % s.k = j % s.k := by
        have heq := vvModPred_p35 hk0 (vvModEq_p35 hk0 hper hinj hw4)
        rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hk0)] at heq
        exact heq
      exact hw1 (by rw [← hq, hqj, ← periodic_mod_eq_p23 hper j])
    · exact hdisj (q % s.k) (by rw [hq]; exact hwCone)
        (by rw [hq]; exact hw1) (by rw [hq]; exact hw2) hw3 hw4
  · by_cases hu3 : vv (p % s.k + 1) = vv j
    · exact hsuccd (p % s.k) u hu3 ⟨αu, βu, hucoe⟩ hp
    by_cases hu4 : vv (p % s.k + 1) = vv (j + 1)
    · have hpj : p % s.k = j % s.k := by
        have heq := vvModPred_p35 hk0 (vvModEq_p35 hk0 hper hinj hu4)
        rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hk0)] at heq
        exact heq
      exact hu1 (by rw [← hp, ← periodic_mod_eq_p23 hper j]; exact congrArg vv hpj)
    · exact hdisj (p % s.k) (by rw [hp]; exact huCone)
        (by rw [hp]; exact hu1) (by rw [hp]; exact hu2) hu3 hu4
/-! ## planemiss7 rungs (lkgrqui-planemiss7-w3, 2026-10-28)

The (A)-winding closure kit, stage 1 (all private `_p35` new names, zero
sorry, no `open Classical` / `native_decide`):

1. `pmModNeGen_p35` / `pmVvModNe_p35` — modular index-arithmetic helpers.
2. `pmAzimOffPlaneNe_p35` — off-plane azimuth translator (`≠ 0` and `≠ π`).
3. `pmConeRingKill_p35` — no ring vertex (other than the dart pair and
   their cyclic neighbours) lies in the closed dart cone (`fan7`
   cone-disjointness, standalone).
4. `pmNegSideOfPi_p35` — azimuth `π` at dart `j` renders `d` in the plane
   with a strictly negative second coordinate.
5. `pmB2AntiWedge_p35` — in-plane `e` at azimuth `π` off the `b`-ray sits
   in the antipodal wedge (`ce < 0 ∧ de < 0`) and `a` sits at azimuth `π`
   of dart `j+1`.

Insertion point: immediately after `pmFork2Kill_p35`. -/

/-- Generic modular separation: for `0 < c < k` the residue cannot repeat
after a `c`-step. -/
private theorem pmModNeGen_p35 {k : ℕ} (hk0 : 0 < k) {x c : ℕ} (hc0 : 0 < c)
    (hck : c < k) (h : (x + c) % k = x % k) : False := by
  have hr : x % k < k := Nat.mod_lt x hk0
  have hc' : c % k = c := Nat.mod_eq_of_lt hck
  rw [Nat.add_mod, hc'] at h
  rcases Nat.lt_or_ge (x % k + c) k with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have e2 : (x % k + c) % k = (x % k + c - k) % k :=
      Nat.mod_eq_sub_mod hge
    rw [e2, Nat.mod_eq_of_lt (by omega : x % k + c - k < k)] at h
    omega

/-- Vertex-separation transport: distinct residues give distinct vertices. -/
private theorem pmVvModNe_p35 {vv : ℕ → V3} {k : ℕ} (hk0 : 0 < k)
    (hper : Periodic vv k)
    (hinj : ∀ x y : ℕ, x < k → y < k → x ≠ y → vv x ≠ vv y)
    {x y : ℕ} (hxy : x % k ≠ y % k) : vv x ≠ vv y := by
  intro heq
  exact hxy (vvModEq_p35 hk0 hper hinj heq)

/-- The anti-ray double for the `a`-line. -/
private theorem pmNegCollA_p35 {a b : V3} (ha0 : a ≠ 0)
    (hnc : ¬ Collinear3 0 a b) : ¬ Collinear3 0 a (-b) := by
  intro hcol
  obtain ⟨lam, hlam⟩ := (collinear3_iff_smul (v := (0:V3)) (w := a)
    (w1 := (-b)) ha0).mp hcol
  refine hnc ((collinear3_iff_smul (v := (0:V3)) (w := a) (w1 := b) ha0).mpr
    ⟨-lam, ?_⟩)
  have hz : (-b - 0 : V3) = -(b - 0) := by
    simp
  have hz2 : b - 0 = -(lam • (a - 0)) := by
    rw [hz] at hlam
    rw [← hlam]
    simp
  rw [hz2, neg_smul]

/-- The `affGt {0, a} {-b}` side conditions bundle. -/
private theorem pmNegBNe_p35 {a b : V3} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hnc : ¬ Collinear3 0 a b) :
    (0:V3) ≠ a ∧ (-b) ≠ (0:V3) ∧ (-b) ≠ a := by
  refine ⟨Ne.symm ha0, ?_, ?_⟩
  · intro he
    rw [neg_eq_zero] at he
    exact hb0 he
  · intro he
    refine hnc ((collinear3_iff_smul (v := (0:V3)) (w := a) (w1 := b) ha0).mpr
      ⟨-1, ?_⟩)
    have hb : b = -a := by
      rw [← he]
      simp
    rw [hb]
    simp [neg_one_smul, sub_zero]

/-- **(A)-rung C1 (pm7): off-plane azimuth translator** — a point strictly
off the `(a, b)` plane sits at an azimuth that is neither `0` nor `π`. -/
private theorem pmAzimOffPlaneNe_p35 {a b x : V3} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hnc : ¬ Collinear3 0 a b)
    (hx : ∀ s t : ℝ, x - 0 ≠ s • (a - 0) + t • (b - 0)) :
    azim 0 a b x ≠ 0 ∧ azim 0 a b x ≠ Real.pi := by
  have hcolx : ¬ Collinear3 0 a x := by
    intro hcol
    obtain ⟨lam, hlam⟩ := (collinear3_iff_smul (v := (0:V3)) (w := a)
      (w1 := x) ha0).mp hcol
    exact hx lam 0 (by rw [hlam]; simp)
  refine ⟨fun h0 => ?_, fun hpi => ?_⟩
  · obtain ⟨c₁, hc₁, d₁, hd₁⟩ :=
      (affGt_pair_iff (v0 := (0:V3)) (v1 := a) (x := b) (y := x)
        (Ne.symm ha0) hb0 (fun he => hnc (by rw [he]; exact collinear3_pair_right rfl))).mp
        ((azim_eq_zero_iff_alt (v0 := (0:V3)) (v1 := a) (w := b) hnc hcolx).mp h0)
    exact hx d₁ c₁ (by rw [hd₁]; exact add_comm _ _)
  · have hnegb := pmNegCollA_p35 ha0 hnc
    obtain ⟨ha0', hb0', hba⟩ := pmNegBNe_p35 ha0 hb0 hnc
    have hπb : azim 0 a b (-b) = Real.pi :=
      pmAzimPlaneNeg_p35 ha0 hb0 hnc (x := -b) (s := 0) (t := -1)
        (by simp) (by norm_num)
    obtain ⟨c₁, hc₁, d₁, hd₁⟩ :=
      (affGt_pair_iff (v0 := (0:V3)) (v1 := a) (x := -b) (y := x)
        ha0' hb0' hba).mp
        ((azim_eq_azim_iff (v0 := (0:V3)) (v1 := a) (w := b) (x := -b) (y := x)
          hnc hnegb hcolx).mp (by rw [hπb, hpi]))
    exact hx d₁ (-c₁) (by rw [hd₁]; module)

/-- **(A)-rung C2 (pm7): the standalone dart-cone ring kill** — a ring
vertex in the closed cone `affGe {0} {vv j, vv (j+1)}` must meet the dart
pair or their immediate cyclic neighbours, else the `fan7` cone
disjointness is violated. -/
private theorem pmConeRingKill_p35 {s : ScsV39} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hk4 : 4 ≤ s.k) (j i : ℕ)
    (hz : vv i ∈ affGe ({0} : Set V3) {vv j, vv (j + 1)})
    (h1 : vv i ≠ vv j) (h2 : vv i ≠ vv (j + 1))
    (h3 : vv (i + 1) ≠ vv j) (h4 : vv (i + 1) ≠ vv (j + 1)) : False := by
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := fanOfBB_p35 hk4 hBB hE hFF
  have hf7 := hfan'.2.2.2.2.2
  have hvne : ∀ m : ℕ, vv m ≠ (0:V3) := by
    intro m hm
    exact hfan'.2.2.2.1 (hm ▸ (Set.mem_range.mpr ⟨m, rfl⟩ : vv m ∈ Set.range vv))
  have hEj : ({vv j, vv (j + 1)} : Set V3) ∈ E := (dartEdgeMems_p35 hk3 hper hE j).1
  have hncdi : ¬ Collinear3 0 (vv i) (vv (i + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨i, rfl⟩)
  have hz2 : vv i ∈ affGe ({0} : Set V3) {vv i, vv (i + 1)} :=
    pmSelfCone_p35 (hvne i) (hvne (i + 1)) (fun he =>
      hncdi (by rw [he]; exact collinear3_pair_right rfl))
  have hEi : ({vv i, vv (i + 1)} : Set V3) ∈ E := (dartEdgeMems_p35 hk3 hper hE i).1
  have hempty : ({vv j, vv (j + 1)} ∩ {vv i, vv (i + 1)} : Set V3) = ∅ := by
    ext z'
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.notMem_empty, iff_false]
    intro hcon
    obtain ⟨hA, hB⟩ := hcon
    rcases hA with hA' | hA' <;> rcases hB with hB' | hB'
    · exact h1 (hB'.symm.trans hA')
    · exact h3 (hB'.symm.trans hA')
    · exact h2 (hB'.symm.trans hA')
    · exact h4 (hB'.symm.trans hA')
  have hz0 := hf7 {vv j, vv (j + 1)}
    (Set.mem_union_left {s | ∃ v ∈ Set.range vv, s = {v}} hEj) {vv i, vv (i + 1)}
    (Set.mem_union_left {s | ∃ v ∈ Set.range vv, s = {v}} hEi)
  rw [hempty] at hz0
  have hmem : vv i ∈ (affGe ({0} : Set V3) (∅ : Set V3)) := by
    rw [← hz0]
    exact Set.mem_inter hz hz2
  simp only [affGe, Affsign, Set.mem_setOf_eq] at hmem
  rw [Set.union_empty] at hmem
  obtain ⟨f, hf, hz, -, -⟩ := hmem
  have hto : hf.toFinset = {0} := Set.Finite.toFinset_singleton
  rw [hto] at hz
  simp at hz
  exact hvne i hz

/-- **(A)-rung C3 (pm7): the `π`-side rendering of the span vertex** — at
azimuth `π` the dart-`(j+k-1)` vertex sits in the dart-`j` plane with a
strictly negative second coordinate. -/
private theorem pmNegSideOfPi_p35 {a b d : V3} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hnc : ¬ Collinear3 0 a b) (hπ : azim 0 a b d = Real.pi) :
    ∃ γ β : ℝ, d - 0 = γ • (a - 0) + β • (b - 0) ∧ β < 0 := by
  have hnad : ¬ Collinear3 0 a d := by
    intro hcol
    rw [azimAxis_p35 hcol] at hπ
    have := Real.pi_pos
    linarith
  have hnegb := pmNegCollA_p35 ha0 hnc
  obtain ⟨ha0', hb0', hba⟩ := pmNegBNe_p35 ha0 hb0 hnc
  have hπb : azim 0 a b (-b) = Real.pi :=
    pmAzimPlaneNeg_p35 ha0 hb0 hnc (x := -b) (s := 0) (t := -1)
      (by simp) (by norm_num)
  obtain ⟨c₁, hc₁, d₁, hd₁⟩ :=
    (affGt_pair_iff (v0 := (0:V3)) (v1 := a) (x := -b) (y := d)
      ha0' hb0' hba).mp
      ((azim_eq_azim_iff (v0 := (0:V3)) (v1 := a) (w := b) (x := -b) (y := d)
        hnc hnegb hnad).mp (by rw [hπb, hπ]))
  refine ⟨d₁, -c₁, ?_, by linarith⟩
  rw [hd₁]
  module

/-- **(A)-rung C4 (pm7): the antipodal wedge** — an in-plane `e` at azimuth
`π` off the `b`-ray has both dart coordinates negative, and `a` sits at
azimuth `π` of the `(b, e)` frame. -/
private theorem pmB2AntiWedge_p35 {a b e : V3} {ce de : ℝ} (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (he0 : e ≠ 0) (hnc : ¬ Collinear3 0 a b)
    (hnce : ¬ Collinear3 0 b e)
    (hπe : azim 0 a b e = Real.pi)
    (heM : e - 0 = ce • (a - 0) + de • (b - 0))
    (hne : azim 0 b e a ≠ 0) :
    ce < 0 ∧ de < 0 ∧ azim 0 b e a = Real.pi := by
  have hde : de < 0 := by
    rcases lt_trichotomy de 0 with h | h0 | h
    · exact h
    · exfalso
      have h0' := pmAzimPlanePos_p35 ha0 hb0 hnc heM (le_of_eq h0.symm)
      rw [h0'] at hπe
      have := Real.pi_pos
      linarith
    · exfalso
      have h0' := pmAzimPlanePos_p35 ha0 hb0 hnc heM (le_of_lt h)
      rw [h0'] at hπe
      have := Real.pi_pos
      linarith
  have hce0 : ce ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at heM
    exact hnce ((collinear3_iff_smul (v := (0:V3)) (w := b) (w1 := e)
      hb0).mpr ⟨de, heM⟩)
  have hstep : ce • (a - 0) = (e - 0) - de • (b - 0) := by
    rw [heM, add_sub_cancel_right]
  have haM : a - 0 = (-(de / ce)) • (b - 0) + (1 / ce) • (e - 0) := by
    refine (smul_right_injective V3 hce0).eq_iff.mp ?_
    rw [hstep, smul_add, smul_smul, mul_neg, smul_smul]
    have hz0 : ce * (1 / ce) = 1 := by
      rw [one_div, mul_inv_cancel₀ hce0]
    have hz1 : ce * (de / ce) = de := by
      rw [mul_comm, div_mul_cancel₀ _ hce0]
    rw [hz1, hz0, one_smul, neg_smul, sub_eq_add_neg, add_comm]
  rcases lt_trichotomy ce 0 with hce | hce0' | hce
  · refine ⟨hce, hde, ?_⟩
    have hinv : (1:ℝ) / ce < 0 := by
      rw [one_div]
      exact inv_lt_zero.mpr hce
    exact pmAzimPlaneNeg_p35 hb0 he0 hnce haM hinv
  · exact absurd hce0' hce0
  · exfalso
    have hinv : (0:ℝ) < 1 / ce := by
      rw [one_div]
      exact inv_pos.mpr hce
    exact hne (pmAzimPlanePos_p35 hb0 he0 hnce haM (le_of_lt hinv))

/-- auxiliary (pm7): the contradiction engine once the Case-A successor is
known in-plane — every placement dies except the negative-`a`-coefficient
winding-order survivor. -/
private theorem pmEOffPlaneAux_p35 {s : ScsV39} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hk4 : 4 ≤ s.k) (j : ℕ)
    (hb0 : vv j ≠ (0:V3)) (hc0 : vv (j + 1) ≠ (0:V3))
    (he0 : vv (j + 1 + 1) ≠ (0:V3))
    (hbc : vv j ≠ vv (j + 1)) (hncbc : ¬ Collinear3 0 (vv j) (vv (j + 1)))
    (hv1 : vv (j + 1 + 1) ≠ vv j) (hv2 : vv (j + 1 + 1) ≠ vv (j + 1))
    (hv3 : vv (j + 2 + 1) ≠ vv j) (hv4 : vv (j + 2 + 1) ≠ vv (j + 1))
    (hθlt : azim 0 (vv j) (vv (j + 1)) (vv (j + s.k - 1)) < Real.pi)
    (heM : ∃ c d : ℝ, vv (j + 1 + 1) - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0)) :
    ∃ ce de : ℝ, vv (j + 1 + 1) - 0 = ce • (vv j - 0) + de • (vv (j + 1) - 0) ∧
      ce < 0 := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := fanOfBB_p35 hk4 hBB hE hFF
  have hθne := dartSpanNeCyc_p35 hk3 hper hinj hE j hfan'
  obtain ⟨ce, de, heM'⟩ := heM
  rcases azimPlanePlace_p35 hb0 hc0 hncbc ⟨ce, de, heM'⟩ with h0e | hπe
  · -- azimuth 0: on-axis or off-axis half-plane
    by_cases hcolae : Collinear3 0 (vv j) (vv (j + 1 + 1))
    · obtain ⟨lam, hlam⟩ := (collinear3_iff_smul (v := (0:V3)) (w := vv j)
        (w1 := vv (j + 1 + 1)) hb0).mp hcolae
      rcases lt_trichotomy lam 0 with hlam0 | hlam00 | hlam0p
      · exact ⟨lam, 0, by rw [hlam]; simp, hlam0⟩
      · exfalso
        simp only [hlam00, zero_smul, add_zero] at hlam
        exact he0 (by simpa using hlam)
      · exfalso
        refine pmConeRingKill_p35 hscs hBB hE hFF hk4 j (j + 2) ?_ hv1 hv2 hv3 hv4
        exact pmConeMem_p35 hb0 hc0 hbc (le_of_lt hlam0p) (by norm_num)
          (show vv (j + 1 + 1) - 0 = lam • (vv j - 0) + (0:ℝ) • (vv (j + 1) - 0)
            from by rw [hlam]; simp)
    · obtain ⟨c₁, hc₁, d₁, hd₁⟩ :=
        (affGt_pair_iff (v0 := (0:V3)) (v1 := vv j) (x := vv (j + 1))
          (y := vv (j + 1 + 1)) (Ne.symm hb0) hc0
          (fun heq => hbc heq.symm)).mp
          ((azim_eq_zero_iff_alt (v0 := (0:V3)) (v1 := vv j)
            (w := vv (j + 1)) hncbc hcolae).mp h0e)
      rcases lt_trichotomy d₁ 0 with hd0 | hd00 | hd
      · exact ⟨d₁, c₁, by rw [hd₁]; exact add_comm _ _, hd0⟩
      · exfalso
        refine pmConeRingKill_p35 hscs hBB hE hFF hk4 j (j + 2) ?_ hv1 hv2 hv3 hv4
        exact pmConeMem_p35 hb0 hc0 hbc (le_of_eq hd00.symm) (le_of_lt hc₁)
          (show vv (j + 1 + 1) - 0 = d₁ • (vv j - 0) + c₁ • (vv (j + 1) - 0)
            from by rw [hd₁]; exact add_comm _ _)
      · exfalso
        refine pmConeRingKill_p35 hscs hBB hE hFF hk4 j (j + 2) ?_ hv1 hv2 hv3 hv4
        exact pmConeMem_p35 hb0 hc0 hbc (le_of_lt hd) (le_of_lt hc₁)
          (show vv (j + 1 + 1) - 0 = d₁ • (vv j - 0) + c₁ • (vv (j + 1) - 0)
            from by rw [hd₁]; exact add_comm _ _)
  · -- azimuth π: above the sector ceiling θ < π
    exfalso
    obtain ⟨hsand, -⟩ := wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan j
    have hle := (hsand (vv (j + 1 + 1)) (Set.mem_range.mpr ⟨j + 2, rfl⟩)).2
    rw [hπe] at hle
    have := Real.pi_pos
    linarith

/-- **(A)-rung D1 (pm7): the Case-A fork** — with the sector span strictly
below `π`, the successor vertex `e := vv (j+2)` is either strictly off the
dart-`j` face plane (the Fork-2 input) or carries a negative `a`-coefficient
(the winding-order survivor). -/
theorem pmEOffPlaneOfLtPi_p35 {s : ScsV39} {p q : ℕ} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (j : ℕ)
    (hθlt : azim 0 (vv j) (vv (j + 1)) (vv (j + s.k - 1)) < Real.pi) :
    ¬ (∃ c d : ℝ, vv (j + 1 + 1) - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0)) ∨
      (∃ ce de : ℝ, vv (j + 1 + 1) - 0 = ce • (vv j - 0) + de • (vv (j + 1) - 0) ∧
        ce < 0) := by
  have hk4 : 4 ≤ s.k := diagKGe4_p35 hscs hdiag
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := fanOfBB_p35 hk4 hBB hE hFF
  have hvne : ∀ m : ℕ, vv m ≠ (0:V3) := by
    intro m hm
    exact hfan'.2.2.2.1 (hm ▸ (Set.mem_range.mpr ⟨m, rfl⟩ : vv m ∈ Set.range vv))
  have hb0 : vv j ≠ (0:V3) := hvne j
  have hc0 : vv (j + 1) ≠ (0:V3) := hvne (j + 1)
  have he0 : vv (j + 1 + 1) ≠ (0:V3) := hvne (j + 1 + 1)
  have hncbc : ¬ Collinear3 0 (vv j) (vv (j + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨j, rfl⟩)
  have hbc : vv j ≠ vv (j + 1) := by
    intro he
    exact hncbc (by rw [he]; exact collinear3_pair_right rfl)
  have hm22 : (j + 2) % s.k ≠ j % s.k := fun hh =>
    pmModNeGen_p35 hk0 (x := j) (c := 2) (by omega) (by omega) hh
  have hm21 : (j + 2) % s.k ≠ (j + 1) % s.k := fun hh =>
    pmModNeGen_p35 hk0 (x := j + 1) (c := 1) (by omega) (by omega) hh
  have hm30 : (j + 3) % s.k ≠ j % s.k := fun hh =>
    pmModNeGen_p35 hk0 (x := j) (c := 3) (by omega) (by omega) hh
  have hm31 : (j + 3) % s.k ≠ (j + 1) % s.k := fun hh =>
    pmModNeGen_p35 hk0 (x := j + 1) (c := 2) (by omega) (by omega) hh
  have hv1 : vv (j + 1 + 1) ≠ vv j := pmVvModNe_p35 hk0 hper hinj hm22
  have hv2 : vv (j + 1 + 1) ≠ vv (j + 1) := pmVvModNe_p35 hk0 hper hinj hm21
  have hv3 : vv (j + 2 + 1) ≠ vv j := pmVvModNe_p35 hk0 hper hinj hm30
  have hv4 : vv (j + 2 + 1) ≠ vv (j + 1) := pmVvModNe_p35 hk0 hper hinj hm31
  by_cases heM : ∃ c d : ℝ, vv (j + 1 + 1) - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0)
  · exact Or.inr (pmEOffPlaneAux_p35 hscs hBB hE hFF hk4 j hb0 hc0 he0 hbc hncbc
      hv1 hv2 hv3 hv4 hθlt heM)
  · exact Or.inl heM

/-- **(A)-rung D2 (pm7): the `θ = π` root reducer** — at a flat sector the
span vertex `d` renders on the negative `b`-side; and (i) if `e` is off the
plane both endpoints carry `α ≥ 0` (the half-plane data), while (ii) if `e`
is in the plane it either carries a negative `a`-coefficient (the
winding-order survivor) or sits in the antipodal wedge with the dart-`(j+1)`
sector flat. -/
theorem pmBRootReduce_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (j : ℕ)
    (hu : ∃ c d : ℝ, u - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hw : ∃ c d : ℝ, w - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hθπ : azim 0 (vv j) (vv (j + 1)) (vv (j + s.k - 1)) = Real.pi) :
    (∃ γ β : ℝ, vv (j + s.k - 1) - 0 = γ • (vv j - 0) + β • (vv (j + 1) - 0) ∧ β < 0) ∧
      ((¬ ∃ ce de : ℝ, vv (j + 1 + 1) - 0 = ce • (vv j - 0) + de • (vv (j + 1) - 0)) →
        (∀ cu du : ℝ, u - 0 = cu • (vv j - 0) + du • (vv (j + 1) - 0) → 0 ≤ cu) ∧
        (∀ cw dw : ℝ, w - 0 = cw • (vv j - 0) + dw • (vv (j + 1) - 0) → 0 ≤ cw)) ∧
      ((∃ ce de : ℝ, vv (j + 1 + 1) - 0 = ce • (vv j - 0) + de • (vv (j + 1) - 0)) →
        (∃ ce de : ℝ, vv (j + 1 + 1) - 0 = ce • (vv j - 0) + de • (vv (j + 1) - 0) ∧
            ce < 0) ∨
        ((∃ ce de : ℝ, vv (j + 1 + 1) - 0 = ce • (vv j - 0) + de • (vv (j + 1) - 0) ∧
            ce < 0 ∧ de < 0) ∧
          azim 0 (vv (j + 1)) (vv (j + 1 + 1)) (vv j) = Real.pi)) := by
  have hk4 : 4 ≤ s.k := diagKGe4_p35 hscs hdiag
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := fanOfBB_p35 hk4 hBB hE hFF
  have hvne : ∀ m : ℕ, vv m ≠ (0:V3) := by
    intro m hm
    exact hfan'.2.2.2.1 (hm ▸ (Set.mem_range.mpr ⟨m, rfl⟩ : vv m ∈ Set.range vv))
  have hb0 : vv j ≠ (0:V3) := hvne j
  have hc0 : vv (j + 1) ≠ (0:V3) := hvne (j + 1)
  have he0 : vv (j + 1 + 1) ≠ (0:V3) := hvne (j + 1 + 1)
  have hncbc : ¬ Collinear3 0 (vv j) (vv (j + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨j, rfl⟩)
  have hbc : vv j ≠ vv (j + 1) := by
    intro he
    exact hncbc (by rw [he]; exact collinear3_pair_right rfl)
  have hncbe : ¬ Collinear3 0 (vv (j + 1)) (vv (j + 1 + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨j + 1, rfl⟩)
  have hm22 : (j + 2) % s.k ≠ j % s.k := fun hh =>
    pmModNeGen_p35 hk0 (x := j) (c := 2) (by omega) (by omega) hh
  have hm21 : (j + 2) % s.k ≠ (j + 1) % s.k := fun hh =>
    pmModNeGen_p35 hk0 (x := j + 1) (c := 1) (by omega) (by omega) hh
  have hm30 : (j + 3) % s.k ≠ j % s.k := fun hh =>
    pmModNeGen_p35 hk0 (x := j) (c := 3) (by omega) (by omega) hh
  have hm31 : (j + 3) % s.k ≠ (j + 1) % s.k := fun hh =>
    pmModNeGen_p35 hk0 (x := j + 1) (c := 2) (by omega) (by omega) hh
  have hv1 : vv (j + 1 + 1) ≠ vv j := pmVvModNe_p35 hk0 hper hinj hm22
  have hv2 : vv (j + 1 + 1) ≠ vv (j + 1) := pmVvModNe_p35 hk0 hper hinj hm21
  have hv3 : vv (j + 2 + 1) ≠ vv j := pmVvModNe_p35 hk0 hper hinj hm30
  have hv4 : vv (j + 2 + 1) ≠ vv (j + 1) := pmVvModNe_p35 hk0 hper hinj hm31
  refine ⟨pmNegSideOfPi_p35 hb0 hc0 hncbc hθπ, ?_, ?_⟩
  · -- the B1 half-plane arm
    intro heP
    have hxe : ∀ s_ t : ℝ, vv (j + 1 + 1) - 0 ≠ s_ • (vv j - 0) +
        t • (vv (j + 1) - 0) := fun s_ t hst => heP ⟨s_, t, hst⟩
    obtain ⟨h0ne, hπne⟩ := pmAzimOffPlaneNe_p35 hb0 hc0 hncbc hxe
    have hcolae : ¬ Collinear3 0 (vv j) (vv (j + 1 + 1)) := by
      intro hcol
      obtain ⟨lam, hlam⟩ := (collinear3_iff_smul (v := (0:V3)) (w := vv j)
        (w1 := vv (j + 1 + 1)) hb0).mp hcol
      exact heP ⟨lam, 0, by rw [hlam]; simp⟩
    obtain ⟨hsand, -⟩ := wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan j
    have hle := (hsand (vv (j + 1 + 1)) (Set.mem_range.mpr ⟨j + 2, rfl⟩)).2
    have hlt : azim 0 (vv j) (vv (j + 1)) (vv (j + 1 + 1)) < Real.pi :=
      lt_of_le_of_ne (hle.trans_eq hθπ) hπne
    have h0lt : 0 < azim 0 (vv j) (vv (j + 1)) (vv (j + 1 + 1)) :=
      lt_of_le_of_ne (azim_nonneg 0 (vv j) (vv (j + 1)) (vv (j + 1 + 1)))
        (Ne.symm h0ne)
    have hbed : (0:ℝ) < (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (vv (j + 1 + 1) : Fin 3 → ℝ) := by
      simpa [sub_zero] using cross_dot_fully_surrounded_fan (x := 0)
        (v1 := vv j) (v := vv (j + 1)) (u1 := vv (j + 1 + 1)) hcolae hncbc h0lt hlt
    refine ⟨fun cu du hcu => pmAlphaGe_p35
      (pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan (j + 1) u
        (Set.mem_range.mpr ⟨p % s.k, hp⟩)) hcu hbed,
      fun cw dw hcw => pmAlphaGe_p35
      (pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan (j + 1) w
        (Set.mem_range.mpr ⟨q % s.k, hq⟩)) hcw hbed⟩
  · -- the B2 antipodal-wedge arm
    intro h
    obtain ⟨ce, de, heM⟩ := h
    rcases azimPlanePlace_p35 hb0 hc0 hncbc ⟨ce, de, heM⟩ with h0e | hπe
    · -- azimuth 0: negative `a`-coefficient or the cone kill
      by_cases hcolae : Collinear3 0 (vv j) (vv (j + 1 + 1))
      · obtain ⟨lam, hlam⟩ := (collinear3_iff_smul (v := (0:V3)) (w := vv j)
          (w1 := vv (j + 1 + 1)) hb0).mp hcolae
        rcases lt_trichotomy lam 0 with hlam0 | hlam00 | hlam0p
        · exact Or.inl ⟨lam, 0, by rw [hlam]; simp, hlam0⟩
        · exfalso
          simp only [hlam00, zero_smul, add_zero] at hlam
          exact he0 (by simpa using hlam)
        · exfalso
          refine pmConeRingKill_p35 hscs hBB hE hFF hk4 j (j + 2) ?_ hv1 hv2 hv3 hv4
          exact pmConeMem_p35 hb0 hc0 hbc (le_of_lt hlam0p) (by norm_num)
            (show vv (j + 1 + 1) - 0 = lam • (vv j - 0) + (0:ℝ) • (vv (j + 1) - 0)
              from by rw [hlam]; simp)
      · obtain ⟨c₁, hc₁, d₁, hd₁⟩ :=
          (affGt_pair_iff (v0 := (0:V3)) (v1 := vv j) (x := vv (j + 1))
            (y := vv (j + 1 + 1)) (Ne.symm hb0) hc0
            (fun heq => hbc heq.symm)).mp
            ((azim_eq_zero_iff_alt (v0 := (0:V3)) (v1 := vv j)
              (w := vv (j + 1)) hncbc hcolae).mp h0e)
        rcases lt_trichotomy d₁ 0 with hd0 | hd00 | hd
        · exact Or.inl ⟨d₁, c₁, by rw [hd₁]; exact add_comm _ _, hd0⟩
        · exfalso
          refine pmConeRingKill_p35 hscs hBB hE hFF hk4 j (j + 2) ?_ hv1 hv2 hv3 hv4
          exact pmConeMem_p35 hb0 hc0 hbc (le_of_eq hd00.symm) (le_of_lt hc₁)
            (show vv (j + 1 + 1) - 0 = d₁ • (vv j - 0) + c₁ • (vv (j + 1) - 0)
              from by rw [hd₁]; exact add_comm _ _)
        · exfalso
          refine pmConeRingKill_p35 hscs hBB hE hFF hk4 j (j + 2) ?_ hv1 hv2 hv3 hv4
          exact pmConeMem_p35 hb0 hc0 hbc (le_of_lt hd) (le_of_lt hc₁)
            (show vv (j + 1 + 1) - 0 = d₁ • (vv j - 0) + c₁ • (vv (j + 1) - 0)
              from by rw [hd₁]; exact add_comm _ _)
    · -- azimuth π: the antipodal wedge + flat dart-(j+1) sector
      have hne := dartSpanNeCyc_p35 hk3 hper hinj hE (j + 1) hfan'
      rw [show (j + 1) + s.k - 1 = j + s.k from by omega,
        wedgeVvAddK_p35 hper j] at hne
      obtain ⟨hce, hde, hθ1⟩ := pmB2AntiWedge_p35 hb0 hc0 he0 hncbc hncbe hπe
        heM hne
      exact Or.inr ⟨⟨ce, de, heM, ⟨hce, hde⟩⟩, hθ1⟩

/-! ## planemiss8 rungs (lkgrqui-planemiss8-w3, 2026-10-28)

The winding-order residual root kit (all conditional, zero sorry): with the
R-tilt / R-flat survivor data in hand these rungs globalize the dart
half-space to the whole ring (every ring vertex on the closed `(a×b)`-side
of the dart-`j` face plane), flatten the successor sector (`θ_{j+1} = π`),
and detect the capped-vertex quadrant (an in-plane ring vertex whose capped
neighbor is strictly above the face plane sits in a forced `(α, β)`-quadrant
— the pm7 DELIVERY sign algebra `det(x, x⁺, ·)`).  Insertion point: after
`pmBRootReduce_p35`, before `pmPlaneCrowding_p35`. -/

/-- (pm8) Cross of the rendered successor against the dart pair: with `e`
rendered on the dart face as `ce•a + de•b`, `cross(b, e) = -ce • cross(a, b)`. -/
private theorem pmCrossSuccNeg_p35 {a b e : V3} {ce de : ℝ}
    (heM : e - 0 = ce • (a - 0) + de • (b - 0)) :
    (crossProduct (b : Fin 3 → ℝ) (e : Fin 3 → ℝ))
      = -ce • (crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)) := by
  simp only [sub_zero] at heM
  have hecoe : (e : Fin 3 → ℝ) = ce • (a : Fin 3 → ℝ) + de • (b : Fin 3 → ℝ) :=
    congrArg (fun w : V3 => (w : Fin 3 → ℝ)) heM
  have hbb : crossProduct (b : Fin 3 → ℝ) (b : Fin 3 → ℝ) = 0 := cross_self _
  have hba : crossProduct (b : Fin 3 → ℝ) (a : Fin 3 → ℝ)
      = -(crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)) :=
    (cross_anticomm (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)).symm
  rw [hecoe, pmCrossAddR_p35, pmCrossSmulR_p35, pmCrossSmulR_p35, hba, hbb]
  module

/-- (pm8) Cross of a rendered plane vector against the `a`-ray: with `x`
rendered as `γ•a + β•b`, `cross(x, a) = -β • cross(a, b)`. -/
private theorem pmCrossPredNeg_p35 {a b x : V3} {γ β : ℝ}
    (hxM : x - 0 = γ • (a - 0) + β • (b - 0)) :
    (crossProduct (x : Fin 3 → ℝ) (a : Fin 3 → ℝ))
      = -β • (crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)) := by
  simp only [sub_zero] at hxM
  have hxcoe : (x : Fin 3 → ℝ) = γ • (a : Fin 3 → ℝ) + β • (b : Fin 3 → ℝ) :=
    congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hxM
  have haa : crossProduct (a : Fin 3 → ℝ) (a : Fin 3 → ℝ) = 0 := cross_self _
  have hba : crossProduct (b : Fin 3 → ℝ) (a : Fin 3 → ℝ)
      = -(crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)) :=
    (cross_anticomm (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)).symm
  rw [hxcoe, pmCrossAddL_p35, pmCrossSmulL_p35, pmCrossSmulL_p35, haa, hba]
  module

/-- **(pm8) R-tilt half-space globalizer**: whenever the successor vertex
`vv (j+2)` sits in the dart-`j` face plane with a strictly negative
`a`-coefficient (the winding-order survivor of `pmEOffPlaneOfLtPi_p35`, and
likewise the `pmBRootReduce_p35` in-plane survivor/antipodal leaves), the
dart-`(j+1)` half-space globalizes: every ring vertex lies on the closed
`(a×b)`-side of the dart-`j` face plane. -/
theorem pmTiltUpperHalf_p35 {s : ScsV39} {p q : ℕ} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF) (j : ℕ)
    (hsurv : ∃ ce de : ℝ, vv (j + 1 + 1) - 0 = ce • (vv j - 0) + de • (vv (j + 1) - 0) ∧
      ce < 0)
    (y : V3) (hy : y ∈ Set.range vv) :
    (0:ℝ) ≤ (crossProduct (vv j : Fin 3 → ℝ) (vv (j + 1) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ) := by
  have hk4 : 4 ≤ s.k := diagKGe4_p35 hscs hdiag
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  obtain ⟨ce, de, heM, hce⟩ := hsurv
  have h1 := pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan (j + 1) y hy
  rw [pmCrossSuccNeg_p35 heM, pmDotSmulL_p35] at h1
  have hpos : (0:ℝ) < -ce := neg_pos.mpr hce
  by_contra hneg
  exact absurd (mul_neg_of_pos_of_neg hpos (lt_of_not_ge hneg)) (not_lt.mpr h1)

/-- **(pm8) R-flat(a) half-space globalizer**: whenever the span vertex
`d := vv (j+k-1)` sits in the dart-`j` face plane on the negative `b`-side
(the `pmBRootReduce_p35` flat-sector data), the dart-`(j+k-1)` half-space
globalizes: every ring vertex lies on the closed `(a×b)`-side of the face
plane. -/
theorem pmFlatAUpperHalf_p35 {s : ScsV39} {p q : ℕ} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF) (j : ℕ)
    (hdsurv : ∃ γ β : ℝ, vv (j + s.k - 1) - 0 = γ • (vv j - 0) + β • (vv (j + 1) - 0) ∧
      β < 0)
    (y : V3) (hy : y ∈ Set.range vv) :
    (0:ℝ) ≤ (crossProduct (vv j : Fin 3 → ℝ) (vv (j + 1) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ) := by
  have hk4 : 4 ≤ s.k := diagKGe4_p35 hscs hdiag
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  obtain ⟨γ, β, hdM, hβ⟩ := hdsurv
  have h1 := pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan (j + s.k - 1) y hy
  have hvk : vv ((j + s.k - 1) + 1) = vv j := by
    rw [show (j + s.k - 1) + 1 = j + s.k from by omega]
    exact wedgeVvAddK_p35 hBB.2.1 j
  rw [hvk, pmCrossPredNeg_p35 hdM, pmDotSmulL_p35] at h1
  have hpos : (0:ℝ) < -β := neg_pos.mpr hβ
  by_contra hneg
  exact absurd (mul_neg_of_pos_of_neg hpos (lt_of_not_ge hneg)) (not_lt.mpr h1)

/-- (pm9) Collinearity is symmetric in the last two arguments. -/
private theorem pmCollSwap_p35 {a b : V3} (h : Collinear3 0 a b) : Collinear3 0 b a := by
  have hset : ({0, a, b} : Set V3) = {0, b, a} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  show Collinear ℝ ({0, b, a} : Set V3)
  rw [← hset]
  exact h

/-- (pm9) Zero-equality transport through the coercion. -/
theorem pmOfLpEqZero_p35 {u : V3} (h : ((u : Fin 3 → ℝ)) = 0) :
    u = (0:V3) := by
  have h2 : ‖u‖ ^ 2 = 0 := by
    rw [pmNormSqDot_p35, h, zero_dotProduct]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)

/-- (pm9) Coercion translation for the normal axis (the type-gap piece):
the coerced cross product reads back as the Pi-side cross product. -/
private theorem pmNormalAxisCoe_p35 {a b : V3} :
    ((WithLp.toLp 2 (crossProduct ((a : V3) : Fin 3 → ℝ)
        ((b : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ)
      = crossProduct ((a : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ) :=
  WithLp.ofLp_toLp 2 _

/-- (pm9) The normal axis is nonzero whenever the dart pair spans a plane. -/
theorem pmNormalAxisNe_p35 {a b : V3} (ha0 : a ≠ (0:V3))
    (hncab : ¬ Collinear3 0 a b) :
    (WithLp.toLp 2 (crossProduct ((a : V3) : Fin 3 → ℝ)
        ((b : V3) : Fin 3 → ℝ)) : V3) ≠ (0:V3) := by
  intro hz
  have hb0 : b ≠ (0:V3) := by
    intro hbz
    exact hncab (collinear3_pair_left hbz)
  have hli : LinearIndependent ℝ (![((a : V3) : Fin 3 → ℝ),
      ((b : V3) : Fin 3 → ℝ)] : Fin 2 → (Fin 3 → ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · by_contra hg0
      have hsum : (∑ j : Fin 2, g j • (![((a : V3) : Fin 3 → ℝ),
          ((b : V3) : Fin 3 → ℝ)] : Fin 2 → (Fin 3 → ℝ)) j)
          = g 0 • ((a : V3) : Fin 3 → ℝ) + g 1 • ((b : V3) : Fin 3 → ℝ) := by
        simp [Fin.sum_univ_two]
      rw [hsum] at hg
      by_cases hg1 : g 1 = 0
      · rw [hg1, zero_smul, add_zero] at hg
        exact ha0 (pmOfLpEqZero_p35 ((smul_eq_zero.mp hg).resolve_left hg0))
      · refine hncab
          ((collinear3_iff_smul (v := (0:V3)) (w := a) (w1 := b) ha0).mpr
            ⟨-g 0 / g 1, ?_⟩)
        have h1 : g 0 • ((a : V3) : Fin 3 → ℝ) + g 1 • ((b : V3) : Fin 3 → ℝ)
            = 0 := hg
        have h2 : ((b : V3) : Fin 3 → ℝ)
            = (-g 0 / g 1) • ((a : V3) : Fin 3 → ℝ) := by
          have h1' : g 1 • (((b : V3) : Fin 3 → ℝ)
              - (-g 0 / g 1) • ((a : V3) : Fin 3 → ℝ)) = 0 := by
            rw [smul_sub, show g 1 • ((b : V3) : Fin 3 → ℝ)
                = (-g 0) • ((a : V3) : Fin 3 → ℝ) from by
                rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h1,
              show g 1 • ((-g 0 / g 1) • ((a : V3) : Fin 3 → ℝ))
                  = (-g 0) • ((a : V3) : Fin 3 → ℝ) from by
                rw [smul_smul]; field_simp]
            module
          exact sub_eq_zero.mp ((smul_eq_zero.mp h1').resolve_left hg1)
        have h3 := congrArg (WithLp.toLp 2) h2
        rw [WithLp.toLp_smul, WithLp.toLp_ofLp, WithLp.toLp_ofLp] at h3
        rw [sub_zero b, sub_zero a]
        exact h3
    · by_contra hg1
      have hsum : (∑ j : Fin 2, g j • (![((a : V3) : Fin 3 → ℝ),
          ((b : V3) : Fin 3 → ℝ)] : Fin 2 → (Fin 3 → ℝ)) j)
          = g 0 • ((a : V3) : Fin 3 → ℝ) + g 1 • ((b : V3) : Fin 3 → ℝ) := by
        simp [Fin.sum_univ_two]
      rw [hsum] at hg
      by_cases hg0 : g 0 = 0
      · rw [hg0, zero_smul, zero_add] at hg
        exact hg1 ((smul_eq_zero.mp hg).resolve_right
          (fun hc => hb0 (pmOfLpEqZero_p35 hc)))
      · refine hncab (pmCollSwap_p35
          ((collinear3_iff_smul (v := (0:V3)) (w := b) (w1 := a) hb0).mpr
            ⟨-g 1 / g 0, ?_⟩))
        have h1 : g 0 • ((a : V3) : Fin 3 → ℝ) + g 1 • ((b : V3) : Fin 3 → ℝ)
            = 0 := hg
        have h2 : ((a : V3) : Fin 3 → ℝ)
            = (-g 1 / g 0) • ((b : V3) : Fin 3 → ℝ) := by
          have h1' : g 0 • (((a : V3) : Fin 3 → ℝ)
              - (-g 1 / g 0) • ((b : V3) : Fin 3 → ℝ)) = 0 := by
            rw [smul_sub, show g 0 • ((a : V3) : Fin 3 → ℝ)
                = (-g 1) • ((b : V3) : Fin 3 → ℝ) from by
                rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1,
              show g 0 • ((-g 1 / g 0) • ((b : V3) : Fin 3 → ℝ))
                  = (-g 1) • ((b : V3) : Fin 3 → ℝ) from by
                rw [smul_smul]; field_simp]
            module
          exact sub_eq_zero.mp ((smul_eq_zero.mp h1').resolve_left hg0)
        have h3 := congrArg (WithLp.toLp 2) h2
        rw [WithLp.toLp_smul, WithLp.toLp_ofLp, WithLp.toLp_ofLp] at h3
        rw [sub_zero a, sub_zero b]
        exact h3
  have hz0 : (crossProduct ((a : V3) : Fin 3 → ℝ)
      ((b : V3) : Fin 3 → ℝ)) = 0 := by
    have he := pmNormalAxisCoe_p35 (a := a) (b := b)
    rw [hz] at he
    exact he.symm.trans rfl
  exact ((crossProduct_ne_zero_iff_linearIndependent).mpr hli) hz0

/-- (pm9) Orthogonality non-collinearity: a nonzero vector orthogonal to a
nonzero axis is never collinear with it. -/
theorem pmAxisOrthoNC_p35 {ax y : V3} (hax0 : ax ≠ (0:V3)) (hy0 : y ≠ (0:V3))
    (hdot : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) : ¬ Collinear3 0 ax y := by
  intro hcol
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0:V3)) (w := ax) (w1 := y)
    hax0).mp hcol
  have hcoe : ((y : Fin 3 → ℝ)) = c • ((ax : Fin 3 → ℝ)) := by
    simpa [sub_zero] using congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hc
  have hc0 : c ≠ 0 := by
    intro hcz
    rw [hcz, zero_smul] at hcoe
    exact hy0 (pmOfLpEqZero_p35 hcoe)
  have h2 : ((y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ))
      = c * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) := by
    rw [hcoe, pmDotSmulL_p35]
  rw [hdot] at h2
  have haxsq : ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) = 0 := by
    rcases mul_eq_zero.mp h2.symm with hc2 | hax2
    · exact absurd hc2 hc0
    · exact hax2
  exact hax0 (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (by rw [pmNormSqDot_p35]; exact haxsq)))

/-- (pm9) Azimuth-zero rendering against the normal axis: `azim 0 ax a x = 0`
puts the target on the open reference ray plus axis slack
(`x = e•ax + c•a` with `c > 0`). -/
theorem pmAzimNormalRender0_p35 {ax a x : V3} (ha0 : a ≠ (0:V3))
    (hnc : ¬ Collinear3 0 ax a) (hncx : ¬ Collinear3 0 ax x)
    (h : azim 0 ax a x = 0) :
    ∃ e c : ℝ, 0 < c ∧ x - 0 = e • (ax - 0) + c • (a - 0) := by
  obtain ⟨c, hc, e, he⟩ :=
    (affGt_pair_iff (v0 := (0:V3)) (v1 := ax) (x := a) (y := x)
      (fun hz => hnc (by rw [hz]; exact collinear3_of_eq rfl))
      ha0 (fun hz => hnc (by rw [hz]; exact collinear3_pair_right rfl))).mp
    ((azim_eq_zero_iff_alt (v0 := (0:V3)) (v1 := ax) (w := a) (x := x) hnc hncx).mp h)
  exact ⟨e, c, hc, by rw [he]; exact add_comm _ _⟩

/-- (pm9) **Orthogonal-frame cosine identity**: for two nonzero vectors in
the plane orthogonal to the axis, the cosine of their azimuth equals the
scaled dot product. -/
theorem pmAzimOrthoCos_p35 {ax a x : V3} (hax0 : ax ≠ (0:V3))
    (ha0 : a ≠ (0:V3)) (hx0 : x ≠ (0:V3))
    (hnc : ¬ Collinear3 0 ax a) (hncx : ¬ Collinear3 0 ax x)
    (hAA : (a : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hXX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) :
    Real.cos (azim 0 ax a x) * (‖a‖ * ‖x‖) = (a : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ) := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul ax hax0
  obtain ⟨ψ, r1, r2, hr1, hr2, hz1, hz2⟩ :=
    azim_frame_spec (v := (0:V3)) (w := ax) (w1 := a) (w2 := x) hnc hncx hon
      (by simp only [dist_eq_norm, sub_zero]; exact halign) hax0
  set θ : ℝ := azim 0 ax a x with hθdef
  have hA1 : ((a : Fin 3 → ℝ) ⬝ᵥ (f1 : Fin 3 → ℝ)) = r1 * Real.cos ψ := by
    have h := congrArg Complex.re hz1
    simpa [zOf, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re,
      Complex.exp_im, Real.exp_zero] using h
  have hA2 : ((a : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ)) = r1 * Real.sin ψ := by
    have h := congrArg Complex.im hz1
    simpa [zOf, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re,
      Complex.exp_im, Real.exp_zero] using h
  have hX1 : ((x : Fin 3 → ℝ) ⬝ᵥ (f1 : Fin 3 → ℝ))
      = r2 * Real.cos (ψ + θ) := by
    have h := congrArg Complex.re hz2
    simpa [zOf, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re,
      Complex.exp_im, Real.exp_zero] using h
  have hX2 : ((x : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ))
      = r2 * Real.sin (ψ + θ) := by
    have h := congrArg Complex.im hz2
    simpa [zOf, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re,
      Complex.exp_im, Real.exp_zero] using h
  have hcoe3 : ((ax : Fin 3 → ℝ)) = ‖ax‖ • ((f3 : Fin 3 → ℝ)) :=
    congrArg (fun w : V3 => (w : Fin 3 → ℝ)) halign
  have hf3a : ((a : Fin 3 → ℝ) ⬝ᵥ (f3 : Fin 3 → ℝ)) = 0 := by
    rw [hcoe3] at hAA
    rw [pmDotSmulR_p35, dotProduct_comm] at hAA
    exact (mul_eq_zero.mp hAA).resolve_left (norm_ne_zero_iff.mpr hax0)
  have hf3x : ((x : Fin 3 → ℝ) ⬝ᵥ (f3 : Fin 3 → ℝ)) = 0 := by
    rw [hcoe3] at hXX
    rw [pmDotSmulR_p35, dotProduct_comm] at hXX
    exact (mul_eq_zero.mp hXX).resolve_left (norm_ne_zero_iff.mpr hax0)
  have hna : ‖a‖ = r1 := by
    have he := on3_expand hon a
    obtain ⟨h11, h22, h33, h12, h13, h23, -⟩ := hon
    have p11 : ((f1 : Fin 3 → ℝ) ⬝ᵥ (f1 : Fin 3 → ℝ)) = 1 := h11
    have p22 : ((f2 : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ)) = 1 := h22
    have p33 : ((f3 : Fin 3 → ℝ) ⬝ᵥ (f3 : Fin 3 → ℝ)) = 1 := h33
    have p12 : ((f1 : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ)) = 0 := h12
    have p13 : ((f1 : Fin 3 → ℝ) ⬝ᵥ (f3 : Fin 3 → ℝ)) = 0 := h13
    have p23 : ((f2 : Fin 3 → ℝ) ⬝ᵥ (f3 : Fin 3 → ℝ)) = 0 := h23
    have hns : ((a : Fin 3 → ℝ) ⬝ᵥ (a : Fin 3 → ℝ))
        = ((a : Fin 3 → ℝ) ⬝ᵥ (f1 : Fin 3 → ℝ)) ^ 2
          + ((a : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ)) ^ 2
          + ((a : Fin 3 → ℝ) ⬝ᵥ (f3 : Fin 3 → ℝ)) ^ 2 := by
      rw [he]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, pmDotAddL_p35, pmDotAddR_p35,
        pmDotSmulL_p35, pmDotSmulR_p35, smul_eq_mul, dotProduct_comm]
      simp only [p11, p22, p33, p12, p13, p23, hf3a]
      ring
    have hsq : ‖a‖ ^ 2 = r1 ^ 2 := by
      rw [pmNormSqDot_p35 a, hns, hA1, hA2, hf3a]
      have hcss := Real.cos_sq_add_sin_sq ψ
      nlinarith [hcss, hr1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hz | hz
    · exact hz
    · have hnz : (0:ℝ) < ‖a‖ := norm_pos_iff.mpr ha0
      linarith
  have hnx : ‖x‖ = r2 := by
    have he := on3_expand hon x
    obtain ⟨h11, h22, h33, h12, h13, h23, -⟩ := hon
    have p11 : ((f1 : Fin 3 → ℝ) ⬝ᵥ (f1 : Fin 3 → ℝ)) = 1 := h11
    have p22 : ((f2 : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ)) = 1 := h22
    have p33 : ((f3 : Fin 3 → ℝ) ⬝ᵥ (f3 : Fin 3 → ℝ)) = 1 := h33
    have p12 : ((f1 : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ)) = 0 := h12
    have p13 : ((f1 : Fin 3 → ℝ) ⬝ᵥ (f3 : Fin 3 → ℝ)) = 0 := h13
    have p23 : ((f2 : Fin 3 → ℝ) ⬝ᵥ (f3 : Fin 3 → ℝ)) = 0 := h23
    have hns : ((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ))
        = ((x : Fin 3 → ℝ) ⬝ᵥ (f1 : Fin 3 → ℝ)) ^ 2
          + ((x : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ)) ^ 2
          + ((x : Fin 3 → ℝ) ⬝ᵥ (f3 : Fin 3 → ℝ)) ^ 2 := by
      rw [he]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, pmDotAddL_p35, pmDotAddR_p35,
        pmDotSmulL_p35, pmDotSmulR_p35, smul_eq_mul, dotProduct_comm]
      simp only [p11, p22, p33, p12, p13, p23, hf3x]
      ring
    have hsq : ‖x‖ ^ 2 = r2 ^ 2 := by
      rw [pmNormSqDot_p35 x, hns, hX1, hX2, hf3x]
      have hcss := Real.cos_sq_add_sin_sq (ψ + θ)
      nlinarith [hcss, hr2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hz | hz
    · exact hz
    · have hnz : (0:ℝ) < ‖x‖ := norm_pos_iff.mpr hx0
      linarith
  have h11 := hon.1
  have h22 := hon.2.1
  have h33 := hon.2.2.1
  have h12 := hon.2.2.2.1
  have h13 := hon.2.2.2.2.1
  have h23 := hon.2.2.2.2.2.1
  have p21 : ((f2 : Fin 3 → ℝ) ⬝ᵥ (f1 : Fin 3 → ℝ)) = 0 := by
    rw [dotProduct_comm]
    exact h12
  have p31 : ((f3 : Fin 3 → ℝ) ⬝ᵥ (f1 : Fin 3 → ℝ)) = 0 := by
    rw [dotProduct_comm]
    exact h13
  have p32 : ((f3 : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ)) = 0 := by
    rw [dotProduct_comm]
    exact h23
  have hdot : ((a : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ)) = r1 * r2 * Real.cos θ := by
    have hea := on3_expand hon a
    have hex := on3_expand hon x
    rw [hea, hex]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, pmDotAddL_p35, pmDotAddR_p35,
      pmDotSmulL_p35, pmDotSmulR_p35, smul_eq_mul]
    simp only [h11, h22, h33, h12, h13, h23, p21, p31, p32, hf3a, hf3x,
      hA1, hA2, hX1, hX2]
    have hcs : Real.cos ψ * Real.cos (ψ + θ) + Real.sin ψ * Real.sin (ψ + θ)
        = Real.cos θ := by
      have heq := Real.cos_sub (ψ + θ) ψ
      rw [show (ψ + θ) - ψ = θ from by ring] at heq
      linear_combination heq.symm
    linear_combination (r1 * r2) * hcs
  rw [hna, hnx, hdot]
  ring


/-- (pm9) **Strict-side azimuth placement** (cross-sign ⟹ polar angle): the
reference ray `a` and the target `x` in the plane orthogonal to the axis with
`(a×x)·ax > 0` place `x` strictly inside the reference half-turn:
`0 < azim 0 ax a x < π`. -/
theorem pmAzimOrthoSideGt_p35 {ax a x : V3} (ha0 : a ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hnc : ¬ Collinear3 0 ax a) (hncx : ¬ Collinear3 0 ax x)
    (hsign : (crossProduct (a : Fin 3 → ℝ) (x : Fin 3 → ℝ)) ⬝ᵥ (ax : Fin 3 → ℝ) > 0) :
    0 < azim 0 ax a x ∧ azim 0 ax a x < Real.pi := by
  have hax0 : ax ≠ (0:V3) := fun he =>
    hnc (by rw [he]; exact collinear3_of_eq rfl)
  have h0ne : azim 0 ax a x ≠ 0 := by
    intro hz
    obtain ⟨e, c, hc, hxx⟩ := pmAzimNormalRender0_p35 ha0 hnc hncx hz
    have hco : ((x : V3) : Fin 3 → ℝ)
        = e • ((ax : V3) : Fin 3 → ℝ) + c • ((a : V3) : Fin 3 → ℝ) := by
      simpa [sub_zero] using congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hxx
    have hcross : (crossProduct (a : Fin 3 → ℝ) ((x : V3) : Fin 3 → ℝ))
        ⬝ᵥ (ax : Fin 3 → ℝ) = 0 := by
      rw [hco, pmCrossAddR_p35, pmCrossSmulR_p35, pmCrossSmulR_p35, cross_self,
        smul_zero, pmDotAddL_p35, pmDotSmulL_p35, zero_dotProduct, add_zero,
        pmDetCyc_p35, cross_self, zero_dotProduct, mul_zero]
    rw [hcross] at hsign
    exact absurd hsign (by linarith)
  have hπ : azim 0 ax a x ≤ Real.pi := by
    by_contra hgt
    have hcompl := azim_compl hnc hncx
    rw [if_neg h0ne] at hcompl
    have hle : azim 0 ax x a ≤ Real.pi := by rw [hcompl]; linarith [azim_nonneg 0 ax a x]
    have hge := pmCrossGeAll_p35 (y := ax) (z := x) (x := a) hax0 hncx
      (azim_nonneg 0 ax x a) hle
    rw [pmDetCyc_p35, show crossProduct (x : Fin 3 → ℝ) (a : Fin 3 → ℝ)
        = -(crossProduct (a : Fin 3 → ℝ) (x : Fin 3 → ℝ)) from
      (cross_anticomm (a : Fin 3 → ℝ) (x : Fin 3 → ℝ)).symm, pmDotNegL_p35] at hge
    linarith
  have hπne : azim 0 ax a x ≠ Real.pi := by
    intro hz
    have hcompl := azim_compl hnc hncx
    rw [if_neg h0ne, hz] at hcompl
    have hle2 : azim 0 ax x a ≤ Real.pi := by rw [hcompl]; linarith
    have hge2 := pmCrossGeAll_p35 (y := ax) (z := x) (x := a) hax0 hncx
      (azim_nonneg 0 ax x a) hle2
    rw [pmDetCyc_p35, show crossProduct (x : Fin 3 → ℝ) (a : Fin 3 → ℝ)
        = -(crossProduct (a : Fin 3 → ℝ) (x : Fin 3 → ℝ)) from
      (cross_anticomm (a : Fin 3 → ℝ) (x : Fin 3 → ℝ)).symm, pmDotNegL_p35] at hge2
    linarith
  exact ⟨lt_of_le_of_ne (azim_nonneg 0 ax a x) (Ne.symm h0ne),
    lt_of_le_of_ne hπ hπne⟩

/-- (pm9) **Negative-side azimuth placement**: `(a×x)·ax < 0` puts the target
in the opposite half-turn: `π < azim 0 ax a x < 2·π`. -/
theorem pmAzimOrthoSideLt_p35 {ax a x : V3} (ha0 : a ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hnc : ¬ Collinear3 0 ax a) (hncx : ¬ Collinear3 0 ax x)
    (hsign : (crossProduct (a : Fin 3 → ℝ) (x : Fin 3 → ℝ)) ⬝ᵥ (ax : Fin 3 → ℝ) < 0) :
    Real.pi < azim 0 ax a x ∧ azim 0 ax a x < 2 * Real.pi := by
  have hax0 : ax ≠ (0:V3) := fun he =>
    hnc (by rw [he]; exact collinear3_of_eq rfl)
  have hgt : ¬ (azim 0 ax a x ≤ Real.pi) := by
    intro hle
    have hge := pmCrossGeAll_p35 (y := ax) (z := a) (x := x) hax0 hnc
      (azim_nonneg 0 ax a x) hle
    rw [pmDetCyc_p35] at hge
    linarith
  exact ⟨not_le.mp hgt, azim_lt_two_pi 0 ax a x⟩

/-- (pm9) **FAN-free chain instance on the normal axis** (the winding engine):
with the order premise, azimuths add. -/
theorem pmAzimNormalChain_p35 {ax a x y : V3} (hax0 : ax ≠ (0:V3))
    (hnc : ¬ Collinear3 0 ax a) (hncx : ¬ Collinear3 0 ax x)
    (hncy : ¬ Collinear3 0 ax y)
    (hle : azim 0 ax a x ≤ azim 0 ax a y) :
    azim 0 ax a y = azim 0 ax a x + azim 0 ax x y :=
  triAzimAdd_p35 (x := (0:V3)) (v := ax) hax0 hnc hncx hncy hle

/-- (pm9) **Azimuthal gap lower bound** (cos form): two orthogonal-to-axis
vectors at annulus norms and chord ≥ 2 meet under an azimuth whose cosine is
at most `2719/3969`, i.e. the gap is at least `2·arcsin(1/(2·h0)) ≈ 46.74°`. -/
theorem pmAzimOrthoGap46_p35 {ax x y : V3} (hax0 : ax ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3)) (hncx : ¬ Collinear3 0 ax x)
    (hncy : ¬ Collinear3 0 ax y)
    (hXX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hYY : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hd : (2:ℝ) ≤ dist x y) :
    Real.cos (azim 0 ax x y) ≤ 2719 / 3969 := by
  have h1 := pmAzimOrthoCos_p35 hax0 hx0 hy0 hncx hncy hXX hYY
  have h2 := pmCosLe46_p35 hx2 hxa hy2 hya hd
  have hP : (0:ℝ) < ‖x‖ * ‖y‖ :=
    mul_pos (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hy0)
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hP

/-- (pm9) **Azimuthal gap upper bound** (cos form): chord ≤ `cstab` forces the
azimuth's cosine to be at least `−10601/80000`, i.e. the gap is at most
`2·arcsin(cstab/4) ≈ 97.63°`. -/
theorem pmAzimOrthoFarCos_p35 {ax x y : V3} (hax0 : ax ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3)) (hncx : ¬ Collinear3 0 ax x)
    (hncy : ¬ Collinear3 0 ax y)
    (hXX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hYY : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hd : dist x y ≤ cstab) :
    -(10601 / 80000) ≤ Real.cos (azim 0 ax x y) := by
  have h1 := pmAzimOrthoCos_p35 hax0 hx0 hy0 hncx hncy hXX hYY
  have h2 := pmFarCos_p35 hx2 hxa hy2 hya hd
  have hP : (0:ℝ) < ‖x‖ * ‖y‖ :=
    mul_pos (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hy0)
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hP

/-- (pm9) **Azimuthal gap in angle form**: within `[0, π]` the cos bound turns
into the `arccos` lower bound. -/
theorem pmAzimOrthoGapGe_p35 {ax x y : V3} (hax0 : ax ≠ (0:V3))
    (hx0 : x ≠ (0:V3)) (hy0 : y ≠ (0:V3)) (hncx : ¬ Collinear3 0 ax x)
    (hncy : ¬ Collinear3 0 ax y)
    (hXX : (x : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hYY : (y : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hx2 : (2:ℝ) ≤ ‖x‖) (hxa : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hya : ‖y‖ ≤ 2 * h0)
    (hd : (2:ℝ) ≤ dist x y)
    (hπ : azim 0 ax x y ≤ Real.pi) :
    Real.arccos (2719 / 3969) ≤ azim 0 ax x y := by
  have hcos := pmAzimOrthoGap46_p35 hax0 hx0 hy0 hncx hncy hXX hYY hx2 hxa hy2 hya hd
  have h2 : Real.arccos (Real.cos (azim 0 ax x y)) = azim 0 ax x y :=
    Real.arccos_cos (azim_nonneg 0 ax x y) hπ
  rw [← h2]
  exact Real.arccos_le_arccos hcos

end Kepler.Text
