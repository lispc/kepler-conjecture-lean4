/-
Kepler.Text.Local.LA35.EjrcfjdPlane — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.EjrcfjdGates

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## OZQVSFF (local_lemmas1.hl:2056) — the convex-local-fan plane-exclusion piece

HOL `OZQVSFF` verbatim: `!u w. convex_local_fan (V,E,FF) /\ {u,v,w} SUBSET V /\ plane P /\
{vec 0,u,v,w} SUBSET P /\ {u,w} INTER aff {vec 0,v} = {} /\
~(aff {v,vec 0} INTER conv0 {w,u} = {}) ==> interior_angle1 (vec 0) FF v = pi /\
rho_node1 FF v IN P /\ ivs_rho_node1 FF v IN P`.

Carrier adaptations (same convention as the W2 orbit kit): `plane P` is the
flyspeck sphere.hl:345 definition rendered over `affineSpan` (the PackingAuto6
`affine hull` correspondence); `aff` is `affineSpan`; `conv0` is the
sphere.hl:294 open cone — the PackingAuto18 twin is off the LA35 import face,
so a defining copy lives here.  Because the LA1 `LocalFan` (hypermapOfFan
carrier) does not force the HOL 2-regularity of the neighbour sets, the orbit
facts are sourced from `lfVertKit_p35`, which carries the two-neighbour
hypothesis `hEE2` explicitly (the deferred `BIJ_BETWEEN_FF_AND_V` wave) —
the same carrier form as the public `WEDGE_IN_FAN_LOFA_DETER2_p35`. -/

/-- flyspeck `conv0` (sphere.hl:294): `affsign (0 <) ∅ S`, the open cone. -/
def ozConv0_p35 (S : Set V3) : Set V3 := affGt (∅ : Set V3) S

/-- `conv0` sees only the underlying point set. -/
private theorem ozConv0_swap_p35 {a b : V3} :
    ozConv0_p35 ({a, b} : Set V3) = ozConv0_p35 ({b, a} : Set V3) := by
  have hAB : ({a, b} : Set V3) = {b, a} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hAB]

/-- Open-cone coefficient extraction (the two-point case of `AFF_GT_0_2`). -/
private theorem ozConv0_coeff_p35 {w u y : V3}
    (h : y ∈ ozConv0_p35 ({w, u} : Set V3)) :
    ∃ t2 t3 : ℝ, 0 < t2 ∧ 0 < t3 ∧ t2 + t3 = 1 ∧ y = t2 • w + t3 • u := by
  rw [ozConv0_p35, affGt, Set.mem_setOf_eq, Affsign] at h
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := h
  by_cases hvw : w = u
  · subst hvw
    have h1 : hfin.toFinset = ({w} : Finset V3) := by
      ext z
      simp [hfin.mem_toFinset]
    rw [h1, Finset.sum_singleton] at hvec hone
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hvec, hone, one_smul, ← add_smul]
    norm_num [one_smul]
  · have h1 : hfin.toFinset = ({w, u} : Finset V3) := by
      ext z
      simp [hfin.mem_toFinset, hvw]
    rw [h1, Finset.sum_insert (show w ∉ ({u} : Finset V3) from by simp [hvw]),
      Finset.sum_singleton] at hvec hone
    exact ⟨f w, f u, hpos w (by simp), hpos u (by simp), hone, hvec⟩

/-- Pair-span vector form (out): a point of `line[ℝ, a, b]`. -/
private theorem ozPairVec_p35 {a b x : V3}
    (hmem : x ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3)) :
    ∃ γ : ℝ, x - a = γ • (b - a) := by
  rw [SetLike.mem_coe, ← vsub_vadd x a, vadd_left_mem_affineSpan_pair] at hmem
  obtain ⟨γ, hγ⟩ := hmem
  exact ⟨γ, hγ.symm⟩

/-- Collinear with `{0, v}` puts the point on the span line. -/
private theorem ozCollMem_p35 {v u : V3} {γ : ℝ} (h : u - 0 = γ • (v - 0)) :
    u ∈ (affineSpan ℝ ({(0:V3), v} : Set V3) : Set V3) := by
  rw [SetLike.mem_coe, ← vsub_vadd u (0:V3), vadd_left_mem_affineSpan_pair]
  exact ⟨γ, by show γ • (v - (0:V3)) = u - (0:V3); exact h.symm⟩

/-- Span-vector form (in) at a triple. -/
private theorem ozTripleMem_p35 {x y z p : V3} (c1 c2 : ℝ)
    (h : p - z = c1 • (x - z) + c2 • (y - z)) :
    p ∈ (affineSpan ℝ ({x, y, z} : Set V3) : Set V3) := by
  have h5 := AffineSubspace.vadd_mem_iff_mem_direction (k := ℝ) (V := V3) (P := V3)
    (v := (p -ᵥ z : V3)) (p := z)
    (subset_affineSpan _ ({x, y, z} : Set V3)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  rw [SetLike.mem_coe, ← vsub_vadd p z, h5, direction_affineSpan,
    vectorSpan_eq_span_vsub_set_right (k := ℝ) (s := ({x, y, z} : Set V3)) (p := z)
      (by simp)]
  have hmem : (p -ᵥ z : V3) ∈ Submodule.span ℝ ({x - z, y - z} : Set V3) :=
    Submodule.mem_span_pair.mpr ⟨c1, c2, h.symm⟩
  have himg : ({x - z, y - z} : Set V3)
      ⊆ (fun q : V3 => q -ᵥ z) '' ({x, y, z} : Set V3) := by
    rintro m (rfl | rfl)
    · exact ⟨x, Set.mem_insert _ _, rfl⟩
    · exact ⟨y, Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩
  have hle : Submodule.span ℝ ({x - z, y - z} : Set V3)
      ≤ Submodule.span ℝ ((fun q : V3 => q -ᵥ z) '' ({x, y, z} : Set V3)) :=
    Submodule.span_mono himg
  exact SetLike.le_def.mp hle hmem

/-- The `LDURDPN` core: an open-segment crossing of the axis line pins the
azimuth at `π` (frame/complex computation over `azim_frame_spec`). -/
theorem ozAzmPi_p35 {v w u z : V3} (hv0 : v ≠ 0) (hncw : ¬ Collinear3 0 v w)
    (hncu : ¬ Collinear3 0 v u) (a b γ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hz : z = a • w + b • u) (hzline : z - 0 = γ • (v - 0)) :
    azim 0 v w u = Real.pi := by
  have hzcomb : z - 0 = a • (w - 0) + b • (u - 0) := by rw [hz]; module
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v - 0) (sub_ne_zero.mpr hv0)
  have hax : (v - 0 : V3) = dist v 0 • f3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨ψ, r1, r2, hr1, hr2, hzw, hzu⟩ :=
    azim_frame_spec (v := (0:V3)) (w := v) (w1 := w) (w2 := u) hncw hncu hon hax hv0
  have hrep1 : zOf f1 f2 (z - 0) = (a:ℂ) * zOf f1 f2 (w - 0) + (b:ℂ) * zOf f1 f2 (u - 0) := by
    rw [hzcomb, zOf_add, zOf_smul, zOf_smul]
  have hrep2 : zOf f1 f2 (z - 0) = zOf f1 f2 (γ • (v - 0)) := by rw [hzline]
  have hrep3 : zOf f1 f2 (γ • (v - 0)) = 0 := by rw [zOf_smul, zOf_axis hax hon, mul_zero]
  rw [hrep2, hrep3, hzw, hzu] at hrep1
  rw [exp_add_I] at hrep1
  have hme : (Complex.exp ((ψ:ℂ) * Complex.I) : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hX0 : (a:ℂ) * r1 + (b:ℂ) * r2 *
      Complex.exp (((azim 0 v w u : ℝ):ℂ) * Complex.I) = 0 := by
    have hcalc : Complex.exp ((ψ:ℂ) * Complex.I)
        * ((a:ℂ) * r1 + (b:ℂ) * r2 *
            Complex.exp (((azim 0 v w u : ℝ):ℂ) * Complex.I)) = 0 := by
      calc Complex.exp ((ψ:ℂ) * Complex.I)
          * ((a:ℂ) * r1 + (b:ℂ) * r2 *
              Complex.exp (((azim 0 v w u : ℝ):ℂ) * Complex.I))
          = (a:ℂ) * r1 * Complex.exp ((ψ:ℂ) * Complex.I)
              + (b:ℂ) * r2 * (Complex.exp ((ψ:ℂ) * Complex.I)
                * Complex.exp (((azim 0 v w u : ℝ):ℂ) * Complex.I)) := by ring
        _ = 0 := by linear_combination -hrep1
    rw [← mul_zero] at hcalc
    exact mul_left_cancel₀ hme hcalc
  have hkey : ((b * r2 : ℝ):ℂ) * Complex.exp (((azim 0 v w u : ℝ):ℂ) * Complex.I)
      = ((a * r1 : ℝ):ℂ) * Complex.exp (((Real.pi:ℝ):ℂ) * Complex.I) := by
    rw [Complex.exp_pi_mul_I, mul_neg_one]
    refine eq_neg_of_add_eq_zero_right ?_
    push_cast
    exact hX0
  have hθpi : Complex.exp (((azim 0 v w u : ℝ):ℂ) * Complex.I)
      = Complex.exp (((Real.pi:ℝ):ℂ) * Complex.I) :=
    exp_pos_mul_eq (mul_pos hb hr2) (mul_pos ha hr1) hkey
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hθpi
  have hb1 : (0:ℝ) ≤ azim 0 v w u := azim_nonneg 0 v w u
  have hb2 : azim 0 v w u < 2 * Real.pi := azim_lt_two_pi 0 v w u
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hB : (0:ℝ) < 2 * Real.pi := by positivity
  have hθeq : azim 0 v w u = Real.pi + (k:ℝ) * (2 * Real.pi) := by
    have h4 := hk
    push_cast at h4
    have h5 : ((azim 0 v w u : ℝ):ℂ) * Complex.I
        = ((Real.pi:ℝ):ℂ) * Complex.I
          + ((k:ℂ) * (2 * ((Real.pi:ℝ):ℂ) * Complex.I)) := by
      linear_combination h4
    have h6 : (((azim 0 v w u : ℝ) - Real.pi : ℝ):ℂ) * Complex.I
        = ((k:ℂ) * (2 * ((Real.pi:ℝ):ℂ))) * Complex.I := by
      rw [Complex.ofReal_sub]
      linear_combination h5
    have h10 := mul_right_cancel₀ Complex.I_ne_zero h6
    have h11 := congrArg Complex.re h10
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero] at h11
    norm_num at h11
    linarith
  have hk0 : (k:ℤ) = 0 := by
    have hn1a : (k:ℤ) ≤ 0 := by
      refine le_of_not_gt ?_
      intro hc
      have hge : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have h1 := mul_le_mul_of_nonneg_right hge hB.le
      linarith
    have hn1b : (0:ℤ) ≤ k := by
      refine le_of_not_gt ?_
      intro hc
      have hle : (k:ℝ) ≤ (-1:ℝ) := by exact_mod_cast (by omega : k ≤ -1)
      have h1 := mul_le_mul_of_nonneg_right hle hB.le
      linarith
    omega
  rw [hk0] at hθeq
  simpa using hθeq

/-- The OZQVSFF core at a fixed `u`/`w` order: the WLOG branch with
`azim 0 v ρ w ≤ azim 0 v ρ u` (`ρ = rho_node1 FF v`). -/
private theorem ozCore_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} {P : Set V3}
    (u v w : V3) (hclf : ConvexLocalFan V E FF)
    (hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2)
    (hsub : ({u, v, w} : Set V3) ⊆ V)
    (hplane : ∃ a b c : V3, ¬ Collinear3 a b c ∧
      P = (affineSpan ℝ ({a, b, c} : Set V3) : Set V3))
    (hP : ({(0:V3), u, v, w} : Set V3) ⊆ P)
    (hdisj : (({u, w} : Set V3) ∩ (affineSpan ℝ ({(0:V3), v} : Set V3) : Set V3)) = ∅)
    (hint : ¬((affineSpan ℝ ({v, (0:V3)} : Set V3) : Set V3) ∩
      ozConv0_p35 ({w, u} : Set V3) = ∅))
    (hord : azim 0 v (rhoNode1 FF v) w ≤ azim 0 v (rhoNode1 FF v) u) :
    interiorAngle1 (0:V3) FF v = Real.pi ∧ rhoNode1 FF v ∈ P ∧ ivsRhoNode1 FF v ∈ P := by
  obtain ⟨hlf, hcvx⟩ := hclf
  obtain ⟨hF, -, -, -, -⟩ := id hlf
  obtain ⟨hVE, -, -, hf2, hf6, -⟩ := hF
  obtain ⟨a0, b0, c0, -, hPE⟩ := hplane
  have hv : v ∈ V := hsub (by simp)
  have hu : u ∈ V := hsub (by simp)
  have hw : w ∈ V := hsub (by simp)
  have hv0 : v ≠ 0 := fun he => hf2 (he ▸ hv)
  have hu0 : u ≠ 0 := fun he => hf2 (he ▸ hu)
  have hw0 : w ≠ 0 := fun he => hf2 (he ▸ hw)
  have hvne0 : (0:V3) ≠ v := fun he => hv0 he.symm
  have huv : u ≠ v := by
    intro he
    have hmem : u ∈ ({u, w} : Set V3) ∩ (affineSpan ℝ ({(0:V3), v} : Set V3) : Set V3) :=
      Set.mem_inter (by simp) (SetLike.mem_coe.mpr
        (by rw [he]; exact right_mem_affineSpan_pair ℝ (0:V3) v))
    rw [hdisj] at hmem
    simp at hmem
  have hwv : w ≠ v := by
    intro he
    have hmem : w ∈ ({u, w} : Set V3) ∩ (affineSpan ℝ ({(0:V3), v} : Set V3) : Set V3) :=
      Set.mem_inter (by simp [he]) (SetLike.mem_coe.mpr
        (by rw [he]; exact right_mem_affineSpan_pair ℝ (0:V3) v))
    rw [hdisj] at hmem
    simp at hmem
  set ρ := rhoNode1 FF v with hρdef
  set ι := ivsRhoNode1 FF v with hιdef
  obtain ⟨k1, k2, -, k4, k5, k6⟩ := lfVertKit_p35 hlf hEE2 hv
  obtain ⟨haif, hwedge⟩ := hcvx (v, ρ) k1
  have haif2 : azimInFan (v, ρ) E = azim 0 v ρ ι := azimInFan_two_p35 k5 k6 rfl
  have hbound : azim 0 v ρ ι ≤ Real.pi := by rw [← haif2]; exact haif
  have hwedge2 : wedgeInFanGe (v, ρ) E = wedgeGe 0 v ρ ι := wedgeInFanGe_two_p35 k5 k6 rfl
  have hmemu : u ∈ wedgeGe 0 v ρ ι := by rw [← hwedge2]; exact hwedge hu
  have hmemw : w ∈ wedgeGe 0 v ρ ι := by rw [← hwedge2]; exact hwedge hw
  simp only [wedgeGe, Set.mem_setOf_eq] at hmemu hmemw
  have hvE : ({v, ρ} : Set V3) ∈ E := by
    have hmem : ρ ∈ EE_p3 v E := by rw [k5]; exact Set.mem_insert _ _
    exact hmem
  have hncρ : ¬ Collinear3 0 v ρ := by
    show ¬ Collinear ℝ (insert (0:V3) ({v, ρ} : Set V3))
    exact hf6 _ hvE
  have hvιE : ({v, ι} : Set V3) ∈ E := by
    have hmem : ι ∈ EE_p3 v E := by
      rw [k5]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Or.inr rfl
    exact hmem
  have hncι : ¬ Collinear3 0 v ι := by
    show ¬ Collinear ℝ (insert (0:V3) ({v, ι} : Set V3))
    exact hf6 _ hvιE
  have hncu : ¬ Collinear3 0 v u := by
    intro hcol
    obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0:V3)) (w := v) (w1 := u) hv0).mp hcol
    have hmem : u ∈ ({u, w} : Set V3) ∩ (affineSpan ℝ ({(0:V3), v} : Set V3) : Set V3) :=
      Set.mem_inter (by simp) (SetLike.mem_coe.mpr (ozCollMem_p35 hc))
    rw [hdisj] at hmem
    simp at hmem
  have hncw : ¬ Collinear3 0 v w := by
    intro hcol
    obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0:V3)) (w := v) (w1 := w) hv0).mp hcol
    have hmem : w ∈ ({u, w} : Set V3) ∩ (affineSpan ℝ ({(0:V3), v} : Set V3) : Set V3) :=
      Set.mem_inter (by simp) (SetLike.mem_coe.mpr (ozCollMem_p35 hc))
    rw [hdisj] at hmem
    simp at hmem
  -- the open-segment crossing point
  have hne : ((affineSpan ℝ ({v, (0:V3)} : Set V3) : Set V3) ∩
      ozConv0_p35 ({w, u} : Set V3)).Nonempty := by
    by_contra hcon
    push_neg at hcon
    exact hint hcon
  obtain ⟨z, hz⟩ := hne
  obtain ⟨hzA, hzC⟩ := hz
  obtain ⟨t2, t3, ht20, ht30, htsum, htvec⟩ := ozConv0_coeff_p35 hzC
  have hset : (affineSpan ℝ ({v, (0:V3)} : Set V3) : Set V3)
      = (affineSpan ℝ ({(0:V3), v} : Set V3) : Set V3) := by
    rw [show ({v, (0:V3)} : Set V3) = ({(0:V3), v} : Set V3) from by
      ext m; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
  obtain ⟨γ', hγ'⟩ := ozPairVec_p35 (a := (0:V3)) (b := v) (x := z)
    (by rw [← hset]; exact hzA)
  have hθπ : azim 0 v w u = Real.pi :=
    ozAzmPi_p35 hv0 hncw hncu t2 t3 γ' ht20 ht30 htvec hγ'
  -- azimuth bookkeeping around the closed sector [ρ, ι]
  obtain ⟨n1, hn1⟩ := azimSumCore_le4 (x := (0:V3)) (v := v) (u := w) (w1 := ρ) (w2 := u)
    hv0 hncw hncρ hncu
  have hPvw : ({(0:V3), v, w} : Set V3) ⊆ P := by
    intro m hm
    refine hP ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    tauto
  have hPvu : ({(0:V3), v, u} : Set V3) ⊆ P := by
    intro m hm
    refine hP ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    tauto
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hB : (0:ℝ) < 2 * Real.pi := by positivity
  rcases eq_or_lt_of_le hmemw.1 with haw0' | hawpos
  · -- aw = 0: the sector start ray is hit, everything pins
    have haw0 : azim 0 v ρ w = 0 := haw0'.symm
    have hwrho : azim 0 v w ρ = 0 := by
      rw [azim_compl hncρ hncw, if_pos haw0]
    have hπeq : azim 0 v w u = azim 0 v ρ u + (n1:ℝ) * (2 * Real.pi) := by
      rw [hn1, hwrho]
      simp
    have hn10 : (n1:ℤ) = 0 := by
      have hn1a : (n1:ℤ) ≤ 0 := by
        refine le_of_not_gt ?_
        intro hc
        have hge : (1:ℝ) ≤ (n1:ℝ) := by exact_mod_cast (by omega : 1 ≤ n1)
        have h1 := mul_le_mul_of_nonneg_right hge hB.le
        have hN : (n1:ℝ) * (2 * Real.pi) = Real.pi - azim 0 v ρ u := by linarith
        have hpi : (0:ℝ) < Real.pi := Real.pi_pos
        linarith
      have hn1b : (0:ℤ) ≤ n1 := by
        refine le_of_not_gt ?_
        intro hc
        have hle : (n1:ℝ) ≤ (-1:ℝ) := by exact_mod_cast (by omega : n1 ≤ -1)
        have h1 := mul_le_mul_of_nonneg_right hle hB.le
        have hN : (n1:ℝ) * (2 * Real.pi) = Real.pi - azim 0 v ρ u := by linarith
        have hpi : (0:ℝ) < Real.pi := Real.pi_pos
        linarith
      omega
    rw [hn10, hθπ] at hπeq
    simp only [Int.cast_zero, zero_mul, add_zero] at hπeq
    have haupi : azim 0 v ρ u = Real.pi := hπeq.symm
    have hari : azim 0 v ρ ι = Real.pi :=
      le_antisymm hbound (haupi ▸ hmemu.2)
    refine ⟨?_, ?_, ?_⟩
    · show azim (0:V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v) = Real.pi
      exact hari
    · -- ρ ∈ P from azim 0 v w ρ = 0
      have hmemρ : ρ ∈ affGt ({(0:V3), v} : Set V3) {w} := by
        rw [← azim_eq_zero_iff_alt hncw hncρ]
        exact hwrho
      obtain ⟨c1, hc1, c2, hρvec⟩ :=
        (affGt_pair_iff (v0 := (0:V3)) (v1 := v) (x := w) (y := ρ) hvne0 hw0 hwv).mp hmemρ
      have hP' : (({w, v, 0} : Set V3)) ⊆ P := by
        intro m hm
        refine hPvw ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
        tauto
      rw [hPE] at hP' ⊢
      exact SetLike.le_def.mp (affineSpan_le.mpr hP')
        (ozTripleMem_p35 (x := w) (y := v) (z := 0) c1 c2 hρvec)
    · -- ι ∈ P: azim u ι = 0 via the two further splits
      obtain ⟨n2, hn2⟩ := azimSumCore_le4 (x := (0:V3)) (v := v) (u := w) (w1 := ρ)
        (w2 := ι) hv0 hncw hncρ hncι
      have hwieq : azim 0 v w ι = Real.pi + (n2:ℝ) * (2 * Real.pi) := by
        rw [hn2, hwrho, hari]
        ring
      have hlt := azim_lt_two_pi 0 v w ι
      have hge := azim_nonneg 0 v w ι
      have hn20 : (n2:ℤ) = 0 := by
        have hn2a : (n2:ℤ) ≤ 0 := by
          refine le_of_not_gt ?_
          intro hc
          have hge2 : (1:ℝ) ≤ (n2:ℝ) := by exact_mod_cast (by omega : 1 ≤ n2)
          have h1 := mul_le_mul_of_nonneg_right hge2 hB.le
          linarith
        have hn2b : (0:ℤ) ≤ n2 := by
          refine le_of_not_gt ?_
          intro hc
          have hle2 : (n2:ℝ) ≤ (-1:ℝ) := by exact_mod_cast (by omega : n2 ≤ -1)
          have h2 := mul_le_mul_of_nonneg_right hle2 hB.le
          have hpi : (0:ℝ) < Real.pi := Real.pi_pos
          linarith
        omega
      rw [hn20] at hwieq
      have hwine : azim 0 v w ι = Real.pi := by simpa using hwieq
      obtain ⟨n3, hn3⟩ := azimSumCore_le4 (x := (0:V3)) (v := v) (u := u) (w1 := w)
        (w2 := ι) hv0 hncu hncw hncι
      have huw : azim 0 v u w = Real.pi := by
        rw [azim_compl hncw hncu, if_neg (by rw [hθπ]; exact Real.pi_ne_zero), hθπ]
        ring
      have huieq : azim 0 v u ι = azim 0 v u w + azim 0 v w ι + (n3:ℝ) * (2 * Real.pi) := hn3
      rw [huw, hwine] at huieq
      have hlt := azim_lt_two_pi 0 v u ι
      have hge := azim_nonneg 0 v u ι
      have hn3m : (n3:ℤ) = -1 := by
        have hn3a : (n3:ℤ) ≤ -1 := by
          refine le_of_not_gt ?_
          intro hc
          have hge3 : (0:ℝ) ≤ (n3:ℝ) := by exact_mod_cast (by omega : 0 ≤ n3)
          have h1 : (0:ℝ) ≤ (n3:ℝ) * (2 * Real.pi) := mul_nonneg hge3 hB.le
          linarith
        have hn3b : (-1:ℤ) ≤ n3 := by
          refine le_of_not_gt ?_
          intro hc
          have hle3 : (n3:ℝ) ≤ (-2:ℝ) := by exact_mod_cast (by omega : n3 ≤ -2)
          have h2 : (n3:ℝ) * (2 * Real.pi) ≤ (-2:ℝ) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right hle3 hB.le
          linarith
        omega
      rw [hn3m] at huieq
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at huieq
      have huine : azim 0 v u ι = 0 := by linarith
      have hmemι : ι ∈ affGt ({(0:V3), v} : Set V3) {u} :=
        (azim_eq_zero_iff_alt hncu hncι).mp huine
      obtain ⟨d1, hd1, d2, hιvec⟩ :=
        (affGt_pair_iff (v0 := (0:V3)) (v1 := v) (x := u) (y := ι) hvne0 hu0 huv).mp hmemι
      have hP' : (({u, v, 0} : Set V3)) ⊆ P := by
        intro m hm
        refine hPvu ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
        tauto
      rw [hPE] at hP' ⊢
      exact SetLike.le_def.mp (affineSpan_le.mpr hP')
        (ozTripleMem_p35 (x := u) (y := v) (z := 0) d1 d2 hιvec)
  · -- aw > 0 collapses: the sum equation forces aw = 0
    have hawne : ¬ (azim 0 v ρ w = 0) := fun he => lt_irrefl _ (he ▸ hawpos)
    have hwrho : azim 0 v w ρ = 2 * Real.pi - azim 0 v ρ w := by
      rw [azim_compl hncρ hncw, if_neg hawne]
    have hπeq : azim 0 v w u = 2 * Real.pi - azim 0 v ρ w
        + azim 0 v ρ u + (n1:ℝ) * (2 * Real.pi) := by
      rw [hn1, hwrho]
    have hN' : (n1:ℝ) * (2 * Real.pi) < 0 := by
      have h2 : azim 0 v w u = 2 * Real.pi - azim 0 v ρ w
          + azim 0 v ρ u + (n1:ℝ) * (2 * Real.pi) := hπeq
      rw [hθπ] at h2
      have hpi : (0:ℝ) < Real.pi := Real.pi_pos
      linarith
    have hN : (2 * Real.pi) * (n1:ℝ) < (2 * Real.pi) * 0 := by
      rw [mul_comm (2 * Real.pi) (n1:ℝ), mul_zero (2 * Real.pi)]
      exact hN'
    have hq1 : (n1:ℝ) < 0 := by
      refine lt_of_mul_lt_mul_left hN hB.le
    have hn1m : (n1:ℤ) = -1 := by
      have q3 : (n1:ℤ) ≤ -1 := by
        refine le_of_not_gt ?_
        intro hc
        have hge : (0:ℝ) ≤ (n1:ℝ) := by exact_mod_cast (by omega : 0 ≤ n1)
        have h1 : (0:ℝ) ≤ (n1:ℝ) * (2 * Real.pi) := mul_nonneg hge hB.le
        linarith
      have q4 : (-1:ℤ) ≤ n1 := by
        refine le_of_not_gt ?_
        intro hc
        have hle : (n1:ℝ) ≤ (-2:ℝ) := by exact_mod_cast (by omega : n1 ≤ -2)
        have h2 := mul_le_mul_of_nonneg_right hle hB.le
        have hb1 : (0:ℝ) ≤ azim 0 v w u := azim_nonneg 0 v w u
        have hpi : (0:ℝ) < Real.pi := Real.pi_pos
        have h3 : azim 0 v w u = 2 * Real.pi - azim 0 v ρ w
            + azim 0 v ρ u + (n1:ℝ) * (2 * Real.pi) := hπeq
        linarith
      omega
    rw [hn1m] at hπeq
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hπeq
    rw [hθπ] at hπeq
    have h4 : azim 0 v ρ w ≤ 0 := by linarith
    exact absurd (le_antisymm h4 hmemw.1) hawne

/-- **OZQVSFF** (local_lemmas1.hl:2056): the diag-exclusion piece — a
convex local fan whose vertex `v` has an open segment between two further
vertices crossing the line `aff {vec 0, v}` pins the interior angle at `v`
to `π` and lands the `rho_node1`/`ivs_rho_node1` endpoints in the plane.
Statement frozen verbatim (see the carrier-adaptation note above). -/
theorem OZQVSFF_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) (P : Set V3)
    (u v w : V3) (hclf : ConvexLocalFan V E FF)
    (hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2)
    (hsub : ({u, v, w} : Set V3) ⊆ V)
    (hplane : ∃ a b c : V3, ¬ Collinear3 a b c ∧
      P = (affineSpan ℝ ({a, b, c} : Set V3) : Set V3))
    (hP : ({(0:V3), u, v, w} : Set V3) ⊆ P)
    (hdisj : (({u, w} : Set V3) ∩ (affineSpan ℝ ({(0:V3), v} : Set V3) : Set V3)) = ∅)
    (hint : ¬((affineSpan ℝ ({v, (0:V3)} : Set V3) : Set V3) ∩
      ozConv0_p35 ({w, u} : Set V3) = ∅)) :
    interiorAngle1 (0:V3) FF v = Real.pi ∧ rhoNode1 FF v ∈ P ∧ ivsRhoNode1 FF v ∈ P := by
  have hsym1 : ({w, v, u} : Set V3) ⊆ V := by
    intro m hm
    refine hsub ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    tauto
  have hsym2 : ({(0:V3), w, v, u} : Set V3) ⊆ P := by
    intro m hm
    refine hP ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    tauto
  have hsym3 : (({w, u} : Set V3) : Set V3) = {u, w} := by
    ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rcases le_total (azim (0:V3) v (rhoNode1 FF v) w)
    (azim (0:V3) v (rhoNode1 FF v) u) with h | h
  · exact ozCore_p35 u v w hclf hEE2 hsub hplane hP hdisj hint h
  · exact ozCore_p35 w v u hclf hEE2 hsym1 hplane hsym2
      (by rw [hsym3]; exact hdisj) (by rw [ozConv0_swap_p35]; exact hint) h
/-! ## EJRCFJD chain W4-prep — OZQVSFF consumption wiring + W4 assembly skeleton
(lane `ejrcfjd-w4prep-w1`, 2026-10-28)

W4 终装预备：把 W4 从「等三件」压缩为「只等两槽」——`kchmam6` 的
`KCHMAMG_thm_p35` 与 `monotrig2` 的 `hnowrap`。两个未到位输入以显式假设
接口化（槽位形态与两波产出形态逐字对齐，见 `EJRCFJD_W4_SKELETON_p35` 槽
注记），其余全部用栈内现成件真证装配。

OZQVSFF 消费接线（HOL 消费路径：local_lemmas.hl:3045 = `LOFA_V_SUBSET_AFF_HULL`
与 ll:3437-3467 = KCHMAMG 体内 `MATCH_MP_TAC (GEN_ALL OZQVSFF)`）：

- `w4pEE2OfSlice_p35` — `hEE2` 由切片构造直接供给（OZQVSFF 块头注披露的
  `lfVertKit` 载体约定在 HAFL 切片扇上的兑现：切片两元形
  `param_nnForm_p35` + 计数）。
- `w4pOZTripleSlice_p35` — 在 HAFL 切片扇载体
  `(vPrime_p3 V fv, ePrime_p3 E' fv, fv)` 处实例化 `OZQVSFF_p35`，产出
  `interiorAngle1 = π ∧ ρ ∈ P ∧ ι ∈ P` 三输出。
- `w4pHintOfOZSlice_p35` — 三输出接到 KCHMAMG 槽的 `hint` 子槽（逐点
  OZQVSFF 回卷见证束的收集形；`ρ/ι ∈ P` 两支是槽内 `LOFA_V_SUBSET_AFF_HULL`
  轨道面 ll:3045 的逐点原料）。

W4 装配骨架（EJRCFJD 收口链；根定理 `EJRCFJD_p35` :5988 的切片扇级条件形，
根 sorry 本体不动）：

- `w4pWindowData_p35` — 对角 dart 的 mono 窗口数据束（切片轨道构造的
  输出面）；其末合取支即 `hnowrap` 槽的逐字形。
- `w4pSandwichDiag_p35` — 对角 dart 支：`monoWindowNowrap_p35` 窗口单调 +
  伙伴端点 ⟹ 闭扇三明治（**hnowrap 槽在此真实消费**）。
- `w4pSandwichInterior_p35` — 非对角 dart 支：`sandwichTwoOfConvex_p35`
  的原扇消费 + 两元 EE 面的载体一致性（全真证）。
- `EJRCFJD_W4_SKELETON_p35` — 终装条件形：banked HAFL 链输出（
  `localFan_p3`，`HAFL_HALF_CIRCLE_SLICED_p35` 产出面）+ GATE-B 三明治
  合装（`covexSandwichOfCore_p35`）⟹ 切片扇 `ConvexLocalFan`（
  `COVEX_OF_HAFL_p35` 消费点即 covex 波记账的 W4 装配式）。
- `w4pNowrapOfRendered_p35` — 量力追加：GATE-B 析取级的
  `monoStepRender0_p35` C1 角点渲染形排除 ⟹ 原始 `hnowrap` 形（真证）；
  渲染形排除本身 = KCHMAMG 槽的消费形态（kchmam6/monotrig2 会师点，
  HOL KCHMAMG 平面化 ll:6790-6927 的骨架级占位，随两波回报闭合）。 -/

/-- 切片构造的两正则供给（OZQVSFF 的 `hEE2` 消费路径）：切片载体上的
邻居集逐点两元——`param_dart_slice_p35` 载体 dart + `param_nnForm_p35`
两元形 + 计数（`slicingGraph_p35` 的计数惯用语）。 -/
theorem w4pEE2OfSlice_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)}
    (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
    (hfin : fv.Finite) :
    ∀ x ∈ vPrime_p3 V fv, (EE_p3 x (ePrime_p3 E' fv)).ncard = 2 := by
  intro x hx
  obtain ⟨-, y, hy⟩ := hx
  have hd : (x, y) ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv) :=
    param_dart_slice_p35 hparam hy
  obtain ⟨a, c, hac, -, -, hEE⟩ := param_nnForm_p35 hsub hparam hfin hd
  rw [hEE, Set.ncard_insert_of_notMem (a := a) (s := ({c} : Set V3))
    (by simp [hac]) (Set.finite_singleton c), Set.ncard_singleton]

/-- **OZQVSFF 消费接线（HAFL 切片扇处）**：`OZQVSFF_p35` 在切片载体
`(vPrime_p3 V fv, ePrime_p3 E' fv, fv)` 的实例——`hEE2` 由切片构造直接
供给（`w4pEE2OfSlice_p35`），产出 `interiorAngle1 = π ∧ ρ ∈ P ∧ ι ∈ P`
三输出（WLOG 菱形支由 `OZQVSFF_p35` 本体承担）。 -/
theorem w4pOZTripleSlice_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} {P : Set V3} {u v w : V3}
    (hconv : ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
    (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
    (hfin : fv.Finite)
    (hsub3 : ({u, v, w} : Set V3) ⊆ vPrime_p3 V fv)
    (hplane : ∃ a b c : V3, ¬ Collinear3 a b c ∧
      P = (affineSpan ℝ ({a, b, c} : Set V3) : Set V3))
    (hP : ({(0:V3), u, v, w} : Set V3) ⊆ P)
    (hdisj : (({u, w} : Set V3) ∩
        (affineSpan ℝ ({(0:V3), v} : Set V3) : Set V3)) = ∅)
    (hint : ¬((affineSpan ℝ ({v, (0:V3)} : Set V3) : Set V3) ∩
      ozConv0_p35 ({w, u} : Set V3) = ∅)) :
    interiorAngle1 (0:V3) fv v = Real.pi ∧ rhoNode1 fv v ∈ P ∧
      ivsRhoNode1 fv v ∈ P :=
  OZQVSFF_p35 (vPrime_p3 V fv) (ePrime_p3 E' fv) fv P u v w hconv
    (w4pEE2OfSlice_p35 hsub hparam hfin) hsub3 hplane hP hdisj hint

/-- KCHMAMG 槽的 `hint` 子槽（切片扇消费形）：逐点 OZQVSFF 回卷见证束
⟹ 全体内角平角面。见证束的平面部分（`hOZ` 的 `P` 支）同时是槽内
`hplane` 子槽（`LOFA_V_SUBSET_AFF_HULL` 轨道面）的逐点原料。 -/
theorem w4pHintOfOZSlice_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)}
    (hconv : ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
    (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
    (hfin : fv.Finite)
    (hOZ : ∀ x ∈ vPrime_p3 V fv, ∃ u w : V3,
      ({u, x, w} : Set V3) ⊆ vPrime_p3 V fv ∧
      (({u, w} : Set V3) ∩
          (affineSpan ℝ ({(0:V3), x} : Set V3) : Set V3)) = ∅ ∧
      ¬((affineSpan ℝ ({x, (0:V3)} : Set V3) : Set V3) ∩
        ozConv0_p35 ({w, u} : Set V3) = ∅) ∧
      ∃ P : Set V3, ({(0:V3), u, x, w} : Set V3) ⊆ P ∧
        ∃ a b c : V3, ¬ Collinear3 a b c ∧
          P = (affineSpan ℝ ({a, b, c} : Set V3) : Set V3)) :
    ∀ x ∈ vPrime_p3 V fv, interiorAngle1 (0:V3) fv x = Real.pi := by
  intro x hx
  obtain ⟨u, w, h1, h2, h3, P, hP1, a, b, c, hnc, hPdef⟩ := hOZ x hx
  exact (w4pOZTripleSlice_p35 hconv hsub hparam hfin h1
    ⟨a, b, c, hnc, hPdef⟩ hP1 h2 h3).1

/-- 对角 dart 的 mono 窗口数据束（切片轨道构造的输出面）：伙伴 `c`、
窗口长 `k`、顶点轨道 `ρ` 及其几何界；**末合取支即 `hnowrap` 槽**
（monotrig2 产出形，逐字 `monoWindowNowrap_p35` 的排除形）。 -/
def w4pWindowData_p35 (V : Set V3) (E' : Set (Set V3)) (fv : Set (V3 × V3))
    (p : V3 × V3) : Prop :=
  ∃ c : V3, ∃ k : ℕ, ∃ ρ : ℕ → V3,
    EE_p3 p.1 (ePrime_p3 E' fv) = ({p.2, c} : Set V3) ∧ p.2 ≠ c ∧ 2 ≤ k ∧
    ρ 0 = p.1 ∧ ρ (k - 1) = c ∧
    (∀ z ∈ vPrime_p3 V fv, ∃ j, j < k ∧ ρ j = z) ∧
    p.1 ≠ 0 ∧ ¬ Collinear3 0 p.1 p.2 ∧
    (∀ i, 0 < i → i < k → ¬ Collinear3 0 p.1 (ρ i)) ∧
    (∀ i, 0 < i → i < k → ρ i ≠ 0) ∧
    (∀ i, 0 < i → i < k → 0 ≤ azim 0 p.1 p.2 (ρ i) ∧
      azim 0 p.1 p.2 (ρ i) ≤ Real.pi) ∧
    (∀ i, i + 1 < k → ¬ Collinear3 0 (ρ i) (ρ (i + 1)) ∧
      0 ≤ azim 0 (ρ i) (ρ (i + 1)) p.1 ∧
      azim 0 (ρ i) (ρ (i + 1)) p.1 ≤ Real.pi) ∧
    (∀ i, i + 1 < k →
      ¬(azim 0 p.1 p.2 (ρ i) = Real.pi ∧
        azim 0 p.1 p.2 (ρ (i + 1)) = 0))

/-- **对角 dart 支（GATE-B 的 mono 窗口，`hnowrap` 槽真实消费）**：
`monoWindowNowrap_p35` 的窗口单调 + 伙伴端点（窗口远端 = 切片两元邻居
伙伴）⟹ 该 dart 的闭扇三明治——`covexSandwichOfCore_p35` 的逐 dart
hcore 面。 -/
theorem w4pSandwichDiag_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} {p : V3 × V3}
    (hd : w4pWindowData_p35 V E' fv p) :
    ∃ c : V3, c ≠ p.2 ∧ c ∈ EE_p3 p.1 (ePrime_p3 E' fv) ∧
      azim 0 p.1 p.2 c ≤ Real.pi ∧
      ∀ z ∈ vPrime_p3 V fv, 0 ≤ azim 0 p.1 p.2 z ∧
        azim 0 p.1 p.2 z ≤ azim 0 p.1 p.2 c := by
  obtain ⟨c, k, ρ, hpc, hcne, hk2, hr0, hlast, hvert, hv0, hb, hvx, hvx0,
    hbnds, hdart, hnowrap⟩ := hd
  have hkm1 : k - 1 < k := by omega
  have hk1 : 0 < k - 1 := by omega
  have hcB := hbnds (k - 1) hk1 hkm1
  rw [hlast] at hcB
  refine ⟨c, Ne.symm hcne, by rw [hpc]; simp, hcB.2, ?_⟩
  intro z hz
  obtain ⟨j, hjk, hjz⟩ := hvert z hz
  refine ⟨azim_nonneg 0 p.1 p.2 z, ?_⟩
  rcases Nat.lt_or_ge j (k - 1) with hj | hj
  · have hmono := monoWindowNowrap_p35 k (v0 := p.1) (b := p.2) ρ hr0 hv0 hb
      hvx hvx0 hbnds hdart hnowrap (i := j) (j := k - 1) hj hkm1
    rw [← hjz, ← hlast]
    exact hmono
  · have hjk1 : j = k - 1 := by omega
    rw [← hjz, hjk1, hlast]

/-- **非对角 dart 支（GATE-B 的免费簿记面）**：原扇在 dart 尾点的两元
邻居形（`sandwichTwoOfConvex_p35` 输入面）+ 切片载体一致性 ⟹ 该 dart 的
三明治。两元面在非对角尾点的载体一致性（`EE_p3 p.1 E =
EE_p3 p.1 (ePrime_p3 E' fv)`）= 切片构造面（w3b2/w4b 记账），此处以双
`hEE` 面承入；`hpFF` = 该 dart 是原扇真 dart（对角 dart 由
`w4pSandwichDiag_p35` 分管）。 -/
theorem w4pSandwichInterior_p35 {V : Set V3} {E : Set (Set V3)}
    {E' : Set (Set V3)} {FF fv : Set (V3 × V3)} {p : V3 × V3} {c : V3}
    (hconv : ConvexLocalFan V E FF) (hpFF : p ∈ FF)
    (hEEo : EE_p3 p.1 E = ({p.2, c} : Set V3)) (hcne : c ≠ p.2)
    (hEEs : EE_p3 p.1 (ePrime_p3 E' fv) = ({p.2, c} : Set V3)) :
    c ≠ p.2 ∧ c ∈ EE_p3 p.1 (ePrime_p3 E' fv) ∧
      azim 0 p.1 p.2 c ≤ Real.pi ∧
      ∀ z ∈ vPrime_p3 V fv, 0 ≤ azim 0 p.1 p.2 z ∧
        azim 0 p.1 p.2 z ≤ azim 0 p.1 p.2 c := by
  have hkey := sandwichTwoOfConvex_p35 (V := V) (E := E) (FF := FF) hconv
    hpFF hEEo hcne
  have hsubV : vPrime_p3 V fv ⊆ V := by
    rintro z hz
    obtain ⟨hzV, -, -⟩ := hz
    exact hzV
  exact ⟨hcne, by rw [hEEs]; simp, hkey.1,
    fun z hz => hkey.2 z (hsubV hz)⟩

/-- **W4 终装装配骨架（条件形）**：EJRCFJD 收口链在切片扇级的合装——
banked HAFL 链输出 `hlf`（`HAFL_HALF_CIRCLE_SLICED_p35` 产出面）+ GATE-B
三明治（对角支 = `w4pSandwichDiag_p35` 消费 `hnowrap` 槽；非对角支 =
`w4pSandwichInterior_p35`）⟹ 切片扇 `ConvexLocalFan`（即根定理
`EJRCFJD_p35` 结论的第二/三合取支的载体面；根 sorry 本体不动）。

对角 dart `dU`/`dW`（两半扇各自的回卷 dart）与窗口束由切片轨道构造
供给（`hdU`/`hdW`/`hsplit`）；`hsplit` 的三支 = 两个对角 dart +
非对角 dart 的双两元 EE 面（切片构造产出）。

**两槽（显式假设，回报后替换即闭合）**：
1. `hnowrap` — monotrig2 产出：两对角 dart 窗口束的末合取支，逐字
   `monoWindowNowrap_p35` 排除形
   `∀ i, i + 1 < k → ¬(azim 0 p.1 p.2 (ρ i) = Real.pi ∧ azim 0 p.1 p.2 (ρ (i + 1)) = 0)`
   （经 `w4pSandwichDiag_p35` 真实消费）。
2. `hkch` — kchmam6 产出 `KCHMAMG_thm_p35` 的结论体在切片扇载体的实例
   （`KCHMAMG_p35` 去 `ConvexLocalFan → Circular →` 前件的结论形，
   `kchPlane_p35` 体逐字内联）。装配填法（kchmam6 回报后）：
   `KCHMAMG_thm_p35 (localFanLA1ofP3Slice_p35 hlf hparam.1)
     (w4pEE2OfSlice_p35 hsub hparam hfin) hplane hint`，其中 `hplane`/
   `hint` 由 `w4pHintOfOZSlice_p35` 链（OZQVSFF 消费接线）供出。
   本骨架不消费 `hkch` 的合取支——其消费点 = `hnowrap` 的供出链（渲染形
   角点排除，见 `w4pNowrapOfRendered_p35` 会师注记）；槽以类型对齐承入，
   防两波产出形漂移。 -/
theorem EJRCFJD_W4_SKELETON_p35 {V : Set V3} {E E' : Set (Set V3)}
    {FF fv : Set (V3 × V3)} {dU dW : V3 × V3}
    (hlf : localFan_p3 (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
    (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
    (hfin : fv.Finite)
    (hkch : (∀ v ∈ vPrime_p3 V fv, interiorAngle1 (0:V3) fv v = Real.pi) ∧
      ∃ A : Set V3,
        (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
            A = (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) ∧
        (0:V3) ∈ A ∧ vPrime_p3 V fv ⊆ A ∧
        ∃ e : V3,
          (∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0) ∧
          cyclicSet_p3 (vPrime_p3 V fv) (0:V3) e ∧
          ∀ v ∈ vPrime_p3 V fv,
            azimCycle_p3 (vPrime_p3 V fv) (0:V3) e v = rhoNode1 fv v ∧
              azim 0 e v (rhoNode1 fv v) =
                dihV (0:V3) e v (rhoNode1 fv v) ∧
              azim 0 e v (rhoNode1 fv v) =
                arcV 0 v (rhoNode1 fv v) ∧
              azim 0 e v (rhoNode1 fv v) < Real.pi)
    (hconvO : ConvexLocalFan V E FF)
    (hdU : dU ∈ fv ∧ w4pWindowData_p35 V E' fv dU)
    (hdW : dW ∈ fv ∧ w4pWindowData_p35 V E' fv dW)
    (hsplit : ∀ p ∈ fv, p = dU ∨ p = dW ∨
      ∃ c : V3, c ≠ p.2 ∧ p ∈ FF ∧
        EE_p3 p.1 E = ({p.2, c} : Set V3) ∧
        EE_p3 p.1 (ePrime_p3 E' fv) = ({p.2, c} : Set V3)) :
    ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv := by
  refine COVEX_OF_HAFL_p35 hlf hparam.1 ?_
  refine covexSandwichOfCore_p35 hsub hparam hfin ?_
  intro p hp
  rcases hsplit p hp with rfl | rfl | ⟨c, hcne, hpFF, hEEo, hEEs⟩
  · exact w4pSandwichDiag_p35 hdU.2
  · exact w4pSandwichDiag_p35 hdW.2
  · exact ⟨c, w4pSandwichInterior_p35 hconvO hpFF hEEo hcne hEEs⟩

/-- **会师草图（量力追加，真证部分）**：GATE-B 析取级的渲染形角点排除
⟹ 原始 `hnowrap` 形。`monoStepCore_p35` 右支的 `azim = 0` 半支被
`monoStepRender0_p35` 渲染进 `b` 开锥（`t > 0`），渲染形排除
（`t ≤ 0`，即「除 `b` 参考射线自身外无轨道点落入 `b` 开半平面」的系数
读出）经其反证即死。`hcornerR`（渲染形排除）即 **KCHMAMG 槽的消费
形态**：kchmam6 回报后，由 `KCHMAMG_thm_p35` 的循环-平面包
（`cyclicSet` + `azimCycle = ρ` + `azim < π` + 全体落平面的 ⊥e 面）与
`pmRenderPi_p35` 的 `π`-侧渲染闭合此步（HOL KCHMAMG 平面化
ll:6790-6927 的骨架级占位；monotrig2 会师点）。 -/
theorem w4pNowrapOfRendered_p35 (k : ℕ) {v0 b : V3} (ρ : ℕ → V3)
    (hv0 : v0 ≠ 0) (hb0 : b ≠ 0) (hbu : b ≠ v0) (hb : ¬ Collinear3 0 v0 b)
    (hnc : ∀ i, i + 1 < k → ¬ Collinear3 0 v0 (ρ (i + 1)))
    (hcornerR : ∀ i, i + 1 < k → azim 0 v0 b (ρ i) = Real.pi →
      ∀ s t : ℝ, ρ (i + 1) - 0 = s • (v0 - 0) + t • (b - 0) → t ≤ 0) :
    ∀ i, i + 1 < k →
      ¬(azim 0 v0 b (ρ i) = Real.pi ∧ azim 0 v0 b (ρ (i + 1)) = 0) := by
  intro i hi hcon
  obtain ⟨s, t, hvec, ht⟩ := monoStepRender0_p35 (u := v0) (b := b)
    hv0 hb0 hbu hb (hnc i hi) hcon.2
  exact absurd (hcornerR i hi hcon.1 s t hvec) (not_le.mpr ht)

/-! ## monotrig2 会师件 — GATE-B `hnowrap` 排除（lane `ejrcfjd-monotrig2-w1`，
2026-10-28；合并基 = stack31p + kchmam2-6 链）

消费 `KCHMAMG_thm_p35`（kchmam6 总装）的结论面排除 monoStep 渲染形回卷角点
（HOL local_lemmas.hl:6790-6927 平面化的 azim-链重述）。数学结构：

- 角点渲染：`azim 0 p.1 p.2 y = 0` ⟹ y 落 b 开半平面（`monoStepRender0_p35`，
  b-系数 t > 0）；`azim 0 p.1 p.2 x = π` ⟹ x 落反 b 开半平面
  （`pmRenderPi_p35` 渲染 + 非共线去零 + 零-方位反证 ⟹ b-系数 t < 0）。
- 半圆符号链：KCHMAMG 平面 A ⊇ {0, p.1, p.2}，轴 e ⊥ A。渲染点
  `sin (azim 0 e p.1 z) = T • ((e × p.1) ⬝ z) = T • t • s0`（`JBDNJJB` +
  cross 线性；`(e × p.1) ⬝ p.1 = 0`），符号 s0 = (e×p.1)⬝p.2 把 b-系数符号
  翻译成方位角 `azim 0 e p.1 z` 的半圆归属。
- 扫掠矛盾（s0 > 0 支本波闭合；s0 < 0 支为同一链的 p.2-参照镜像，以
  `hsgn` 显式承入取向选择，见块尾残差注记）：α_y = azim 0 e p.1 y ∈
  (0, π)、α_x = azim 0 e p.1 x ∈ (π, 2π)。y = ρ_fan x（步 dart +
  `kchRhoDet_p35`），KCHMAMG 在 x 处给 `azimCycle_p3 V'' 0 e x = ρ_fan x`
  （`kchAzimCycleEps_p35` ε-最小化）与 `azim 0 e x y < π`。
  `azimAddTriple_p35`（α_y < α_x 窗口加法）给 azim 0 e y x = α_x − α_y，
  `azim_compl` 整圈闭合 azim 0 e x y = 2π − (α_x − α_y)；ε-最小化对参照点
  q := p.1 给 azim 0 e x y ≤ azim 0 e x p.1 = 2π − α_x；两式相减 α_y ≤ 0，
  与 α_y > 0 矛盾。

残差记账（诚实）：s0 < 0 支（e 轴反向取向）需要 p.2-参照版的同型扫掠链
（ε-最小化取 q := p.2、wrap-支经 azim_compl 加法另证、等角点 y ∥ p.2 经
两点同射线排除），本波未闭合，独立记账。 -/

/-- sin 符号 ⟹ 半圆归属（正弦正支）：0 ≤ α < 2π 且 sin α > 0 ⟹ α < π。 -/
private theorem monoSinHalf_p35 {α : ℝ} (ha0 : 0 ≤ α) (hlt : α < 2 * Real.pi)
    (hs : 0 < Real.sin α) : α < Real.pi := by
  rcases le_or_gt Real.pi α with hge | h
  · have ha' : 0 ≤ 2 * Real.pi - α ∧ 2 * Real.pi - α ≤ Real.pi :=
      ⟨by linarith, by linarith⟩
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi ha'.1 ha'.2
    have hsin' : Real.sin (2 * Real.pi - α) = -Real.sin α := by
      rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
    linarith
  · exact h

/-- sin 符号 ⟹ 半圆归属（正弦负支）：0 ≤ α 且 sin α < 0 ⟹ π < α。 -/
private theorem monoSinHalfNeg_p35 {α : ℝ} (ha0 : 0 ≤ α)
    (hs : Real.sin α < 0) : Real.pi < α := by
  rcases lt_or_ge α Real.pi with h | h
  · linarith [Real.sin_nonneg_of_nonneg_of_le_pi ha0 h.le]
  · rcases eq_or_lt_of_le h with hEq | hLt
    · rw [← hEq, Real.sin_pi] at hs; linarith
    · exact hLt

/-- ⊥e 非共线助手：z ≠ 0、z ⬝ e = 0、e ⬝ e ≠ 0 ⟹ ¬ Collinear3 0 e z。 -/
theorem monoNotCollE_p35 {e z : V3} (hz0 : z ≠ 0)
    (hperp : ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0)
    (hE : ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) ≠ 0) :
    ¬ Collinear3 0 e z := by
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hE
    exact hE (by rw [kchCoeZero_p35]; simp)
  intro hc
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := e) (w1 := z) he0).mp hc
  have hd : ((z - 0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
    rw [kchCoeSub_p35, kchCoeZero_p35, sub_zero]
    exact hperp
  rw [hc] at hd
  rw [kchCoeSmul_p35, kchCoeSub_p35, kchCoeZero_p35, sub_zero, smul_dotProduct] at hd
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hd with h | h
    · exact h
    · exact absurd h hE
  rw [hc0, zero_smul, sub_zero] at hc
  exact hz0 hc

/-- 半圆符号链（s0 > 0 支）：渲染点 z = s•v0 + t•b 的 b-系数符号翻译成
轴 e 方位角的半圆归属。 -/
private theorem monoHalfPos_p35 {e v0 b z : V3}
    (hev0 : ¬ Collinear3 0 e v0) (hez : ¬ Collinear3 0 e z)
    (hs0 : 0 < (crossProduct (e : Fin 3 → ℝ) (v0 : Fin 3 → ℝ)) ⬝ᵥ (b : Fin 3 → ℝ)) :
    (∀ s t : ℝ, z - 0 = s • (v0 - 0) + t • (b - 0) →
      0 < t → azim 0 e v0 z < Real.pi) ∧
    (∀ s t : ℝ, z - 0 = s • (v0 - 0) + t • (b - 0) →
      t < 0 → Real.pi < azim 0 e v0 z) := by
  constructor
  · intro s t hvec ht
    obtain ⟨T, hT, hsin⟩ := JBDNJJB (u := e) (v := v0) (w := z) hev0 hez
    have hcoe : ((z - 0 : V3) : Fin 3 → ℝ)
        = s • ((v0 : V3) : Fin 3 → ℝ) + t • ((b : V3) : Fin 3 → ℝ) := by
      rw [hvec, kchCoeAdd_p35, kchCoeSmul_p35, kchCoeSmul_p35]
      rw [kchCoeSub_p35, kchCoeZero_p35, sub_zero, kchCoeSub_p35, kchCoeZero_p35,
        sub_zero]
    have hzc : ((z : V3) : Fin 3 → ℝ)
        = s • ((v0 : V3) : Fin 3 → ℝ) + t • ((b : V3) : Fin 3 → ℝ) := by
      rw [← hcoe, kchCoeSub_p35, kchCoeZero_p35, sub_zero]
    have hdcs : (crossProduct (e : Fin 3 → ℝ) (v0 : Fin 3 → ℝ)) ⬝ᵥ
        (v0 : Fin 3 → ℝ) = 0 := by
      rw [dotProduct_comm]
      exact dot_cross_self e v0
    have hdot : (crossProduct (e : Fin 3 → ℝ) (v0 : Fin 3 → ℝ)) ⬝ᵥ
        ((z : V3) : Fin 3 → ℝ)
        = t * ((crossProduct (e : Fin 3 → ℝ) (v0 : Fin 3 → ℝ)) ⬝ᵥ (b : Fin 3 → ℝ)) := by
      rw [hzc, dotProduct_add, dotProduct_smul, dotProduct_smul, hdcs]
      ring
    have ha0 : 0 ≤ azim 0 e v0 z := azim_nonneg 0 e v0 z
    have hlt2 : azim 0 e v0 z < 2 * Real.pi := azim_lt_two_pi 0 e v0 z
    have hspos : 0 < Real.sin (azim 0 e v0 z) := by
      rw [hsin, hdot]
      exact mul_pos hT (mul_pos ht hs0)
    exact monoSinHalf_p35 ha0 hlt2 hspos
  · intro s t hvec ht
    obtain ⟨T, hT, hsin⟩ := JBDNJJB (u := e) (v := v0) (w := z) hev0 hez
    have hcoe : ((z - 0 : V3) : Fin 3 → ℝ)
        = s • ((v0 : V3) : Fin 3 → ℝ) + t • ((b : V3) : Fin 3 → ℝ) := by
      rw [hvec, kchCoeAdd_p35, kchCoeSmul_p35, kchCoeSmul_p35]
      rw [kchCoeSub_p35, kchCoeZero_p35, sub_zero, kchCoeSub_p35, kchCoeZero_p35,
        sub_zero]
    have hzc : ((z : V3) : Fin 3 → ℝ)
        = s • ((v0 : V3) : Fin 3 → ℝ) + t • ((b : V3) : Fin 3 → ℝ) := by
      rw [← hcoe, kchCoeSub_p35, kchCoeZero_p35, sub_zero]
    have hdcs : (crossProduct (e : Fin 3 → ℝ) (v0 : Fin 3 → ℝ)) ⬝ᵥ
        (v0 : Fin 3 → ℝ) = 0 := by
      rw [dotProduct_comm]
      exact dot_cross_self e v0
    have hdot : (crossProduct (e : Fin 3 → ℝ) (v0 : Fin 3 → ℝ)) ⬝ᵥ
        ((z : V3) : Fin 3 → ℝ)
        = t * ((crossProduct (e : Fin 3 → ℝ) (v0 : Fin 3 → ℝ)) ⬝ᵥ (b : Fin 3 → ℝ)) := by
      rw [hzc, dotProduct_add, dotProduct_smul, dotProduct_smul, hdcs]
      ring
    have ha0 : 0 ≤ azim 0 e v0 z := azim_nonneg 0 e v0 z
    have hsneg : Real.sin (azim 0 e v0 z) < 0 := by
      rw [hsin, hdot]
      have h2 : (t:ℝ) * ((crossProduct (e : Fin 3 → ℝ) (v0 : Fin 3 → ℝ)) ⬝ᵥ
          (b : Fin 3 → ℝ)) < 0 := by nlinarith
      nlinarith
    exact monoSinHalfNeg_p35 ha0 hsneg

/-- **HNOWRAP 主件（monotrig2 × kchmam6 会师，public）**：KCHMAMG 结论面
（`KCHMAMG_thm_p35` 产出面，e 槽已实例化形）+ 窗口束前件（即
`w4pWindowData_p35` 的逐字展开前件）+ 切片轨道供给 ⟹ `w4pWindowData_p35`
末合取支（hnowrap 槽逐字形）。`hv0V`/`hrV`/`hstep`/`hb0`/`hfanL`/`hEE2`
为切片轨道构造的直接供给（`EJRCFJD_W4_SKELETON_p35` 的 `hdU`/`hsplit`
供给面 + `localFanLA1ofP3Slice_p35`/`w4pEE2OfSlice_p35` 桥）。 -/
theorem HNOWRAP_OF_KCHMAMG_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} {p : V3 × V3} {k : ℕ} {ρ : ℕ → V3} {e : V3}
    (hr0 : ρ 0 = p.1) (hv0 : p.1 ≠ 0) (hb0 : p.2 ≠ 0)
    (hb : ¬ Collinear3 0 p.1 p.2)
    (hvx : ∀ i, 0 < i → i < k → ¬ Collinear3 0 p.1 (ρ i))
    (hvx0 : ∀ i, 0 < i → i < k → ρ i ≠ 0)
    (hfanL : LocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
    (hEE2 : ∀ u ∈ vPrime_p3 V fv, (EE_p3 u (ePrime_p3 E' fv)).ncard = 2)
    (hv0V : p.1 ∈ vPrime_p3 V fv)
    (hrV : ∀ j, j < k → ρ j ∈ vPrime_p3 V fv)
    (hstep : ∀ i, i + 1 < k → (ρ i, ρ (i + 1)) ∈ fv)
    (hplane : ∃ A : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
          A = (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) ∧
        (0:V3) ∈ A ∧ vPrime_p3 V fv ⊆ A ∧
        ∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0)
    (hcy : cyclicSet_p3 (vPrime_p3 V fv) (0:V3) e)
    (hq : ∀ v ∈ vPrime_p3 V fv,
      azimCycle_p3 (vPrime_p3 V fv) (0:V3) e v = rhoNode1 fv v ∧
        azim 0 e v (rhoNode1 fv v) = dihV (0:V3) e v (rhoNode1 fv v) ∧
        azim 0 e v (rhoNode1 fv v) = arcV 0 v (rhoNode1 fv v) ∧
        azim 0 e v (rhoNode1 fv v) < Real.pi)
    (hsgn : 0 < (crossProduct (e : Fin 3 → ℝ) (p.1 : Fin 3 → ℝ)) ⬝ᵥ
      (p.2 : Fin 3 → ℝ)) :
    ∀ i, i + 1 < k →
      ¬(azim 0 p.1 p.2 (ρ i) = Real.pi ∧ azim 0 p.1 p.2 (ρ (i + 1)) = 0) := by
  intro i hi hcon
  have hik : i < k := Nat.lt_of_succ_lt hi
  -- i > 0（ρ 0 = p.1 在轴上，方位 0 ≠ π）
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0, hr0] at hcon
    rw [azimAxis_p35 (collinear3_pair_right (v0 := (0:V3)) (v1 := p.1)
      (x := p.1) rfl)] at hcon
    exact Real.pi_ne_zero hcon.1.symm
  have hpos : 0 < i := Nat.pos_of_ne_zero hi0
  set x := ρ i with hxd
  set y := ρ (i + 1) with hyd
  have hvx1 : ¬ Collinear3 0 p.1 x := hvx i hpos hik
  have hvx2 : ¬ Collinear3 0 p.1 y := hvx (i + 1) (Nat.succ_pos i) hi
  have hvx01 : x ≠ 0 := hvx0 i hpos hik
  have hvx02 : y ≠ 0 := hvx0 (i + 1) (Nat.succ_pos i) hi
  -- KCHMAMG 面
  obtain ⟨A, ⟨-, hAdef⟩, h0A, hAVA, heperp⟩ := hplane
  have hEpos := kchCyclicDotSelfPos_p35 hcy
  have hEnz : (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) ≠ 0 :=
    ne_of_gt hEpos
  have hnc1 : ¬ Collinear3 0 e p.1 := monoNotCollE_p35 hv0 (by
    rw [dotProduct_comm]; exact heperp p.1 (hAVA hv0V)) hEnz
  have hncx : ¬ Collinear3 0 e x := monoNotCollE_p35 hvx01 (by
    rw [dotProduct_comm]; exact heperp x (hAVA (hrV i hik))) hEnz
  have hncy : ¬ Collinear3 0 e y := monoNotCollE_p35 hvx02 (by
    rw [dotProduct_comm]; exact heperp y (hAVA (hrV (i + 1) hi))) hEnz
  have hxv : e ≠ 0 := Ne.symm hcy.1
  have hp1e : p.1 ≠ e := by
    intro h
    refine hEnz ?_
    have hd0 := heperp p.1 (hAVA hv0V)
    rw [h] at hd0
    exact hd0
  -- p.2 ≠ p.1（非共线去退化）
  have hbu : p.2 ≠ p.1 := by
    intro h
    apply hb
    rw [h]
    exact collinear3_pair_right (v0 := (0:V3)) (v1 := p.1) (x := p.1) rfl
  -- y 侧渲染（b 开锥，t > 0）
  obtain ⟨s, t, hvecy, hty⟩ := monoStepRender0_p35 (u := p.1) (b := p.2)
    hv0 hb0 hbu hb hvx2 hcon.2
  -- x 侧渲染（π 侧）+ b-系数负号
  obtain ⟨s', t', hvecx⟩ := pmRenderPi_p35 (a := p.1) (b := p.2) (x := x)
    hv0 hb0 hb hcon.1
  have htx0 : t' ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hvecx
    apply hvx1
    exact (collinear3_iff_smul (v := (0:V3)) (w := p.1) (w1 := x) hv0).mpr
      ⟨s', hvecx⟩
  have htxneg : t' < 0 := by
    rcases lt_or_gt_of_ne htx0 with h | h
    · exact h
    · exfalso
      have hmem : x ∈ affGt ({(0:V3), p.1} : Set V3) {p.2} :=
        (affGt_pair_iff (v0 := (0:V3)) (v1 := p.1) (x := p.2) (y := x)
          (Ne.symm hv0) hb0 hbu).mpr ⟨t', h, s', by rw [hvecx]; exact add_comm _ _⟩
      rw [(azim_eq_zero_iff_alt (v0 := (0:V3)) (v1 := p.1) (w := p.2) (x := x)
        hb hvx1).mpr hmem] at hcon
      exact Real.pi_ne_zero hcon.1.symm
  -- 半圆符号链
  have hgateY := monoHalfPos_p35 (v0 := p.1) (b := p.2) hnc1 hncy hsgn
  have hgateX := monoHalfPos_p35 (v0 := p.1) (b := p.2) hnc1 hncx hsgn
  have hgte_y := hgateY.1 s t hvecy hty
  have hgte_x := hgateX.2 s' t' hvecx htxneg
  -- α_y > 0（零方位把 y 打进 p.1 射线，与 t > 0 矛盾）
  have haypos : 0 < azim 0 e p.1 y := by
    rcases lt_or_ge 0 (azim 0 e p.1 y) with h | h
    · exact h
    · exfalso
      have h0y : azim 0 e p.1 y = 0 := le_antisymm h (azim_nonneg 0 e p.1 y)
      have hdot : ((y : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
        rw [dotProduct_comm]; exact heperp y (hAVA (hrV (i + 1) hi))
      have yne : y ≠ e := by
        intro h
        rw [h] at hdot
        exact hEnz hdot
      obtain ⟨cc, hcc, hh, hye⟩ := (affGt_pair_iff (v0 := (0:V3)) (v1 := e)
        (x := p.1) (y := y) hcy.1 hv0 hp1e).mp
        ((azim_eq_zero_iff_alt (v0 := (0:V3)) (v1 := e) (w := p.1) (x := y)
          hnc1 hncy).mp h0y)
      have hp1e0 : ((p.1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
        rw [dotProduct_comm]; exact heperp p.1 (hAVA hv0V)
      have hexp : ((y - 0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)
          = cc * (((p.1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ))
            + hh * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) := by
        rw [hye, kchCoeAdd_p35, kchCoeSmul_p35, kchCoeSmul_p35, add_dotProduct,
          smul_dotProduct, smul_eq_mul, smul_dotProduct, smul_eq_mul,
          kchCoeSub_p35, kchCoeZero_p35, sub_zero, kchCoeSub_p35, kchCoeZero_p35,
          sub_zero]
      have htot : cc * (((p.1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ))
          + hh * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) = 0 := by
        rw [← hexp, kchCoeSub_p35, kchCoeZero_p35, sub_zero]
        exact hdot
      have hh0 : hh = 0 := by
        rw [hp1e0, mul_zero, zero_add] at htot
        exact (mul_eq_zero.mp htot).resolve_right hEnz
      rw [hh0, zero_smul, add_zero] at hye
      apply hb
      have hz2 : t • ((p.2 : V3) - 0) = (cc - s) • ((p.1 : V3) - 0) := by
        have h1 : y - 0 = s • ((p.1 : V3) - 0) + t • ((p.2 : V3) - 0) := hvecy
        rw [hye] at h1
        rw [sub_smul, h1]
        abel
      have hpar : ((p.2 : V3) - 0) = ((cc - s) / t) • ((p.1 : V3) - 0) := by
        have hinv := congrArg (fun z : V3 => (t⁻¹ : ℝ) • z) hz2
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hty), one_smul] at hinv
        rw [hinv, smul_smul, mul_comm, div_eq_mul_inv]
      exact (collinear3_iff_smul (v := (0:V3)) (w := p.1) (w1 := p.2) hv0).mpr
        ⟨(cc - s) / t, hpar⟩
  -- y = ρ_fan x（步 dart + kchRhoDet）与 ε-最小化
  have hrho : rhoNode1 fv x = y := kchRhoDet_p35 hfanL hEE2 (hstep i hi)
  have hxV : x ∈ vPrime_p3 V fv := hrV i hik
  have hqx := hq x hxV
  have hsub : ¬ (vPrime_p3 V fv ⊆ {x}) := by
    intro hc0
    exact hvx1 (collinear3_pair_right (v0 := (0:V3)) (v1 := p.1) (x := x)
      (Set.mem_singleton_iff.mp (hc0 hv0V)).symm)
  have hVfin : (vPrime_p3 V fv).Finite := hcy.2.1
  have hne : ({z : V3 | z ∈ vPrime_p3 V fv ∧ z ≠ x} : Set V3).Nonempty :=
    ⟨p.1, hv0V, fun h => hvx1 (collinear3_pair_right (v0 := (0:V3)) (v1 := p.1)
      (x := x) h.symm)⟩
  obtain ⟨a, haW, hamin⟩ := Set.exists_min_image
    ({z : V3 | z ∈ vPrime_p3 V fv ∧ z ≠ x} : Set V3)
    (fun z : V3 => azim 0 e x z) (hVfin.subset fun z hz => hz.1) hne
  have hPex : ∃ u : V3, u ≠ x ∧ u ∈ vPrime_p3 V fv ∧
      ∀ q ∈ vPrime_p3 V fv, q ≠ x →
        azim 0 e x u < azim 0 e x q ∨
          azim 0 e x u = azim 0 e x q ∧
            ‖projection (u - 0) (e - 0)‖ ≤ ‖projection (q - 0) (e - 0)‖ := by
    obtain ⟨b, hbT, hbmin⟩ := Set.exists_min_image
      ({z : V3 | z ∈ vPrime_p3 V fv ∧ z ≠ x ∧ azim 0 e x z = azim 0 e x a} : Set V3)
      (fun z : V3 => ‖projection (z - 0) (e - 0)‖)
      (hVfin.subset fun z hz => hz.1)
      ⟨a, haW.1, haW.2, rfl⟩
    exact ⟨b, hbT.2.1, hbT.1, fun q hq' hqx' => by
      rcases lt_or_eq_of_le (hamin q ⟨hq', hqx'⟩) with hlt | heq
      · exact Or.inl (by rw [hbT.2.2]; exact hlt)
      · exact Or.inr ⟨hbT.2.2.trans heq, hbmin q ⟨hq', hqx', heq.symm⟩⟩⟩
  have hpeps := Classical.epsilon_spec hPex
  rw [kchAzimCycleEps_p35 (vPrime_p3 V fv) (0:V3) e x hsub] at hqx
  rw [hqx.1] at hpeps
  obtain ⟨-, -, hmin⟩ := hpeps
  have hmin1 : azim 0 e x (rhoNode1 fv x) ≤ azim 0 e x p.1 := by
    rcases hmin p.1 hv0V (fun h => hvx1 (collinear3_pair_right (v0 := (0:V3))
      (v1 := p.1) (x := x) h.symm)) with h | h
    · exact le_of_lt h
    · exact le_of_eq h.1
  rw [hrho] at hmin1
  -- 整圈闭合 + 矛盾
  have hadd := azimAddTriple_p35 (x := (0:V3)) (v := e) (u := p.1) (w1 := y)
    (w2 := x) hxv hnc1 hncy hncx (le_of_lt (by linarith))
  have hynx : azim 0 e y x ≠ 0 := by intro h0; linarith
  have hvnx : azim 0 e p.1 x ≠ 0 := by intro h0; linarith
  have hd1 : azim 0 e x y = 2 * Real.pi - azim 0 e y x := by
    rw [azim_compl hncy hncx, if_neg hynx]
  have hd2 : azim 0 e x p.1 = 2 * Real.pi - azim 0 e p.1 x := by
    rw [azim_compl hnc1 hncx, if_neg hvnx]
  have hltπ := hqx.2.2.2
  rw [hrho] at hltπ
  linarith


/-! ## EJRCFJD chain W4 splice — the `hplane` orbit-plane face (lane
`ejrcfjd-hplane-w1`, 2026-10-28)

KCHMAMG 槽的 `hplane` 输入（平面含全体轨道点）：HOL `LOFA_V_SUBSET_AFF_HULL`
(local_lemmas.hl:2990) 的 p35 渲染 — `LOCAL_FAN_ORBIT_MAP_V` 覆盖
（`kchOrbitMapV_p35`，已在 31n 合流栈）+ ρ-幂归纳；归纳步引擎
`EXISTS_INTERSECTION_PROPERPLY`（local_lemmas.hl:2897）按消费级重述渲染：

- 路线裁决（对 w4root DELIVERY §5 的三案）：**归纳步渲染案兑付**，但渲染形
  取「0-顶点线消费级」而非 HOL 逐字形——HOL 的 `aff_gt {x} ∩ aff_lt {x}`
  一般顶点形在栈内零消费方（OZQVSFF 链/归纳步只消费 0-顶点线 +
  双端点不过线的强形）；`vplPairAt_p35` 产出比 HOL EIP 更强的弦束
  （双端点 `a,b ∉ aff {0,z}` + 开锥交点 `t ∈ aff {0,z} ∩ ozConv0 {a,b}`），
  正是 `OZQVSFF_p35` 的 `hdisj`/`hint` 槽形。JBDNJJB 第三条路与窗口束
  `hvert` 备选未触发。

- 归纳步的数学核（EXISTS_INTERSECTION_PROPERPLY 的 0-顶点重述）：楔内交叉
  点 `y = β•v + γ•w = c•u`（`β,γ > 0`、`c < 0`）给 `u = m1•v + m2•w`
  （`m1,m2 < 0`，`vplCrossCone_p35`）；于是权重 `1,-m1,-m2 > 0` 下
  三点的 z-线符号满足 `s(u) + (-m1)·s(v) + (-m2)·s(w) = 0` 且
  `s(v) = β`、`s(w) = -α` 不同时为零（`z ≠ 0`，`α β` 为 `z` 的
  `(v,w)`-坐标），故三点中必有 `s`-异号对（`vplPairAt_p35`：
  坐标-符号叶枚举，`vplPairFin_p35` 装配）——异号对的开线段与 z-线相交
  且两端点均不过 z-线，正是 OZQVSFF 在轨道点 `z` 处消费的双前提。
  与 HOL EIP 逐字对照：HOL 由 `INTERSECTION_LEMMA +
  INTER_AFF_GT_LT_IMP_INTER_AFF_CONV0 + sym_line_fan1 +
  AFF2_DET_BY_TWO_POINTS + SUBSET_AFF2_IMP_COLL` 五件渲染同一几何
  （其 `a ∉ aff {x,z}` 单端点弱形 + 端点落在 z-线支的交换簿记，在本
  路线中由符号叶枚举直接绕开）；五件均不在 LA35 import 面，免渲染。

- 产出（public）：`VPLANE_OF_DART_CROSS_p35`（HOL LOFA_V_SUBSET_AFF_HULL
  逐字前提面：dart `(v,w) ∈ FF` + 楔内交叉 + `u ∈ V` ⟹ 平面含全体 V）
  与 `VPLANE_OF_CIRCULAR_p35`（`Circular V E` 槽形包装：圆交叉边经
  `lfVertKit` 的 EE 两元形折成面 dart——HOL `LOFA_IN_E_IMP_IN_FF`
  （local_lemmas.hl:1887）的 p35 等价物，ι-伙伴路线，
  免 BIJ_BETWEEN_FF_AND_V）。形态对齐 `KCHMAMG_thm_p35` 的 `hplane` 槽
  （`kchPlane_p35 P ∧ 0 ∈ P ∧ V ⊆ P`）与 w4prep 骨架 `hkch` 槽内
  `A = affineSpan {u,v,w} ∧ V ⊆ A` 合取支（`kchPlane_p35` 展开 +
  `vPrime_p3 V fv ⊆ V` 平凡收窄）。W4 splice 收窄后：KCHMAMG_thm_p35
  装配 = `VPLANE_OF_CIRCULAR_p35 hconv hEE2 hcirc` + `hint` 面。 -/

/-! ### 0. 共享小件 -/

/-- FF-dart 三非共线的分量非退化（HOL `LOCAL_FAN_IN_FF_NOT_COLLINEAR`
的分量面：v ≠ 0、w ≠ 0、v ≠ w）。 -/
private theorem vplDartNe_p35 {v w : V3} (hnc : ¬ Collinear ℝ ({(0:V3), v, w} : Set V3)) :
    v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w := by
  refine ⟨fun hv => hnc ?_, fun hw => hnc ?_, fun hvw => hnc ?_⟩
  · have hsub : ({(0:V3), (0:V3), w} : Set V3) ⊆ ({(0:V3), w} : Set V3) := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      tauto
    rw [hv]
    exact Collinear.subset hsub (collinear_pair ℝ (0:V3) w)
  · have hsub : ({(0:V3), v, (0:V3)} : Set V3) ⊆ ({(0:V3), v} : Set V3) := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      tauto
    rw [hw]
    exact Collinear.subset hsub (collinear_pair ℝ (0:V3) v)
  · have hsub : ({(0:V3), w, w} : Set V3) ⊆ ({(0:V3), w} : Set V3) := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      tauto
    rw [hvw]
    exact Collinear.subset hsub (collinear_pair ℝ (0:V3) w)

/-- 过 0 三点的仿射包 = 两向量的纯 span（`affineSpan_insert_zero` 桥）。 -/
theorem vplSpan3_p35 (v w : V3) :
    (affineSpan ℝ ({(0:V3), v, w} : Set V3) : Set V3)
      = (Submodule.span ℝ ({v, w} : Set V3) : Set V3) := by
  rw [show ({(0:V3), v, w} : Set V3) = insert (0:V3) ({v, w} : Set V3) from rfl]
  simpa using (affineSpan_insert_zero (k := ℝ) (V := V3) ({v, w} : Set V3))

/-- `aff_lt {0} {u}` 的射线系数抽取：任一点 = 负系数纯 `u`-倍。
`u = 0` 时集为空（`f 0 < 0` 与 `∑ = 1` 矛盾），全况统一负系数形。 -/
private theorem vplAffLtRay_p35 {u y : V3}
    (hy : y ∈ affLt ({(0:V3)} : Set V3) ({u} : Set V3)) :
    ∃ c : ℝ, c < 0 ∧ y = c • u := by
  rw [affLt, Set.mem_setOf_eq, Affsign] at hy
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := hy
  have hu0' : u ≠ 0 := by
    intro hu0
    have h1 : hfin.toFinset = ({(0:V3)} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_singleton_iff,
        hu0, or_self, Finset.mem_singleton]
    rw [h1, Finset.sum_singleton] at hvec hone
    have hm : (0:V3) ∈ ({u} : Set V3) := by rw [hu0]; simp
    have h2 : f (0:V3) < 0 := hpos (0:V3) hm
    exact absurd h2 (by linarith [hone])
  have h1 : hfin.toFinset = ({(0:V3), u} : Finset V3) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
  rw [h1, Finset.sum_insert
    (by
      intro hc
      exact absurd (Finset.mem_coe.mpr hc)
        (by simp [Set.mem_singleton_iff, Ne.symm hu0'])),
    Finset.sum_singleton] at hvec hone
  refine ⟨f u, hpos u (by simp), ?_⟩
  rw [hvec]
  simp

/-- 楔内交叉点 ⟹ `u` 落在 `{v, w}` 的负锥（HOL
`EXISTS_INTERSECTION_PROPERPLY` 交叉前提的系数化：`y = β•v + γ•w = c•u`、
`β,γ > 0`、`c < 0` ⟹ `u = (β/c)•v + (γ/c)•w`，两系数皆负）。 -/
private theorem vplCrossCone_p35 {v w u y : V3}
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : v ≠ w)
    (h1 : y ∈ affGt ({(0:V3)} : Set V3) ({v, w} : Set V3))
    (h2 : y ∈ affLt ({(0:V3)} : Set V3) ({u} : Set V3)) :
    ∃ m1 m2 : ℝ, m1 < 0 ∧ m2 < 0 ∧ u = m1 • v + m2 • w := by
  obtain ⟨β, γ, hβ, hγ, hyv⟩ := (triMemAffGt_p35 (v0 := (0:V3)) (x := v) (y := w)
    hv0 hw0 hvw).mp h1
  obtain ⟨c, hc, hyu⟩ := vplAffLtRay_p35 h2
  have hyv' : y = β • v + γ • w := by simpa using hyv
  refine ⟨β / c, γ / c, ?_, ?_, ?_⟩
  · have h := div_neg_of_neg_of_pos (a := -β) (b := -c)
      (neg_lt_zero.mpr hβ) (neg_pos.mpr hc)
    rwa [neg_div_neg_eq] at h
  · have h := div_neg_of_neg_of_pos (a := -γ) (b := -c)
      (neg_lt_zero.mpr hγ) (neg_pos.mpr hc)
    rwa [neg_div_neg_eq] at h
  · have hkey : c • u = β • v + γ • w := by rw [← hyu]; exact hyv'
    refine smul_right_injective V3 (ne_of_lt hc) ?_
    show c • u = c • ((β / c) • v + (γ / c) • w)
    rw [smul_add, smul_smul, smul_smul]
    have hcβ : (c:ℝ) * (β / c) = β := by
      rw [mul_comm]; exact div_mul_cancel₀ β (ne_of_lt hc)
    have hcγ : (c:ℝ) * (γ / c) = γ := by
      rw [mul_comm]; exact div_mul_cancel₀ γ (ne_of_lt hc)
    rw [hcβ, hcγ]
    exact hkey

/-! ### 2. 坐标-符号机器（z-线的 (v,w)-坐标符号函数） -/

/-- `{v, w}` 线性无关时的坐标注入性（HOL `SUBSET_AFF2_IMP_COLL` 的反演面）。 -/
private theorem vplCoordInj_p35 {v w : V3} (hv0 : v ≠ 0)
    (hncw : ¬ ∃ c : ℝ, w = c • v) {c1 d1 c2 d2 : ℝ}
    (h : (c1 - d1) • v + (c2 - d2) • w = 0) : c1 = d1 ∧ c2 = d2 := by
  by_cases hcd : c1 = d1
  · refine ⟨hcd, ?_⟩
    rw [hcd, sub_self, zero_smul, zero_add] at h
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hncw ⟨0, by simp⟩
    have h2 := smul_eq_zero.mp h
    cases h2 with
    | inl h2 => linarith [h2]
    | inr h2 => exact absurd h2 hw0
  · have hcd2 : c2 ≠ d2 := by
      intro hc2
      rw [hc2, sub_self, zero_smul, add_zero] at h
      have h2 := smul_eq_zero.mp h
      cases h2 with
      | inl h2 => exact hcd (by linarith [h2])
      | inr h2 => exact absurd h2 hv0
    have hB0 : (c2 - d2) ≠ 0 := sub_ne_zero.mpr hcd2
    have h2 : (c2 - d2) • w = -((c1 - d1) • v) :=
      eq_neg_of_add_eq_zero_left (show ((c2 - d2) • w) + ((c1 - d1) • v) = 0 from by
        rw [add_comm]; exact h)
    have hscal2 : (c2 - d2) * -((c1 - d1) / (c2 - d2)) = -(c1 - d1) := by
      field_simp
    exfalso
    apply hncw
    refine ⟨-((c1 - d1) / (c2 - d2)), ?_⟩
    apply smul_right_injective V3 hB0
    show (c2 - d2) • w = (c2 - d2) • (-((c1 - d1) / (c2 - d2)) • v)
    calc (c2 - d2) • w = -((c1 - d1) • v) := h2
      _ = (-(c1 - d1)) • v := (neg_smul _ _).symm
      _ = ((c2 - d2) * -((c1 - d1) / (c2 - d2))) • v := by rw [hscal2]
      _ = (c2 - d2) • (-((c1 - d1) / (c2 - d2)) • v) := (smul_smul _ _ _).symm

/-- 开锥两元构造（`ozConv0_coeff_p35` 的反向）：正系数和一组合落
`ozConv0 {a, b}`。 -/
private theorem vplOzTwoMem_p35 {a b t : V3} (hab : a ≠ b) {l : ℝ}
    (hl1 : 0 < l) (hl2 : l < 1) (ht : t = l • a + (1 - l) • b) :
    t ∈ ozConv0_p35 ({a, b} : Set V3) := by
  have hfin : ((∅ : Set V3) ∪ ({a, b} : Set V3)).Finite :=
    Set.Finite.union Set.finite_empty (Set.Finite.insert a (Set.finite_singleton b))
  have hfinset : hfin.toFinset = ({a, b} : Finset V3) := by
    ext z
    simp [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_empty_iff_false,
      Finset.mem_insert, Finset.mem_singleton]
  set f : V3 → ℝ := fun x => if x = a then l else 1 - l with hf
  have hfa : f a = l := by
    show (if a = a then l else (1 - l:ℝ)) = l
    exact if_pos rfl
  have hfb : f b = 1 - l := by
    show (if b = a then l else (1 - l:ℝ)) = 1 - l
    exact if_neg (Ne.symm hab)
  rw [ozConv0_p35, affGt, Set.mem_setOf_eq, Affsign]
  refine ⟨f, hfin, ?_, ?_, ?_⟩
  · rw [hfinset, Finset.sum_insert
      (by
        intro hc
        exact absurd (Finset.mem_coe.mpr hc)
          (by simp [Set.mem_singleton_iff, hab])),
      Finset.sum_singleton]
    show t = f a • a + f b • b
    rw [hfa, hfb, ht]
  · intro z hz
    by_cases hza : z = a
    · show (0:ℝ) < f z
      rw [hza, hfa]
      exact hl1
    · have hzb : z = b := by
        rcases Set.mem_insert_iff.mp hz with h | h
        · exact absurd h hza
        · exact h
      show (0:ℝ) < f z
      rw [hzb, hfb]
      linarith
  · rw [hfinset, Finset.sum_insert
      (by
        intro hc
        exact absurd (Finset.mem_coe.mpr hc)
          (by simp [Set.mem_singleton_iff, hab])),
      Finset.sum_singleton]
    show f a + f b = 1
    rw [hfa, hfb]
    linarith

/-- 线性组合差归零（hoff/habne 的向量簿记核）。 -/
private theorem vplSubSmul2_p35 {v w : V3} (c1 c2 d1 d2 : ℝ)
    (h : c1 • v + c2 • w = d1 • v + d2 • w) :
    (c1 - d1) • v + (c2 - d2) • w = 0 := by
  rw [sub_smul, sub_smul, ← add_sub_add_comm, h, sub_self]

/-- **弦转移装配叶**（EXISTS_INTERSECTION_PROPERPLY 的构造半）：`a`、`b`
的 `(v,w)`-坐标已知、z-线符号异号 ⟹ 两端点均不过 z-线 + 开线段交 z-线。
`α β` 为 `z` 的坐标；`ca1 ca2`/`da1 da2` 为 `a`/`b` 的坐标；
`hsa`/`hsb` 即异号前提。 -/
private theorem vplPairFin_p35 {v w z a b : V3} {α β ca1 ca2 da1 da2 : ℝ}
    (hz : z = α • v + β • w) (hz0 : z ≠ 0) (hv0 : v ≠ 0)
    (hncw : ¬ ∃ c : ℝ, w = c • v)
    (hza : a = ca1 • v + ca2 • w) (hzb : b = da1 • v + da2 • w)
    (hsa : 0 < ca1 * β - ca2 * α) (hsb : da1 * β - da2 * α < 0) :
    a ≠ b ∧
      (({a, b} : Set V3) ∩ (affineSpan ℝ ({(0:V3), z} : Set V3) : Set V3)) = ∅ ∧
      ∃ t : V3, t ∈ (affineSpan ℝ ({(0:V3), z} : Set V3) : Set V3) ∧
        t ∈ ozConv0_p35 ({a, b} : Set V3) := by
  have hab0' : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hz0 (by rw [hz, hc.1, hc.2]; simp)
  -- 端点不过线：线上的点 = k•z 的坐标比例化与符号非零矛盾
  have hoff : ∀ (e1 e2 : ℝ) (p : V3), p = e1 • v + e2 • w →
      e1 * β - e2 * α ≠ 0 →
      p ∉ (affineSpan ℝ ({(0:V3), z} : Set V3) : Set V3) := by
    intro e1 e2 p hp hsp hmem
    obtain ⟨k, hk⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    have hk' : p = (k : ℝ) • z := by
      rw [← hk, AffineMap.lineMap_apply_module]
      simp
    have hmid : p = (k * α) • v + (k * β) • w := by
      rw [hk', hz, smul_add, smul_smul, smul_smul]
    have hkey : e1 • v + e2 • w = (k * α) • v + (k * β) • w := by
      rw [← hp]; exact hmid
    obtain ⟨i1, i2⟩ :=
      vplCoordInj_p35 hv0 hncw (vplSubSmul2_p35 _ _ _ _ hkey)
    rw [i1, i2] at hsp
    have h6 : ((k * α) * β) - ((k * β) * α) = 0 := by ring
    rw [h6] at hsp
    exact absurd hsp (by simp)
  have ha' := hoff ca1 ca2 a hza ((ne_of_gt hsa))
  have hb' := hoff da1 da2 b hzb ((ne_of_lt hsb))
  -- a ≠ b（同点 ⟹ 同坐标 ⟹ 同符号）
  have habne : a ≠ b := by
    intro hab
    rw [← hab] at hzb
    have hzz : ca1 • v + ca2 • w = da1 • v + da2 • w := hza.symm.trans hzb
    obtain ⟨i1, i2⟩ := vplCoordInj_p35 hv0 hncw (vplSubSmul2_p35 _ _ _ _ hzz)
    rw [i1, i2] at hsa
    linarith [hsa, hsb]
  -- 交点参数：l := sbv / (sbv - sav) ∈ (0,1)
  have hdne : da1 * β - da2 * α - (ca1 * β - ca2 * α) ≠ 0 := by linarith
  set l := (da1 * β - da2 * α) / (da1 * β - da2 * α - (ca1 * β - ca2 * α)) with hl
  have hlpos : 0 < l := by
    rw [hl]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hl1 : l < 1 := by
    have hden : (0:ℝ) < -(da1 * β - da2 * α - (ca1 * β - ca2 * α)) := by linarith
    rw [hl, ← neg_div_neg_eq, div_lt_one hden]
    linarith
  have hdisj : (({a, b} : Set V3) ∩
      (affineSpan ℝ ({(0:V3), z} : Set V3) : Set V3)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    obtain ⟨hx1, hx2⟩ := (Set.mem_inter_iff x _ _).mp hx
    rcases hx1 with hx1 | hx1
    · exact ha' (hx1 ▸ hx2)
    · exact hb' (hx1 ▸ hx2)
  -- 交点坐标符号归零
  set n1 := l * ca1 + (1 - l) * da1 with hn1
  set n2 := l * ca2 + (1 - l) * da2 with hn2
  have hn1n2 : n1 * β - n2 * α = 0 := by
    have h1 : l * (da1 * β - da2 * α - (ca1 * β - ca2 * α))
        = da1 * β - da2 * α := by
      rw [hl, div_mul_cancel₀ _ hdne]
    rw [hn1, hn2]
    rw [mul_sub, mul_sub, mul_sub] at h1
    ring_nf at h1 ⊢
    linarith [h1]
  have htcoord : l • a + (1 - l) • b = n1 • v + n2 • w := by
    rw [hza, hzb]
    module
  refine ⟨habne, hdisj, l • a + (1 - l) • b, ?_,
    vplOzTwoMem_p35 habne hlpos hl1 rfl⟩
  refine hab0'.elim ?_ ?_
  · intro ha0
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨n1 / α, ?_⟩
    rw [AffineMap.lineMap_apply_module, htcoord, hz]
    simp only [smul_zero, zero_add, smul_add, smul_smul]
    rw [div_mul_cancel₀ _ ha0, show (n1 / α) * β = n2 from by
      field_simp
      linarith]
  · intro hb0
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨n2 / β, ?_⟩
    rw [AffineMap.lineMap_apply_module, htcoord, hz]
    simp only [smul_zero, zero_add, smul_add, smul_smul]
    rw [div_mul_cancel₀ _ hb0, show (n2 / β) * α = n1 from by
      field_simp
      linarith]

/-! ### 3. 归纳步引擎（EXISTS_INTERSECTION_PROPERPLY 的 0-顶点消费级渲染） -/

/-- **弦转移引擎**：`{v,w}` 平面 + 负锥点 `u` + 平面内非零点 `z` ⟹
`u,v,w` 中有异号对：两端点均不过 z-线、开线段交 z-线（OZQVSFF 的
`hdisj`/`hint` 双前提一步到位）。 -/
private theorem vplPairAt_p35 {v w u z : V3}
    (hv0 : v ≠ 0) (hnc : ¬ Collinear ℝ ({(0:V3), v, w} : Set V3))
    (hmu : ∃ m1 m2 : ℝ, m1 < 0 ∧ m2 < 0 ∧ u = m1 • v + m2 • w)
    (hzP : z ∈ (affineSpan ℝ ({(0:V3), v, w} : Set V3) : Set V3))
    (hz0 : z ≠ 0) :
    ∃ a b t : V3, ({a, b} : Set V3) ⊆ ({u, v, w} : Set V3) ∧ a ≠ b ∧
      (({a, b} : Set V3) ∩ (affineSpan ℝ ({(0:V3), z} : Set V3) : Set V3)) = ∅ ∧
      t ∈ (affineSpan ℝ ({(0:V3), z} : Set V3) : Set V3) ∧
      t ∈ ozConv0_p35 ({a, b} : Set V3) := by
  obtain ⟨hw0, -, hvw⟩ := vplDartNe_p35 hnc
  -- z 的 (v,w)-坐标
  have hzspan : z ∈ (Submodule.span ℝ ({v, w} : Set V3) : Set V3) := by
    rw [← vplSpan3_p35 v w]
    exact hzP
  obtain ⟨α, β, hzcoord⟩ :=
    Submodule.mem_span_pair.mp hzspan
  -- 独立性（SUBSET_AFF2_IMP_COLL 反演）
  have hncw : ¬ ∃ c : ℝ, w = c • v := by
    rintro ⟨c, hc⟩
    exact hnc ((collinear3_iff_smul (v := (0:V3)) (w := v) (w1 := w) hv0).mpr
      ⟨c, by simp [hc]⟩)
  obtain ⟨m1, m2, hm1, hm2, hmu⟩ := hmu
  -- 三个 s-值：s(u) = m1*β - m2*α，s(v) = β，s(w) = -α；正权恒等式
  set sa := m1 * β - m2 * α with hsaD
  have hsum : sa + (-m1) * β + (-m2) * (-α) = 0 := by ring
  have hwpos1 : (0:ℝ) < -m1 := by linarith
  have hwpos2 : (0:ℝ) < -m2 := by linarith
  have hneg : sa < 0 ∨ β < 0 ∨ -α < 0 := by
    by_contra hall
    push_neg at hall
    obtain ⟨h1, h2, h3⟩ := hall
    have t2 : (0:ℝ) ≤ (-m1) * β := mul_nonneg hwpos1.le h2
    have t3 : (0:ℝ) ≤ (-m2) * (-α) := mul_nonneg hwpos2.le h3
    have ht2 : (-m1) * β = 0 := by linarith [hsum, t2, t3, h1]
    have ht3 : (-m2) * (-α) = 0 := by linarith [hsum, t2, t3, h1]
    have hβ0 : β = 0 := by
      rcases mul_eq_zero.mp ht2 with h | h
      · linarith [h, hwpos1]
      · exact h
    have hα0 : α = 0 := by
      rcases mul_eq_zero.mp ht3 with h | h
      · linarith [h, hwpos2]
      · linarith
    exact hz0 (by rw [← hzcoord, hα0, hβ0]; simp)
  have hpos : 0 < sa ∨ 0 < β ∨ 0 < -α := by
    by_contra hall
    push_neg at hall
    obtain ⟨h1, h2, h3⟩ := hall
    have h2' : (0:ℝ) ≤ -β := by linarith
    have h3' : (0:ℝ) ≤ α := by linarith
    have t2' : (0:ℝ) ≤ (-m1) * (-β) := mul_nonneg hwpos1.le h2'
    have t3' : (0:ℝ) ≤ (-m2) * α := mul_nonneg hwpos2.le h3'
    rw [mul_neg] at t2'
    have ht2 : (-m1) * β ≤ 0 := neg_nonneg.mp t2'
    have ht3 : (-m2) * (-α) ≤ 0 := by
      have h : (0:ℝ) ≤ -((-m2) * (-α)) := by rw [mul_neg, neg_neg]; exact t3'
      exact neg_nonneg.mp h
    have ht2z : (-m1) * β = 0 := by linarith [hsum, ht2, ht3, h1]
    have ht3z : (-m2) * (-α) = 0 := by linarith [hsum, ht2, ht3, h1]
    have hβ0 : β = 0 := by
      rcases mul_eq_zero.mp ht2z with h | h
      · linarith [h, hwpos1]
      · exact h
    have hα0 : α = 0 := by
      rcases mul_eq_zero.mp ht3z with h | h
      · linarith [h, hwpos2]
      · linarith
    exact hz0 (by rw [← hzcoord, hα0, hβ0]; simp)
  -- 叶枚举（异号对 3×3）
  obtain hnU | hnV | hnW := hneg
  · obtain hpU | hpV | hpW := hpos
    · exact (lt_irrefl _ (lt_trans hnU hpU)).elim
    · obtain ⟨hab, hdis, t, ht1, ht2⟩ :=
        vplPairFin_p35 hzcoord.symm hz0 hv0 hncw
          (show v = (1:ℝ) • v + (0:ℝ) • w by rw [one_smul, zero_smul, add_zero])
          hmu (by rw [one_mul, zero_mul, sub_zero]; exact hpV) hnU
      exact ⟨v, u, t, by intro x hx; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢; tauto, hab, hdis, ht1, ht2⟩
    · obtain ⟨hab, hdis, t, ht1, ht2⟩ :=
        vplPairFin_p35 hzcoord.symm hz0 hv0 hncw
          (show w = (0:ℝ) • v + (1:ℝ) • w by rw [zero_smul, one_smul, zero_add])
          hmu (by rw [zero_mul, one_mul, zero_sub]; exact hpW) hnU
      exact ⟨w, u, t, by intro x hx; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢; tauto, hab, hdis, ht1, ht2⟩
  · obtain hpU | hpV | hpW := hpos
    · obtain ⟨hab, hdis, t, ht1, ht2⟩ :=
        vplPairFin_p35 hzcoord.symm hz0 hv0 hncw hmu
          (show v = (1:ℝ) • v + (0:ℝ) • w by rw [one_smul, zero_smul, add_zero])
          hpU (by rw [one_mul, zero_mul, sub_zero]; exact hnV)
      exact ⟨u, v, t, by intro x hx; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢; tauto, hab, hdis, ht1, ht2⟩
    · exact (lt_irrefl _ (lt_trans hnV hpV)).elim
    · obtain ⟨hab, hdis, t, ht1, ht2⟩ :=
        vplPairFin_p35 hzcoord.symm hz0 hv0 hncw
          (show w = (0:ℝ) • v + (1:ℝ) • w by rw [zero_smul, one_smul, zero_add])
          (show v = (1:ℝ) • v + (0:ℝ) • w by rw [one_smul, zero_smul, add_zero])
          (by rw [zero_mul, one_mul, zero_sub]; exact hpW)
          (by rw [one_mul, zero_mul, sub_zero]; exact hnV)
      exact ⟨w, v, t, by intro x hx; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢; tauto, hab, hdis, ht1, ht2⟩
  · obtain hpU | hpV | hpW := hpos
    · obtain ⟨hab, hdis, t, ht1, ht2⟩ :=
        vplPairFin_p35 hzcoord.symm hz0 hv0 hncw hmu
          (show w = (0:ℝ) • v + (1:ℝ) • w by rw [zero_smul, one_smul, zero_add])
          hpU (by rw [zero_mul, one_mul, zero_sub]; exact hnW)
      exact ⟨u, w, t, by intro x hx; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢; tauto, hab, hdis, ht1, ht2⟩
    · obtain ⟨hab, hdis, t, ht1, ht2⟩ :=
        vplPairFin_p35 hzcoord.symm hz0 hv0 hncw
          (show v = (1:ℝ) • v + (0:ℝ) • w by rw [one_smul, zero_smul, add_zero])
          (show w = (0:ℝ) • v + (1:ℝ) • w by rw [zero_smul, one_smul, zero_add])
          (by rw [one_mul, zero_mul, sub_zero]; exact hpV)
          (by rw [zero_mul, one_mul, zero_sub]; exact hnW)
      exact ⟨v, w, t, by intro x hx; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢; tauto, hab, hdis, ht1, ht2⟩
    · exact (lt_irrefl _ (lt_trans hnW hpW)).elim

/-! ### 4. 主件（public）：HOL `LOFA_V_SUBSET_AFF_HULL` 逐字前提面 -/

/-- **VPLANE（hplane 的 V⊆P 轨道面，dart 交叉形）**：HOL
`LOFA_V_SUBSET_AFF_HULL`（local_lemmas.hl:2990）的 p35 渲染——`FF` 内
dart `(v,w)` 的开锥与 `u ∈ V` 的反向线交叉 ⟹ 存在过 0 平面 `P`（由
`{0,v,w}` 张成）含全体 `V`。结论面 = `KCHMAMG_thm_p35` 的 `hplane` 槽逐字
（`kchPlane_p35 P ∧ 0 ∈ P ∧ V ⊆ P`）。
证明 = `kchOrbitMapV_p35` 轨道覆盖 + ρ-幂归纳；归纳步 = `vplPairAt_p35`
弦转移 + `OZQVSFF_p35` 在轨道点处的消费（`ρ z ∈ P` 即步进）。 -/
theorem VPLANE_OF_DART_CROSS_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)}
    (hconv : ConvexLocalFan V E FF) (hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2)
    {v w u : V3} (hd : (v, w) ∈ FF) (hu : u ∈ V)
    (hcross : ¬(affGt ({(0:V3)} : Set V3) ({v, w} : Set V3) ∩
      affLt ({(0:V3)} : Set V3) ({u} : Set V3) = ∅)) :
    ∃ P : Set V3, kchPlane_p35 P ∧ (0:V3) ∈ P ∧ V ⊆ P := by
  have hfanL : LocalFan V E FF := hconv.1
  have hnc := kchDartNonColl_p35 hfanL hd
  have hvV : v ∈ V := (kchDartInV_p35 hfanL hd).1
  have hwV : w ∈ V := (kchDartInV_p35 hfanL hd).2
  obtain ⟨hv0, hw0, hvw⟩ := vplDartNe_p35 hnc
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hcross
  obtain ⟨m1, m2, hm1, hm2, hmu⟩ := vplCrossCone_p35 hv0 hw0 hvw hy.1 hy.2
  refine ⟨affineSpan ℝ ({(0:V3), v, w} : Set V3), ⟨(0:V3), v, w, hnc, rfl⟩, ?_, ?_⟩
  · rw [vplSpan3_p35]
    exact Submodule.zero_mem _
  · intro x hx
    have horb := kchOrbitMapV_p35 hfanL hEE2 v hvV
    rw [← horb] at hx
    obtain ⟨n, hn⟩ := hx
    rw [← hn]
    clear hn x
    -- 平面点辅助（{u, v, w} 的 span/V 双面）
    have hvP : v ∈ (Submodule.span ℝ ({v, w} : Set V3) : Set V3) :=
      Submodule.subset_span (Set.mem_insert v ({w} : Set V3))
    have hwP : w ∈ (Submodule.span ℝ ({v, w} : Set V3) : Set V3) :=
      Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_singleton_iff.mpr rfl))
    have huP : u ∈ (Submodule.span ℝ ({v, w} : Set V3) : Set V3) := by
      rw [hmu]
      exact Submodule.add_mem _ (Submodule.smul_mem _ m1 hvP)
        (Submodule.smul_mem _ m2 hwP)
    have huvwP : ({u, v, w} : Set V3) ⊆
        (Submodule.span ℝ ({v, w} : Set V3) : Set V3) := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      obtain rfl | rfl | rfl := hq
      · exact huP
      · exact hvP
      · exact hwP
    have huvwV : ({u, v, w} : Set V3) ⊆ V := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      obtain rfl | rfl | rfl := hq
      · exact hu
      · exact hvV
      · exact hwV
    induction n with
    | zero =>
      rw [vplSpan3_p35]
      exact Submodule.subset_span (Set.mem_insert v ({w} : Set V3))
    | succ k ih =>
      set zw : V3 := (rhoNode1 FF)^[k] v with hzwdef
      have hzk : zw ∈ V := kchIterInV_p35 hfanL hEE2 hvV k
      have hdart : (zw, (rhoNode1 FF)^[k + 1] v) ∈ FF := by
        rw [hzwdef, Function.iterate_succ_apply' (rhoNode1 FF) k v]
        exact (lfVertKit_p35 hfanL hEE2 hzk).1
      have hz0 : zw ≠ 0 := by
        intro hzz
        refine kchDartNonColl_p35 hfanL hdart ?_
        have hsub : ({(0:V3), (0:V3), (rhoNode1 FF)^[k + 1] v} : Set V3) ⊆
            ({(0:V3), (rhoNode1 FF)^[k + 1] v} : Set V3) := by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
          tauto
        rw [hzz]
        exact Collinear.subset hsub (collinear_pair ℝ (0:V3) ((rhoNode1 FF)^[k + 1] v))
      obtain ⟨a, b, t, hsub2, hab, hdisj, ht1, ht2⟩ :=
        vplPairAt_p35 hv0 hnc ⟨m1, m2, hm1, hm2, hmu⟩ ih hz0
      have haV3 : a ∈ ({u, v, w} : Set V3) := hsub2 (by simp)
      have hbV3 : b ∈ ({u, v, w} : Set V3) := hsub2 (by simp)
      have haP3 : a ∈ (Submodule.span ℝ ({v, w} : Set V3) : Set V3) := huvwP haV3
      have hbP3 : b ∈ (Submodule.span ℝ ({v, w} : Set V3) : Set V3) := huvwP hbV3
      -- OZQVSFF 在 z := ρ^[k] v、对 (a, b)
      have hint' : ¬((affineSpan ℝ ({zw, (0:V3)} : Set V3) : Set V3) ∩
        ozConv0_p35 ({b, a} : Set V3) = ∅) := by
        intro hempty
        refine Set.eq_empty_iff_forall_notMem.mp hempty t ⟨?_, ?_⟩
        · rw [Set.pair_comm] at ht1
          exact ht1
        · rw [ozConv0_swap_p35]
          exact ht2
      have hstep := OZQVSFF_p35 (V := V) (E := E) (FF := FF)
        (P := affineSpan ℝ ({(0:V3), v, w} : Set V3))
        a zw b hconv hEE2
        (by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl
          · exact huvwV haV3
          · exact hzk
          · exact huvwV hbV3)
        ⟨(0:V3), v, w, hnc, rfl⟩
        (by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rw [vplSpan3_p35]
          rcases hq with rfl | rfl | rfl | rfl
          · exact Submodule.zero_mem _
          · exact haP3
          · exact (by rw [← vplSpan3_p35 v w]; exact ih : zw ∈
              (Submodule.span ℝ ({v, w} : Set V3) : Set V3))
          · exact hbP3)
        hdisj hint'
      rw [Function.iterate_succ_apply', ← hzwdef]
      exact hstep.2.1

/-- **VPLANE（Circular 槽形包装）**：HOL `LOFA_IN_E_IMP_IN_FF`
（local_lemmas.hl:1887）的 p35 ι-伙伴等价物——`Circular V E` 的交叉边
`{a,b} ∈ E` 经 `lfVertKit` 的 EE 两元形折成面 dart（`b = ρ a` 直接、
`b = ι a` 时 `(ι a, a) ∈ FF`），再落 `VPLANE_OF_DART_CROSS_p35`。 -/
theorem VPLANE_OF_CIRCULAR_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)}
    (hconv : ConvexLocalFan V E FF) (hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2)
    (hcirc : Circular V E) :
    ∃ P : Set V3, kchPlane_p35 P ∧ (0:V3) ∈ P ∧ V ⊆ P := by
  obtain ⟨a, b, u, hE, hu, hcross⟩ := hcirc
  have hVE : (⋃₀ E) ⊆ V := hconv.1.1.1
  have haV : a ∈ V := hVE (Set.mem_sUnion_of_mem (Set.mem_insert _ _) hE)
  have hkit := lfVertKit_p35 hconv.1 hEE2 haV
  have hbEE : b ∈ EE_p3 a E := hE
  rw [hkit.2.2.2.2.1] at hbEE
  rcases Set.mem_insert_iff.mp hbEE with hb | hb
  · refine VPLANE_OF_DART_CROSS_p35 hconv hEE2 ?_ hu hcross
    rw [hb]; exact hkit.1
  · have hswap : (({a, b} : Set V3)) = ({b, a} : Set V3) := by
      ext q
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hswap] at hcross
    refine VPLANE_OF_DART_CROSS_p35 hconv hEE2 ?_ hu hcross
    rw [hb]; exact hkit.2.1

end Kepler.Text
