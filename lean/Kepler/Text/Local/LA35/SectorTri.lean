/-
Kepler.Text.Local.LA35.SectorTri — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.ModSlice

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ### TECOXBMv2 step ladder (lkgrqui-tecoxbm-w2; QKNVMLB.hl 3730-4024)

Six-step ladder along the HOL `prove_by_refinement` subgoals: step01 the
k-case split, step02 the diagonal distance lower bound, step03 the window
membership, step04/05 the per-case wedge coverage (k = 4 resp. k = 5/6;
FROZEN RESIDUALS — blocked on the TECOXBM giant, see DISCHARGES), step06 the
final assembly (closed from step01 + the residuals' conclusions). -/

/-- step01 (HOL 3743-3772): a diagonal of a conforming system forces
`k ∈ {4,5,6}` (`SCS_K_PRIME_CASE_3` + `SCS_K_LE_6` + arithmetic). -/
theorem TECOXBMv2_step01_p35 (s : ScsV39) (p q : ℕ) (hscs : isScsV39 s)
    (hdiag : scsDiag s.k p q) : s.k = 4 ∨ s.k = 5 ∨ s.k = 6 := by
  have h3 : 3 < s.k := SCS_K_PRIME_CASE_3_p35 s p q hscs hdiag
  have h6 : s.k ≤ 6 := hscs.2.2.1
  omega

/-! ### Sector-triangle kit (lkgrqui-tecoxbm3-w2; TECOXBM1 as the
sector-triangle core, TECOXBM.hl:1456)

Premise verification (this lane, 2026-10-28; full-tree grep + `#check`
probes, see probes/): `Kepler.Geom.wedge_eq_affGt` — the open lune
`wedge v0 v1 w1 w2 = affGt {v0,v1} {w1,w2}` (HOL `WEDGE_LUNE_GT`,
flyspeck.ml:3805) — is PROVED in `Kepler/Geom/LuneVolume.lean`, which
LocalAuto1 imports, hence in scope here.  The wedgeGe↔affGe bridge
re-carving budgeted at ≈300 ln by lkgrqui-tecoxbm2-w2 is therefore
unnecessary on the open-sector side; the closed-sector side needs no bridge
either: `wedgeGe` (Kepler.Text.wedgeGe, PackingAuto2:271) is by DEFINITION
the azimuth sandwich, so `wedgeSectorMem_p35` already gives the per-vertex
azimuth bounds.  The strictness engine below is a private copy of the
slicingfan azimuth-addition lemma (declared later in the file).

Ladder after this kit (PLAN.md §1): L0/L1 (open-triangle membership,
consecutive-vertex non-collinearity), L2 (lune rewrite), L5 (cone transfer),
L6 (strict azimuth sandwich) are CLOSED here, zero sorry.  L3 (flat-dart and
diag same-azimuth exclusions) and L4 (θ = π branch bookkeeping) remain ROOTs
and are collected in the single named residual `sectorTriCore_p35`, which
replaces the two per-case step04/05 residuals. -/

/-- The `{v0}`-singleton twin of `affGt_pair_iff`: open-triangle membership
(the LuneVolume `mem_affGt_two_pairs_iff` is private and unreachable). -/
theorem triMemAffGt_p35 {v0 x y z : V3} (hx0 : x ≠ v0) (hy0 : y ≠ v0)
    (hxy : x ≠ y) :
    z ∈ affGt ({v0} : Set V3) {x, y} ↔
      ∃ β γ : ℝ, 0 < β ∧ 0 < γ ∧ z - v0 = β • (x - v0) + γ • (y - v0) := by
  have hfin : ({v0} ∪ {x, y} : Set V3).Finite :=
    Set.Finite.insert v0 (Set.Finite.insert x (Set.finite_singleton y))
  have h3 : hfin.toFinset = ({v0, x, y} : Finset V3) := by
    ext w
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  have hsum : ∀ f : V3 → ℝ, ∑ w ∈ hfin.toFinset, f w = f v0 + f x + f y := by
    intro f
    simp only [h3]
    rw [Finset.sum_insert
        (show v0 ∉ (({x, y} : Finset V3)) from by simp [Ne.symm hx0, Ne.symm hy0])]
    rw [Finset.sum_insert
        (show x ∉ (({y} : Finset V3)) from by simp [hxy])]
    rw [Finset.sum_singleton]
    ring
  have hsumv : ∀ f : V3 → ℝ, ∑ w ∈ hfin.toFinset, f w • w
      = f v0 • v0 + f x • x + f y • y := by
    intro f
    simp only [h3]
    rw [Finset.sum_insert
        (show v0 ∉ (({x, y} : Finset V3)) from by simp [Ne.symm hx0, Ne.symm hy0])]
    rw [Finset.sum_insert
        (show x ∉ (({y} : Finset V3)) from by simp [hxy])]
    rw [Finset.sum_singleton]
    abel
  unfold affGt Affsign
  constructor
  · rintro ⟨f, hf, hz, hpos, hone⟩
    rw [hsumv f] at hz
    rw [hsum f] at hone
    have hfx : 0 < f x := hpos x (by simp)
    have hfy : 0 < f y := hpos y (by simp)
    refine ⟨f x, f y, hfx, hfy, ?_⟩
    have hf0 : f v0 = 1 - f x - f y := by linarith
    rw [hz, hf0]
    module
  · rintro ⟨β, γ, hβ, hγ, hz⟩
    refine ⟨fun v => if v = x then β else if v = y then γ else 1 - β - γ, hfin,
      ?_, ?_, ?_⟩
    · rw [hsumv _]
      rw [show z = (z - v0) + v0 from (sub_add_cancel z v0).symm, hz]
      simp only [if_neg (Ne.symm hx0), if_neg (Ne.symm hy0),
        if_neg (Ne.symm hxy), if_true, if_false]
      module
    · intro w hw
      simp only []
      rcases Set.mem_insert_iff.mp hw with h | h
      · rw [if_pos h]; exact hβ
      · have h2 : w = y := Set.mem_singleton_iff.mp h
        rw [if_neg (fun he => hxy (he.symm.trans h2)), if_pos h2]
        exact hγ
    · rw [hsum _]
      simp only [if_neg (Ne.symm hx0), if_neg (Ne.symm hy0),
        if_neg (Ne.symm hxy), if_true, if_false]
      ring

/-- The two-pair twin (`mem_affGt_two_pairs_iff` shape): membership in
`affGt {v0, v1} {x, y}` with strictly positive `x`/`y` coefficients and a
free axis coefficient. -/
private theorem pairMemAffGt_p35 {v0 v1 x y z : V3} (hv01 : v0 ≠ v1)
    (hx0 : x ≠ v0) (hx1 : x ≠ v1) (hy0 : y ≠ v0) (hy1 : y ≠ v1) (hxy : x ≠ y) :
    z ∈ affGt ({v0, v1} : Set V3) {x, y} ↔
      ∃ β γ δ : ℝ, 0 < β ∧ 0 < γ ∧
        z - v0 = β • (x - v0) + γ • (y - v0) + δ • (v1 - v0) := by
  have hfin : ({v0, v1} ∪ {x, y} : Set V3).Finite :=
    (Set.Finite.insert v0 (Set.finite_singleton v1)).union
      (Set.Finite.insert x (Set.finite_singleton y))
  have h3 : hfin.toFinset = ({v0, v1, x, y} : Finset V3) := by
    ext w
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hsum : ∀ f : V3 → ℝ, ∑ w ∈ hfin.toFinset, f w
      = f v0 + f v1 + f x + f y := by
    intro f
    simp only [h3]
    rw [Finset.sum_insert
        (show v0 ∉ (({v1, x, y} : Finset V3)) from by
          simp [hv01, Ne.symm hx0, Ne.symm hy0])]
    rw [Finset.sum_insert
        (show v1 ∉ (({x, y} : Finset V3)) from by simp [Ne.symm hx1, Ne.symm hy1])]
    rw [Finset.sum_insert
        (show x ∉ (({y} : Finset V3)) from by simp [hxy])]
    rw [Finset.sum_singleton]
    ring
  have hsumv : ∀ f : V3 → ℝ, ∑ w ∈ hfin.toFinset, f w • w
      = f v0 • v0 + f v1 • v1 + f x • x + f y • y := by
    intro f
    simp only [h3]
    rw [Finset.sum_insert
        (show v0 ∉ (({v1, x, y} : Finset V3)) from by
          simp [hv01, Ne.symm hx0, Ne.symm hy0])]
    rw [Finset.sum_insert
        (show v1 ∉ (({x, y} : Finset V3)) from by simp [Ne.symm hx1, Ne.symm hy1])]
    rw [Finset.sum_insert
        (show x ∉ (({y} : Finset V3)) from by simp [hxy])]
    rw [Finset.sum_singleton]
    abel
  unfold affGt Affsign
  constructor
  · rintro ⟨f, hf, hz, hpos, hone⟩
    rw [hsumv f] at hz
    rw [hsum f] at hone
    have hfx : 0 < f x := hpos x (by simp)
    have hfy : 0 < f y := hpos y (by simp)
    refine ⟨f x, f y, f v1, hfx, hfy, ?_⟩
    have hf0 : f v0 = 1 - f v1 - f x - f y := by linarith
    rw [hz, hf0]
    module
  · rintro ⟨β, γ, δ, hβ, hγ, hz⟩
    refine ⟨fun v => if v = x then β else if v = y then γ else
      if v = v1 then δ else 1 - β - γ - δ, hfin, ?_, ?_, ?_⟩
    · rw [hsumv _]
      rw [show z = (z - v0) + v0 from (sub_add_cancel z v0).symm, hz]
      simp only [if_neg (Ne.symm hx0), if_neg (Ne.symm hy0), if_neg hv01,
        if_neg (Ne.symm hx1), if_neg (Ne.symm hy1), if_neg (Ne.symm hxy),
        if_true, if_false]
      module
    · intro w hw
      simp only []
      rcases Set.mem_insert_iff.mp hw with h | h
      · rw [if_pos h]; exact hβ
      · have h2 : w = y := Set.mem_singleton_iff.mp h
        rw [if_neg (fun he => hxy (he.symm.trans h2)), if_pos h2]
        exact hγ
    · rw [hsum _]
      simp only [if_neg (Ne.symm hx0), if_neg (Ne.symm hy0), if_neg hv01,
        if_neg (Ne.symm hx1), if_neg (Ne.symm hy1), if_neg (Ne.symm hxy),
        if_true, if_false]
      ring

/-- A successor residue is a different residue once `2 ≤ k` (private twin;
the later `wedgeModEqAddCancel_p35` cannot be referenced here). -/
private theorem triModNe_p35 {k a : ℕ} (hk2 : 2 ≤ k) : a % k ≠ (a + 1) % k := by
  intro he
  have hmod : (a + 1) % k = (a % k + 1) % k := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show (1:ℕ) < k by omega)]
  rw [hmod] at he
  have hlt : a % k < k := Nat.mod_lt a (by omega)
  rcases Nat.lt_or_ge (a % k + 1) k with h | h
  · rw [Nat.mod_eq_of_lt h] at he
    omega
  · have h1 : a % k + 1 = k := by omega
    rw [h1, Nat.mod_self] at he
    omega

/-- Ladder L1: consecutive window vertices are never collinear with the
origin.  Distance bounds are exactly the `NONPARALLEL_BALL_ANNULUS` inputs:
annulus norms (`hBB.1`), `2 ≤ dist` (the a-bound at residue indices, so no
`Periodic2` transport of `s.a` is needed) and `dist ≤ cstab` (the `isScsV39`
consecutive b-bound, direct at `(j, j+1)`). -/
theorem vvNonCollStep_p35 {s : ScsV39} {vv : ℕ → V3} (hscs : isScsV39 s)
    (hBB : BBsV39 s vv) (hk3 : 3 < s.k) (i : ℕ) :
    ¬ Collinear3 0 (vv i) (vv (i + 1)) ∧
      ¬ Collinear3 0 (vv (i + s.k - 1)) (vv i) := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hk2 : 2 ≤ s.k := by omega
  have hper : Periodic vv s.k := hBB.2.1
  have hann : ∀ j : ℕ, vv j ∈ ballAnnulus := fun j =>
    hBB.1 (Set.mem_range.mpr ⟨j, rfl⟩)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hage, -, hbc, -, -, -⟩ := hscs
  have hstep : ∀ j : ℕ, ¬ Collinear3 0 (vv j) (vv (j + 1)) := by
    intro j
    have hres := hage (j % s.k) ((j + 1) % s.k)
      ⟨Nat.mod_lt _ hk0, Nat.mod_lt _ hk0, triModNe_p35 hk2⟩
    have hab := (hBB.2.2.1 (j % s.k) ((j + 1) % s.k)).1
    have hab2 := (hBB.2.2.1 j (j + 1)).2
    have hveq : dist (vv (j % s.k)) (vv ((j + 1) % s.k))
        = dist (vv j) (vv (j + 1)) := by
      rw [periodic_mod_eq_p23 hper j, periodic_mod_eq_p23 hper (j + 1)]
    exact NONPARALLEL_BALL_ANNULUS (hann j) (hann (j + 1))
      (by
        calc (2:ℝ) ≤ s.a (j % s.k) ((j + 1) % s.k) := hres
          _ ≤ dist (vv (j % s.k)) (vv ((j + 1) % s.k)) := hab
          _ = dist (vv j) (vv (j + 1)) := hveq
          _ = ‖vv j - vv (j + 1)‖ := dist_eq_norm _ _)
      (hab2.trans (hbc j hk3))
  refine ⟨hstep i, ?_⟩
  have hpred := hstep (i + s.k - 1)
  have hik : vv (i + s.k - 1 + 1) = vv i := by
    rw [show i + s.k - 1 + 1 = i + s.k from by omega]
    rw [← periodic_mod_eq_p23 hper (i + s.k), Nat.add_mod_right]
    exact periodic_mod_eq_p23 hper i
  rw [hik] at hpred
  exact hpred

/-- FAN-free azimuth addition (private copy of the slicingfan
`azimAddTriple_p35`, which is declared later in the file; proof verbatim,
with the FAN hypothesis replaced by the three fan6-type non-collinearity
facts, which is all it consumes). -/
theorem triAzimAdd_p35 {x v u w1 w2 : V3} (hxv : v ≠ x)
    (hu : ¬ Collinear3 x v u) (h1 : ¬ Collinear3 x v w1) (h2 : ¬ Collinear3 x v w2)
    (hle : azim x v u w1 ≤ azim x v u w2) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v - x)
    (sub_ne_zero.mpr hxv)
  have hax : (v - x : V3) = dist v x • f3 := by
    rw [dist_eq_norm]
    exact halign
  obtain ⟨ψ, ru, r1, hru, hr1, hzu, hzw1⟩ := azim_frame_spec hu h1 hon hax hxv
  obtain ⟨ψ2, ru2, r2, hru2, hr2, hzu2, hzw2⟩ := azim_frame_spec hu h2 hon hax hxv
  obtain ⟨ψ', r1', r2', hr1', hr2', hzw1', hzw2'⟩ :=
    azim_frame_spec h1 h2 hon hax hxv
  have hψu : Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((ψ2 : ℝ) : ℂ) * Complex.I) :=
    exp_pos_mul_eq hru hru2 (hzu.symm.trans hzu2)
  have hE2 : Complex.exp ((((ψ + azim x v u w1 : ℝ) : ℂ)) * Complex.I)
      = Complex.exp (((ψ' : ℝ) : ℂ) * Complex.I) :=
    exp_pos_mul_eq hr1 hr1' (hzw1.symm.trans hzw1')
  have hE1' : Complex.exp ((((ψ2 + azim x v u w2 : ℝ) : ℂ)) * Complex.I)
      = Complex.exp ((((ψ' + azim x v w1 w2 : ℝ) : ℂ)) * Complex.I) :=
    exp_pos_mul_eq hr2 hr2' (hzw2.symm.trans hzw2')
  rw [exp_add_I, exp_add_I] at hE1'
  rw [exp_add_I] at hE2
  rw [hψu.symm] at hE1'
  rw [← hE2] at hE1'
  have hE3 : Complex.exp (((azim x v u w2 : ℝ) : ℂ) * Complex.I)
      = Complex.exp ((((azim x v u w1 + azim x v w1 w2 : ℝ) : ℂ)) * Complex.I) := by
    have hkey : Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)
        * Complex.exp (((azim x v u w2 : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)
        * Complex.exp ((((azim x v u w1 + azim x v w1 w2 : ℝ) : ℂ)) * Complex.I) := by
      rw [hE1', mul_assoc, ← exp_add_I]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hkey
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE3
  have hc2 : ((azim x v u w2 : ℝ) : ℂ) * Complex.I
      = ((((azim x v u w1 + azim x v w1 w2 : ℝ)
          + (n:ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
    rw [hn]
    push_cast
    ring
  have hc3 : azim x v u w2
      = azim x v u w1 + azim x v w1 w2 + (n:ℝ) * (2 * Real.pi) := by
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc2
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  have hr1'0 : (0:ℝ) ≤ azim x v u w1 := azim_nonneg x v u w1
  have hr2'0 : (0:ℝ) ≤ azim x v w1 w2 := azim_nonneg x v w1 w2
  have hr3'0 : (0:ℝ) ≤ azim x v u w2 := azim_nonneg x v u w2
  have hr3'1 : azim x v u w2 < 2 * Real.pi := azim_lt_two_pi x v u w2
  have hφ1 : azim x v w1 w2 < 2 * Real.pi := azim_lt_two_pi x v w1 w2
  rcases Int.lt_trichotomy n 0 with hneg | hzero | hnpos
  · exfalso
    have hle2 : ((n:ℤ) : ℝ) ≤ -1 := by
      have := (by omega : (n : ℤ) ≤ -1)
      exact_mod_cast this
    have hmul : (n:ℝ) * (2 * Real.pi) ≤ (-1:ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hle2 h2pi.le
    linarith
  · rw [hzero] at hc3
    simp only [Int.cast_zero, zero_mul, add_zero] at hc3
    exact hc3
  · exfalso
    have hge : ((n:ℤ) : ℝ) ≥ 1 := by
      have := (by omega : (n : ℤ) ≥ 1)
      exact_mod_cast this
    have hmul : (n:ℝ) * (2 * Real.pi) ≥ (1:ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hge h2pi.le
    linarith

/-- Ladder L5 (cone transfer): a positive combination of the two diag rays
lies in the open wedge they span with the axis, once the ray pair is
strictly placed (`0 < azim < π`); the lune rewrite is the imported
`Kepler.Geom.wedge_eq_affGt` (HOL `WEDGE_LUNE_GT`) and the membership the
two-pair characterization with zero axis coefficient. -/
theorem coneMem_p35 {v0 ax u w t : V3} (haxu : ¬ Collinear3 v0 ax u)
    (haxw : ¬ Collinear3 v0 ax w) (huw : u ≠ w)
    (hθ0 : 0 < azim v0 ax u w) (hθπ : azim v0 ax u w < Real.pi)
    (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (ht : t - v0 = β • (u - v0) + γ • (w - v0)) :
    t ∈ wedge v0 ax u w := by
  have hv01 : v0 ≠ ax := fun he => haxu (collinear3_of_eq he.symm)
  have hrew : wedge v0 ax u w = affGt ({v0, ax} : Set V3) {u, w} :=
    wedge_eq_affGt haxu haxw hθ0 hθπ
  rw [hrew]
  refine (pairMemAffGt_p35 (v0 := v0) (v1 := ax) (x := u) (y := w) (z := t)
    hv01 (fun he => haxu (collinear3_pair_left he))
    (fun he => haxu (collinear3_pair_right he))
    (fun he => haxw (collinear3_pair_left he))
    (fun he => haxw (collinear3_pair_right he)) huw).mpr
    ⟨β, γ, 0, hβ, hγ, by rw [ht]; module⟩

/-- Ladder L6 (strict azimuth sandwich): with `p` at positive azimuth from
the sector start ray `b`, `q` further counterclockwise at total angle ≤ π,
and `r` strictly between `p` and `q` as seen from the ray through `p`, `r`
is strictly between `b` and `q`.  Route: two azimuth-addition instances
(the private copy `triAzimAdd_p35`) with the counterclockwise order resolved
by `azim_compl` — the reversed order would force `azim(b,p) > π` while
`azim(b,p) ≤ azim(b,q) ≤ π`. -/
theorem azimSandwich_p35 {v0 ax b p q r : V3}
    (hvb : v0 ≠ ax) (haxb : ¬ Collinear3 v0 ax b) (haxp : ¬ Collinear3 v0 ax p)
    (haxq : ¬ Collinear3 v0 ax q) (haxr : ¬ Collinear3 v0 ax r)
    (hbp : 0 < azim v0 ax b p)
    (hbpq : azim v0 ax b p ≤ azim v0 ax b q)
    (hbqπ : azim v0 ax b q ≤ Real.pi)
    (hpr0 : 0 < azim v0 ax p r) (hprq : azim v0 ax p r < azim v0 ax p q) :
    0 < azim v0 ax b r ∧ azim v0 ax b r < azim v0 ax b q := by
  have hbp0 : 0 ≤ azim v0 ax b p := azim_nonneg v0 ax b p
  have hprne : azim v0 ax p r ≠ 0 := ne_of_gt hpr0
  have haddq : azim v0 ax b q = azim v0 ax b p + azim v0 ax p q :=
    triAzimAdd_p35 (Ne.symm hvb) haxb haxp haxq hbpq
  have horder : azim v0 ax b p ≤ azim v0 ax b r := by
    rcases lt_or_ge (azim v0 ax b r) (azim v0 ax b p) with hlt | hge
    · exfalso
      have haddr : azim v0 ax b p = azim v0 ax b r + azim v0 ax r p :=
        triAzimAdd_p35 (Ne.symm hvb) haxb haxr haxp hlt.le
      have hcompl : azim v0 ax r p = 2 * Real.pi - azim v0 ax p r := by
        rw [azim_compl haxp haxr, if_neg hprne]
      have hbr0 : (0:ℝ) ≤ azim v0 ax b r := azim_nonneg v0 ax b r
      have hbpπ : Real.pi < azim v0 ax b p := by
        rw [haddr, hcompl]
        linarith
      linarith
    · exact hge
  have haddr : azim v0 ax b r = azim v0 ax b p + azim v0 ax p r :=
    triAzimAdd_p35 (Ne.symm hvb) haxb haxp haxr horder
  refine ⟨by rw [haddr]; linarith, ?_⟩
  rw [haddr, haddq]
  linarith

/-- Pair-set enumeration (local copy of the mid-kit `pairMem_p35`; the mid
helper is declared later in the file and cannot be referenced here). -/
private theorem wedgePairMem_p35 {a w b c : V3} (h : ({a, w} : Set V3) = {b, c}) :
    (a = b ∨ a = c) ∧ (w = b ∨ w = c) := by
  have m1 : a ∈ ({b, c} : Set V3) := by rw [← h]; simp
  have m2 : w ∈ ({b, c} : Set V3) := by rw [← h]; simp
  refine ⟨?_, ?_⟩
  · rcases Set.mem_insert_iff.mp m1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Set.mem_singleton_iff.mp h1)
  · rcases Set.mem_insert_iff.mp m2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Set.mem_singleton_iff.mp h2)

/-- Mod-k cancellation of a common summand (local copy of the mid-kit
`modEqAddCancel_p35`, which is declared later in the file). -/
private theorem wedgeModEqAddCancel_p35 {k i t : ℕ} (hk0 : 0 < k)
    (h : i % k = (i + t) % k) : t % k = 0 := by
  have h1 : (i % k + t % k) % k = i % k := by
    have e : (i % k + t % k) % k = (i + t) % k := by rw [Nat.add_mod i t k]
    rw [e, h]
  have hik : i % k < k := Nat.mod_lt i hk0
  have htk : t % k < k := Nat.mod_lt t hk0
  have d : (i % k + t % k) % k = i % k + t % k ∨
      (i % k + t % k) % k + k = i % k + t % k := by
    rcases Nat.lt_or_ge (i % k + t % k) k with hlt | hge
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · refine Or.inr (by
        have hX : i % k + t % k = (i % k + t % k - k) + k * 1 := by omega
        rw [hX, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (show i % k + t % k - k < k by omega)]
        omega)
  rcases d with d | d <;> omega

/-- `k`-shifted indices carry the same `vv`-value (local copy of
`vvAddK_p35`, declared later in the file). -/
theorem wedgeVvAddK_p35 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k)
    (i : ℕ) : vv (i + k) = vv i := by
  rw [← periodic_mod_eq_p23 hper (i + k), Nat.add_mod_right]
  exact periodic_mod_eq_p23 hper i

/-- The vertex and its cyclic successor differ once `3 ≤ k` (local copy of
`vvNeStep_p35`, declared later in the file). -/
private theorem wedgeVvNeStep_p35 {vv : ℕ → V3} {k : ℕ} (hk3 : 3 ≤ k)
    (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j) (i : ℕ) :
    vv i ≠ vv (i + 1) := by
  intro hh
  have hk0 : 0 < k := lt_of_le_of_lt (by norm_num) hk3
  have h := wedgeModEqAddCancel_p35 hk0 (i := i) (t := 1) (vvModEq_p35 hk0 hper hinj hh)
  have h1 : (1:ℕ) % k = 1 := Nat.mod_eq_of_lt (by omega)
  omega

/-- Edge membership in the cyclic edge set: the two neighbours (local copy
of `vvMemEdge_p35`, declared later in the file, routed through the wedge
copies above and the preceding `vvModEq_p35`/`vvStep_p35`/`vvModPred_p35`). -/
private theorem wedgeVvMemEdge_p35 {vv : ℕ → V3} {E : Set (Set V3)} {k : ℕ}
    (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E) (i : ℕ) (w : V3) :
    w ∈ ee (vv i) E ↔ w = vv (i + k - 1) ∨ w = vv (i + 1) := by
  have hk0 : 0 < k := lt_of_le_of_lt (by norm_num) hk3
  have hnosing : ∀ j : ℕ, vv j ≠ vv (j + 1) := fun j => wedgeVvNeStep_p35 hk3 hper hinj j
  show {vv i, w} ∈ E ↔ _
  constructor
  · intro hw
    rw [← hE] at hw
    obtain ⟨j, hj⟩ := hw
    obtain ⟨ha, hwbc⟩ := wedgePairMem_p35 hj.symm
    rcases ha with hai | hai
    · have hmod : i % k = j % k := vvModEq_p35 hk0 hper hinj hai
      rcases hwbc with hw1 | hw1
      · exfalso
        have hsucc : vv j = vv (j + 1) := by
          have m : vv (j + 1) ∈ ({vv i, w} : Set V3) := by rw [← hj]; simp
          rw [hw1, hai] at m
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m
          exact m.elim (fun h => h.symm) (fun h => h.symm)
        exact absurd hsucc (hnosing j)
      · refine Or.inr ?_
        rw [hw1, vvStep_p35 hper hmod]
    · have hmod1 : i % k = (j + 1) % k := vvModEq_p35 hk0 hper hinj hai
      rcases hwbc with hw1 | hw1
      · refine Or.inl ?_
        have hpred : (i + k - 1) % k = j % k := by
          have hstep : (i + k - 1 + 1) % k = (j + 1) % k := by
            rw [show i + k - 1 + 1 = i + k from by omega, Nat.add_mod_right]
            exact hmod1
          exact vvModPred_p35 hk0 hstep
        rw [hw1, ← periodic_mod_eq_p23 hper j, ← hpred,
          periodic_mod_eq_p23 hper (i + k - 1)]
      · exfalso
        rw [← hai] at hw1
        have m : vv j ∈ ({vv i, w} : Set V3) := by rw [← hj]; simp
        rw [hw1] at m
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m
        have hvj : vv j = vv i := m.elim id id
        exact absurd (hvj.trans hai) (hnosing j)
  · rintro (rfl | rfl)
    · show {vv i, vv (i + k - 1)} ∈ E
      rw [← hE]
      exact Set.mem_range.mpr ⟨i + k - 1, by
        show {vv (i + k - 1), vv (i + k - 1 + 1)} = {vv i, vv (i + k - 1)}
        rw [show i + k - 1 + 1 = i + k from by omega, wedgeVvAddK_p35 hper i]
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto⟩
    · show {vv i, vv (i + 1)} ∈ E
      rw [← hE]
      exact Set.mem_range.mpr ⟨i, rfl⟩

/-- The two-element `azimCycle`: on a neighbour set `{a, p}` (with `a ≠ p`)
the cycle successor of `p` is `a` (local copy of the bridge kit's
`azimCycle2_p35`, declared later in the file). -/
theorem wedgeAzimCycle2_p35 {a p : V3} {W : Set V3} (v w : V3) (hap : a ≠ p)
    (hW : W = {a, p}) : azimCycle_p3 W v w p = a := by
  have hsub : ¬(W ⊆ {p}) := by
    intro hc
    exact hap (hc (by rw [hW]; simp))
  rw [azimCycle_p3, if_neg hsub]
  refine epsFixed_p35 ?_ ?_
  · rw [hW]
    refine ⟨hap, by simp, ?_⟩
    intro q hq hqp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with h | h
    · subst h
      exact Or.inr ⟨rfl, le_refl _⟩
    · exact absurd h hqp
  · intro y hy
    rw [hW] at hy
    obtain ⟨hy1, hy2, -⟩ := hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy2
    rcases hy2 with h | h
    · exact h
    · exact absurd h hy1

/-- The cyclic predecessor and successor of `vv i` differ once `3 ≤ k`
(predecessor step of `vvInangleEq_p35`, split out for reuse). -/
private theorem wedgeCyclicNC_p35 {vv : ℕ → V3} {k : ℕ} (hk3 : 3 ≤ k)
    (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j) (i : ℕ) :
    vv (i + k - 1) ≠ vv (i + 1) := by
  intro hh
  have hk0 : 0 < k := lt_of_le_of_lt (by norm_num) hk3
  have hmod := vvModEq_p35 hk0 hper hinj hh
  have hplus : ((i + k - 1) + 1) % k = ((i + 1) + 1) % k := by
    have g1 : ((i + k - 1) + 1) % k = ((i + k - 1) % k + 1 % k) % k := by
      rw [Nat.add_mod]
    have g2 : ((i + 1) + 1) % k = ((i + 1) % k + 1 % k) % k := by
      rw [Nat.add_mod]
    rw [g1, g2, hmod]
  rw [show (i + k - 1) + 1 = i + k from by omega, Nat.add_mod_right] at hplus
  have h3 := wedgeModEqAddCancel_p35 hk0 (i := i) (t := 2) hplus
  have h4 : (2:ℕ) % k = 2 := Nat.mod_eq_of_lt (by omega)
  omega

/-- The two-point neighbour set at `vv i` (the `EE_p3` rendering of
`vvMemEdge_p35`). -/
private theorem wedgeCyclicEE_p35 {vv : ℕ → V3} {E : Set (Set V3)} {k : ℕ}
    (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E) (i : ℕ) :
    EE_p3 (vv i) E = {vv (i + k - 1), vv (i + 1)} := by
  ext w
  exact wedgeVvMemEdge_p35 hk3 hper hinj hE i w

/-- The fan successor at a cyclic dart is the cyclic predecessor
(`sigmaFan` rendering of the `azimCycle2_p35` two-point cycle; twin of the
`hsucc` step inside `vvInangleEq_p35`). -/
private theorem wedgeCyclicSigma_p35 {vv : ℕ → V3} {E : Set (Set V3)} {k : ℕ}
    (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E) (i : ℕ) :
    Kepler.Text.Fan.sigmaFan 0 Set.univ E (vv i) (vv (i + 1)) = vv (i + k - 1) := by
  have hstep : vv (i + k - 1) ≠ vv (i + 1) := wedgeCyclicNC_p35 hk3 hper hinj i
  have hee : ee (vv i) E = {vv (i + k - 1), vv (i + 1)} := by
    ext w
    exact wedgeVvMemEdge_p35 hk3 hper hinj hE i w
  have hsoe : Kepler.Text.Fan.setOfEdge (vv i) Set.univ E = ee (vv i) E := by
    ext z
    show ({vv i, z} ∈ E ∧ z ∈ (Set.univ : Set V3)) ↔ {vv i, z} ∈ E
    simp
  have hne2 : Kepler.Text.Fan.setOfEdge (vv i) Set.univ E ≠ {vv (i + 1)} := by
    intro hc
    have hmem : vv (i + k - 1) ∈ Kepler.Text.Fan.setOfEdge (vv i) Set.univ E := by
      rw [hsoe, hee]
      simp
    rw [hc, Set.mem_singleton_iff] at hmem
    exact hstep hmem
  simp only [Kepler.Text.Fan.sigmaFan, if_neg hne2]
  refine epsFixed_p35 ?_ ?_
  · refine ⟨?_, hstep, ?_⟩
    · rw [hsoe, hee]
      simp
    · intro w1 hw1 hw1ne
      rw [hsoe, hee] at hw1
      rcases Set.mem_insert_iff.mp hw1 with h | h
      · rw [h]
      · exact absurd h hw1ne
  · intro z hz
    obtain ⟨hz1, hz2, -⟩ := hz
    rw [hsoe, hee] at hz1
    rcases Set.mem_insert_iff.mp hz1 with h | h
    · exact h
    · exact absurd (Set.mem_singleton_iff.mp h) hz2

/-- The cyclic dart's open fan wedge, concretized: at every dart of the
`k`-window cycle the `wedgeInFanGt_p3` case split resolves through the
two-point neighbour set (`TECOXBM.hl` wedge machinery specialized to the
cyclic fan; k ≥ 3). -/
theorem wedgeCyclic_p35 {vv : ℕ → V3} {E : Set (Set V3)} {k : ℕ} (hk3 : 3 ≤ k)
    (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E) (i : ℕ) :
    wedgeInFanGt_p3 (vv i, vv (i + 1)) E =
      Kepler.Geom.wedge 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) := by
  have hstep : vv (i + k - 1) ≠ vv (i + 1) := wedgeCyclicNC_p35 hk3 hper hinj i
  have hee : EE_p3 (vv i) E = {vv (i + k - 1), vv (i + 1)} :=
    wedgeCyclicEE_p35 hk3 hper hinj hE i
  have hncard : 1 < (EE_p3 (vv i) E).ncard := by
    rw [hee, Set.ncard_insert_of_notMem
      (show vv (i + k - 1) ∉ ({vv (i + 1)} : Set V3) from by simp [hstep])]
    simp
  simp only [wedgeInFanGt_p3]
  rw [if_pos hncard, wedgeAzimCycle2_p35 (v := 0) (w := vv i) hstep hee]

/-- The closed-sector side of the convex local fan at a cyclic dart: every
window vertex lies in the closed azimuth sector at the dart, and the sector
angle is at most `π` (the `ConvexLocalFan` conjuncts with the two-point
neighbour resolution of `azimInFan`/`wedgeInFanGe`). -/
theorem wedgeSectorMem_p35 {vv : ℕ → V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {k : ℕ} (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hfan : ConvexLocalFan (Set.range vv) E FF) (i : ℕ) :
    (∀ x ∈ Set.range vv, x ∈ wedgeGe 0 (vv i) (vv (i + 1)) (vv (i + k - 1))) ∧
      azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) ≤ Real.pi := by
  have hstep : vv (i + k - 1) ≠ vv (i + 1) := wedgeCyclicNC_p35 hk3 hper hinj i
  have hee : ee (vv i) E = {vv (i + k - 1), vv (i + 1)} := by
    ext w
    exact wedgeVvMemEdge_p35 hk3 hper hinj hE i w
  have hncard : 1 < (ee (vv i) E).ncard := by
    rw [hee, Set.ncard_insert_of_notMem
      (show vv (i + k - 1) ∉ ({vv (i + 1)} : Set V3) from by simp [hstep])]
    simp
  have hsig : Kepler.Text.Fan.sigmaFan 0 Set.univ E (vv i) (vv (i + 1))
      = vv (i + k - 1) := wedgeCyclicSigma_p35 hk3 hper hinj hE i
  obtain ⟨-, hsec⟩ := hfan
  obtain ⟨hsigaz, hsige⟩ := hsec (vv i, vv (i + 1))
    (by rw [← hFF]; exact Set.mem_range.mpr ⟨i, rfl⟩)
  constructor
  · intro x hx
    have hx2 := hsige hx
    rw [wedgeInFanGe, if_pos hncard, hsig] at hx2
    exact hx2
  · rw [azimInFan, if_pos hncard, hsig] at hsigaz
    exact hsigaz

/-! ## sector-triangle residual kit (lkgrqui-sectortri-w2, 2026-10-28)

The fan-theory input is ALREADY a hypothesis: `BBsV39` (LocalAuto1:411)
carries `(s.k ≤ 3 ∨ ConvexLocalFan (range vv) edges darts)` as its last
conjunct, and the Kepler.Text.Fan chapter (in the import closure via
LocalAuto1/3/4/PackingAuto2; `#print axioms` standard three, probe
lkgrqui-sectortri-w2/probes/probe1_fanvis.lean) supplies the neighbor
azimuth injectivity that kills the flat-dart branch. -/

/-- Unordered pair swap. -/
theorem pairSwap_p35 {α : Type*} [DecidableEq α] (x y : α) :
    {x, y} = ({y, x} : Set α) := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- F0a: a diagonal forces `4 ≤ s.k` (for `k = 3` the three forbidden
residue equalities of `scsDiag` exhaust all residues). -/
theorem diagKGe4_p35 {s : ScsV39} {p q : ℕ} (hscs : isScsV39 s)
    (hdiag : scsDiag s.k p q) : 4 ≤ s.k := by
  by_cases hk : s.k ≤ 3
  · exfalso
    have hk3 : 3 ≤ s.k := hscs.2.1
    have h3 : s.k = 3 := by omega
    rw [h3] at hdiag
    obtain ⟨h1, h2, h3'⟩ := hdiag
    have hp3 : p % 3 < 3 := Nat.mod_lt p (by omega)
    have hq3 : q % 3 < 3 := Nat.mod_lt q (by omega)
    have hpv : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hqv : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hpv with hp' <;> rcases hqv with hq' <;> omega
  · omega

/-- F0b: the fan structure extracted from `BBsV39`'s last conjunct for
`k ≥ 4` (the `s.k ≤ 3` guard is excluded by the diagonal). -/
theorem fanOfBB_p35 {s : ScsV39} {vv : ℕ → V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hk4 : 4 ≤ s.k) (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF) :
    Kepler.Text.Fan.FAN 0 (Set.range vv) E := by
  rcases hBB.2.2.2 with hle | hcl
  · omega
  · subst hE
    subst hFF
    exact hcl.1.1

/-- F0c: both dart edges at dart `i` (the second via periodicity). -/
theorem dartEdgeMems_p35 {vv : ℕ → V3} {E : Set (Set V3)} {k : ℕ}
    (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E) (i : ℕ) :
    {vv i, vv (i + 1)} ∈ E ∧ {vv i, vv (i + k - 1)} ∈ E := by
  have h1 : ({vv i, vv (i + 1)} : Set V3) ∈
      Set.range (fun j => ({vv j, vv (j + 1)} : Set V3)) := ⟨i, rfl⟩
  have h2 : ({vv i, vv (i + k - 1)} : Set V3) ∈
      Set.range (fun j => ({vv j, vv (j + 1)} : Set V3)) := by
    refine ⟨i + k - 1, ?_⟩
    show ({vv (i + k - 1), vv (i + k - 1 + 1)} : Set V3) = {vv i, vv (i + k - 1)}
    have hk1 : (i + k - 1) + 1 = i + k := by omega
    have hk : vv ((i + k - 1) + 1) = vv i := by rw [hk1]; exact hper i
    rw [pairSwap_p35 (vv (i + k - 1)) (vv ((i + k - 1) + 1)), hk]
  rw [hE] at h1 h2
  exact ⟨h1, h2⟩

/-- L3a (flat-dart exclusion, CLOSED): the sector angle at every dart of
the cyclic fan is nonzero — the two dart neighbors would otherwise be
distinct neighbors at azimuth 0, contradicting the fan's neighbor
azimuth injectivity (`Fan.unique_azim0_point_fan`). -/
theorem dartSpanNeCyc_p35 {vv : ℕ → V3} {E : Set (Set V3)} {k : ℕ}
    (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E) (i : ℕ)
    (hfan : Kepler.Text.Fan.FAN 0 (Set.range vv) E) :
    azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) ≠ 0 := by
  obtain ⟨hab, hac⟩ := dartEdgeMems_p35 hk3 hper hE i
  intro h0
  exact wedgeCyclicNC_p35 hk3 hper hinj i
    (Kepler.Text.Fan.unique_azim0_point_fan (x := 0) (v := vv i)
      (u := vv (i + 1)) (w := vv (i + k - 1)) (V := Set.range vv) (E := E)
      hfan hab hac h0).symm

/-- Azimuth-of-axis-point vanishes (the collinear disjunct of `azim`). -/
theorem azimAxis_p35 {a b x : V3} (h : Collinear3 0 a x) :
    azim 0 a b x = 0 := by
  rw [azim, if_pos (Or.inr h)]

/-! ## PlaneMiss corner kit (lkgrqui-planemiss-w3, 2026-10-28)

Shared closed core for the four azimuth corners of `sectorTriPlaneMiss_p35`
(HOL TECOXBM.hl:311 `AFF_GT_INTER_AFF_SY` strictness core).  The corners
render as: C1/C3/C4 put both diagonal endpoints in the dart face plane
`aff {0, vv i, vv (i+1)}`, C2 in the span face plane `aff {0, vv i, vv (i+k-1)}`
(Kepler `azim` vanishes on the whole axis line, so the = 0 rendering is a
plane span, not a ray); and the whole ring sits in the closed half-space of
the dart face (azimuth sandwich `[0, θ] ⊆ [0, π]` through the sin bridge).
The residual exclusion (`planeCrowding`: two distinct, mutually non-adjacent
ring vertices inside one dart-face side) is the remaining named root —
cf. HOL `WEDGE_GE_EQ_AFF_GE` + `CROSS_DOT_POS_SY` σ-cycle iteration. -/

/-- dot with a right smul factor (local bridge for the cross-pairing). -/
private theorem pmDotSmul_p35 (c : ℝ) (f g : Fin 3 → ℝ) :
    g ⬝ᵥ (c • f) = c * (g ⬝ᵥ f) := by
  unfold dotProduct
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, smul_eq_mul]
    ring

/-- The cross pairing vanishes along the axis line. -/
private theorem pmCrossAxisZero_p35 {a b x : V3} (hx : ∃ c : ℝ, x - 0 = c • (a - 0)) :
    (crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)) ⬝ᵥ (x : Fin 3 → ℝ) = 0 := by
  obtain ⟨c, hc⟩ := hx
  have h2 : x - 0 = c • (a - 0) := hc
  simp only [sub_zero] at h2
  have hcoe : ((x : V3) : Fin 3 → ℝ) = c • ((a : V3) : Fin 3 → ℝ) :=
    congrArg (fun w : V3 => (w : Fin 3 → ℝ)) h2
  rw [hcoe, pmDotSmul_p35, dotProduct_comm,
    show crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)
        = -(crossProduct (b : Fin 3 → ℝ) (a : Fin 3 → ℝ)) from
      (cross_anticomm (b : Fin 3 → ℝ) (a : Fin 3 → ℝ)).symm,
    dotProduct_neg, dot_cross_self (b : Fin 3 → ℝ) (a : Fin 3 → ℝ)]
  simp

/-- Half-space bound at a dart (open-sector case; sin bridge). -/
private theorem pmCrossGe_p35 {y z x : V3} (hcolx : ¬ Collinear3 0 y x)
    (hnc : ¬ Collinear3 0 y z)
    (h0 : 0 ≤ azim 0 y z x) (hπ : azim 0 y z x ≤ Real.pi) :
    0 ≤ (crossProduct (y : Fin 3 → ℝ) (z : Fin 3 → ℝ)) ⬝ᵥ (x : Fin 3 → ℝ) := by
  have h := cross_dot_fully_surrounded_ge_fan (x := 0) (v1 := y) (v := z) (u1 := x)
    hcolx hnc h0 hπ
  simpa [sub_zero] using h

/-- Half-space bound at a dart (combined, collinear fallback included):
every point whose azimuth from the dart lies in `[0, π]` sits in the closed
`{y × z ≥ 0}` half-space. -/
theorem pmCrossGeAll_p35 {y z x : V3} (hvi0 : y ≠ 0)
    (hnc : ¬ Collinear3 0 y z)
    (h0 : 0 ≤ azim 0 y z x) (hπ : azim 0 y z x ≤ Real.pi) :
    0 ≤ (crossProduct (y : Fin 3 → ℝ) (z : Fin 3 → ℝ)) ⬝ᵥ (x : Fin 3 → ℝ) := by
  by_cases hcol : Collinear3 0 y x
  · obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := y) (w1 := x) hvi0).mp hcol
    have h2 : x - 0 = c • (y - 0) := hc
    simp only [sub_zero] at h2
    rw [show ((x : V3) : Fin 3 → ℝ) = c • ((y : V3) : Fin 3 → ℝ) from
      congrArg (fun w : V3 => (w : Fin 3 → ℝ)) h2, pmDotSmul_p35, dotProduct_comm,
      show crossProduct (y : Fin 3 → ℝ) (z : Fin 3 → ℝ)
          = -(crossProduct (z : Fin 3 → ℝ) (y : Fin 3 → ℝ)) from
        (cross_anticomm (z : Fin 3 → ℝ) (y : Fin 3 → ℝ)).symm,
      dotProduct_neg, dot_cross_self (z : Fin 3 → ℝ) (y : Fin 3 → ℝ)]
    simp
  · exact pmCrossGe_p35 hcol hnc h0 hπ

/-- Azimuth zero at a dart renders the point in the dart face plane span. -/
private theorem pmRender0_p35 {y z x : V3} (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hnc : ¬ Collinear3 0 y z) (h : azim 0 y z x = 0) :
    ∃ s t : ℝ, x - 0 = s • (y - 0) + t • (z - 0) := by
  by_cases hcol : Collinear3 0 y x
  · obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := y) (w1 := x) hy0).mp hcol
    exact ⟨c, 0, by rw [hc, zero_smul, add_zero]⟩
  · obtain ⟨c, hc, h2, hh⟩ :=
      (affGt_pair_iff (v0 := 0) (v1 := y) (x := z) (y := x) (Ne.symm hy0) hz0
        (fun he => hnc (by rw [he]; exact collinear3_pair_right rfl))).mp
      ((azim_eq_zero_iff_alt (v0 := 0) (v1 := y) (w := z) (x := x) hnc hcol).mp h)
    exact ⟨h2, c, by rw [hh]; module⟩

/-- Azimuth equal to the sector span renders the point in the span face
plane span (HOL `AZIM_EQ`-route through `azim_eq_azim_iff`). -/
private theorem pmRenderSpan_p35 {y z sg x : V3} (hy0 : y ≠ 0) (hsg0 : sg ≠ 0)
    (hncz : ¬ Collinear3 0 y z) (hncsg : ¬ Collinear3 0 y sg)
    (h : azim 0 y z x = azim 0 y z sg) :
    ∃ s t : ℝ, x - 0 = s • (y - 0) + t • (sg - 0) := by
  by_cases hcol : Collinear3 0 y x
  · obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := y) (w1 := x) hy0).mp hcol
    exact ⟨c, 0, by rw [hc, zero_smul, add_zero]⟩
  · obtain ⟨c, hc, h2, hh⟩ :=
      (affGt_pair_iff (v0 := 0) (v1 := y) (x := sg) (y := x) (Ne.symm hy0) hsg0
        (fun he => hncsg (by rw [he]; exact collinear3_pair_right rfl))).mp
      ((azim_eq_azim_iff (v0 := 0) (v1 := y) (w := z) (x := sg) (y := x)
        hncz hncsg hcol).mp h.symm)
    exact ⟨h2, c, by rw [hh]; module⟩

/-- Two distinct fan vertices on the same positive ray from the fan center
contradict `fan7` (singleton instance `affGe {0} {v} ∩ affGe {0} {u} =
affGe {0} ∅` while the ray `v ≠ 0` sits on the left). -/
theorem pmSameRayKill_p35 {v u : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : Kepler.Text.Fan.FAN 0 V E) (hv : v ∈ V) (hu : u ∈ V)
    (hvu : v ≠ u) (hv0 : v ≠ 0)
    (h : ∃ t : ℝ, 0 < t ∧ u - 0 = t • (v - 0)) : False := by
  obtain ⟨t, ht, hue⟩ := h
  have h7 : Kepler.Text.Fan.fan7 0 V E := hfan.2.2.2.2.2
  have he1 : ({v} : Set V3) ∈ E ∪ {s : Set V3 | ∃ w ∈ V, s = {w}} :=
    Set.mem_union_right _ (Set.mem_setOf.mpr ⟨v, hv, rfl⟩)
  have he2 : ({u} : Set V3) ∈ E ∪ {s : Set V3 | ∃ w ∈ V, s = {w}} :=
    Set.mem_union_right _ (Set.mem_setOf.mpr ⟨u, hu, rfl⟩)
  have hEq := h7 {v} he1 {u} he2
  have htne : t ≠ 0 := ne_of_gt ht
  have hve : v - 0 = t⁻¹ • (u - 0) := by
    rw [hue, smul_smul, inv_mul_cancel₀ htne, one_smul]
  have hm1 : v ∈ affGe ({0} : Set V3) ({v} : Set V3) := by
    refine ⟨fun z => if z = v then 1 else 0, by simp, ?_, ?_, ?_⟩
    · simp [hv0]
    · intro w hw
      simp only [Set.mem_singleton_iff] at hw
      rw [hw]; simp
    · simp
  have hv2 : v = t⁻¹ • u := by simpa using hve
  have hu0u : u ≠ 0 := by
    intro hz
    apply hv0
    rw [hv2, hz, smul_zero]
  have hfinU : (({0} ∪ {u} : Set V3)).Finite := by simp
  have htf2 : hfinU.toFinset = ({0, u} : Finset V3) := by
    ext z
    simp
    tauto
  have hmem0 : (0:V3) ∉ ({u} : Finset V3) := fun h =>
    hu0u (Finset.mem_singleton.mp h).symm
  have hne0 : ¬ ((0:V3) = u) := fun h => hu0u h.symm
  have hb0 : (fun z : V3 => if z = u then t⁻¹ else 1 - t⁻¹) 0 = 1 - t⁻¹ := by
    show (if (0:V3) = u then (t⁻¹:ℝ) else (1 - t⁻¹:ℝ)) = 1 - t⁻¹
    rw [if_neg hne0]
  have hbu : (fun z : V3 => if z = u then t⁻¹ else 1 - t⁻¹) u = t⁻¹ := by
    show (if (u:V3) = u then (t⁻¹:ℝ) else (1 - t⁻¹:ℝ)) = t⁻¹
    rw [if_pos rfl]
  have hm2 : v ∈ affGe ({0} : Set V3) ({u} : Set V3) := by
    refine ⟨fun z => if z = u then t⁻¹ else 1 - t⁻¹, hfinU, ?_, ?_, ?_⟩
    · rw [htf2, Finset.sum_insert hmem0, Finset.sum_singleton,
        hb0, hbu, smul_zero, zero_add]
      exact hv2
    · intro w hw
      simp only [Set.mem_singleton_iff] at hw
      rw [hw]
      have hbe : (fun z : V3 => if z = u then t⁻¹ else 1 - t⁻¹) u = t⁻¹ := by simp
      rw [hbe]
      exact le_of_lt (inv_pos.mpr ht)
    · rw [htf2, Finset.sum_insert hmem0, if_neg hne0, Finset.sum_singleton,
        if_pos (rfl : u = u)]
      field_simp
      ring
  have hint0 : v ∈ affGe ({0} : Set V3) {v} ∩ affGe ({0} : Set V3) {u} :=
    ⟨hm1, hm2⟩
  rw [hEq] at hint0
  have hcap : ({v} ∩ {u} : Set V3) = (∅ : Set V3) := by
    ext z
    simp [hvu]
  rw [hcap] at hint0
  obtain ⟨f, hfin, hsum, -, -⟩ := hint0
  have htf : hfin.toFinset = ({(0:V3)} : Finset V3) := by
    ext z
    simp
  rw [htf] at hsum
  simp at hsum
  exact hv0 hsum

/-- Ring-level: at every dart the whole ring sits in the closed half-space
`{vv i × vv (i+1) ≥ 0}` of the dart face (closed-sector azimuth sandwich
through the sin bridge; the collinear-on-axis-line case contributes `= 0`). -/
theorem pmCrossGeDart_p35 {vv : ℕ → V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {k : ℕ} (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hfan : ConvexLocalFan (Set.range vv) E FF) (i : ℕ) (x : V3)
    (hx : x ∈ Set.range vv) :
    0 ≤ (crossProduct ((vv i : V3) : Fin 3 → ℝ)
        ((vv (i + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (x : Fin 3 → ℝ) := by
  obtain ⟨hsand, hθ⟩ := wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan i
  obtain ⟨h0le, hle⟩ := hsand x hx
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
  have hnc : ¬ Collinear3 0 (vv i) (vv (i + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨i, rfl⟩)
  have hvi0 : vv i ≠ (0:V3) := fun hj =>
    hfan'.2.2.2.1 (hj ▸ (Set.mem_range.mpr ⟨i, rfl⟩ : vv i ∈ Set.range vv))
  by_cases hcol : Collinear3 0 (vv i) x
  · obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := vv i) (w1 := x) hvi0).mp hcol
    rw [pmCrossAxisZero_p35 (b := (vv (i + 1) : V3)) ⟨c, hc⟩]
  · exact pmCrossGe_p35 hcol hnc h0le (le_trans hle hθ)

/-- Corner C1 rendering (closed conditional): the C1 equalities put both
diagonal endpoints in the dart face plane, with the whole ring in the closed
face half-space.  The remaining exclusion (two mutually non-adjacent ring
vertices inside one face side, with `dist u w ≤ cstab`) is the named
`planeCrowding` residual. -/
private theorem pmC1Render_p35 {vv : ℕ → V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {k : ℕ} (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hfan : ConvexLocalFan (Set.range vv) E FF) (i : ℕ) (u w : V3)
    (_huR : u ∈ Set.range vv) (_hwR : w ∈ Set.range vv)
    (hu0 : azim 0 (vv i) (vv (i + 1)) u = 0)
    (hw0 : azim 0 (vv i) (vv (i + 1)) w = 0) :
    (∃ s t : ℝ, u - 0 = s • (vv i - 0) + t • (vv (i + 1) - 0)) ∧
    (∃ s t : ℝ, w - 0 = s • (vv i - 0) + t • (vv (i + 1) - 0)) ∧
    (∀ y ∈ Set.range vv, 0 ≤ (crossProduct ((vv i : V3) : Fin 3 → ℝ)
        ((vv (i + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ)) := by
  have hvne : ∀ j : ℕ, vv j ≠ (0:V3) := by
    intro j hj
    have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
    exact hfan'.2.2.2.1 (hj ▸ (Set.mem_range.mpr ⟨j, rfl⟩ : vv j ∈ Set.range vv))
  have hnc : ¬ Collinear3 0 (vv i) (vv (i + 1)) := by
    have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
    exact Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨i, rfl⟩)
  refine ⟨pmRender0_p35 (hvne i) (hvne (i + 1)) hnc hu0,
    pmRender0_p35 (hvne i) (hvne (i + 1)) hnc hw0,
    fun y hy => pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan i y hy⟩

/-- Corner C2 rendering (closed conditional): the C2 equalities put both
diagonal endpoints in the span face plane `aff {0, vv i, vv (i+k-1)}`, with
the whole ring in the closed dart-face half-space. -/
private theorem pmC2Render_p35 {vv : ℕ → V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {k : ℕ} (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hfan : ConvexLocalFan (Set.range vv) E FF) (i : ℕ) (u w : V3)
    (_huR : u ∈ Set.range vv) (_hwR : w ∈ Set.range vv)
    (huθ : azim 0 (vv i) (vv (i + 1)) u = azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1)))
    (hwθ : azim 0 (vv i) (vv (i + 1)) w = azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1))) :
    (∃ s t : ℝ, u - 0 = s • (vv i - 0) + t • (vv (i + k - 1) - 0)) ∧
    (∃ s t : ℝ, w - 0 = s • (vv i - 0) + t • (vv (i + k - 1) - 0)) ∧
    (∀ y ∈ Set.range vv, 0 ≤ (crossProduct ((vv i : V3) : Fin 3 → ℝ)
        ((vv (i + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ)) := by
  have hvne : ∀ j : ℕ, vv j ≠ (0:V3) := by
    intro j hj
    have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
    exact hfan'.2.2.2.1 (hj ▸ (Set.mem_range.mpr ⟨j, rfl⟩ : vv j ∈ Set.range vv))
  have hnc : ¬ Collinear3 0 (vv i) (vv (i + 1)) := by
    have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
    exact Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨i, rfl⟩)
  have hncsg : ¬ Collinear3 0 (vv i) (vv (i + k - 1)) := by
    have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
    exact Kepler.Text.Fan.fan_not_collinear hfan' (dartEdgeMems_p35 hk3 hper hE i).2
  refine ⟨pmRenderSpan_p35 (hvne i) (hvne (i + k - 1)) hnc hncsg huθ,
    pmRenderSpan_p35 (hvne i) (hvne (i + k - 1)) hnc hncsg hwθ,
    fun y hy => pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan i y hy⟩

/-- Corner C1 at the theorem level: `isScsV39`/`BBsV39` boilerplate
extraction (`diagKGe4` gives `k ≥ 4`, so the fan disjunct resolves) plus the
C1 azimuth equalities render into the closed `pmC1Render_p35` conclusion. -/
theorem pmC1AtDart_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (i : ℕ) (hu0 : azim 0 (vv i) (vv (i + 1)) u = 0)
    (hw0 : azim 0 (vv i) (vv (i + 1)) w = 0) :
    (∃ s t : ℝ, u - 0 = s • (vv i - 0) + t • (vv (i + 1) - 0)) ∧
    (∃ s t : ℝ, w - 0 = s • (vv i - 0) + t • (vv (i + 1) - 0)) ∧
    (∀ y ∈ Set.range vv, 0 ≤ (crossProduct ((vv i : V3) : Fin 3 → ℝ)
        ((vv (i + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ)) := by
  have hk4 : 4 ≤ s.k := diagKGe4_p35 hscs hdiag
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  exact pmC1Render_p35 hk3 hper hinj hE hFF hfan i u w
    (Set.mem_range.mpr ⟨p % s.k, hp⟩) (Set.mem_range.mpr ⟨q % s.k, hq⟩) hu0 hw0

/-- Corner C2 at the theorem level: same boilerplate, span-face rendering. -/
theorem pmC2AtDart_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (i : ℕ)
    (huθ : azim 0 (vv i) (vv (i + 1)) u = azim 0 (vv i) (vv (i + 1)) (vv (i + s.k - 1)))
    (hwθ : azim 0 (vv i) (vv (i + 1)) w = azim 0 (vv i) (vv (i + 1)) (vv (i + s.k - 1))) :
    (∃ c d : ℝ, u - 0 = c • (vv i - 0) + d • (vv (i + s.k - 1) - 0)) ∧
    (∃ c d : ℝ, w - 0 = c • (vv i - 0) + d • (vv (i + s.k - 1) - 0)) ∧
    (∀ y ∈ Set.range vv, 0 ≤ (crossProduct ((vv i : V3) : Fin 3 → ℝ)
        ((vv (i + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ)) := by
  have hk4 : 4 ≤ s.k := diagKGe4_p35 hscs hdiag
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  exact pmC2Render_p35 hk3 hper hinj hE hFF hfan i u w
    (Set.mem_range.mpr ⟨p % s.k, hp⟩) (Set.mem_range.mpr ⟨q % s.k, hq⟩) huθ hwθ

/-! ## PlaneMiss π-corner kit (lkgrqui-planemiss2-w3, 2026-10-28)

The C3/C4 π-side rendering: `azim = π` puts the point in the dart face
plane span (frame route through `rep_smul_of_zOf`, the reverse of
`azimPlanePlace_p35`); the C3/C4 corner equalities therefore also collapse
to both diagonal endpoints lying in one dart face plane, additionally
forcing the flat sector span `θ_j = π` (when `θ_j < π` the corner is killed
outright by `wedgeSectorMem_p35`).  All four corners C1–C4 reduce to the
single named residual `pmPlaneCrowding_p35`. -/

/-- Azimuth `π` renders the point into the dart face plane span (HOL
`AZIM_EQ_0_PI_EQ_COPLANAR`-flavored; frame route). -/
theorem pmRenderPi_p35 {a b x : V3} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hnc : ¬ Collinear3 0 a b) (h : azim 0 a b x = Real.pi) :
    ∃ s t : ℝ, x - 0 = s • (a - 0) + t • (b - 0) := by
  by_cases hcolx : Collinear3 0 a x
  · obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := a) (w1 := x) ha0).mp hcolx
    exact ⟨c, 0, by rw [hc, zero_smul, add_zero]⟩
  · obtain ⟨e1, e2, e3, hon, hal⟩ := exists_on3_eq_smul (a - 0) (sub_ne_zero.mpr ha0)
    have hax : (a - 0 : V3) = dist a 0 • e3 := by rw [dist_eq_norm]; exact hal
    obtain ⟨ψ, r1, r2, hr1, hr2, hzb, hzx⟩ := azim_frame_spec hnc hcolx hon hax
      (by simpa using ha0)
    rw [h] at hzx
    have hsplit : (((ψ + Real.pi : ℝ):ℂ) * Complex.I)
        = ((ψ:ℝ):ℂ) * Complex.I + ((Real.pi:ℝ):ℂ) * Complex.I := by
      rw [Complex.ofReal_add]; ring
    have hr1c : ((r1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr1)
    have hzx' : zOf e1 e2 (x - 0) = (((-(r2 / r1) : ℝ):ℂ)) * zOf e1 e2 (b - 0) := by
      rw [hzx, hzb, hsplit, Complex.exp_add, Complex.exp_pi_mul_I]
      push_cast
      field_simp [hr1c]
    obtain ⟨h1, hh⟩ := rep_smul_of_zOf hon hax ha0 b x (-(r2 / r1)) hzx'
    exact ⟨h1, -(r2 / r1), by rw [hh]; exact add_comm _ _⟩

/-- Corner C3 rendering (closed conditional): `φ_u(j) = 0 ∧ φ_w(j) = π`
puts both diagonal endpoints in the dart face plane, forces the flat sector
span `θ_j = π` (the `π > θ_j` case is killed by the sector bound), and
keeps the whole ring in the closed face half-space. -/
private theorem pmC3Render_p35 {vv : ℕ → V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {k : ℕ} (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hfan : ConvexLocalFan (Set.range vv) E FF) (i : ℕ) (u w : V3)
    (_huR : u ∈ Set.range vv) (hwR : w ∈ Set.range vv)
    (hu0 : azim 0 (vv i) (vv (i + 1)) u = 0)
    (hwπ : azim 0 (vv i) (vv (i + 1)) w = Real.pi) :
    (∃ s t : ℝ, u - 0 = s • (vv i - 0) + t • (vv (i + 1) - 0)) ∧
    (∃ s t : ℝ, w - 0 = s • (vv i - 0) + t • (vv (i + 1) - 0)) ∧
    (azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) = Real.pi) ∧
    (∀ y ∈ Set.range vv, 0 ≤ (crossProduct ((vv i : V3) : Fin 3 → ℝ)
        ((vv (i + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ)) := by
  have hvne : ∀ j : ℕ, vv j ≠ (0:V3) := by
    intro j hj
    have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
    exact hfan'.2.2.2.1 (hj ▸ (Set.mem_range.mpr ⟨j, rfl⟩ : vv j ∈ Set.range vv))
  have hnc : ¬ Collinear3 0 (vv i) (vv (i + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan.1.1
      (by rw [← hE]; exact Set.mem_range.mpr ⟨i, rfl⟩)
  obtain ⟨hθ0, hθle⟩ := (wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan i).1 w hwR
  refine ⟨pmRender0_p35 (hvne i) (hvne (i + 1)) hnc hu0,
    pmRenderPi_p35 (hvne i) (hvne (i + 1)) hnc hwπ,
    le_antisymm (wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan i).2
      (by rw [← hwπ]; exact hθle),
    fun y hy => pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan i y hy⟩

/-- Corner C4 rendering (closed conditional): mirror of `pmC3Render_p35`
with the π-side on `u`. -/
private theorem pmC4Render_p35 {vv : ℕ → V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {k : ℕ} (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hfan : ConvexLocalFan (Set.range vv) E FF) (i : ℕ) (u w : V3)
    (huR : u ∈ Set.range vv) (_hwR : w ∈ Set.range vv)
    (huπ : azim 0 (vv i) (vv (i + 1)) u = Real.pi)
    (hw0 : azim 0 (vv i) (vv (i + 1)) w = 0) :
    (∃ s t : ℝ, u - 0 = s • (vv i - 0) + t • (vv (i + 1) - 0)) ∧
    (∃ s t : ℝ, w - 0 = s • (vv i - 0) + t • (vv (i + 1) - 0)) ∧
    (azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) = Real.pi) ∧
    (∀ y ∈ Set.range vv, 0 ≤ (crossProduct ((vv i : V3) : Fin 3 → ℝ)
        ((vv (i + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ)) := by
  have hvne : ∀ j : ℕ, vv j ≠ (0:V3) := by
    intro j hj
    have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
    exact hfan'.2.2.2.1 (hj ▸ (Set.mem_range.mpr ⟨j, rfl⟩ : vv j ∈ Set.range vv))
  have hnc : ¬ Collinear3 0 (vv i) (vv (i + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan.1.1
      (by rw [← hE]; exact Set.mem_range.mpr ⟨i, rfl⟩)
  obtain ⟨hθ0, hθle⟩ := (wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan i).1 u huR
  refine ⟨pmRenderPi_p35 (hvne i) (hvne (i + 1)) hnc huπ,
    pmRender0_p35 (hvne i) (hvne (i + 1)) hnc hw0,
    le_antisymm (wedgeSectorMem_p35 hk3 hper hinj hE hFF hfan i).2
      (by rw [← huπ]; exact hθle),
    fun y hy => pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan i y hy⟩

/-- Corner C3 at the theorem level: `isScsV39`/`BBsV39` boilerplate
extraction (`diagKGe4` gives `k ≥ 4`, so the fan disjunct resolves) plus
the C3 equalities render into the closed `pmC3Render_p35` conclusion. -/
theorem pmC3AtDart_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (i : ℕ) (hu0 : azim 0 (vv i) (vv (i + 1)) u = 0)
    (hwπ : azim 0 (vv i) (vv (i + 1)) w = Real.pi) :
    (∃ s t : ℝ, u - 0 = s • (vv i - 0) + t • (vv (i + 1) - 0)) ∧
    (∃ s t : ℝ, w - 0 = s • (vv i - 0) + t • (vv (i + 1) - 0)) ∧
    (azim 0 (vv i) (vv (i + 1)) (vv (i + s.k - 1)) = Real.pi) ∧
    (∀ y ∈ Set.range vv, 0 ≤ (crossProduct ((vv i : V3) : Fin 3 → ℝ)
        ((vv (i + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ)) := by
  have hk4 : 4 ≤ s.k := diagKGe4_p35 hscs hdiag
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  exact pmC3Render_p35 hk3 hper hinj hE hFF hfan i u w
    (Set.mem_range.mpr ⟨p % s.k, hp⟩) (Set.mem_range.mpr ⟨q % s.k, hq⟩) hu0 hwπ

/-- Corner C4 at the theorem level: same boilerplate, π-side on `u`. -/
theorem pmC4AtDart_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (i : ℕ) (huπ : azim 0 (vv i) (vv (i + 1)) u = Real.pi)
    (hw0 : azim 0 (vv i) (vv (i + 1)) w = 0) :
    (∃ s t : ℝ, u - 0 = s • (vv i - 0) + t • (vv (i + 1) - 0)) ∧
    (∃ s t : ℝ, w - 0 = s • (vv i - 0) + t • (vv (i + 1) - 0)) ∧
    (azim 0 (vv i) (vv (i + 1)) (vv (i + s.k - 1)) = Real.pi) ∧
    (∀ y ∈ Set.range vv, 0 ≤ (crossProduct ((vv i : V3) : Fin 3 → ℝ)
        ((vv (i + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ)) := by
  have hk4 : 4 ≤ s.k := diagKGe4_p35 hscs hdiag
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  exact pmC4Render_p35 hk3 hper hinj hE hFF hfan i u w
    (Set.mem_range.mpr ⟨p % s.k, hp⟩) (Set.mem_range.mpr ⟨q % s.k, hq⟩) huπ hw0

/-! ## PlaneMiss endgame ladder (lkgrqui-planemiss3-w3, 2026-10-28)

Terminal-squeeze pieces staged above the `pmPlaneCrowding_p35` residual.
Rung 1 = scalar triple product algebra; rung 2 = the propagation
dichotomy (HOL TECOXBM.hl:311 CROSS_TRIPLE/SKEW segment: a ring vertex
inside the dart-`j` face plane propagates that plane to at least one of
its two ring neighbours — the σ-cycle iteration seed); rung 3 = the
annulus chord–cosine bridge with the exact winding constants
`2719/3969 = 1 - 1250/3969` (angle ≥ 2·arcsin(1/(2·h0)) ≈ 46.74°, the
k = 6 step lower bound) and `1031/5000` (angle ≤ 2·arcsin((2·h0)/4) ≈
78.15°, the k = 6 step upper bound), feeding the planar winding + metric
squeeze endgame (k ∈ {4,5,6}; k=6 diagonal-2 squeeze: min far chord
3.1065 > cstab, see DELIVERY numerics). -/

/-- Triple product cyclic permutation (Mathlib
`triple_product_permutation` + `dotProduct_comm`). -/
theorem pmTripleCyc_p35 (f g h : Fin 3 → ℝ) :
    (crossProduct f g) ⬝ᵥ h = (crossProduct g h) ⬝ᵥ f := by
  rw [dotProduct_comm (crossProduct f g) h, triple_product_permutation h f g,
    dotProduct_comm (crossProduct g h) f]

/-- crossProduct additivity in the first slot. -/
theorem pmCrossAddL_p35 (p q r : Fin 3 → ℝ) :
    crossProduct (p + q) r = crossProduct p r + crossProduct q r := by
  funext i
  fin_cases i <;> simp [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply]

/-- crossProduct linearity in the first slot (`smul`). -/
theorem pmCrossSmulL_p35 (t : ℝ) (p r : Fin 3 → ℝ) :
    crossProduct (t • p) r = t • crossProduct p r := by
  funext i
  fin_cases i <;> simp [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply]

/-- crossProduct additivity in the second slot. -/
theorem pmCrossAddR_p35 (p q r : Fin 3 → ℝ) :
    crossProduct p (q + r) = crossProduct p q + crossProduct p r := by
  rw [← cross_anticomm (q + r) p, ← cross_anticomm q p, ← cross_anticomm r p,
    pmCrossAddL_p35, neg_add]

/-- crossProduct linearity in the second slot (`smul`). -/
theorem pmCrossSmulR_p35 (t : ℝ) (p r : Fin 3 → ℝ) :
    crossProduct p (t • r) = t • crossProduct p r := by
  rw [← cross_anticomm (t • r) p, pmCrossSmulL_p35, ← cross_anticomm p r,
    smul_neg, neg_neg]

/-- dotProduct additivity in the first slot. -/
theorem pmDotAddL_p35 (p q r : Fin 3 → ℝ) :
    (p + q) ⬝ᵥ r = p ⬝ᵥ r + q ⬝ᵥ r := by
  unfold dotProduct
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- dotProduct additivity in the second slot. -/
theorem pmDotAddR_p35 (p q r : Fin 3 → ℝ) :
    p ⬝ᵥ (q + r) = p ⬝ᵥ q + p ⬝ᵥ r := by
  rw [dotProduct_comm p (q + r), pmDotAddL_p35, dotProduct_comm q p,
    dotProduct_comm r p]

/-- dotProduct linearity in the first slot (`smul`). -/
theorem pmDotSmulL_p35 (t : ℝ) (p r : Fin 3 → ℝ) :
    (t • p) ⬝ᵥ r = t * (p ⬝ᵥ r) := by
  unfold dotProduct
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, smul_eq_mul]
    ring

/-- dotProduct oddness in the first slot. -/
theorem pmDotNegL_p35 (p r : Fin 3 → ℝ) : (-p) ⬝ᵥ r = -(p ⬝ᵥ r) := by
  unfold dotProduct
  simp only [Pi.neg_apply]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (neg_mul_eq_neg_mul (p i) (r i)).symm

/-- dotProduct oddness in the second slot. -/
private theorem pmDotNegR_p35 (p r : Fin 3 → ℝ) : p ⬝ᵥ (-r) = -(p ⬝ᵥ r) := by
  rw [dotProduct_comm p (-r), pmDotNegL_p35, dotProduct_comm r p]

/-- Norm-square bridge: `‖v‖² = v ⬝ᵥ v` on `V3`. -/
theorem pmNormSqDot_p35 (v : V3) :
    ‖v‖ ^ 2 = (v : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  have hvi : (v : Fin 3 → ℝ) i = v i := rfl
  rw [hvi, Real.norm_eq_abs, sq_abs, pow_two]

/-- The dot–norm–dist identity `x ⬝ᵥ y = (‖x‖² + ‖y‖² − dist x y²)/2`. -/
theorem pmDotNormDist_p35 (x y : V3) :
    (x : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ)
      = (‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2 := by
  have hdist : dist x y = ‖x - y‖ := dist_eq_norm x y
  have hns : dist x y ^ 2
      = ((x - y : V3) : Fin 3 → ℝ) ⬝ᵥ ((x - y : V3) : Fin 3 → ℝ) := by
    rw [hdist]
    exact pmNormSqDot_p35 (x - y)
  have hcoe : ((x - y : V3) : Fin 3 → ℝ) = (x : Fin 3 → ℝ) - (y : Fin 3 → ℝ) := rfl
  have hA : ((x : Fin 3 → ℝ) - (y : Fin 3 → ℝ))
        ⬝ᵥ ((x : Fin 3 → ℝ) - (y : Fin 3 → ℝ))
      = (x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ)
        - 2 * ((x : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ))
        + (y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ) := by
    have e0 : ((x : Fin 3 → ℝ) - (y : Fin 3 → ℝ))
        = (x : Fin 3 → ℝ) + -(y : Fin 3 → ℝ) := sub_eq_add_neg _ _
    rw [e0]
    simp only [pmDotAddL_p35, pmDotAddR_p35, pmDotNegR_p35, pmDotNegL_p35,
      neg_neg, dotProduct_comm (y : Fin 3 → ℝ) (x : Fin 3 → ℝ)]
    ring
  rw [hcoe] at hns
  rw [pmNormSqDot_p35 x, pmNormSqDot_p35 y, hns, hA]
  linarith

/-- Annulus cosine upper bound at `a`-pairs (the k = 6 winding step
constant): two annulus vectors at chord ≥ 2 meet under a vector angle
whose cosine is at most `2719/3969 = 1 - 1250/3969`, i.e. the angle is ≥
`2·arcsin(1/(2·h0)) ≈ 46.74°`. -/
theorem pmCosLe46_p35 {x y : V3} (hx2 : 2 ≤ ‖x‖) (hx : ‖x‖ ≤ 2 * h0)
    (hy2 : 2 ≤ ‖y‖) (hy : ‖y‖ ≤ 2 * h0) (hd : 2 ≤ dist x y) :
    (x : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ) ≤ (2719 / 3969) * (‖x‖ * ‖y‖) := by
  have h02 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  rw [h02] at hx hy
  have hG : (2:ℝ) * (2719 / 3969) * (‖x‖ * ‖y‖) - ‖x‖ ^ 2 - ‖y‖ ^ 2 + 4 ≥ 0 := by
    have e : (2:ℝ) * (2719 / 3969) * (‖x‖ * ‖y‖) - ‖x‖ ^ 2 - ‖y‖ ^ 2 + 4
        = (63 / 25 - ‖x‖) * (63 / 25 + ‖x‖ - 2 * (2719 / 3969) * ‖y‖)
          + (63 / 25 - ‖y‖) * (63 / 25 + ‖y‖ - 2 * (2719 / 3969) * (63 / 25)) := by
      ring
    rw [e]
    have p1 : 0 ≤ (63 / 25 - ‖x‖) * (63 / 25 + ‖x‖ - 2 * (2719 / 3969) * ‖y‖) :=
      mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ (63 / 25 - ‖y‖) * (63 / 25 + ‖y‖ - 2 * (2719 / 3969) * (63 / 25)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hd2 : (4:ℝ) ≤ dist x y ^ 2 := by nlinarith [hd]
  have hid := pmDotNormDist_p35 x y
  linarith

/-- Far-diagonal cosine bridge: two annulus vectors at chord ≤ `cstab` meet
under an angle whose cosine is `≥ −10601/80000` scaled by the radii product,
i.e. the vector angle is `≤ 2·arcsin(cstab/4) ≈ 97.63°`. -/
theorem pmFarCos_p35 {x y : V3} (hx2 : (2:ℝ) ≤ ‖x‖) (hx : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hy : ‖y‖ ≤ 2 * h0) (hd : dist x y ≤ cstab) :
    -(10601 / 80000) * (‖x‖ * ‖y‖) ≤ (x : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ) := by
  have h02 : (2:ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hc : cstab = 301 / 100 := by norm_num [cstab]
  rw [h02] at hx hy
  rw [hc] at hd
  have hG : ‖x‖ ^ 2 + ‖y‖ ^ 2 + (10601 / 40000) * (‖x‖ * ‖y‖) - (90601 / 10000) ≥ 0 := by
    have e : ‖x‖ ^ 2 + ‖y‖ ^ 2 + (10601 / 40000) * (‖x‖ * ‖y‖) - (90601 / 10000)
        = (‖x‖ - 2) * (‖x‖ + 2 + (10601 / 40000) * ‖y‖)
          + (‖y‖ - 2) * (‖y‖ + 2 + (10601 / 40000) * 2) := by ring
    rw [e]
    have p1 : 0 ≤ (‖x‖ - 2) * (‖x‖ + 2 + (10601 / 40000) * ‖y‖) :=
      mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ (‖y‖ - 2) * (‖y‖ + 2 + (10601 / 40000) * 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hd2 : dist x y ^ 2 ≤ (301 / 100) ^ 2 :=
    by nlinarith [hd, (dist_nonneg : (0:ℝ) ≤ dist x y)]
  have hid := pmDotNormDist_p35 x y
  linarith

/-- Same-ray kill: two distinct annulus points on one ray (`c ≥ 0`) have
chord `|‖x‖ − ‖y‖| ≤ 2·h0 − 2 = 13/25 < 2`, contradicting the a-bound. -/
theorem pmNotSameRay_p35 {x y : V3} {c : ℝ} (hx2 : (2:ℝ) ≤ ‖x‖) (hx : ‖x‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y‖) (hy : ‖y‖ ≤ 2 * h0) (hc : 0 ≤ c) (hxy : x - 0 = c • (y - 0))
    (hge : (2:ℝ) ≤ dist x y) : False := by
  have h02 : (2:ℝ) * h0 = 63 / 25 := by norm_num [h0]
  rw [h02] at hx hy
  have h1 : x = c • y := by simpa using hxy
  have hnym : ‖x‖ = c * ‖y‖ := by
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have h2 : x - y = (c - 1) • y := by rw [h1]; module
  have h3 : dist x y = ‖x - y‖ := by simp [dist_eq_norm]
  have hdist : dist x y = |(c:ℝ) - 1| * ‖y‖ := by
    rw [h3, h2, norm_smul, Real.norm_eq_abs]
  rcases le_or_gt c 1 with hc1 | hc1
  · have hAbs : |(c:ℝ) - 1| = 1 - c :=
      (abs_of_nonpos (by linarith : c - 1 ≤ 0)).trans (neg_sub c 1)
    have hEq : dist x y = ‖y‖ - ‖x‖ := by rw [hdist, hAbs, hnym]; ring
    linarith [hEq, hx2, hy]
  · have hAbs : |(c:ℝ) - 1| = c - 1 := abs_of_nonneg (show (0:ℝ) ≤ c - 1 by linarith)
    have hEq : dist x y = ‖x‖ - ‖y‖ := by rw [hdist, hAbs, hnym]; ring
    linarith [hEq, hx, hy2]

end Kepler.Text
