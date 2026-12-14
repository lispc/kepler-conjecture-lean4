/-
Kepler.Text.Local.LA35.EjrcfjdGates — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.SliceHypermap

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

-- refactor-c1a split marker: end of preamble, verbatim body follows

/-! ## EJRCFJD chain W5 — the `hvisit` discharge (half-circle node-visit
injectivity) and the slicing-context `hstep` supply

The orbit parametrization `F_PRIME_EQ_F_vv_p35` describes the slice face as
the `k'`-window dart range `i ↦ (vv (i % k' + p % k), vv ((i + 1) % k' + p % k))`.
Everything else is window arithmetic:

1. `hvisitWindow_p35` — equal `vv`-values at window-shifted indices have equal
   residues; cancellation of the common summand `p % k` (`modAddCancel_p35`)
   plus `k' < k` gives `i % k' = j % k'`;
2. `HVISIT_HALF_CIRCLE_p35` — **the `hvisit` discharge**: `Prod.fst` is
   injective on the slice face (the half-circle simple-cycle content, the
   geometric residue of HOL chapter 2, here read off the parametrization —
   the azim/sector deep water sits inside `F_PRIME_EQ_F_vv_p35`);
3. `HALF_CIRCLE_STEP_SEQ_p35` — the carrier step along the window (lift of
   the F_PRIME transition cascade: the strict sector placements via
   `TECOXBMv2_p35` + `wedgeDiagAzim_p35`, the sigma tables via
   `sigmaTableDiag_p35`, the augmented neighbourhood tables, and the
   three-class ff-transition — interior 2-cycle / turning dart / trans dart);
4. `HALF_CIRCLE_STEP_p35` — the `hstep` supply: every slice-face dart steps
   (in the augmented carrier) to a `(p.2, c)` pair with `c ≠ p.1` (the
   distinctness is the `+2`-shift window argument under `3 ≤ k' < k`);
5. `HAFL_HALF_CIRCLE_SLICED_p35` — the assembly: with both named inputs of
   `HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35` discharged (and `Graph` proved from
   the cyclic data by `slicingGraph_p35`), the slice face of the augmented
   carrier is a local fan.  Remaining inputs: the augmented-carrier fan
   (`PROVE_SLICING_FAN_p35` scope) and the slice hypermap `HS'` with its
   base-dart membership (bridge wave, `EJRCFJD_p35` scope). -/

/-- Window-shift residue equality: equal `vv`-values at `i % k' + r` and
`j % k' + r` force `i % k' = j % k'` (common-summand cancellation, then the
`k' < k` window). -/
theorem hvisitWindow_p35 {vv : ℕ → V3} {k k' : ℕ} (hk0 : 0 < k) (hk'0 : 0 < k')
    (hlt : k' < k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j) (r : ℕ) {i j : ℕ}
    (h : vv (i % k' + r) = vv (j % k' + r)) : i % k' = j % k' := by
  have hmod : (i % k' + r) % k = (j % k' + r) % k := vvModEq_p35 hk0 hper hinj h
  have hc := modAddCancel_p35 hmod
  rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt i hk'0) hlt),
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt j hk'0) hlt)] at hc
  exact hc

/-- **EJRCFJD chain W5 (the `hvisit` discharge)** — the half-circle
node-visit injectivity: `Prod.fst` is injective on the slice face of the
augmented carrier, from the orbit parametrization `F_PRIME_EQ_F_vv_p35` and
the `k' < k` window arithmetic. -/
theorem HVISIT_HALF_CIRCLE_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hk' : s'.k = k') (hk : s.k = k)
    (hp : vv (p % k) = u) (hq : vv (q % k) = w)
    (hV : Set.range vv = V)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hnorm : norm (u - w) ≤ cstab)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
    (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS) :
    Set.InjOn Prod.fst (HS.face (u, rhoNode1 FF u)) := by
  have hk0 : 0 < k := by rw [← hk]; have := hscs.2.1; omega
  have hge := SCS_K_PRIME_LE_GE_p35 s p q d' mkj hscs hdiag s' hs'.symm
  have hk'0 : 0 < k' := by rw [← hk']; have := hge.1; omega
  have hlt : k' < k := by
    have h2 := hge.2.2
    rw [hk', hk] at h2
    exact h2
  have hper : Periodic vv k := by rw [← hk]; exact hBB.2.1
  have hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j := by
    intro i j hi hj hne he
    have i' : i < s.k := by rw [hk]; exact hi
    have j' : j < s.k := by rw [hk]; exact hj
    exact vvInjAux_p35 s vv hscs hBB i j i' j' hne he
  have hF := F_PRIME_EQ_F_vv_p35 s s' s'' p q d' d'' mkj k k' u w V E FF vv HS hs' hs'' hk' hk
    hp hq hV hE hFF hnorm hscs hdiag hBB hHS
  rw [hF.symm]
  intro d₁ hd₁ d₂ hd₂ hfst
  obtain ⟨i, rfl⟩ := hd₁
  obtain ⟨j, rfl⟩ := hd₂
  have hf1 : vv (i % k' + p % k) = vv (j % k' + p % k) := hfst
  have h11 := hvisitWindow_p35 hk0 hk'0 hlt hper hinj (p % k) hf1
  have h11' : (i + 1) % k' = (j + 1) % k' := by
    have ht : (i % k' + 1) % k' = (j % k' + 1) % k' :=
      congrArg (fun t => (t + 1) % k') h11
    have key1 : (i + 1) % k' = (i % k' + 1) % k' := by rw [Nat.mod_add_mod]
    have key2 : (j + 1) % k' = (j % k' + 1) % k' := by rw [Nat.mod_add_mod]
    rw [key1, key2]
    exact ht
  have h12 : vv ((i + 1) % k' + p % k) = vv ((j + 1) % k' + p % k) :=
    congrArg (fun t => vv (t + p % k)) h11'
  show (vv (i % k' + p % k), vv ((i + 1) % k' + p % k))
      = (vv (j % k' + p % k), vv ((j + 1) % k' + p % k))
  rw [h11, h12]

/-- The carrier step along the half-circle window: `ff` maps the `i`-th
window dart of the augmented carrier to the `(i + 1)`-st (lift of the
F_PRIME transition cascade). -/
theorem HALF_CIRCLE_STEP_SEQ_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hk' : s'.k = k') (hk : s.k = k)
    (hp : vv (p % k) = u) (hq : vv (q % k) = w)
    (hV : Set.range vv = V)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hnorm : norm (u - w) ≤ cstab)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
    (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS) :
    ∀ i : ℕ, ffOfHyp_p3 0 V (E ∪ {{u, w}})
        (vv (i % k' + p % k), vv ((i + 1) % k' + p % k))
      = (vv ((i + 1) % k' + p % k), vv ((i + 1 + 1) % k' + p % k)) := by
  -- 0. the cyclic world
  have hk0 : 0 < k := by rw [← hk]; have := hscs.2.1; omega
  have hper : Periodic vv k := by rw [← hk]; exact hBB.2.1
  have hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j := by
    intro i j hi hj hne he
    have i' : i < s.k := by rw [hk]; exact hi
    have j' : j < s.k := by rw [hk]; exact hj
    exact vvInjAux_p35 s vv hscs hBB i j i' j' hne he
  have hge := SCS_K_PRIME_LE_GE_p35 s p q d' mkj hscs hdiag s' hs'.symm
  have hk3 : 3 ≤ k' := by rw [← hk']; exact hge.1
  have hklt : k' < k := by
    have h2 := hge.2.2
    rw [hk', hk] at h2
    exact h2
  have hk4 : 4 ≤ k := by omega
  have hk3c : 3 ≤ k := by omega
  have hk'0 : 0 < k' := by omega
  have hPk : p % k < k := Nat.mod_lt _ hk0
  have hQk : q % k < k := Nat.mod_lt _ hk0
  have h1k : (1:ℕ) % k' = 1 := Nat.mod_eq_of_lt (by omega)
  have h1k2 : (2:ℕ) % k' = 2 := Nat.mod_eq_of_lt (by omega)
  -- 1. non-collinearity of the four window pairs at the diagonal endpoints
  have h3sk : 3 < s.k := by rw [hk]; omega
  have hncU1 : ¬ Collinear3 0 u (vv (p % k + 1)) := by
    have h1 := IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_PRIME_3_p35 s vv (p % k) h3sk hscs hBB
    rw [hk] at h1
    have e0 : vv (p % k % k) = vv (p % k) := periodic_mod_eq_p23 hper (p % k)
    have e1 : vv ((p % k + 1) % k) = vv (p % k + 1) := periodic_mod_eq_p23 hper (p % k + 1)
    rw [e0, hp, e1] at h1
    exact h1
  have hncUp : ¬ Collinear3 0 u (vv (p % k + k - 1)) := by
    have h2 := IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_PRIME_3_p35 s vv (p % k + k - 1) h3sk hscs hBB
    rw [hk] at h2
    have e2 : vv ((p % k + k - 1 + 1) % k) = vv (p % k) := by
      rw [show p % k + k - 1 + 1 = p % k + k from by omega, Nat.add_mod_right,
        periodic_mod_eq_p23 hper (p % k)]
    rw [periodic_mod_eq_p23 hper (p % k + k - 1), e2, hp] at h2
    exact sfCollComm_p35 h2
  have hncW1 : ¬ Collinear3 0 w (vv (q % k + 1)) := by
    have h1 := IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_PRIME_3_p35 s vv (q % k) h3sk hscs hBB
    rw [hk] at h1
    have e0 : vv (q % k % k) = vv (q % k) := periodic_mod_eq_p23 hper (q % k)
    have e1 : vv ((q % k + 1) % k) = vv (q % k + 1) := periodic_mod_eq_p23 hper (q % k + 1)
    rw [e0, hq, e1] at h1
    exact h1
  have hncWp : ¬ Collinear3 0 w (vv (q % k + k - 1)) := by
    have h2 := IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_PRIME_3_p35 s vv (q % k + k - 1) h3sk hscs hBB
    rw [hk] at h2
    have e2 : vv ((q % k + k - 1 + 1) % k) = vv (q % k) := by
      rw [show q % k + k - 1 + 1 = q % k + k from by omega, Nat.add_mod_right,
        periodic_mod_eq_p23 hper (q % k)]
    rw [periodic_mod_eq_p23 hper (q % k + k - 1), e2, hq] at h2
    exact sfCollComm_p35 h2
  -- 2. the strict sector placement of the diagonal endpoints (TECOXBMv2 wedge)
  have htecdist : dist u w ≤ cstab := by rw [dist_eq_norm]; exact hnorm
  have hUW : u ≠ w := NOT_EQ_DIAG_p35 s p q u w vv hscs hdiag htecdist
    (by rw [hk]; exact hp) (by rw [hk]; exact hq) hBB
  have hdiagE : {u, w} ∉ E :=
    DIAG_NOT_IN_EDGES_p35 s p q u w E vv hscs hdiag htecdist
      (by rw [hk]; exact hp) (by rw [hk]; exact hq) hE.symm hBB
  have htecc := TECOXBMv2_p35 s p q u w V E FF vv hscs hdiag htecdist
    (by rw [hk]; exact hp) (by rw [hk]; exact hq) hV hE hFF hBB
  rw [← hp, ← hq] at htecc
  have hu0 : u ≠ 0 := fun he => hncU1 (collinear3_of_eq he)
  have hw0 : w ≠ 0 := fun he => hncW1 (collinear3_of_eq he)
  have hUW' : vv (p % k) ≠ vv (q % k) := fun he => hUW (by rw [← hp, ← hq]; exact he)
  have hstepU : vv (p % k + k - 1) ≠ vv (p % k + 1) := sfPredNeSucc_p35 hk4 hper hinj (p % k)
  have hstepW : vv (q % k + k - 1) ≠ vv (q % k + 1) := sfPredNeSucc_p35 hk4 hper hinj (q % k)
  obtain ⟨hncUW, hposU, hltU⟩ := wedgeDiagAzim_p35 (k := k) (p % k) (q % k) hk3c hper hinj
    hE hFF htecc (by rw [hp]; exact hu0) (by rw [hq]; exact hw0)
    (fun he => hUW (by rw [← hp, ← hq]; exact he)) (by rw [hp]; exact hncU1) hstepU
  rw [hp, hq] at hncUW hposU hltU
  have hteccW : ∀ x ∈ FF, affGt ({0} : Set V3) {vv (q % k), vv (p % k)} ⊆ wedgeInFanGt_p3 x E := by
    intro x hx a ha
    exact htecc x hx (by simpa [Set.pair_comm] using ha)
  obtain ⟨hncWU, hposW, hltW⟩ := wedgeDiagAzim_p35 (k := k) (q % k) (p % k) hk3c hper hinj
    hE hFF hteccW (by rw [hq]; exact hw0) (by rw [hp]; exact hu0)
    (fun he => hUW (by rw [← hp, ← hq]; exact he.symm)) (by rw [hq]; exact hncW1) hstepW
  rw [hq, hp] at hncWU hposW hltW
  -- 3. the sigma tables at the two diagonal nodes (THE single point)
  have hwne1 : w ≠ vv (p % k + 1) := by
    intro h
    have hm := (sfMemEdge_p35 (k := k) hk3c hper hinj hE (p % k) w).mpr (Or.inr h)
    rw [hp] at hm
    exact hdiagE hm
  have hwneP : w ≠ vv (p % k + k - 1) := by
    intro h
    have hm := (sfMemEdge_p35 (k := k) hk3c hper hinj hE (p % k) w).mpr (Or.inl h)
    rw [hp] at hm
    exact hdiagE hm
  have huw1 : u ≠ vv (q % k + 1) := by
    intro h
    have hm := (sfMemEdge_p35 (k := k) hk3c hper hinj hE (q % k) u).mpr (Or.inr h)
    rw [hq] at hm
    exact hdiagE (by simpa [Set.pair_comm, EE_p3] using hm)
  have huwP : u ≠ vv (q % k + k - 1) := by
    intro h
    have hm := (sfMemEdge_p35 (k := k) hk3c hper hinj hE (q % k) u).mpr (Or.inl h)
    rw [hq] at hm
    exact hdiagE (by simpa [Set.pair_comm, EE_p3] using hm)
  obtain ⟨-, -, -, hivsU, -, -⟩ :=
    sigmaTableDiag_p35 (u := u) (s := vv (p % k + 1)) (pr := vv (p % k + k - 1)) (a := w)
      hncU1 hncUp (sfPredNeSucc_p35 hk4 hper hinj (p % k)) hwne1 hwneP hncUW hposU hltU
  have hBmod : (k' - 1 + p % k) % k = q % k := by
    have hW := W_EW_K_SCS_ADD_P_p35 s s' p q d' mkj k k' u w vv hs' hk' hk hp hq hscs hdiag hBB
    have hv : vv (k' - 1 + p % k) = vv (q % k) := by rw [hW, hq]
    have h := vvModEq_p35 hk0 hper hinj hv
    rwa [Nat.mod_eq_of_lt hQk] at h
  have hcongr : (k' - 2 + p % k) % k = (q % k + k - 1) % k := by
    have h : (k' - 1 + p % k - 1) % k = (q + k - 1) % k :=
      sfModPred_p35 (k := k) (x := k' - 1 + p % k) (y := q) (by omega) hk0 hBmod
    rw [show k' - 1 + p % k - 1 = k' - 2 + p % k from by omega] at h
    rw [h]
    have e1 : q % k + k - 1 = q % k + (k - 1) := by omega
    have e2 : q + k - 1 = q + (k - 1) := by omega
    rw [e2, e1, Nat.mod_add_mod]
  have hvcongr : vv (k' - 2 + p % k) = vv (q % k + k - 1) := sfVVMod_p35 hper hcongr
  have hncWp' : ¬ Collinear3 0 w (vv (k' - 2 + p % k)) := by
    rw [hvcongr]
    exact hncWp
  have hstepW' : vv (k' - 2 + p % k) ≠ vv (q % k + 1) := fun he =>
    hstepW (hvcongr.symm.trans he)
  have huwP' : u ≠ vv (k' - 2 + p % k) := fun he => huwP (he.trans hvcongr)
  have hltW' : azim 0 w (vv (q % k + 1)) u < azim 0 w (vv (q % k + 1)) (vv (k' - 2 + p % k)) := by
    rw [hvcongr]
    exact hltW
  obtain ⟨-, -, -, -, -, hivsW⟩ :=
    sigmaTableDiag_p35 (u := w) (s := vv (q % k + 1)) (pr := vv (k' - 2 + p % k)) (a := u)
      hncW1 hncWp' hstepW' huw1 huwP' hncWU hposW hltW'
  -- 4. the augmented neighbourhoods
  have hEEu : EE_p3 u (E ∪ {{u, w}}) = {vv (p % k + k - 1), vv (p % k + 1), w} := by
    ext x
    have hkey := sfMemEdge_p35 hk3c hper hinj hE (p % k) x
    rw [hp] at hkey
    simp only [EE_p3, Set.mem_setOf_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · rcases hkey.mp h with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
      · have hm1 : w ∈ ({u, x} : Set V3) := by rw [h]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1
        rcases hm1 with hm | hm
        · exact absurd hm.symm hUW
        · exact Or.inr (Or.inr hm.symm)
    · rintro (hx | hx | hx)
      · exact Or.inl (hkey.mpr (Or.inl hx))
      · exact Or.inl (hkey.mpr (Or.inr hx))
      · exact Or.inr (by rw [hx, Set.pair_comm])
  have hEEw : EE_p3 w (E ∪ {{u, w}}) = {vv (k' - 2 + p % k), vv (q % k + 1), u} := by
    ext x
    have hkey := sfMemEdge_p35 hk3c hper hinj hE (q % k) x
    rw [hq] at hkey
    simp only [EE_p3, Set.mem_setOf_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · rcases hkey.mp h with hx | hx
        · exact Or.inl (hx.trans hvcongr.symm)
        · exact Or.inr (Or.inl hx)
      · have hm1 : u ∈ ({w, x} : Set V3) := by rw [h]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1
        rcases hm1 with hm | hm
        · exact absurd hm hUW
        · exact Or.inr (Or.inr hm.symm)
    · rintro (hx | hx | hx)
      · exact Or.inl (hkey.mpr (Or.inl (hx.trans hvcongr)))
      · exact Or.inl (hkey.mpr (Or.inr hx))
      · exact Or.inr (by rw [hx, Set.pair_comm])
  -- 5. the face-map transition along the k'-window
  set R : ℕ → V3 × V3 := fun i => (vv (i % k' + p % k), vv ((i + 1) % k' + p % k)) with hRdef
  have hWew : vv (k' - 1 + p % k) = w := W_EW_K_SCS_ADD_P_p35 s s' p q d' mkj k k' u w vv
    hs' hk' hk hp hq hscs hdiag hBB
  have hstep : ∀ r : ℕ, ffOfHyp_p3 0 V (E ∪ {{u, w}}) (R r) = R (r + 1) := by
    intro r
    generalize ht : r % k' = t
    have htl : t < k' := by rw [← ht]; exact Nat.mod_lt _ (by omega)
    simp only [hRdef]
    have hrw1 : vv (r % k' + p % k) = vv (t + p % k) := by rw [ht]
    rw [hrw1]
    rcases Nat.lt_or_ge t (k' - 1) with h1 | h1
    · have ht1 : (r + 1) % k' = t + 1 := by
        rw [Nat.add_mod, h1k, ht]
        exact Nat.mod_eq_of_lt (by omega)
      rcases Nat.lt_or_ge t (k' - 2) with h2 | h2
      · -- interior dart: the 2-cycle ivs
        have hrw2 : vv ((r + 1) % k' + p % k) = vv (t + 1 + p % k) := by rw [ht1]
        rw [hrw2]
        have hmem : (vv (t + p % k), vv (t + 1 + p % k))
            ∈ dartsOfHyp_p3 (E ∪ {{u, w}}) V := by
          refine Set.mem_union_left _ ?_
          show {vv (t + p % k), vv (t + 1 + p % k)} ∈ E ∪ {{u, w}}
          refine Or.inl ?_
          rw [← hE]
          exact Set.mem_range.mpr ⟨t + p % k, by rw [Nat.add_right_comm]⟩
        rw [ffOfHyp_p3, if_pos hmem]
        dsimp only
        have hshiftNe : ∀ a b : ℕ, a < k → b < k → a ≠ b → vv (a + p % k) ≠ vv (b + p % k) :=
          fun a b ha hb hne => fun he => hne (sfVVInjShift_p35 hk0 hper hinj ha hb he)
        have hbU : vv (t + 1 + p % k) ≠ u := fun he =>
          hshiftNe 0 (t + 1) (by omega) (by omega) (by omega)
            (by rw [Nat.zero_add, hp]; exact he.symm)
        have hbW : vv (t + 1 + p % k) ≠ w := fun he =>
          hshiftNe (t + 1) (k' - 1) (by omega) (by omega) (by omega) (he.trans hWew.symm)
        have hEEb : EE_p3 (vv (t + 1 + p % k)) (E ∪ {{u, w}})
            = {vv (t + p % k), vv (t + 2 + p % k)} := by
          rw [sfEEinterior_p35 hk3c hper hinj hE (t + 1 + p % k) hbU hbW]
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (hx | hx)
            · left
              rw [hx, show t + 1 + p % k + k - 1 = t + p % k + k from by omega,
                ← periodic_mod_eq_p23 hper (t + p % k),
                ← periodic_mod_eq_p23 hper (t + p % k + k), Nat.add_mod_right]
            · right
              rw [hx, show t + 1 + p % k + 1 = t + 2 + p % k from by omega]
          · rintro (hx | hx)
            · left
              rw [hx, show t + 1 + p % k + k - 1 = t + p % k + k from by omega,
                ← periodic_mod_eq_p23 hper (t + p % k),
                ← periodic_mod_eq_p23 hper (t + p % k + k), Nat.add_mod_right]
            · right
              rw [hx, show t + 1 + p % k + 1 = t + 2 + p % k from by omega]
        have hac : vv (t + p % k) ≠ vv (t + 2 + p % k) :=
          hshiftNe t (t + 2) (by omega) (by omega) (by omega)
        rw [hEEb, (ivsTwo_p35 hac).1]
        have ht2 : (r + 1 + 1) % k' = t + 2 := by
          rw [show r + 1 + 1 = r + 2 from by omega, Nat.add_mod, h1k2, ht]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [hRdef, ht1, ht2]
      · -- the turning dart (pred w, w) ↦ (w, u)
        have ht2 : t = k' - 2 := by omega
        have hrw2 : vv ((r + 1) % k' + p % k) = w := by
          rw [show (r + 1) % k' = k' - 1 from by
            rw [Nat.add_mod, h1k, ht, ht2, show k' - 2 + 1 = k' - 1 from by omega]
            exact Nat.mod_eq_of_lt (by omega), hWew]
        rw [hrw2, ht2]
        have hmem : (vv (k' - 2 + p % k), w) ∈ dartsOfHyp_p3 (E ∪ {{u, w}}) V := by
          refine Set.mem_union_left _ ?_
          show {vv (k' - 2 + p % k), w} ∈ E ∪ {{u, w}}
          refine Or.inl ?_
          rw [hvcongr, ← hq]
          show {vv (q % k + k - 1), vv (q % k)} ∈ E
          have hz := (sfMemEdge_p35 hk3c hper hinj hE (q % k)
            (vv (q % k + k - 1))).mpr (Or.inl rfl)
          simpa [Set.pair_comm, EE_p3] using hz
        rw [ffOfHyp_p3, if_pos hmem]
        dsimp only
        rw [hEEw, hivsW]
        have htA : (r + 1) % k' = k' - 1 := by
          rw [Nat.add_mod, h1k, ht, ht2, show k' - 2 + 1 = k' - 1 from by omega]
          exact Nat.mod_eq_of_lt (by omega)
        have htB : (r + 1 + 1) % k' = 0 := by
          rw [show r + 1 + 1 = r + 2 from by omega, Nat.add_mod, h1k2, ht, ht2,
            show k' - 2 + 2 = k' from by omega, Nat.mod_self]
        simp only [hRdef, htA, htB, Nat.zero_add, hWew, hp]
    · -- the trans dart (w, u) ↦ (u, succ u)
      have ht1 : t = k' - 1 := by omega
      have hrw2 : vv ((r + 1) % k' + p % k) = u := by
        rw [show (r + 1) % k' = 0 from by
          rw [Nat.add_mod, h1k, ht, ht1, show k' - 1 + 1 = k' from by omega, Nat.mod_self],
          Nat.zero_add]
        exact hp
      rw [hrw2, ht1, hWew]
      have hmem : (w, u) ∈ dartsOfHyp_p3 (E ∪ {{u, w}}) V := by
        refine Set.mem_union_left _ ?_
        show {(w, u).1, (w, u).2} ∈ E ∪ {{u, w}}
        refine Or.inr ?_
        rw [Set.mem_singleton_iff]
        exact Set.pair_comm ((w, u).1) ((w, u).2)
      rw [ffOfHyp_p3, if_pos hmem]
      dsimp only
      rw [hEEu, hivsU]
      have htA : (r + 1) % k' = 0 := by
        rw [Nat.add_mod, h1k, ht, ht1, show k' - 1 + 1 = k' from by omega, Nat.mod_self]
      have htB : (r + 1 + 1) % k' = 1 := by
        rw [show r + 1 + 1 = r + 2 from by omega, Nat.add_mod, h1k2, ht, ht1,
          show k' - 1 + 2 = k' + 1 from by omega, Nat.add_comm, Nat.add_mod_right, h1k]
      simp only [hRdef, htA, htB, Nat.zero_add, hp,
        show (1:ℕ) + p % k = p % k + 1 from Nat.add_comm 1 (p % k)]
  intro i
  have hs := hstep i
  simp only [hRdef] at hs
  exact hs

/-- **EJRCFJD chain W5 (the `hstep` supply)** — every dart of the slice face
steps (in the augmented carrier) to a `(p.2, c)` pair with `c ≠ p.1`: the
W4b per-dart step determination, discharged in the slicing context from
`HALF_CIRCLE_STEP_SEQ_p35` and the `+2`-shift window arithmetic. -/
theorem HALF_CIRCLE_STEP_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hk' : s'.k = k') (hk : s.k = k)
    (hp : vv (p % k) = u) (hq : vv (q % k) = w)
    (hV : Set.range vv = V)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hnorm : norm (u - w) ≤ cstab)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
    (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS) :
    ∀ p ∈ HS.face (u, rhoNode1 FF u),
      ∃ c : V3, ffOfHyp_p3 0 V (E ∪ {{u, w}}) p = (p.2, c) ∧ c ≠ p.1 := by
  have hk0 : 0 < k := by rw [← hk]; have := hscs.2.1; omega
  have hge := SCS_K_PRIME_LE_GE_p35 s p q d' mkj hscs hdiag s' hs'.symm
  have hk'0 : 0 < k' := by rw [← hk']; have := hge.1; omega
  have hk3 : 3 ≤ k' := by rw [← hk']; exact hge.1
  have hlt : k' < k := by
    have h2 := hge.2.2
    rw [hk', hk] at h2
    exact h2
  have hper : Periodic vv k := by rw [← hk]; exact hBB.2.1
  have hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j := by
    intro i j hi hj hne he
    have i' : i < s.k := by rw [hk]; exact hi
    have j' : j < s.k := by rw [hk]; exact hj
    exact vvInjAux_p35 s vv hscs hBB i j i' j' hne he
  intro x hx
  have hF := F_PRIME_EQ_F_vv_p35 s s' s'' p q d' d'' mkj k k' u w V E FF vv HS hs' hs'' hk' hk
    hp hq hV hE hFF hnorm hscs hdiag hBB hHS
  rw [hF.symm] at hx
  obtain ⟨i, rfl⟩ := hx
  refine ⟨vv ((i + 1 + 1) % k' + p % k), HALF_CIRCLE_STEP_SEQ_p35 s s' s'' p q d' d'' mkj
    k k' u w V E FF vv HS hs' hs'' hk' hk hp hq hV hE hFF hnorm hscs hdiag hBB hHS i, ?_⟩
  intro he
  have hmod : ((i + 1 + 1) % k' + p % k) % k = (i % k' + p % k) % k :=
    vvModEq_p35 hk0 hper hinj he
  have hc := modAddCancel_p35 hmod
  have hik : i % k' < k' := Nat.mod_lt i hk'0
  have hi2 : (i + 1 + 1) % k' < k' := Nat.mod_lt _ hk'0
  rw [Nat.mod_eq_of_lt (lt_trans hi2 hlt), Nat.mod_eq_of_lt (lt_trans hik hlt)] at hc
  -- hc : (i + 1 + 1) % k' = i % k'
  have key : (i + 1 + 1) % k' = (i % k' + 2) % k' := by rw [Nat.mod_add_mod]
  rw [key, Nat.add_mod, Nat.mod_eq_of_lt hik,
    Nat.mod_eq_of_lt (show (2:ℕ) < k' by omega)] at hc
  -- hc : (i % k' + 2) % k' = i % k'
  rcases Nat.lt_or_ge (i % k' + 2) k' with hcase | hcase
  · rw [Nat.mod_eq_of_lt hcase] at hc
    omega
  · have hx : (i % k' + 2) % k' = i % k' + 2 - k' := by
      rw [show i % k' + 2 = k' + (i % k' + 2 - k') from (Nat.add_sub_cancel' hcase).symm,
        Nat.add_comm k' (i % k' + 2 - k'), Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hx] at hc
    omega

/-- The augmented carrier is a graph: the cyclic edges are two-element sets
(the successor is never equal, `3 ≤ k`), and the diagonal is a two-element
set. -/
private theorem slicingGraph_p35 {vv : ℕ → V3} {k : ℕ} {u w : V3} {E : Set (Set V3)}
    (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E) (huw : u ≠ w) :
    Kepler.Text.Fan.Graph (E ∪ {{u, w}}) := by
  have hk0 : 0 < k := lt_of_le_of_lt (by norm_num) hk3
  have hnext : ∀ i : ℕ, vv i ≠ vv (i + 1) := by
    intro i hh
    have hik : i % k < k := Nat.mod_lt i hk0
    have hm : i % k = (i + 1) % k := vvModEq_p35 hk0 hper hinj hh
    have key : (i + 1) % k = (i % k + 1) % k := by rw [Nat.mod_add_mod]
    rw [key] at hm
    rcases Nat.lt_or_ge (i % k + 1) k with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at hm
      omega
    · have hx : (i % k + 1) % k = i % k + 1 - k := by
        rw [show i % k + 1 = k + (i % k + 1 - k) from (Nat.add_sub_cancel' h1).symm,
          Nat.add_comm k (i % k + 1 - k), Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hx] at hm
      omega
  intro e he
  rcases he with hEe | hDe
  · rw [← hE] at hEe
    obtain ⟨i, rfl⟩ := hEe
    have h2 : ({vv i, vv (i + 1)} : Set V3).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (a := vv i) (s := ({vv (i + 1)} : Set V3))
        (by simp [hnext i]) (Set.finite_singleton (vv (i + 1))), Set.ncard_singleton]
    refine ⟨Set.Finite.insert (vv i) (Set.finite_singleton (vv (i + 1))), ?_⟩
    rw [← Set.ncard_eq_toFinset_card ({vv i, vv (i + 1)} : Set V3)
      (Set.Finite.insert (vv i) (Set.finite_singleton (vv (i + 1))))]
    exact h2
  · rw [show e = ({u, w} : Set V3) from hDe]
    have h2 : ({u, w} : Set V3).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (a := u) (s := ({w} : Set V3))
        (by simp [huw]) (Set.finite_singleton w), Set.ncard_singleton]
    refine ⟨Set.Finite.insert u (Set.finite_singleton w), ?_⟩
    rw [← Set.ncard_eq_toFinset_card ({u, w} : Set V3)
      (Set.Finite.insert u (Set.finite_singleton w))]
    exact h2

/-- **EJRCFJD chain W5 (assembly)** — the W4a conditional assembly with both
named inputs (`hstep`, `hvisit`) discharged from the slicing context: the
slice face of the augmented carrier is a local fan.  Remaining inputs: the
augmented-carrier fan (`PROVE_SLICING_FAN_p35` scope) and the slice
hypermap `HS'` with its base-dart membership (bridge wave, `EJRCFJD_p35`
scope). -/
theorem HAFL_HALF_CIRCLE_SLICED_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hk' : s'.k = k') (hk : s.k = k)
    (hp : vv (p % k) = u) (hq : vv (q % k) = w)
    (hV : Set.range vv = V)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hnorm : norm (u - w) ≤ cstab)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
    (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS)
    (hfan : Kepler.Text.Fan.FAN 0 V (E ∪ {{u, w}}))
    (HS' : Hypermap (V3 × V3))
    (hHS' : IsHypE_p35 (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))
      (ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u))) HS')
    (hd' : (u, rhoNode1 FF u) ∈ dartsOfHyp_p3 (ePrime_p3 (E ∪ {{u, w}})
      (HS.face (u, rhoNode1 FF u))) (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))) :
    localFan_p3 (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))
      (ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u)))
      (HS.face (u, rhoNode1 FF u)) := by
  have hk0 : 0 < k := by rw [← hk]; have := hscs.2.1; omega
  have hge := SCS_K_PRIME_LE_GE_p35 s p q d' mkj hscs hdiag s' hs'.symm
  have hk'0 : 0 < k' := by rw [← hk']; have := hge.1; omega
  have hklt : k' < k := by
    have h2 := hge.2.2
    rw [hk', hk] at h2
    exact h2
  have hk3c : 3 ≤ k := by omega
  have hper : Periodic vv k := by rw [← hk]; exact hBB.2.1
  have hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j := by
    intro i j hi hj hne he
    have i' : i < s.k := by rw [hk]; exact hi
    have j' : j < s.k := by rw [hk]; exact hj
    exact vvInjAux_p35 s vv hscs hBB i j i' j' hne he
  have htecdist : dist u w ≤ cstab := by rw [dist_eq_norm]; exact hnorm
  have hUW : u ≠ w := NOT_EQ_DIAG_p35 s p q u w vv hscs hdiag htecdist
    (by rw [hk]; exact hp) (by rw [hk]; exact hq) hBB
  have hrho : rhoNode1 FF u = vv (p % k + 1) := by
    have h := VV_SUC_EQ_RHO_NODE_p35 s k (p % k) p q u V E FF vv hk hp hV hE hFF hscs hdiag hBB 1
    rw [Function.iterate_one, show (1:ℕ) + p % k = p % k + 1 from Nat.add_comm 1 (p % k)] at h
    exact h
  have hd : (u, rhoNode1 FF u) ∈ dartsOfHyp_p3 (E ∪ {{u, w}}) V := by
    refine Set.mem_union_left _ ?_
    show {(u, rhoNode1 FF u).1, (u, rhoNode1 FF u).2} ∈ E ∪ {{u, w}}
    rw [hrho]
    refine Or.inl ?_
    rw [← hE, ← hp]
    exact Set.mem_range.mpr ⟨p % k, rfl⟩
  have hgraph : Kepler.Text.Fan.Graph (E ∪ {{u, w}}) := slicingGraph_p35 hk3c hper hinj hE hUW
  exact HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35 hgraph HS hHS hfan hd
    (HALF_CIRCLE_STEP_p35 s s' s'' p q d' d'' mkj k k' u w V E FF vv HS hs' hs'' hk' hk
      hp hq hV hE hFF hnorm hscs hdiag hBB hHS)
    (HVISIT_HALF_CIRCLE_p35 s s' s'' p q d' d'' mkj k k' u w V E FF vv HS hs' hs'' hk' hk
      hp hq hV hE hFF hnorm hscs hdiag hBB hHS) HS' hHS' hd'
/-! ## GATE-A — the `localFan_p3` → LA1 `LocalFan` bridge
(lane ejrcfjd-covex2-w1, 2026-10-28)

The HAFL chapter lands the half-circle slice face at the LA3 carrier
`localFan_p3`; the conditional COVEX piece `COVEX_OF_LOFA_HALF_CIRCLE_p35`
(below) consumes the LA1 `LocalFan` carrier instead.  AzimBridge carries the
master bridge `LocalFan.of_localFan_p3` (AzimBridge.lean:740) but is not
  2026-10-28); the non-import is now lane discipline, not a blocker);
`sorry`, and LocalAuto11 is not imported by LocalAuto35 (it imports
fanbase-s3 kit route), together with the no-isolated-vertex dart
identification that kills its second hypothesis at the slice faces: slice
darts with distinct endpoints force every slice vertex to carry an edge, so
the `self_pairs` branch of `dartsOfHyp_p3` is dead.  Component-level
transpose: the `hypermapOfFan` components are re-expressed pointwise against
the abstract `localFan_p3` hypermap `H` through the `ff/nn/eeOfHyp_p3` if-form
definitions (`AZIM_CYCLE_EQ_SIGMA_FAN`/`IVS_AZIM_EQ_INVERSE_SIGMA_FAN` from
LocalAuto3 + `Fan.inverse_sigma_fan_eq_inverse1`), the orbits transfer by
iterate congruence, and `dih2k_p3` transfers to `Dih2k` conjunct by conjunct.
-/

/-- Iterate congruence: pointwise-equal maps have equal iterates (the
fanbase-s3 `iterateCongrFb` recast). -/
private theorem iterateCongr_p35 {α : Type*} {f g : α → α} (h : ∀ y, f y = g y) :
    ∀ (n : ℕ) (y : α), f^[n] y = g^[n] y := by
  intro n
  induction n with
  | zero => intro y; rfl
  | succ m ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih y, h]

section W1CoreP35

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-- `nnOfHyp_p3` preserves the first coordinate (both `ite` branches). -/
theorem w1_nnFst_p35 (z : V3 × V3) : (nnOfHyp_p3 0 V E z).1 = z.1 := by
  unfold nnOfHyp_p3
  split <;> rfl

/-- `nnOfHyp_p3` on a genuine (ord-pair) dart. -/
theorem w1_nn_apply_p35 (V : Set V3) {E : Set (Set V3)} {a b : V3}
    (hab : {a, b} ∈ E) :
    nnOfHyp_p3 0 V E (a, b) = (a, azimCycle_p3 (EE_p3 a E) 0 a b) := by
  unfold nnOfHyp_p3
  rw [if_pos (IN_E_IMP_IMP_IN_DARTS (V := V) hab)]

/-- Step 1 (HOL: the `self_pairs` layer is incompatible with `dih2k`):
`localFan_p3` has no isolated vertex. -/
theorem w1NoIsoAux_p35 (h : localFan_p3 V E FF) : ∀ u ∈ V, EE_p3 u E ≠ ∅ := by
  obtain ⟨H, hdarts, hedge, hnode, hface, hfan, ⟨x, hx, hFF⟩, hdih⟩ := h
  have hcard := hdih.1
  have horb := hdih.2.1
  have hcardPos : 0 < H.darts.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hFFpos : 0 < FF.ncard := by have := hcard; omega
  intro u hu hEu
  have hselfD : (u, u) ∈ dartsOfHyp_p3 E V := by
    have hs : (u, u) ∈ selfPairs_p3 E V := ⟨rfl, hu, hEu⟩
    exact Set.mem_union_right _ hs
  have hself : (u, u) ∈ (↑H.darts : Set (V3 × V3)) := by rw [hdarts]; exact hselfD
  have hselfF : (u, u) ∈ H.darts := Finset.mem_coe.mpr hself
  -- faceMap fixes it (the `EE u E = ∅` branch of `ivs_azim_cycle`)
  have hfixF : (H.faceMap : V3 × V3 → V3 × V3) (u, u) = (u, u) := by
    rw [hface]
    unfold ffOfHyp_p3
    rw [if_pos hselfD]
    have hivs : ivsAzimCycle_p3 (EE_p3 (u, u).2 E) 0 (u, u).2 (u, u).1 = (u, u).2 := by
      unfold ivsAzimCycle_p3
      exact if_pos hEu
    rw [hivs]
  have hfaceU : H.face (u, u) = {(u, u)} :=
    orbitMap_eq_singleton (f := H.faceMap) hfixF
  -- nodeMap fixes it (the `W ⊆ {p}` branch of `azim_cycle`)
  have hsubE : EE_p3 (u, u).1 E ⊆ {(u, u).2} := by
    show (EE_p3 u E : Set V3) ⊆ {u}
    rw [hEu]
    exact Set.empty_subset _
  have hfixN : (H.nodeMap : V3 × V3 → V3 × V3) (u, u) = (u, u) := by
    rw [hnode]
    unfold nnOfHyp_p3
    rw [if_pos hselfD]
    have hacy : azimCycle_p3 (EE_p3 (u, u).1 E) 0 (u, u).1 (u, u).2 = (u, u).2 :=
      W_SUBSET_SINGLETON_IMP_IDE hsubE 0 _
    rw [hacy]
  -- dih2k's belt conjunct collapses to a singleton dart set
  have h2 := horb (u, u) hselfF
  rw [hfaceU, Set.image_singleton, hfixN, Set.union_singleton] at h2
  have hcard1 : H.darts.card = 1 := by
    have hnc := Set.ncard_coe_finset H.darts
    rw [h2] at hnc
    simpa using hnc.symm
  omega

/-- The azimuthal three-neighbor contradiction (`|EE| ≤ 2` core): a third
neighbor `q` beyond `u0` and its successor `s` forces `2·π ≤ azim < 2·π`. -/
theorem w1_azim3_p35 (hfan : Fan.FAN 0 V E) {v u0 s q : V3}
    (hu0E : {v, u0} ∈ E) (hsE : {v, s} ∈ E) (hqE : {v, q} ∈ E)
    (hmin1 : azim 0 v u0 s ≤ azim 0 v u0 q)
    (hmin2 : azim 0 v s u0 ≤ azim 0 v s q)
    (hsne : s ≠ u0) : False := by
  have hadd := Fan.sum2_azim_fan hfan hu0E hsE hqE hmin1
  have hncU : ¬ Collinear3 0 v u0 := Fan.fan_not_collinear hfan hu0E
  have hncS : ¬ Collinear3 0 v s := Fan.fan_not_collinear hfan hsE
  have hzero : azim 0 v u0 s ≠ 0 := fun hzz =>
    hsne (Eq.symm (Fan.unique_azim0_point_fan hfan hu0E hsE hzz))
  have hcomp : azim 0 v s u0 = 2 * Real.pi - azim 0 v u0 s := by
    rw [azim_compl hncU hncS, if_neg hzero]
  have hlt := azim_lt_two_pi (v := 0) (w := v) (w1 := u0) (w2 := q)
  linarith

/-- Upper bound: `azim_cycle` = `sigmaFan` under `FAN`, and `nn² = id`
(`hasOrders_p3 nodeMap 2`) forces `|EE| ≤ 2` via `SIGMA_FAN`-minimality +
`w1_azim3_p35` (the three-neighbor azimuth contradiction). -/
theorem w1SigmaBndAux_p35 (h : localFan_p3 V E FF) :
    ∀ u ∈ V, (EE_p3 u E).ncard ≤ 2 := by
  obtain ⟨H, hdarts, hedge, hnode, hface, hfan, ⟨x, hx, hFF⟩, hdih⟩ := id h
  have hsub : ⋃₀ E ⊆ V := hfan.1
  have hVfin : V.Finite := hfan.2.2.1.1
  have hnn2 : (⇑H.nodeMap)^[2] = id := by
    have hon := hdih.2.2.2.2
    exact hon.2
  have hnnSq : ∀ d : V3 × V3,
      (⇑H.nodeMap) ((⇑H.nodeMap) d) = d := by
    intro d
    have hd := congrFun hnn2 d
    rw [show (⇑H.nodeMap)^[2]
        = (⇑H.nodeMap) ∘ (⇑H.nodeMap) from by
        simp [Function.iterate_succ]] at hd
    exact hd
  intro v hv
  have hEEne : EE_p3 v E ≠ ∅ := w1NoIsoAux_p35 h v hv
  have hEEsoe : EE_p3 v E = Fan.setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE hsub v
  have hfinEE : (EE_p3 v E).Finite :=
    hVfin.subset fun w hw => hsub (EE_SUBSET_UNIONS_E v E hw)
  obtain ⟨u0, hu0⟩ : (EE_p3 v E).Nonempty := Set.nonempty_iff_ne_empty.mpr hEEne
  have hu0E : {v, u0} ∈ E := hu0
  have hu0soe : u0 ∈ Fan.setOfEdge v V E := by rw [← hEEsoe]; exact hu0
  by_cases hcA : EE_p3 v E ⊆ {u0}
  · have h1 := Set.ncard_le_ncard hcA (Set.finite_singleton u0)
    have h2 : ({u0} : Set V3).ncard = 1 := Set.ncard_singleton u0
    omega
  · have hneU : Fan.setOfEdge v V E ≠ {u0} := by
      intro he
      have hq0 : ∃ q ∈ EE_p3 v E, q ≠ u0 := by
        by_contra hcon
        push_neg at hcon
        exact hcA fun q hq => hcon q hq
      obtain ⟨q, hqE, hqu⟩ := hq0
      have hqS : q ∈ Fan.setOfEdge v V E := by rw [← hEEsoe]; exact hqE
      rw [he] at hqS
      exact hqu (by simpa using hqS)
    obtain ⟨hsm, hsne, hsmin⟩ := Fan.SIGMA_FAN hneU hfan hu0soe
    set s : V3 := Fan.sigmaFan 0 V E v u0 with hsdef
    have hEs : {v, s} ∈ E := hsm.1
    have hstep1 : (⇑H.nodeMap) (v, u0) = (v, s) := by
      rw [hnode]
      exact (w1_nn_apply_p35 V hu0E).trans (congrArg (fun t : V3 => (v, t))
        (AZIM_CYCLE_EQ_SIGMA_FAN hfan hu0soe))
    have key := hnnSq (v, u0)
    rw [hstep1] at key
    have hstep2 : (⇑H.nodeMap) (v, s) = (v, azimCycle_p3 (EE_p3 v E) 0 v s) := by
      rw [hnode]
      exact w1_nn_apply_p35 V hEs
    rw [hstep2] at key
    have hz : azimCycle_p3 (EE_p3 v E) 0 v s = u0 := congrArg Prod.snd key
    have hsf2 : Fan.sigmaFan 0 V E v s = u0 := by
      rw [← AZIM_CYCLE_EQ_SIGMA_FAN hfan hsm]
      exact hz
    have hneS : Fan.setOfEdge v V E ≠ {s} := by
      intro he
      have hu0s : u0 ∈ ({s} : Set V3) := by rw [← he]; exact hu0soe
      exact hsne (show u0 = s from by simpa using hu0s).symm
    obtain ⟨-, hsne2, hsmin2⟩ := Fan.SIGMA_FAN hneS hfan hsm
    rw [hsf2] at hsmin2
    have hsub2 : EE_p3 v E ⊆ {u0, s} := by
      intro q hq
      by_cases hqu : q = u0
      · rw [hqu]
        exact Set.mem_insert u0 {s}
      · by_cases hqs : q = s
        · rw [hqs]
          exact Set.mem_insert_of_mem u0 rfl
        · exfalso
          exact w1_azim3_p35 hfan hu0E hEs hq
            (hsmin q (by rw [← hEEsoe]; exact hq) hqu)
            (hsmin2 q (by rw [← hEEsoe]; exact hq) hqs) hsne
    have h2le : (EE_p3 v E).ncard ≤ ({u0, s} : Set V3).ncard :=
      Set.ncard_le_ncard hsub2 (Set.finite_insert.mpr (Set.finite_singleton s))
    rw [Set.ncard_insert_of_notMem (a := u0) (s := {s})
        (fun hmem => hsne (show u0 = s from by simpa using hmem).symm)
        (Set.finite_singleton s),
      Set.ncard_singleton] at h2le
    exact h2le

/-- Lower bound: belt disjointness (counting: `darts.card = 2*FF.ncard`
against the `dih2k` orbit-union identity) makes `|EE v E| = 2*t_v` with
`t_v ≥ 1` — every vertex carries a face dart above it. -/
theorem w1TwoLeAux_p35 (h : localFan_p3 V E FF) :
    ∀ u ∈ V, 2 ≤ (EE_p3 u E).ncard := by
  have hnoIso := w1NoIsoAux_p35 h
  obtain ⟨H, hdarts, hedge, hnode, hface, hfan, ⟨x, hx, hFF⟩, hdih⟩ := h
  have hcard := hdih.1
  have horb := hdih.2.1
  have hsub : ⋃₀ E ⊆ V := hfan.1
  intro v hv
  have hEEne : EE_p3 v E ≠ ∅ := hnoIso v hv
  obtain ⟨u0, hu0⟩ : (EE_p3 v E).Nonempty := Set.nonempty_iff_ne_empty.mpr hEEne
  have hu0E : {v, u0} ∈ E := hu0
  have hFFsub : FF ⊆ (↑H.darts : Set (V3 × V3)) := by
    rw [hFF]; exact H.face_subset_darts hx
  have hfinFF : FF.Finite := Set.Finite.subset H.darts.finite_toSet hFFsub
  have hbelt : (↑H.darts : Set (V3 × V3)) = FF ∪ ((⇑H.nodeMap) '' FF) := by
    have := horb x hx
    rwa [← hFF] at this
  have hninj : Function.Injective (⇑H.nodeMap) := Equiv.injective _
  have hcardI : ((⇑H.nodeMap) '' FF).ncard = FF.ncard :=
    Set.InjOn.ncard_image fun a _ b _ hnc => hninj hnc
  have hdisj : FF ∩ ((⇑H.nodeMap) '' FF) = (∅ : Set (V3 × V3)) := by
    have hun := Set.ncard_union_add_ncard_inter FF ((⇑H.nodeMap) '' FF) hfinFF
      (hfinFF.image (⇑H.nodeMap))
    have hcardU : (FF ∪ (⇑H.nodeMap) '' FF).ncard = H.darts.card := by
      rw [← hbelt, Set.ncard_coe_finset]
    rw [hcardU, hcardI] at hun
    have h0 : (FF ∩ (⇑H.nodeMap) '' FF).ncard = 0 := by omega
    rwa [Set.ncard_eq_zero (hfinFF.subset Set.inter_subset_left)] at h0
  -- ncard (darts above v) = ncard (EE v E), and the split Sv = Tv ⊔ nn''Tv
  have hcardSv : ({d : V3 × V3 | d ∈ (↑H.darts : Set (V3 × V3)) ∧ d.1 = v}).ncard
      = (EE_p3 v E).ncard := by
    have hSvimg : {d : V3 × V3 | d ∈ (↑H.darts : Set (V3 × V3)) ∧ d.1 = v}
        = (fun w : V3 => (v, w)) '' (EE_p3 v E) := by
      ext d
      obtain ⟨dv, dw⟩ := d
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨hd, hd1⟩
        have hdart : (dv, dw) ∈ dartsOfHyp_p3 E V := by
          rw [← hdarts]; exact hd
        rcases Set.mem_union _ _ _ |>.mp hdart with hord | hself
        · exact ⟨dw, hd1 ▸ (show ({dv, dw} : Set V3) ∈ E from hord), by rw [hd1]⟩
        · rw [hd1] at hself
          exact absurd hself.2.2 (hnoIso v hv)
      · rintro ⟨w, hw, hwE⟩
        injection hwE with h1 h2
        have hvd : (dv, dw) ∈ (↑H.darts : Set (V3 × V3)) := by
          rw [hdarts, ← h1, ← h2]
          exact Set.mem_union_left _ (show (v, w) ∈ ordPairs_p3 E from hw)
        exact ⟨hvd, h1.symm⟩
    rw [hSvimg]
    exact Set.InjOn.ncard_image fun a _ b _ hnc => by simpa using hnc
  have hsplit : {d : V3 × V3 | d ∈ (↑H.darts : Set (V3 × V3)) ∧ d.1 = v}
      = {d : V3 × V3 | d ∈ FF ∧ d.1 = v}
        ∪ ((⇑H.nodeMap) '' {d : V3 × V3 | d ∈ FF ∧ d.1 = v}) := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hd, hd1⟩
      rcases Set.mem_union _ _ _ |>.mp (hbelt ▸ hd) with hF | hI
      · exact Or.inl ⟨hF, hd1⟩
      · obtain ⟨z, hzF, hzd⟩ := hI
        refine Or.inr ⟨z, ⟨hzF, ?_⟩, hzd⟩
        have hz1 : z.1 = ((⇑H.nodeMap) z).1 := by rw [hnode]; exact (w1_nnFst_p35 z).symm
        rw [hz1, hzd]
        exact hd1
    · rintro (⟨hF, hd1⟩ | ⟨z, ⟨hzF, hz1⟩, hzd⟩)
      · exact ⟨by rw [hbelt]; exact Set.mem_union_left _ hF, hd1⟩
      · refine ⟨?_, ?_⟩
        · rw [← hzd, hbelt]
          exact Set.mem_union_right _ ⟨z, hzF, rfl⟩
        · rw [← hzd, hnode, w1_nnFst_p35 z]
          exact hz1
  have hdisjT : ({d : V3 × V3 | d ∈ FF ∧ d.1 = v}
      ∩ ((⇑H.nodeMap) '' {d : V3 × V3 | d ∈ FF ∧ d.1 = v})) = (∅ : Set (V3 × V3)) := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun d hd => ?_
    obtain ⟨hdT, hdI⟩ := hd
    obtain ⟨z, hzT, hzd⟩ := hdI
    have hmemFF : d ∈ (FF ∩ ((⇑H.nodeMap) '' FF) : Set (V3 × V3)) :=
      ⟨hdT.1, z, hzT.1, hzd⟩
    rw [hdisj] at hmemFF
    exact hmemFF
  have hTvfin : ({d : V3 × V3 | d ∈ FF ∧ d.1 = v}).Finite :=
    hfinFF.subset fun d hd => hd.1
  have hTvI : (((⇑H.nodeMap) '' {d : V3 × V3 | d ∈ FF ∧ d.1 = v}).ncard)
      = ({d : V3 × V3 | d ∈ FF ∧ d.1 = v}).ncard :=
    Set.InjOn.ncard_image fun a _ b _ hnc => hninj hnc
  have hunT := Set.ncard_union_add_ncard_inter
    {d : V3 × V3 | d ∈ FF ∧ d.1 = v}
    (((⇑H.nodeMap) '' {d : V3 × V3 | d ∈ FF ∧ d.1 = v})) hTvfin
    (hTvfin.image (⇑H.nodeMap))
  rw [← hsplit, hcardSv, hdisjT, Set.ncard_empty, hTvI] at hunT
  -- Tv nonempty: the dart (v, u0) is in Tv or in its nn-image
  have hTvne : {d : V3 × V3 | d ∈ FF ∧ d.1 = v}.Nonempty := by
    have hvd : (v, u0) ∈ (↑H.darts : Set (V3 × V3)) := by
      rw [hdarts]
      exact Set.mem_union_left _ (show (v, u0) ∈ ordPairs_p3 E from hu0E)
    have hin : (v, u0) ∈ {d : V3 × V3 | d ∈ FF ∧ d.1 = v}
        ∪ ((⇑H.nodeMap) '' {d : V3 × V3 | d ∈ FF ∧ d.1 = v}) := by
      rw [← hsplit]
      exact ⟨hvd, rfl⟩
    rcases Set.mem_union _ _ _ |>.mp hin with hT | hI
    · exact ⟨(v, u0), hT⟩
    · obtain ⟨z, hzT, _⟩ := hI
      exact ⟨z, hzT⟩
  have hTv1 : 1 ≤ ({d : V3 × V3 | d ∈ FF ∧ d.1 = v}).ncard :=
    (Set.ncard_pos hTvfin).mpr hTvne
  have hfin : (EE_p3 v E).ncard = 2 * ({d : V3 × V3 | d ∈ FF ∧ d.1 = v}).ncard := by
    rw [← hcardSv]; omega
  omega

end W1CoreP35

/-- **GATE-A bridge** — LA3 `localFan_p3` + absence of isolated self-pair
darts gives LA1 `LocalFan`.  Private recast of AzimBridge
`LocalFan.of_localFan_p3` (AzimBridge.lean:740; that file imports LocalAuto2,
which is excluded from the LA35 face).  Component access via plain `.1`/`.2`
projections: a flat-pattern `obtain` here whnf-unfolds the `dih2k_p3` def past
its intended conjunction shape and mis-binds the components. -/
private theorem localFanLA1ofP3_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hp3 : localFan_p3 V E FF) (hno : dartsOfHyp_p3 E V = Fan.dart1OfFan V E) :
    LocalFan V E FF := by
  have hp3keep : localFan_p3 V E FF := hp3
  obtain ⟨H, hdarts, hedge, hnode, hface, hfan, ⟨x, hx, hFF⟩, hdih⟩ := hp3
  have c1 := hdih.1
  have c2 := hdih.2.1
  have c3 := hdih.2.2.1
  have c4 := hdih.2.2.2.1
  have c5 := hdih.2.2.2.2
  -- Fan.hypermapOfFan components in if-form on/off dart1OfFan
  have hme : ∀ d : V3 × V3, (@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan)) d = if d ∈ Fan.dart1OfFan V E then Fan.eFanPair V E d
      else d := by
    intro d
    show (@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan)) d = _
    unfold Fan.hypermapOfFan Kepler.Text.Fan.extendPerm
    simp only [Equiv.ofBijective_apply]
    unfold Kepler.Text.Fan.res
    rw [(Fan.finite_dart1_fan hfan).coe_toFinset]
  have hmn : ∀ d : V3 × V3, (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan)) d = if d ∈ Fan.dart1OfFan V E then Fan.nFanPair 0 V E d
      else d := by
    intro d
    show (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan)) d = _
    unfold Fan.hypermapOfFan Kepler.Text.Fan.extendPerm
    simp only [Equiv.ofBijective_apply]
    unfold Kepler.Text.Fan.res
    rw [(Fan.finite_dart1_fan hfan).coe_toFinset]
  have hmf : ∀ d : V3 × V3, (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan)) d = if d ∈ Fan.dart1OfFan V E then Fan.fFanPair 0 V E d
      else d := by
    intro d
    show (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan)) d = _
    unfold Fan.hypermapOfFan Kepler.Text.Fan.extendPerm
    simp only [Equiv.ofBijective_apply]
    unfold Kepler.Text.Fan.res
    rw [(Fan.finite_dart1_fan hfan).coe_toFinset]
  -- ofHyp components in if-form (definitional)
  have hifE : ∀ d : V3 × V3, eeOfHyp_p3 0 V E d =
      if d ∈ dartsOfHyp_p3 E V then (d.2, d.1) else d := fun _ => rfl
  have hifN : ∀ d : V3 × V3, nnOfHyp_p3 0 V E d =
      if d ∈ dartsOfHyp_p3 E V then (d.1, azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2) else d :=
    fun _ => rfl
  have hifF : ∀ d : V3 × V3, ffOfHyp_p3 0 V E d =
      if d ∈ dartsOfHyp_p3 E V then (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E) 0 d.2 d.1) else d :=
    fun _ => rfl
  -- pointwise bridges (hno kills the self-pair branch)
  have hptE : ∀ d : V3 × V3, ⇑H.edgeMap d =
      ⇑(@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan 0 V E hfan)) d := by
    intro d
    by_cases hd : d ∈ Fan.dart1OfFan V E
    · have hDD : d ∈ dartsOfHyp_p3 E V := by rw [hno]; exact hd
      rw [hedge]
      simp only [hifE d, hme d, if_pos hd, if_pos hDD]
      rfl
    · have hNN : ¬(d ∈ dartsOfHyp_p3 E V) := by rw [hno]; exact hd
      rw [hedge]
      simp only [hifE d, hme d, if_neg hd, if_neg hNN]
  have hptN : ∀ d : V3 × V3, ⇑H.nodeMap d =
      ⇑(@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan 0 V E hfan)) d := by
    intro d
    by_cases hd : d ∈ Fan.dart1OfFan V E
    · have hDD : d ∈ dartsOfHyp_p3 E V := by rw [hno]; exact hd
      rw [hnode]
      rw [hifN d, hmn d]
      simp only [if_pos hd, if_pos hDD,
        AZIM_CYCLE_EQ_SIGMA_FAN hfan
          ((Fan.properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd)]
      rfl
    · have hNN : ¬(d ∈ dartsOfHyp_p3 E V) := by rw [hno]; exact hd
      rw [hnode]
      rw [hifN d, hmn d, if_neg hd, if_neg hNN]
  have hptF : ∀ d : V3 × V3, ⇑H.faceMap d =
      ⇑(@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan 0 V E hfan)) d := by
    intro d
    by_cases hd : d ∈ Fan.dart1OfFan V E
    · have hDD : d ∈ dartsOfHyp_p3 E V := by rw [hno]; exact hd
      have hpE : ({d.2, d.1} : Set V3) ∈ E :=
        Set.pair_comm _ _ ▸ (hd : ({d.1, d.2} : Set V3) ∈ E)
      rw [hface]
      rw [hifF d, hmf d]
      simp only [if_pos hd, if_pos hDD,
        IVS_AZIM_EQ_INVERSE_SIGMA_FAN hfan hpE,
        Fan.inverse_sigma_fan_eq_inverse1 hfan hpE]
      rfl
    · have hNN : ¬(d ∈ dartsOfHyp_p3 E V) := by rw [hno]; exact hd
      rw [hface]
      rw [hifF d, hmf d, if_neg hd, if_neg hNN]
  -- dart Finset agreement
  have hcoeD : ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan) : Set (V3 × V3))) = Fan.dart1OfFan V E := by
    -- pin the [DecidableEq] instance to the instProd form (baked at the
    -- Fan.lean definition site); scoped to this have block only.
    haveI : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
    exact (Fan.finite_dart1_fan hfan).coe_toFinset
  have hDart' : (@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan)) = H.darts :=
    Finset.coe_injective (hcoeD.trans (hno.symm.trans hdarts.symm))
  -- iterate / orbit transport
  have hitF := iterateCongr_p35 hptF
  have hNF : ⇑H.nodeMap =
      ⇑(@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan 0 V E hfan)) :=
    funext hptN
  have horb : ∀ y : V3 × V3, orbitMap (H.faceMap : Equiv.Perm (V3 × V3)) y =
      orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan 0 V E hfan)) y := by
    intro y
    ext z
    simp only [orbitMap, Set.mem_setOf_eq, Equiv.Perm.coe_pow]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, (hitF n y).symm ▸ hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, hitF n y ▸ hn⟩
  refine ⟨hfan, x, ?_, ?_, ?_, ?_⟩
  · rw [hDart']
    exact hx
  · rw [hFF]
    ext z
    simp only [Hypermap.face, orbitMap, Set.mem_setOf_eq, Equiv.Perm.coe_pow]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, (hitF n x).symm ▸ hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, hitF n x ▸ hn⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hDart']
      exact c1
    · intro dmem hdmem
      have hd2 : dmem ∈ (↑H.darts : Set (V3 × V3)) := by
        have h3 : dmem ∈ (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
          (Fan.hypermapOfFan 0 V E hfan)) : Set (V3 × V3)) := Finset.mem_coe.mpr hdmem
        rwa [hDart'] at h3
      rw [hDart', c2 dmem hd2,
        show H.face dmem = orbitMap (H.faceMap : Equiv.Perm (V3 × V3)) dmem from rfl,
        ← horb dmem, ← hNF]
    · refine ⟨?_, ?_⟩
      · intro i hi0 hik h1
        have hEq : (H.faceMap : V3 × V3 → V3 × V3)^[i] = id := by
          funext y
          rw [hitF i y, ← Equiv.Perm.coe_pow, h1]
          rfl
        exact c3.1 i hi0 hik hEq
      · refine Equiv.Perm.ext fun y => ?_
        rw [Equiv.Perm.coe_pow, ← hitF (FF.ncard) y, c3.2]
        rfl
    · refine ⟨?_, ?_⟩
      · intro i hi0 hik h1
        have hEq : (H.edgeMap : V3 × V3 → V3 × V3)^[i] = id := by
          funext y
          rw [iterateCongr_p35 hptE i y, ← Equiv.Perm.coe_pow, h1]
          rfl
        exact c4.1 i hi0 hik hEq
      · refine Equiv.Perm.ext fun y => ?_
        rw [Equiv.Perm.coe_pow, ← iterateCongr_p35 hptE (2 : ℕ) y, c4.2]
        rfl
    · refine ⟨?_, ?_⟩
      · intro i hi0 hik h1
        have hEq : (H.nodeMap : V3 × V3 → V3 × V3)^[i] = id := by
          funext y
          rw [iterateCongr_p35 hptN i y, ← Equiv.Perm.coe_pow, h1]
          rfl
        exact c5.1 i hi0 hik hEq
      · refine Equiv.Perm.ext fun y => ?_
        rw [Equiv.Perm.coe_pow, ← iterateCongr_p35 hptN (2 : ℕ) y, c5.2]
        rfl
  · -- α2 conjunct: 2-正则（核心引理块副本，AzimBridge.lean:909）
    intro u hu
    exact localFanLA3TwoNbr_p35 hp3keep u hu

/-- **GATE-A, slice-face corollary** — the HAFL chapter lands the slice face
as LA3 `localFan_p3`; whenever the slice darts are true darts (distinct
endpoints — the no-degeneracy conjunct `faceCycleParam_p35 … 1` of the W3b2
interface, supplied by the slicing kit at the W4 assembly) the no-iso
identification upgrades it to the LA1 `LocalFan` carrier consumed by
`COVEX_OF_LOFA_HALF_CIRCLE_p35`. -/
theorem localFanLA1ofP3Slice_p35 {V : Set V3} {E' : Set (Set V3)} {fv : Set (V3 × V3)}
    (hp3 : localFan_p3 (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
    (hnd : ∀ p ∈ fv, p.1 ≠ p.2) :
    LocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv := by
  refine localFanLA1ofP3_p35 hp3 (dartsOfHypEqDart1_p35 ?_)
  intro v hv
  obtain ⟨-, w, hw⟩ := hv
  have hsub := LOCAL_FAN_IMP_FF_SUBSET_DARTS hp3
  have hmem : (v, w) ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv) := hsub hw
  have hne : v ≠ w := hnd (v, w) hw
  simp only [dartsOfHyp_p3, ordPairs_p3, Set.mem_union, Set.mem_setOf_eq] at hmem
  rcases hmem with h | h
  · exact ⟨w, h⟩
  · exact absurd h.1 hne

/-! ## EJRCFJD chain W3b-c — the `COVEX_OF_LOFA_HALF_CIRCLE` chapter
(lane ejrcfjd-covex-w1, 2026-10-28)

HOL `COVEX_OF_LOFA_HALF_CIRCLE` (local_lemmas1.hl:3973, 677 ln) upgrades the
slice face from `local_fan` (the W3b/W4a `HAFL` chapter, closed above) to
`convex_local_fan`: the `azim_in_fan ≤ π` conjunct plus the closed-sector
containment `v_prime ⊆ wedge_in_fan_ge` at every slice dart.  The HOL proof
consists of (i) orbit bookkeeping — `EE w fv = {v, ivs_rho_node1 FF w}`, the
orbit form of `v_prime V fv`, the slice-face `rho_node1`/`ivs_rho_node1`
determinations (`DETERM_RHO_NODE`/`IVS_RHO_NODE1_DETE`,
`AZIM_CYCLE_TWO_POINT_SET`) — and (ii) the geometric core: two applications
of `MONO_AZIM_AS_BTA_I` (local_lemmas.hl:6448, 480 ln of trigonometry over
`NEXT_PRO_IMP_ALLS_STRICT`, ll:6275) at the slicing endpoints `w` and `v`,
which sandwich every carrier orbit point into the closed azimuth sector of
its slice dart.

On the LA35 face the bookkeeping half is already discharged by the W3b2
interface: `faceCycleParam_p35` conjunct 3 gives the two-element slice
neighbour set at every node (`azimCycle_pairEE_p35`/`sigmaFan_two_p35`
resolve both cycle maps to the transposition), and the orbit form of the
face is `SLICE_DARTS_EQ_p35`.  What remains is exactly the azimuth
sandwich — stated as `covexSandwich_p35` (GATE-B: per-dart closed sector
`azim 0 p.1 p.2 z ≤ azim 0 p.1 p.2 c ≤ π` over the slice vertices; HOL
discharge = the two `MONO_AZIM_AS_BTA_I` applications) — and the LA1-side
`LocalFan` carrier (GATE-A: the HAFL chapter lands as `localFan_p3`; the
bridge to `Kepler.Text.LocalFan`'s `hypermapOfFan` surface is wired by the
W2 surface kit but not yet assembled).  `NEXT_PRO_IMP_ALLS_STRICT_p35` and
the `MONO_AZIM_AS_BTA_I_p35` calibrated skeleton are closed here, so GATE-B
reduces to the single-step trig (HOL ll:6457-6927). -/

/-- HOL `NEXT_PRO_IMP_ALLS_STRICT` (local_lemmas.hl:6275): a step-monotone
chain on a preorder window is pairwise monotone (transitivity induction;
the full extent of the proof's logical content). -/
theorem NEXT_PRO_IMP_ALLS_STRICT_p35 {β : Type*} [Preorder β] {k : ℕ} {f : ℕ → β}
    (hstep : ∀ i, i + 1 < k → f i ≤ f (i + 1)) {i j : ℕ} (hij : i < j) (hjk : j < k) :
    f i ≤ f j := by
  have key : ∀ d i, i + d < k → f i ≤ f (i + d) := by
    intro d
    induction d with
    | zero => exact fun _ _ => le_refl _
    | succ n ihn =>
        intro i hik
        have h1 : f i ≤ f (i + 1) := hstep i (by omega)
        have h2 : f (i + 1) ≤ f (i + 1 + n) := ihn (i + 1) (by omega)
        rw [show i + (n + 1) = i + 1 + n from by omega]
        exact h1.trans h2
  have hji : i ≤ j := le_of_lt hij
  have hd : i + (j - i) = j := Nat.add_sub_cancel' hji
  rw [← hd]
  exact key (j - i) i (by rw [hd]; exact hjk)

/-- HOL `MONO_AZIM_AS_BTA_I` (local_lemmas.hl:6448) in calibrated form: the
orbit-window monotonicity `bta i ≤ bta j` (`i < j < CARD V`) from the
per-step azimuth inequality.  The HOL residue — the single-step trig at the
convex local fan (`azim 0 v0 (vv 1) (vv i) ≤ azim 0 v0 (vv 1) (vv (i+1))`,
ll:6457-6927) — is the GATE-B deep water of the COVEX chapter. -/
theorem MONO_AZIM_AS_BTA_I_p35 (k : ℕ) {v0 : V3} (ρ : ℕ → V3)
    (hstep : ∀ i, i + 1 < k → azim 0 v0 (ρ 1) (ρ i) ≤ azim 0 v0 (ρ 1) (ρ (i + 1)))
    {i j : ℕ} (hij : i < j) (hjk : j < k) :
    azim 0 v0 (ρ 1) (ρ i) ≤ azim 0 v0 (ρ 1) (ρ j) :=
  NEXT_PRO_IMP_ALLS_STRICT_p35 hstep hij hjk

/-- Two-element neighbour set: `azimInFan` at the dart is the azimuth over
the transposition partner (the slice-dart concretizer; the `sigmaFan`
two-point swap `sigmaFan_two_p35` localized to the `azimInFan` unfolding). -/
theorem azimInFan_two_p35 {E : Set (Set V3)} {p : V3 × V3} {b c : V3}
    (hEE : EE_p3 p.1 E = ({b, c} : Set V3)) (hbc : b ≠ c) (hb : p.2 = b) :
    azimInFan p E = azim 0 p.1 p.2 c := by
  have hEq : ee p.1 E = ({b, c} : Set V3) := by
    rw [show (ee p.1 E : Set V3) = EE_p3 p.1 E from rfl]
    exact hEE
  have hnc : 1 < (ee p.1 E).ncard := by
    rw [hEq, show ({b, c} : Set V3) = insert b ({c} : Set V3) from rfl,
      Set.ncard_insert_of_notMem (show (b : V3) ∉ ({c} : Set V3) from by simp [hbc])]
    norm_num
  rw [azimInFan, if_pos hnc, hb]
  exact congrArg (azim 0 p.1 b)
    ((sigmaFan_two_p35 (V := Set.univ) (x := 0) (Set.subset_univ _) hEE hbc).1)

/-- Two-element neighbour set: `wedgeInFanGe` at the dart is the closed
geometric wedge over the dart and the transposition partner (twin of
`azimInFan_two_p35` at the `wedgeInFanGe` unfolding). -/
theorem wedgeInFanGe_two_p35 {E : Set (Set V3)} {p : V3 × V3} {b c : V3}
    (hEE : EE_p3 p.1 E = ({b, c} : Set V3)) (hbc : b ≠ c) (hb : p.2 = b) :
    wedgeInFanGe p E = wedgeGe 0 p.1 p.2 c := by
  have hEq : ee p.1 E = ({b, c} : Set V3) := by
    rw [show (ee p.1 E : Set V3) = EE_p3 p.1 E from rfl]
    exact hEE
  have hnc : 1 < (ee p.1 E).ncard := by
    rw [hEq, show ({b, c} : Set V3) = insert b ({c} : Set V3) from rfl,
      Set.ncard_insert_of_notMem (show (b : V3) ∉ ({c} : Set V3) from by simp [hbc])]
    norm_num
  rw [wedgeInFanGe, if_pos hnc, hb]
  exact congrArg (wedgeGe 0 p.1 b)
    ((sigmaFan_two_p35 (V := Set.univ) (x := 0) (Set.subset_univ _) hEE hbc).1)

/-- **The calibrated GATE-B residue of the COVEX chapter**: at every slice
face dart `p = (p.1, p.2)` the slice neighbour set of the tail is the
two-element set `{p.2, c}` (`c` the transposition partner, distinct from the
dart head), and every slice vertex sits in the closed azimuth sector
`0 ≤ azim 0 p.1 p.2 z ≤ azim 0 p.1 p.2 c ≤ π`.  HOL discharges this at the
slicing wave by the two `MONO_AZIM_AS_BTA_I` applications (interior orbit
darts at `w`/`v`) plus the original fan's convexity at the diagonal darts. -/
def covexSandwich_p35 (V : Set V3) (E' : Set (Set V3)) (fv : Set (V3 × V3)) :
    Prop :=
  ∀ p ∈ fv, ∃ c : V3, c ≠ p.2 ∧
    EE_p3 p.1 (ePrime_p3 E' fv) = ({p.2, c} : Set V3) ∧
    azim 0 p.1 p.2 c ≤ Real.pi ∧
    ∀ z ∈ vPrime_p3 V fv, 0 ≤ azim 0 p.1 p.2 z ∧ azim 0 p.1 p.2 z ≤ azim 0 p.1 p.2 c

/-- **EJRCFJD chain W3b-c (main)** — HOL `COVEX_OF_LOFA_HALF_CIRCLE`
(local_lemmas1.hl:3973) in calibrated conditional form: the slice face of a
half-circle slicing is a **convex** local fan as soon as the slice carries
the LA1 `LocalFan` structure (GATE-A: the HAFL chapter's `localFan_p3`
bridge) and the azimuth sandwich (GATE-B: `covexSandwich_p35`, the
`MONO_AZIM_AS_BTA_I` residue).  Both conjuncts of `ConvexLocalFan` beyond
the carrier close here from the two-element slice-neighbour resolution:
`azimInFan_two_p35` collapses the `azim_in_fan ≤ π` conjunct onto the
sandwich bound, `wedgeInFanGe_two_p35` collapses the `v_prime ⊆
wedge_in_fan_ge` conjunct onto the sandwich sector. -/
theorem COVEX_OF_LOFA_HALF_CIRCLE_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)}
    (hlf : LocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
    (hsand : covexSandwich_p35 V E' fv) :
    ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv := by
  refine ⟨hlf, ?_⟩
  intro p hp
  obtain ⟨c, hcp, hEE, hpi, hs⟩ := hsand p hp
  have hbc : p.2 ≠ c := fun hh => hcp hh.symm
  constructor
  · rw [azimInFan_two_p35 hEE hbc rfl]
    exact hpi
  · intro z hz
    rw [wedgeInFanGe_two_p35 hEE hbc rfl]
    simp only [wedgeGe, Set.mem_setOf_eq]
    exact hs z hz

/-- **EJRCFJD chain W3b-c** — HOL `COVEX_OF_LOFA_HALF_CIRCLE2`
(local_lemmas1.hl:4650, 21 ln): both half faces of the slicing are convex
local fans — two `COVEX_OF_LOFA_HALF_CIRCLE_p35` assemblies (the symmetric
`INSERT_COMM` step of the HOL original is carried by the caller's `fw`
data). -/
theorem COVEX_OF_LOFA_HALF_CIRCLE2_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv fw : Set (V3 × V3)}
    (hlfv : LocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
    (hsandv : covexSandwich_p35 V E' fv)
    (hlfw : LocalFan (vPrime_p3 V fw) (ePrime_p3 E' fw) fw)
    (hsandw : covexSandwich_p35 V E' fw) :
    ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv ∧
      ConvexLocalFan (vPrime_p3 V fw) (ePrime_p3 E' fw) fw :=
  ⟨COVEX_OF_LOFA_HALF_CIRCLE_p35 hlfv hsandv,
    COVEX_OF_LOFA_HALF_CIRCLE_p35 hlfw hsandw⟩

/-- **GATE-B, EE component** — under the W3b2 face-cycle parametrization the
two-element slice neighbour set of `covexSandwich_p35` at a face dart is
free: `param_nnForm_p35` gives the two-element `EE` at the tail (`{a, c}`
with `(a, p.1) ∈ fv`, `(p.1, c) ∈ fv`), and the dart head `p.2` sits in that
set by `sliceEE_char_p35` (it is a face out-neighbour of `p.1`), so the
transposition partner is whichever of `a`/`c` differs from `p.2`. -/
theorem sandwichEEOfParam_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)}
    (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
    (hfin : fv.Finite) {p : V3 × V3} (hp : p ∈ fv) :
    ∃ c : V3, c ≠ p.2 ∧ EE_p3 p.1 (ePrime_p3 E' fv) = ({p.2, c} : Set V3) := by
  obtain ⟨a, c, hac, -, -, hEE⟩ :=
    param_nnForm_p35 hsub hparam hfin (param_dart_slice_p35 hparam hp)
  have hp2mem : (p.2 : V3) ∈ EE_p3 p.1 (ePrime_p3 E' fv) := by
    rw [sliceEE_char_p35 hsub hparam.1 p.1]
    exact Or.inl hp
  rw [hEE, Set.mem_insert_iff, Set.mem_singleton_iff] at hp2mem
  rcases hp2mem with hh | hh
  · refine ⟨c, ?_, by rw [hEE, hh]⟩
    intro hcon
    rw [hh] at hcon
    exact hac hcon.symm
  · refine ⟨a, ?_, by rw [hEE, hh, pairSwap_p35 a c]⟩
    intro hcon
    rw [hh] at hcon
    exact hac hcon

/-- **GATE-B, calibrated core** — the honest `MONO_AZIM_AS_BTA_I` residue of
the COVEX chapter, reduced to the pure azimuth inequalities: at every slice
face dart the partner in the two-element slice neighbour set carries the
closed sector `azim 0 p.1 p.2 c ≤ π` and every slice vertex lands in it.
Together with `sandwichEEOfParam_p35` this upgrades the W3b2
parametrization interface to the full `covexSandwich_p35` — the COVEX
chapter's remaining geometric input, all of it consumed by the two
`MONO_AZIM_AS_BTA_I` applications of the HOL original
(local_lemmas1.hl:4261/:4505). -/
theorem covexSandwichOfCore_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)}
    (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
    (hfin : fv.Finite)
    (hcore : ∀ p ∈ fv, ∃ c : V3, c ≠ p.2 ∧
      c ∈ EE_p3 p.1 (ePrime_p3 E' fv) ∧
      azim 0 p.1 p.2 c ≤ Real.pi ∧
      ∀ z ∈ vPrime_p3 V fv, 0 ≤ azim 0 p.1 p.2 z ∧
        azim 0 p.1 p.2 z ≤ azim 0 p.1 p.2 c) :
    covexSandwich_p35 V E' fv := by
  intro p hp
  obtain ⟨c, hcp, hcm, hpi, hs⟩ := hcore p hp
  obtain ⟨c', hcp', hEE⟩ := sandwichEEOfParam_p35 hsub hparam hfin hp
  rw [hEE] at hcm
  have hcc : c = c' := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcm
    rcases hcm with h | h
    · exact absurd h hcp
    · exact h
  refine ⟨c', hcp', hEE, ?_, ?_⟩
  · rw [← hcc]; exact hpi
  · intro z hz
    rw [hcc] at hs
    exact hs z hz

/-- **COVEX chapter, GATE-A half closed** — the conditional COVEX piece
reduced to the GATE-B sandwich alone: the HAFL landing shape (`localFan_p3`
over the slice carriers) upgrades to the LA1 `LocalFan` carrier by the GATE-A
bridge above (true slice darts kill the isolated self-pair branch), so the
COVEX chapter now consumes exactly one geometric hypothesis beyond the slice
data — `covexSandwich_p35`, the `MONO_AZIM_AS_BTA_I` trig residue
(local_lemmas.hl:6457-6927, not on the LA35 import face). -/
theorem COVEX_OF_HAFL_p35 {V : Set V3} {E' : Set (Set V3)} {fv : Set (V3 × V3)}
    (hp3 : localFan_p3 (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
    (hnd : ∀ p ∈ fv, p.1 ≠ p.2)
    (hsand : covexSandwich_p35 V E' fv) :
    ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv :=
  COVEX_OF_LOFA_HALF_CIRCLE_p35 (localFanLA1ofP3Slice_p35 hp3 hnd) hsand

/-- **GATE-B, interior-dart half (closed)** — at a slice dart whose tail keeps
its two-element neighbour set in the carrier (`EE_p3 p.1 E = {p.2, c}`: the
diagonal does not touch the tail, so the augmented and slice neighbour sets
coincide), the closed sector of the ORIGINAL convex local fan collapses onto
the sandwich at that dart: the `azim ≤ π` bound via the two-point
`azimInFan` resolution, the sector containment `∀ z ∈ V` via the two-point
`wedgeInFanGe` resolution, the nonnegativity via `azim_nonneg`.  This
discharges the HOL original's interior-dart bookkeeping (local_lemmas1.hl
COVEX chapter: every non-diagonal slice dart takes its sandwich straight from
the `convex_local_fan (V,E,FF)` first hypothesis); only the two diagonal
darts (tails at the slicing endpoints) consume the `MONO_AZIM_AS_BTA_I`
trig — the GATE-B deep water. -/
theorem sandwichTwoOfConvex_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {p : V3 × V3} {c : V3}
    (hconv : ConvexLocalFan V E FF) (hp : p ∈ FF)
    (hEE : EE_p3 p.1 E = ({p.2, c} : Set V3)) (hcb : c ≠ p.2) :
    azim 0 p.1 p.2 c ≤ Real.pi ∧
    ∀ z ∈ V, 0 ≤ azim 0 p.1 p.2 z ∧ azim 0 p.1 p.2 z ≤ azim 0 p.1 p.2 c := by
  have hconj := hconv.2 p hp
  have hpi : azimInFan p E ≤ Real.pi := hconj.1
  have hV : V ⊆ wedgeInFanGe p E := hconj.2
  refine ⟨?_, fun z hz => ⟨azim_nonneg 0 p.1 p.2 z, ?_⟩⟩
  · rw [azimInFan_two_p35 hEE (Ne.symm hcb) rfl] at hpi
    exact hpi
  · have hzW : z ∈ wedgeInFanGe p E := hV hz
    rw [wedgeInFanGe_two_p35 hEE (Ne.symm hcb) rfl] at hzW
    simp only [wedgeGe, Set.mem_setOf_eq] at hzW
    exact hzW.2

/-! ## GATE-B MONO_AZIM 单步三角（lane `ejrcfjd-monotrig-w1`, 2026-10-28）

HOL `MONO_AZIM_AS_BTA_I`（local_lemmas.hl:6448）把窗口单调性归到凸局扇轨道
相邻点的单步不等式 `azim 0 v0 (ρ 1) (ρ i) ≤ azim 0 v0 (ρ 1) (ρ (i+1))`
（本体 ll:6457-6927，480 行）。HOL 单步走 Trigonometry2 正交标架组
（`trig_th`/`NOT_EQ_IMP_EXISTS_BASIC`/`R_POS_SIN_COS_IDENT`/
`SIN_COS_IDEN_IFF_DIFFER_PERS`/`SIN_COS_PERIODIC_IN_WHOLE`），并以
KCHMAMG（ll:3197）平面化 + `circular` 路线杀掉方位回卷角点
`(va, vb) = (π, 0)`。LA35 面上 sin/cos 标架组整体由 import 面
`JBDNJJB` 方位-正弦桥（Planarity.lean:2702：`sin (azim 0 u v w) =
t * ((u × v) ⬝ w)`，`t > 0`）替换，单步三角坍缩为：
(i) `azimAddTriple_p35` 假定窗口内的加法；(ii) 两次 `pmCrossGeAll_p35`
半空间实例（对角 dart 楔含 v0 的 `≤ π` 半支 + 循环置换反向）；(iii)
`JBDNJJB` 零传递。活下来的即下方诚实的三角核心——回卷角点被隔离为
显式析取支：**该析取支的扇论排除（轨道无两点落入 (0, v0) 轴的同一方
位类：HOL KCHMAMG 领地）本波不开，即 GATE-B 的精确残差**（同族于栈上
_named_ root `pmPlaneCrowding_p35` 的 C1/C4 角点）。-/

/-- **GATE-B 三角核心（MONO_AZIM 单步，回卷隔离）** — 参考射线 `b`、扇轴
`(0, u)`：若 `x` 的方位不超过 `y` 的方位则左支；否则 `azimAddTriple_p35`
在假定窗口内加出步差 `δ = azim 0 u y x ∈ (0, π]`，`JBDNJJB` 给
`sin δ = t * ((u × y) ⬝ x)`（`t > 0`），对角楔 `x → y` 对 `u` 的 `≤ π`
半支经 `pmCrossGeAll_p35` 与循环置换反号夹出 `(u × y) ⬝ x = 0`，故
`sin δ = 0`、`δ = π`，即 `(va, vb) = (π, 0)`。HOL 原路在这一点进入
KCHMAMG 平面化（ll:6790-6927）导出矛盾；此处如实保留为析取支。 -/
theorem monoStepCore_p35 {u b x y : V3} (hu0 : u ≠ 0)
    (hb : ¬ Collinear3 0 u b) (hx : ¬ Collinear3 0 u x)
    (hy : ¬ Collinear3 0 u y) (hx0 : x ≠ 0) (hncxy : ¬ Collinear3 0 x y)
    (hvapi : azim 0 u b x ≤ Real.pi)
    (hdart0 : 0 ≤ azim 0 x y u) (hdartpi : azim 0 x y u ≤ Real.pi)
    (hvb0 : 0 ≤ azim 0 u b y) :
    azim 0 u b x ≤ azim 0 u b y ∨
      (azim 0 u b x = Real.pi ∧ azim 0 u b y = 0) := by
  rcases lt_or_ge (azim 0 u b y) (azim 0 u b x) with hlt | hle
  · right
    have hadd : azim 0 u b x = azim 0 u b y + azim 0 u y x :=
      azimAddTriple_p35 (x := (0 : V3)) (v := u) (u := b) (w1 := y) (w2 := x)
        hu0 hb hy hx hlt.le
    have hδpos : 0 < azim 0 u y x := by linarith
    have hδpi : azim 0 u y x ≤ Real.pi := by linarith
    -- JBDNJJB 桥：sin δ = t * ((u × y) ⬝ x)，t > 0
    obtain ⟨t, ht, hsin⟩ := JBDNJJB (u := u) (v := y) (w := x) hy hx
    -- 对角楔半空间（pmCrossGeAll 于 dart (x, y) 对 u）
    have hd := pmCrossGeAll_p35 (y := x) (z := y) (x := u) hx0 hncxy hdart0 hdartpi
    -- 循环置换 + 反交换：(u × y) ⬝ x = -((x × y) ⬝ u)
    have hcyc : (crossProduct (u : Fin 3 → ℝ) (y : Fin 3 → ℝ)) ⬝ᵥ (x : Fin 3 → ℝ)
        = -((crossProduct (x : Fin 3 → ℝ) (y : Fin 3 → ℝ)) ⬝ᵥ (u : Fin 3 → ℝ)) := by
      rw [pmTripleCyc_p35, ← cross_anticomm (x : Fin 3 → ℝ) (y : Fin 3 → ℝ),
        dotProduct_comm, dotProduct_neg, dotProduct_comm]
    have hTge : (0:ℝ) ≤ (crossProduct (u : Fin 3 → ℝ) (y : Fin 3 → ℝ)) ⬝ᵥ (x : Fin 3 → ℝ) := by
      by_contra hneg
      push_neg at hneg
      have hsp : (0:ℝ) ≤ Real.sin (azim 0 u y x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hδpos.le hδpi
      rw [hsin] at hsp
      have hprod : t * ((crossProduct (u : Fin 3 → ℝ) (y : Fin 3 → ℝ)) ⬝ᵥ (x : Fin 3 → ℝ)) < 0 :=
        mul_neg_of_pos_of_neg ht hneg
      linarith
    have hT0 : (crossProduct (u : Fin 3 → ℝ) (y : Fin 3 → ℝ)) ⬝ᵥ (x : Fin 3 → ℝ) = 0 :=
      le_antisymm (by rw [hcyc]; linarith) hTge
    have hsin0 : Real.sin (azim 0 u y x) = 0 := by
      rw [hsin, hT0]; ring
    have hδeq : azim 0 u y x = Real.pi := by
      rcases eq_or_lt_of_le hδpi with h | hlt2
      · exact h
      · exact absurd (Real.sin_pos_of_pos_of_lt_pi hδpos hlt2)
          (by rw [hsin0]; simp)
    have hvaeq : azim 0 u b x = Real.pi := by
      rw [hadd, hδeq]; linarith
    have hsub : azim 0 u b y = azim 0 u b x - azim 0 u y x := by linarith
    rw [hsub, hvaeq, hδeq]
    simp
  · exact Or.inl hle

/-- **MONO_AZIM 单步（轨道标定形）** — HOL `MONO_AZIM_AS_BTA_I` 的 `hstep`
生成器：凸局扇轨道数据（顶点/对角非共线、参考楔 `≤ π` 界、对角楔界）
前置下，逐相邻对给出「单调 或 回卷角点」析取。`ρ 0 = v0` 时 `i = 0`
平凡（`azim 0 v0 b v0 = 0`）。 -/
theorem monoStepOrbit_p35 (k : ℕ) {v0 b : V3} (ρ : ℕ → V3)
    (hr0 : ρ 0 = v0) (hv0 : v0 ≠ 0) (hb : ¬ Collinear3 0 v0 b)
    (hvx : ∀ i, 0 < i → i < k → ¬ Collinear3 0 v0 (ρ i))
    (hvx0 : ∀ i, 0 < i → i < k → ρ i ≠ 0)
    (hbnds : ∀ i, 0 < i → i < k → 0 ≤ azim 0 v0 b (ρ i) ∧
      azim 0 v0 b (ρ i) ≤ Real.pi)
    (hdart : ∀ i, i + 1 < k → ¬ Collinear3 0 (ρ i) (ρ (i + 1)) ∧
      0 ≤ azim 0 (ρ i) (ρ (i + 1)) v0 ∧
      azim 0 (ρ i) (ρ (i + 1)) v0 ≤ Real.pi) (i : ℕ) (hik : i + 1 < k) :
    azim 0 v0 b (ρ i) ≤ azim 0 v0 b (ρ (i + 1)) ∨
      (azim 0 v0 b (ρ i) = Real.pi ∧ azim 0 v0 b (ρ (i + 1)) = 0) := by
  rcases Nat.lt_or_ge i 1 with hi0 | hi1
  · have hi : i = 0 := Nat.lt_one_iff.mp hi0
    left
    rw [hi, hr0, azimAxis_p35 (collinear3_pair_right (v0 := (0 : V3))
      (v1 := v0) (x := v0) rfl)]
    exact azim_nonneg 0 v0 b _
  · exact monoStepCore_p35 (u := v0) (b := b) (x := ρ i) (y := ρ (i + 1))
      hv0 hb (hvx i hi1 (lt_of_le_of_lt (Nat.le_succ i) hik))
      (hvx (i + 1) (Nat.succ_pos i) hik) (hvx0 i hi1 (lt_of_le_of_lt (Nat.le_succ i) hik))
      (hdart i hik).1 (hbnds i hi1 (lt_of_le_of_lt (Nat.le_succ i) hik)).2
      (hdart i hik).2.1 (hdart i hik).2.2 (hbnds (i + 1) (Nat.succ_pos i) hik).1

/-- **MONO_AZIM 窗口单调（无回卷假设下闭）** — 栈上
`MONO_AZIM_AS_BTA_I_p35` 窗口骨架 + 上件单步（回卷支被 `hnowrap`
排除后的 `Or.resolve_right`）。GATE-B 对角 dart 夹板的最终扇论输入
即 `hnowrap`：相邻轨道点方位不落 `(π, 0)` 角点（等价地：无第二轨道点
与 `ρ 1` 同方位类——HOL KCHMAMG ll:3197 支配的残余）。 -/
theorem monoWindowNowrap_p35 (k : ℕ) {v0 b : V3} (ρ : ℕ → V3)
    (hr0 : ρ 0 = v0) (hv0 : v0 ≠ 0) (hb : ¬ Collinear3 0 v0 b)
    (hvx : ∀ i, 0 < i → i < k → ¬ Collinear3 0 v0 (ρ i))
    (hvx0 : ∀ i, 0 < i → i < k → ρ i ≠ 0)
    (hbnds : ∀ i, 0 < i → i < k → 0 ≤ azim 0 v0 b (ρ i) ∧
      azim 0 v0 b (ρ i) ≤ Real.pi)
    (hdart : ∀ i, i + 1 < k → ¬ Collinear3 0 (ρ i) (ρ (i + 1)) ∧
      0 ≤ azim 0 (ρ i) (ρ (i + 1)) v0 ∧
      azim 0 (ρ i) (ρ (i + 1)) v0 ≤ Real.pi)
    (hnowrap : ∀ i, i + 1 < k →
      ¬(azim 0 v0 b (ρ i) = Real.pi ∧ azim 0 v0 b (ρ (i + 1)) = 0))
    {i j : ℕ} (hij : i < j) (hjk : j < k) :
    azim 0 v0 b (ρ i) ≤ azim 0 v0 b (ρ j) := by
  have hstep : ∀ m, m + 1 < k → azim 0 v0 b (ρ m) ≤ azim 0 v0 b (ρ (m + 1)) := by
    intro m hm
    rcases monoStepOrbit_p35 k ρ hr0 hv0 hb hvx hvx0 hbnds hdart m hm with h | h
    · exact h
    · exact absurd h (hnowrap m hm)
  -- 窗口归纳（NEXT_PRO_IMP_ALLS_STRICT 骨架的泛射线内联；b 与 ρ 1 的
  -- 高阶合一在 term-mode 会卡 whnf，故不走 MONO_AZIM_AS_BTA_I_p35 装配）
  have key : ∀ d m, m + d < k → azim 0 v0 b (ρ m) ≤ azim 0 v0 b (ρ (m + d)) := by
    intro d
    induction d with
    | zero => exact fun _ _ => le_refl _
    | succ n ihn =>
        intro m hmk
        have h1 := hstep m (by omega)
        have h2 := ihn (m + 1) (by omega)
        rw [show m + (n + 1) = m + 1 + n from by omega]
        exact h1.trans h2
  have hji : i ≤ j := le_of_lt hij
  have hd : i + (j - i) = j := Nat.add_sub_cancel' hji
  rw [← hd]
  exact key (j - i) i (by rw [hd]; exact hjk)

/-- **回卷支锐化（W4 排除输入，C1 角点形态）** — `monoStepCore_p35` 右支的
`azim 0 u b y = 0` 半支把点 `y` 渲染进参考射线 `b` 自 `(0, u)` 轴线的
**开**锥：`y = s • u + t • b` 且 `0 < t`（`affGt_pair_iff` 的严格系数）。
与对偶半支 `azim 0 u b x = π`（HOL `AZIM_EQ_PI_ALT` 形态：`x` 落 `b`
反向开半平面）合取，回卷角点 = 「两相邻轨道点同落 (0, u, b) 平面且分居
轴线两侧」——正是 KCHMAMG 平面化（local_lemmas.hl:3197）消费的输入形态。 -/
theorem monoStepRender0_p35 {u b y : V3} (hu0 : u ≠ 0) (hb0 : b ≠ 0)
    (hbu : b ≠ u) (hb : ¬ Collinear3 0 u b) (hy : ¬ Collinear3 0 u y)
    (h : azim 0 u b y = 0) :
    ∃ s t : ℝ, y - 0 = s • (u - 0) + t • (b - 0) ∧ 0 < t := by
  by_cases hcol : Collinear3 0 u y
  · exact absurd hcol hy
  · obtain ⟨c, hc, s, hs⟩ :=
      (affGt_pair_iff (v0 := (0 : V3)) (v1 := u) (x := b) (y := y)
        (Ne.symm hu0) hb0 hbu).mp
      ((azim_eq_zero_iff_alt (v0 := (0 : V3)) (v1 := u) (w := b) (x := y)
        hb hcol).mp h)
    exact ⟨s, c, by rw [hs]; module, hc⟩

end Kepler.Text
