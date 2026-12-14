/-
Kepler.Text.Local.LA35.SliceHypermap — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.KchmamgAsm

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## EJRCFJD chain W3b — the slicing fan II wave (scout §4 W3b)

HOL `HAFL_CIRCLE_FORM_LOCAL_FAN` (local_lemmas1.hl:3077) concludes
`local_fan (v_prime V fv, e_prime (E ∪ {{v,w}}) fv, fv)` for the slice face
`fv = face (hypermap (HYP (vec 0, V, E ∪ {{v,w}}))) (v, rho_node1 FF v)`.
Its proof scaffolds three chapters:

1. the sliced vertex/edge sets still carry a FAN
   (`Wrgcvdr_cizmrrh.IMP_FAN_V_PRIME_E_PRIME`, WRGCVDR.hl:2780 — pure
   face-orbit bookkeeping, no geometry);
2. the half-circle orbit parametrization of the slice face
   (`fv = {(w,v)} ∪ {(ITER n (rho_node1 FF) v, ITER (n+1) (rho_node1 FF) v) |
   ∀ m < n+1, ITER m (rho_node1 FF) v ≠ w}` — the genuinely geometric deep
   water, whose localized inputs are the two diagonal-crossing steps
   `FACE_MAP_*_p35` landed in W3a);
3. the `dih2k` transfer to the sliced carrier
   (`Lvducxu.LOCALIZE_PRESERVE_FACE` + the order bookkeeping).

This wave lands chapter 1 closed (`FAN_V_PRIME_E_PRIME_p35`, over the W3a
orbit kit: the second-end supply `(b,c) ∈ fv` for a face dart `(a,b)` is the
`ff`-orbit step `fvStep_p35`, no two-regularity needed), the carrier
destructor kit, the slice-face cardinality step, and the conditional
assemblies `HAFL_RED_p35` / `HAFL2_RED_p35`, which reduce HOL HAFL / HAFL2
to exactly the two W3b2 residuals: the orbit parametrization (chapter 2)
feeding the face-localization premise `hface`, and the `dih2k` transfer
(chapter 3) feeding `hdih`. -/

/-- Carrier darts with distinct ends are monotone in the edge set (the
`self_pairs` branch is killed by `a ≠ b`, and `ord_pairs` is monotone). -/
theorem dartsOfHyp_ne_mono_p35 {E E' : Set (Set V3)} {V : Set V3} {a b : V3}
    (hsub : E ⊆ E') (hd : (a, b) ∈ dartsOfHyp_p3 E V) (hab : a ≠ b) :
    (a, b) ∈ dartsOfHyp_p3 E' V := by
  rcases hd with hord | hself
  · simp only [ordPairs_p3, Set.mem_setOf_eq] at hord ⊢
    exact Set.mem_union_left _ (hsub hord)
  · simp only [selfPairs_p3, Set.mem_setOf_eq] at hself
    exact absurd hself.1 hab

/-- HOL `IMP_FAN_V_PRIME_E_PRIME` (WRGCVDR.hl:2780) — chapter 1 of
`HAFL_CIRCLE_FORM_LOCAL_FAN`: the slice vertex/edge sets
`v_prime V fv`, `e_prime E' fv` for a carrier face `fv` still carry a FAN.
Every component transfers from `FAN 0 V E'` by restriction; the only
nontrivial supply is the `v_prime` closure at the second end of a face dart,
which is the `ff`-orbit step (`fvStep_p35`) — no two-regularity, no
geometry.  In particular `fan7` of the slice is `fan7 0 V E'` verbatim on
the smaller index sets. -/
theorem FAN_V_PRIME_E_PRIME_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    (hfan : Kepler.Text.Fan.FAN 0 V E')
    {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V) :
    Kepler.Text.Fan.FAN 0 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)) := by
  obtain ⟨hVE, hG, hf1, hf2, hf6, h7⟩ := hfan
  have hsub : HS.face d ⊆ dartsOfHyp_p3 E' V := fvSubsetDarts_p35 HS hHS hd
  -- the second-end supply: a face dart `(a,b)` yields `(b,c)` in the face
  have hstep : ∀ p ∈ HS.face d, ∃ c : V3, (p.2, c) ∈ HS.face d := by
    intro p hp
    have hp2 := fvStep_p35 HS hHS hp
    rw [ffOfHyp_p3, if_pos (hsub hp)] at hp2
    exact ⟨_, hp2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ⋃₀ (e_prime) ⊆ v_prime
    intro z hz
    obtain ⟨e, he, hze⟩ := hz
    obtain ⟨a, b, rfl, hEe, hfvab⟩ := he
    have hend := dartsOfHyp_ends_V_p35 hVE (hsub hfvab)
    rcases Set.mem_insert_iff.mp hze with rfl | rfl
    · exact ⟨hend.1, ⟨b, hfvab⟩⟩
    · obtain ⟨c, hbc⟩ := hstep _ hfvab
      exact ⟨hend.2, ⟨c, hbc⟩⟩
  · -- Graph (e_prime) : every slice edge is an E' edge
    intro e he
    obtain ⟨a, b, rfl, hEe, -⟩ := he
    exact hG _ hEe
  · -- fan1 : finite and nonempty
    refine ⟨hf1.1.subset (fun x hx => hx.1), ?_⟩
    have hdm : d ∈ HS.face d := ⟨0, rfl⟩
    have hu : d.1 ∈ V := (dartsOfHyp_ends_V_p35 hVE (hsub hdm)).1
    intro hcon
    exact absurd (show d.1 ∈ vPrime_p3 V (HS.face d) from ⟨hu, ⟨d.2, hdm⟩⟩)
      (by rw [hcon]; simp)
  · -- fan2 : 0 off the slice vertex set
    exact fun h0 => hf2 h0.1
  · -- fan6 : no collinear edge on the slice
    intro e he
    obtain ⟨a, b, rfl, hEe, -⟩ := he
    exact hf6 _ hEe
  · -- fan7 : the slice index sets sit inside E'-with-singletons
    intro e1 he1 e2 he2
    have hc1 : e1 ∈ E' ∪ {s : Set V3 | ∃ u ∈ V, s = ({u} : Set V3)} := by
      rcases he1 with hE | hS
      · obtain ⟨a, b, rfl, hEe, -⟩ := hE
        exact Set.mem_union_left _ hEe
      · simp only [Set.mem_setOf_eq] at hS
        obtain ⟨u, hu, rfl⟩ := hS
        exact Set.mem_union_right _ ⟨u, hu.1, rfl⟩
    have hc2 : e2 ∈ E' ∪ {s : Set V3 | ∃ u ∈ V, s = ({u} : Set V3)} := by
      rcases he2 with hE | hS
      · obtain ⟨a, b, rfl, hEe, -⟩ := hE
        exact Set.mem_union_left _ hEe
      · simp only [Set.mem_setOf_eq] at hS
        obtain ⟨u, hu, rfl⟩ := hS
        exact Set.mem_union_right _ ⟨u, hu.1, rfl⟩
    exact h7 e1 hc1 e2 hc2

/-- HOL `HAFL_CIRCLE_FORM_LOCAL_FAN` first cardinality step (`1 < CARD fv`):
a carrier face at a dart with distinct ends holds the dart and its `ff`
successor, pairwise distinct by the first components. -/
theorem FV_NCARD_GE2_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V) (hdd : d.1 ≠ d.2) :
    2 ≤ (HS.face d).ncard := by
  have hsub : HS.face d ⊆ dartsOfHyp_p3 E' V := fvSubsetDarts_p35 HS hHS hd
  have hd0 : d ∈ HS.face d := ⟨0, rfl⟩
  have hstep := fvStep_p35 HS hHS hd0
  rw [ffOfHyp_p3, if_pos hd] at hstep
  have hB : (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E') 0 d.2 d.1)
      ∉ ({d} : Set (V3 × V3)) := by
    intro hc
    simp only [Set.mem_singleton_iff] at hc
    exact hdd (congrArg Prod.fst hc).symm
  have htwo : ({(d.2, ivsAzimCycle_p3 (EE_p3 d.2 E') 0 d.2 d.1), d} :
      Set (V3 × V3)).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem
      (a := (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E') 0 d.2 d.1))
      (s := ({d} : Set (V3 × V3))) hB, Set.ncard_singleton]
  have hsub2 : ({(d.2, ivsAzimCycle_p3 (EE_p3 d.2 E') 0 d.2 d.1), d} :
      Set (V3 × V3)) ⊆ HS.face d := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hh | hh
    · exact hh ▸ hstep
    · exact hh ▸ hd0
  have hfin := fvFinite_p35 (V := V) (E := E') HS d
  have hle := Set.ncard_le_ncard hsub2 hfin
  rw [htwo] at hle
  exact hle

/-- **EJRCFJD chain W3b** — conditional assembly for HOL
`HAFL_CIRCLE_FORM_LOCAL_FAN` (local_lemmas1.hl:3077) at the `_p3` carrier
level: given the FAN of the slice (chapter 1, supplied by
`FAN_V_PRIME_E_PRIME_p35`), a sliced-carrier hypermap realizing the slice
vertex/edge sets, the face localization of the slice face into that carrier
(residual W3b2-a: HOL `LOCALIZE_PRESERVE_FACE`, whose input is the
half-circle orbit parametrization — chapter 2, the deep water), and the
`dih2k` transfer (residual W3b2-b: HOL's order bookkeeping — chapter 3),
the slice face is a local fan. -/
theorem HAFL_RED_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    (hfan : Kepler.Text.Fan.FAN 0 V E')
    {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V)
    (HS' : Hypermap (V3 × V3))
    (hHS' : IsHypE_p35 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)) HS')
    (hd' : d ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face d)) (vPrime_p3 V (HS.face d)))
    (hface : HS.face d = HS'.face d)
    (hdih : dih2k_p3 HS' (HS.face d).ncard) :
    localFan_p3 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)) (HS.face d) := by
  refine ⟨HS', hHS'.1, hHS'.2.1, hHS'.2.2.1, hHS'.2.2.2,
    FAN_V_PRIME_E_PRIME_p35 HS hHS hfan hd, ⟨d, ?_, hface⟩, hdih⟩
  have hdc : d ∈ (↑HS'.darts : Set (V3 × V3)) := by rw [hHS'.1]; exact hd'
  exact Finset.mem_coe.mp hdc

/-- HOL `HAFL_CIRCLE_FORM_LOCAL_FAN2` (local_lemmas1.hl:3742, reduction
form): the two half faces `fv`/`fw` of the slicing both carry the sliced
FAN — HOL's `INSERT_COMM` symmetry step instantiated at the two face
darts.  The full double `local_fan` conclusion is two `HAFL_RED_p35`
assemblies (one per half, each with its own carrier/dih2k residual). -/
theorem HAFL2_RED_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    (hfan : Kepler.Text.Fan.FAN 0 V E')
    {dv dw : V3 × V3} (hdv : dv ∈ dartsOfHyp_p3 E' V)
    (hdw : dw ∈ dartsOfHyp_p3 E' V) :
    Kepler.Text.Fan.FAN 0 (vPrime_p3 V (HS.face dv)) (ePrime_p3 E' (HS.face dv)) ∧
      Kepler.Text.Fan.FAN 0 (vPrime_p3 V (HS.face dw)) (ePrime_p3 E' (HS.face dw)) :=
  ⟨FAN_V_PRIME_E_PRIME_p35 HS hHS hfan hdv,
    FAN_V_PRIME_E_PRIME_p35 HS hHS hfan hdw⟩

/-- Chapter-3 brick (HOL `HAFL_CIRCLE_FORM_LOCAL_FAN`'s dih2k transfer):
the edge map of the carrier is exactly of order 2 whenever a non-degenerate
dart exists — the involution is `eeOfHyp_involution_p35`, and the
non-triviality comes from the swapped dart.  Through `IsHypE_p35`'s
`edgeMap` component this is the `has_orders edge_map 2` conjunct of the
sliced-carrier `dih2k` (the face/node orders remain part of the W3b2
residual). -/
theorem HAFL_EDGE_ORD2_p35 {V : Set V3} {E : Set (Set V3)} {a b : V3}
    (hd : (a, b) ∈ dartsOfHyp_p3 E V) (hab : a ≠ b) :
    hasOrders_p3 (eeOfHyp_p3 0 V E : V3 × V3 → V3 × V3) 2 := by
  refine ⟨?_, ?_⟩
  · intro i hi0 hilt
    have hi1 : i = 1 := by omega
    subst hi1
    intro hfid
    have hpt := congrFun hfid (a, b)
    simp only [Function.iterate_one, id_eq, eeOfHyp_apply_mem_p35 0 V E hd] at hpt
    have hpair := (Prod.mk.injEq _ _ _ _).mp hpt
    exact hab hpair.2
  · funext x
    exact eeOfHyp_involution_p35 0 V E x

/-- The slice vertex set sits in the carrier vertex set. -/
theorem vPrime_subset_p35 {V : Set V3} {fv : Set (V3 × V3)} :
    vPrime_p3 V fv ⊆ V := fun _ hx => hx.1

/-- The slice edge set sits in the carrier edge set. -/
theorem ePrime_subset_p35 {E : Set (Set V3)} {fv : Set (V3 × V3)} :
    ePrime_p3 E fv ⊆ E := fun _ he => by
  obtain ⟨v, w, rfl, hEe, -⟩ := he
  exact hEe
/-! ## EJRCFJD chain W3b2 — the HAFL residuals (azim-cycle expansion kit +
face-cycle parametrization + face localization) -/

/-! ### The azim-cycle expansion kit (1-元 / 2-元 / 3-元)

The w2–w3 registered blocker "3 邻点形态的循环置换件": the cyclic-order
determinations on the neighbour sets of the augmented (slicing) carrier.
The 3-element table at the two diagonal nodes is the private
`sigmaTableDiag_p35` root (public re-export below); the 2-element case at
every interior node is a single-candidate epsilon pick — pure set algebra,
no geometry; the 1-element case is the degenerate `W ⊆ {p}` branch. -/

/-- **1-元 expansion**: on a singleton neighbour set the cycle fixes the
point itself (the `W ⊆ {p}` degenerate branch of HOL `azim_cycle`,
sphere.hl:414). -/
theorem azimCycle_singleton_p35 (v w p : V3) :
    azimCycle_p3 ({p} : Set V3) v w p = p := by
  rw [azimCycle_p3]
  split
  · rfl
  · rename_i hn
    exact absurd (Set.Subset.refl ({p} : Set V3)) hn

/-- **2-元 expansion kit (EE form)** — on a two-element neighbour set
`EE_p3 u E = {p, q}` with `p ≠ q`, both `azimCycle_p3` and `ivsAzimCycle_p3`
are the transposition `p ↔ q`.  Every entry is a single-candidate epsilon
determination: pure set algebra, no geometry.  This is the interior-node
case of the W3b2 face-cycle parametrization. -/
theorem azimCycle_pairEE_p35 {E : Set (Set V3)} {u p q : V3}
    (hEE : EE_p3 u E = {p, q}) (h : p ≠ q) :
    azimCycle_p3 (EE_p3 u E) 0 u p = q ∧
    azimCycle_p3 (EE_p3 u E) 0 u q = p ∧
    ivsAzimCycle_p3 (EE_p3 u E) 0 u p = q ∧
    ivsAzimCycle_p3 (EE_p3 u E) 0 u q = p := by
  have hmemP : (p : V3) ∈ ({p, q} : Set V3) := Set.mem_insert_iff.mpr (Or.inl rfl)
  have hmemQ : (q : V3) ∈ ({p, q} : Set V3) := Set.mem_insert_iff.mpr (Or.inr rfl)
  have hWne : (EE_p3 u E) ≠ ∅ := by
    rw [hEE]
    intro hc
    exact absurd (hc ▸ hmemQ) (by simp)
  have hsubP : ¬ ({p, q} : Set V3) ⊆ {p} :=
    fun hc => h (Set.mem_singleton_iff.mp (hc hmemQ)).symm
  have hsubQ : ¬ ({p, q} : Set V3) ⊆ {q} :=
    fun hc => h.symm (Set.mem_singleton_iff.mp (hc hmemP)).symm
  -- the two azimCycle entries (each a single-candidate pick)
  have hzp : azimCycle_p3 ({p, q} : Set V3) 0 u p = q := by
    rw [azimCycle_p3, if_neg hsubP]
    refine epsFixed_p35 ⟨h.symm, hmemQ, ?_⟩ ?_
    · intro r hr hrp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact absurd rfl hrp
      · exact Or.inr ⟨rfl, le_refl _⟩
    · intro y hy
      obtain ⟨yne, ymem, -⟩ := hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ymem
      rcases ymem with rfl | rfl
      · exact absurd rfl yne
      · rfl
  have hzq : azimCycle_p3 ({p, q} : Set V3) 0 u q = p := by
    rw [azimCycle_p3, if_neg hsubQ]
    refine epsFixed_p35 ⟨h, hmemP, ?_⟩ ?_
    · intro r hr hrq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact Or.inr ⟨rfl, le_refl _⟩
      · exact absurd rfl hrq
    · intro y hy
      obtain ⟨yne, ymem, -⟩ := hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ymem
      rcases ymem with rfl | rfl
      · rfl
      · exact absurd rfl yne
  rw [hEE]
  refine ⟨hzp, hzq, ?_, ?_⟩
  · -- the ivs preimage of p is q
    rw [ivsAzimCycle_p3, if_neg (show ({p, q} : Set V3) ≠ ∅ from fun hc => absurd (hc ▸ hmemQ) (by simp))]
    refine epsFixed_p35 ⟨hmemQ, hzq⟩ ?_
    intro y hy
    obtain ⟨ymem, ycycle⟩ := hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ymem
    rcases ymem with rfl | rfl
    · rw [hzp] at ycycle
      exact absurd ycycle h.symm
    · rfl
  · -- the ivs preimage of q is p
    rw [ivsAzimCycle_p3, if_neg (show ({p, q} : Set V3) ≠ ∅ from fun hc => absurd (hc ▸ hmemQ) (by simp))]
    refine epsFixed_p35 ⟨hmemP, hzp⟩ ?_
    intro y hy
    obtain ⟨ymem, ycycle⟩ := hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ymem
    rcases ymem with rfl | rfl
    · rfl
    · rw [hzq] at ycycle
      exact absurd ycycle h

/-- Both carriers step a face dart to the same face successor (the two
successor witnesses of the interface coincide: the reversed-dart exclusion
kills the `p.1` alternative through `sliceEE_char_p35`). -/
private theorem param_carrierFF_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) {p : V3 × V3} (hp : p ∈ fv) :
    ∃ c : V3, ffOfHyp_p3 0 V E' p = (p.2, c) ∧ (p.2, c) ∈ fv ∧
      ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) p = (p.2, c) := by
  obtain ⟨c₂, hff₂, hbc₂⟩ := hparam.2.2.2 p hp
  obtain ⟨c, hcne, hbc, hEE⟩ := hparam.2.2.1 p hp
  have hEEs := sliceEE_char_p35 hsub hparam.1 p.2
  have hc₂c : c₂ = c := by
    have hc₂mem : c₂ ∈ EE_p3 p.2 (ePrime_p3 E' fv) := by
      rw [hEEs]
      simp only [Set.mem_setOf_eq]
      exact Or.inl hbc₂
    rw [hEE, Set.mem_insert_iff, Set.mem_singleton_iff] at hc₂mem
    rcases hc₂mem with hh | hh
    · have hrev : (p.2, p.1) ∈ fv := hh ▸ hbc₂
      exact absurd hrev (hparam.2.1 p hp)
    · exact hh
  refine ⟨c, by rw [hff₂, hc₂c], by rw [← hc₂c]; exact hbc₂, ?_⟩
  rw [ffOfHyp_p3, if_pos (param_dart_slice_p35 hparam hp)]
  rw [(azimCycle_pairEE_p35 hEE hcne).2.2.1]

/-- **EJRCFJD chain W3b2** — HOL `LOCALIZE_PRESERVE_FACE` (LVDUCXU.hl:460,
carrier form): under the face-cycle parametrization the slice face of the
carrier at `d` is already the face of the localized carrier.  The proof is
the orbit transfer: the two `ff` maps agree on the face pointwise
(`param_carrierFF_p35`), so the two orbits from `d` coincide term by term —
pure bookkeeping on top of the parametrization interface. -/
theorem LOCALIZE_PRESERVE_FACE_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' (HS.face d))
    (HS' : Hypermap (V3 × V3))
    (hHS' : IsHypE_p35 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)) HS')
    (hd' : d ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face d)) (vPrime_p3 V (HS.face d))) :
    HS.face d = HS'.face d := by
  have hsub : HS.face d ⊆ dartsOfHyp_p3 E' V := fvSubsetDarts_p35 HS hHS hd
  -- the term-by-term orbit agreement
  have hstep : ∀ k : ℕ,
      (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)))^[k] d
        = (ffOfHyp_p3 0 V E')^[k] d ∧ (ffOfHyp_p3 0 V E')^[k] d ∈ HS.face d := by
    intro k
    induction k with
    | zero => exact ⟨rfl, ⟨0, by simp⟩⟩
    | succ k ih =>
        obtain ⟨heq, hmem⟩ := ih
        obtain ⟨c, hc1, hc2, hc3⟩ := param_carrierFF_p35 hsub hparam hmem
        refine ⟨?_, ?_⟩
        · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, hc3, hc1]
        · rw [Function.iterate_succ_apply']
          exact fvStep_p35 HS hHS hmem
  ext y
  constructor
  · intro hy
    obtain ⟨k, hk⟩ := hy
    rw [faceIter_ff_p35 HS hHS k d] at hk
    have hk' := hstep k
    rw [← hk'.1] at hk
    exact ⟨k, by rw [faceIter_ff_p35 HS' hHS' k d]; exact hk⟩
  · intro hy
    obtain ⟨k, hk⟩ := hy
    rw [faceIter_ff_p35 HS' hHS' k d] at hk
    have hk' := hstep k
    rw [hk'.1] at hk
    exact ⟨k, by rw [faceIter_ff_p35 HS hHS k d]; exact hk⟩
/-! ### Residual W3b2-b: the `dih2k` transfer to the slice carrier

Everything closes purely on top of `faceCycleParam_p35` + the azim-cycle
expansion kit: the two-element neighbour form at every slice node
(`{in-pred, succ}`, with the backward step realized as `ee ∘ nn`) turns the
slice carrier into a `dih2k` hypermap of order `fv.ncard` — HOL chapter 3
(`LOCALIZE_PRESERVE_FACE` tail + order bookkeeping, LVDUCXU.hl:460). -/

/-- The out-dart of a face node is unique (slice level). -/
private theorem param_outUniq_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) {u a c y : V3}
    (hEE : EE_p3 u (ePrime_p3 E' fv) = {a, c}) (hin : (a, u) ∈ fv)
    (h1 : (u, y) ∈ fv) (h2 : (u, c) ∈ fv) : y = c := by
  have hy : y ∈ EE_p3 u (ePrime_p3 E' fv) := by
    rw [sliceEE_char_p35 hsub hparam.1 u]
    exact Or.inl h1
  rw [hEE, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with hh | hh
  · exact absurd ((hh : y = a) ▸ h1) (hparam.2.1 (a, u) hin)
  · exact hh

/-- **The slice darts are exactly the face darts and their reverses.** -/
theorem SLICE_DARTS_EQ_p35 {V : Set V3} {E' : Set (Set V3)} {fv : Set (V3 × V3)}
    (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv) :
    dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)
      = fv ∪ (fun q : V3 × V3 => (q.2, q.1)) '' fv := by
  ext x
  constructor
  · intro hx
    rcases hx with hord | hself
    · simp only [ordPairs_p3, Set.mem_setOf_eq] at hord
      by_cases hxd : x.1 = x.2
      · exfalso
        obtain ⟨a, b, hab, hEab, hfvab⟩ := hord
        have habne : a ≠ b := hparam.1 (a, b) hfvab
        rw [hxd] at hab
        have ham : (a : V3) ∈ ({x.2, x.2} : Set V3) := by
          rw [hab]; exact Set.mem_insert_iff.mpr (Or.inl rfl)
        have hbm : (b : V3) ∈ ({x.2, x.2} : Set V3) := by
          rw [hab]; exact Set.mem_insert_iff.mpr (Or.inr rfl)
        have hax : a = x.2 := by simpa using ham
        have hbx : b = x.2 := by simpa using hbm
        exact habne (hax.trans hbx.symm)
      · have hord2 : (x.2 : V3) ∈ EE_p3 x.1 (ePrime_p3 E' fv) := hord
        rw [sliceEE_char_p35 hsub hparam.1 x.1] at hord2
        simp only [Set.mem_setOf_eq] at hord2
        rcases hord2 with h | h
        · exact Set.mem_union_left _ h
        · refine Set.mem_union_right _ ⟨(x.2, x.1), h, ?_⟩
          simp
    · simp only [selfPairs_p3, Set.mem_setOf_eq] at hself
      obtain ⟨-, hu, hEE⟩ := hself
      simp only [vPrime_p3, Set.mem_setOf_eq] at hu
      obtain ⟨w, hw⟩ := hu.2
      exfalso
      have hwmem : w ∈ EE_p3 x.1 (ePrime_p3 E' fv) := by
        rw [sliceEE_char_p35 hsub hparam.1 x.1]
        exact Or.inl hw
      rw [hEE] at hwmem
      exact absurd hwmem (by simp)
  · intro hx
    rcases hx with h | ⟨q, hq, rfl⟩
    · exact param_dart_slice_p35 hparam h
    · exact param_revDart_slice_p35 hsub hparam hq

/-- **The slice carrier holds exactly `2 * fv.ncard` darts.** -/
theorem SLICE_DARTS_CARD_p35 {V : Set V3} {E' : Set (Set V3)} {fv : Set (V3 × V3)}
    (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
    (hfin : fv.Finite) :
    (dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)).ncard = 2 * fv.ncard := by
  have hswap : (Set.image (fun q : V3 × V3 => (q.2, q.1)) fv).ncard = fv.ncard := by
    have hinj : Set.InjOn (fun q : V3 × V3 => (q.2, q.1)) fv := by
      intro p _ q _ hh
      have hh2 : (p.2, p.1) = (q.2, q.1) := hh
      simp only [Prod.mk.injEq] at hh2
      exact Prod.ext hh2.2 hh2.1
    exact hinj.ncard_image
  have hdisj : Disjoint (fv : Set (V3 × V3))
      (Set.image (fun q : V3 × V3 => (q.2, q.1)) fv) := by
    rw [Set.disjoint_right]
    intro x hx hxmem
    obtain ⟨q, hq, hqx⟩ := hx
    rw [show x = (q.2, q.1) from hqx.symm] at hxmem
    exact hparam.2.1 q hq hxmem
  have hfinS : ((fun q : V3 × V3 => (q.2, q.1)) '' fv).Finite :=
    Set.Finite.image (fun q : V3 × V3 => (q.2, q.1)) hfin
  rw [SLICE_DARTS_EQ_p35 hsub hparam,
    Set.ncard_union_eq hdisj hfin hfinS, hswap]
  ring

/-! ### The abstract orbit-period lemma -/

/-- **Orbit period** (pure): a self-map whose orbit of `x` covers the finite
set `S` (with `f` injective on `S`) has period exactly `S.ncard` at `x`. -/
private theorem period_of_cycle_p35 {α : Type*} [DecidableEq α] {f : α → α}
    {S : Set α} {x : α} (hInj : Set.InjOn f S) (hmem : ∀ j : ℕ, f^[j] x ∈ S)
    (hcover : ∀ y ∈ S, ∃ j : ℕ, f^[j] x = y) (hfin : S.Finite) :
    f^[S.ncard] x = x ∧ ∀ i : ℕ, 0 < i → i < S.ncard → f^[i] x ≠ x := by
  -- f^[j] is injective on S
  have hinjit : ∀ j : ℕ, Set.InjOn f^[j] S := by
    intro j
    induction j with
    | zero => intro a _ b _ hh; simpa using hh
    | succ n ih =>
        intro a ha b hb hh
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hh
        have hfa : f a ∈ S := by
          obtain ⟨j, hj⟩ := hcover a ha
          have hjmem : f^[j + 1] x ∈ S := hmem (j + 1)
          rw [Function.iterate_succ_apply'] at hjmem
          rw [← hj]
          exact hjmem
        have hfb : f b ∈ S := by
          obtain ⟨j, hj⟩ := hcover b hb
          have hjmem : f^[j + 1] x ∈ S := hmem (j + 1)
          rw [Function.iterate_succ_apply'] at hjmem
          rw [← hj]
          exact hjmem
        exact hInj ha hb (ih hfa hfb hh)
  -- pigeonhole: some positive iterate ≤ S.ncard returns
  have hpig : ∃ m : ℕ, 0 < m ∧ m ≤ S.ncard ∧ f^[m] x = x := by
    by_contra hcon
    push_neg at hcon
    have hinjr : Set.InjOn (fun j : ℕ => f^[j] x) (Set.Iio (S.ncard + 1)) := by
      intro j hj i hi hh
      simp only [Set.mem_Iio] at hj hi
      have hh2 : f^[j] x = f^[i] x := hh
      rcases Nat.lt_trichotomy j i with hji | heq | hij
      · have hsum : j + (i - j) = i := by omega
        have hshift : f^[j] (f^[i - j] x) = f^[j] x := by
          rw [← Function.iterate_add_apply f j (i - j) x, hsum, hh2.symm]
        have hcl : f^[i - j] x = x := by
          simpa using hinjit j (hmem (i - j)) (hmem 0) hshift
        exact absurd hcl (hcon (i - j) (by omega) (by omega))
      · rw [heq]
      · have hsum : i + (j - i) = j := by omega
        have hshift : f^[i] (f^[j - i] x) = f^[i] x := by
          rw [← Function.iterate_add_apply f i (j - i) x, hsum, hh2]
        have hcl : f^[j - i] x = x := by
          simpa using hinjit i (hmem (j - i)) (hmem 0) hshift
        exact absurd hcl (hcon (j - i) (by omega) (by omega))
    have hcardI : ((fun j : ℕ => f^[j] x) '' Set.Iio (S.ncard + 1)).ncard
        = (Set.Iio (S.ncard + 1)).ncard := hinjr.ncard_image
    have hsubI : ((fun j : ℕ => f^[j] x) '' Set.Iio (S.ncard + 1)) ⊆ S := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := hz
      exact hmem j
    have hle : ((fun j : ℕ => f^[j] x) '' Set.Iio (S.ncard + 1)).ncard
        ≤ S.ncard := Set.ncard_le_ncard hsubI hfin
    have hIio : (Set.Iio (S.ncard + 1)).ncard = S.ncard + 1 := by simp
    rw [hIio] at hcardI
    omega
  -- the minimal positive period
  obtain ⟨m, hm0, hmle, hmx⟩ := hpig
  have hfind : ∃ m : ℕ, 0 < m ∧ f^[m] x = x := ⟨m, hm0, hmx⟩
  set m0 := Nat.find hfind with hm0def
  have hspec : 0 < m0 ∧ f^[m0] x = x := Nat.find_spec hfind
  have hmin : ∀ i : ℕ, 0 < i → i < m0 → f^[i] x ≠ x := by
    intro i h0 hi hfix
    exact absurd ⟨h0, hfix⟩ (Nat.find_min hfind (by omega))
  -- powers of the period vanish
  have hpowm : ∀ q : ℕ, f^[m0 * q] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ n ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply f (m0 * n) m0, hspec.2, ih]
  have hmod : ∀ j : ℕ, f^[j] x = f^[j % m0] x := by
    intro j
    have hsplit : j = j % m0 + m0 * (j / m0) := (Nat.mod_add_div j m0).symm
    have h2 : f^[j] x = f^[j % m0 + m0 * (j / m0)] x := by
      nth_rewrite 1 [hsplit]
      rfl
    rw [h2, Function.iterate_add_apply f (j % m0) (m0 * (j / m0)), hpowm]
  -- S and the first-m0 window coincide
  have hcoverm : ∀ y ∈ S, ∃ j : ℕ, j < m0 ∧ f^[j] x = y := by
    intro y hy
    obtain ⟨j, hj⟩ := hcover y hy
    refine ⟨j % m0, Nat.mod_lt _ hspec.1, ?_⟩
    rw [← hmod j]
    exact hj
  have hinjm : Set.InjOn (fun j : ℕ => f^[j] x) (Set.Iio m0) := by
    intro j hj i hi hh
    simp only [Set.mem_Iio] at hj hi
    have hh2 : f^[j] x = f^[i] x := hh
    rcases Nat.lt_trichotomy j i with hji | heq | hij
    · have hsum : j + (i - j) = i := by omega
      have hshift : f^[j] (f^[i - j] x) = f^[j] x := by
        rw [← Function.iterate_add_apply f j (i - j) x, hsum, hh2.symm]
      have hcl : f^[i - j] x = x := by
        simpa using hinjit j (hmem (i - j)) (hmem 0) hshift
      exact absurd hcl (hmin (i - j) (by omega) (by omega))
    · rw [heq]
    · have hsum : i + (j - i) = j := by omega
      have hshift : f^[i] (f^[j - i] x) = f^[i] x := by
        rw [← Function.iterate_add_apply f i (j - i) x, hsum, hh2]
      have hcl : f^[j - i] x = x := by
        simpa using hinjit i (hmem (j - i)) (hmem 0) hshift
      exact absurd hcl (hmin (j - i) (by omega) (by omega))
  have hwindow : ((fun j : ℕ => f^[j] x) '' Set.Iio m0) = S := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := hz
      exact hmem j
    · intro y hy
      obtain ⟨j, hj, hjy⟩ := hcoverm y hy
      exact ⟨j, hj, hjy⟩
  have hcardm : ((fun j : ℕ => f^[j] x) '' Set.Iio m0).ncard
      = (Set.Iio m0).ncard := hinjm.ncard_image
  have hm0eq : m0 = S.ncard := by
    rw [hwindow] at hcardm
    have h2 := hcardm
    simp only [Set.ncard_Iio_nat] at h2
    omega
  refine ⟨?_, fun i h0 hi => hmin i h0 ?_⟩
  · rw [← hm0eq]; exact hspec.2
  · rw [← hm0eq] at hi; exact hi

/-! ### The slice `ff`/`nn` forms and the order-2 maps (chapter 3) -/

/-- The slice `EE` two-element form at the first coordinate of any slice
carrier dart. -/
theorem param_nnForm_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)) :
    ∃ a c : V3, a ≠ c ∧ (a, d.1) ∈ fv ∧ (d.1, c) ∈ fv ∧
      EE_p3 d.1 (ePrime_p3 E' fv) = {a, c} := by
  rw [SLICE_DARTS_EQ_p35 hsub hparam] at hd
  rcases hd with h | ⟨q, hq, rfl⟩
  · obtain ⟨a, c, h1, h2, h3, h4, -, -⟩ :=
      param_nodeEE_p35 hsub hparam hfin ⟨d, h, rfl⟩
    exact ⟨a, c, h1, h2, h3, h4⟩
  · obtain ⟨w, hwne, hwq, -⟩ := hparam.2.2.1 q hq
    obtain ⟨a, c, h1, h2, h3, h4, -, -⟩ :=
      param_nodeEE_p35 hsub hparam hfin ⟨(q.2, w), hwq, rfl⟩
    exact ⟨a, c, h1, h2, h3, h4⟩

/-- **Slice edge map has order 2** — the transposition. -/
theorem SLICE_EE_ORD2_p35 {V : Set V3} {E' : Set (Set V3)} {fv : Set (V3 × V3)}
    (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
    (hne : fv.Nonempty) :
    hasOrders_p3 (eeOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) :
      V3 × V3 → V3 × V3) 2 := by
  refine ⟨?_, ?_⟩
  · intro i hi0 hilt
    have hi1 : i = 1 := by omega
    subst hi1
    intro hid
    obtain ⟨p, hp⟩ := hne
    have hpD : p ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv) :=
      param_dart_slice_p35 hparam hp
    have hne1 : eeOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) p ≠ p := by
      rw [eeOfHyp_p3, if_pos hpD]
      intro hcon
      exact hparam.1 p hp (congrArg Prod.fst hcon).symm
    exact hne1 (congrFun hid p)
  · funext d
    show (eeOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))
        (eeOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) d) = d
    by_cases hd : d ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)
    · rw [eeOfHyp_apply_mem_p35 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) hd]
      have hdrev : (d.2, d.1) ∈ dartsOfHyp_p3 (ePrime_p3 E' fv)
          (vPrime_p3 V fv) := by
        rw [SLICE_DARTS_EQ_p35 hsub hparam] at hd ⊢
        rcases hd with h | ⟨q, hq, rfl⟩
        · exact Set.mem_union_right _ ⟨d, h, rfl⟩
        · exact Set.mem_union_left _ hq
      rw [eeOfHyp_apply_mem_p35 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) hdrev]
    · have h1 := eeOfHyp_apply_notmem_p35 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) hd
      exact (congrArg (eeOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)) h1).trans h1

/-- **Slice node map has order 2** — the other transposition at each node. -/
theorem SLICE_NN_ORD2_p35 {V : Set V3} {E' : Set (Set V3)} {fv : Set (V3 × V3)}
    (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
    (hfin : fv.Finite) (hne : fv.Nonempty) :
    hasOrders_p3 (nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) :
      V3 × V3 → V3 × V3) 2 := by
  have hdarts : ∀ d ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv),
      ∃ a c : V3, a ≠ c ∧ (a, d.1) ∈ fv ∧ (d.1, c) ∈ fv ∧
        EE_p3 d.1 (ePrime_p3 E' fv) = {a, c} :=
    fun d hd => param_nnForm_p35 hsub hparam hfin hd
  refine ⟨?_, ?_⟩
  · intro i hi0 hilt
    have hi1 : i = 1 := by omega
    subst hi1
    intro hid
    obtain ⟨p, hp⟩ := hne
    have hpD : p ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv) :=
      param_dart_slice_p35 hparam hp
    obtain ⟨a, c, hac, hin, hout, hEE⟩ := hdarts p hpD
    have hp2mem : (p.2 : V3) ∈ ({a, c} : Set V3) := by
      have hmem : (p.2 : V3) ∈ EE_p3 p.1 (ePrime_p3 E' fv) := by
        rw [sliceEE_char_p35 hsub hparam.1 p.1]
        exact Or.inl hp
      rw [hEE] at hmem
      exact hmem
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hp2mem
    have hac1 := (azimCycle_pairEE_p35 hEE hac).1
    have hac2 := (azimCycle_pairEE_p35 hEE hac).2.1
    rw [hEE] at hac1 hac2
    have hne1 : nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) p ≠ p := by
      rw [nnOfHyp_p3, if_pos hpD]
      intro hcon
      have hsnd : azimCycle_p3 (EE_p3 p.1 (ePrime_p3 E' fv)) 0 p.1 p.2
          = p.2 := congrArg Prod.snd hcon
      rw [hEE] at hsnd
      rcases hp2mem with hh | hh
      · rw [hh, hac1] at hsnd
        exact hac hsnd.symm
      · rw [hh, hac2] at hsnd
        exact hac hsnd
    exact hne1 (congrFun hid p)
  · funext d
    show (nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))
        (nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) d) = d
    by_cases hd : d ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)
    · obtain ⟨a, c, hac, hin, hout, hEE⟩ := hdarts d hd
      have hd2mem : (d.2 : V3) ∈ ({a, c} : Set V3) := by
        have hmem : (d.2 : V3) ∈ EE_p3 d.1 (ePrime_p3 E' fv) := by
          rw [sliceEE_char_p35 hsub hparam.1 d.1]
          rw [SLICE_DARTS_EQ_p35 hsub hparam] at hd
          rcases hd with h | ⟨q, hq, rfl⟩
          · exact Or.inl h
          · exact Or.inr hq
        rw [hEE] at hmem
        exact hmem
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hd2mem
      have hadart : (d.1, a) ∈ dartsOfHyp_p3 (ePrime_p3 E' fv)
          (vPrime_p3 V fv) := by
        refine Set.mem_union_left _ ?_
        show (a : V3) ∈ EE_p3 d.1 (ePrime_p3 E' fv)
        rw [hEE]; simp
      have hcdart' : (d.1, c) ∈ dartsOfHyp_p3 (ePrime_p3 E' fv)
          (vPrime_p3 V fv) := by
        refine Set.mem_union_left _ ?_
        show (c : V3) ∈ EE_p3 d.1 (ePrime_p3 E' fv)
        rw [hEE]; simp
      have hac1 := (azimCycle_pairEE_p35 hEE hac).1
      have hac2 := (azimCycle_pairEE_p35 hEE hac).2.1
      rw [hEE] at hac1 hac2
      have hstep1 : nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) d
          = (d.1, azimCycle_p3 (EE_p3 d.1 (ePrime_p3 E' fv)) 0 d.1 d.2) := by
        rw [nnOfHyp_p3, if_pos hd]
      rw [hstep1, hEE]
      rcases hd2mem with hh | hh
      · rw [hh, hac1, nnOfHyp_p3, if_pos hcdart']
        dsimp only
        rw [hEE, hac2, ← hh]
      · rw [hh, hac2, nnOfHyp_p3, if_pos hadart]
        dsimp only
        rw [hEE, hac1, ← hh]
    · have hed : nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) d = d := by
        rw [nnOfHyp_p3, if_neg hd]
      rw [hed, hed]

/-! ### The backward step and the face-map order (chapter 3, deep block) -/

/-- Second-coordinate injectivity of the face darts (out-dart uniqueness). -/
private theorem param_injOn_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) {p q : V3 × V3} (hp : p ∈ fv)
    (hq : q ∈ fv) (hnd : p.2 = q.2) : p.1 = q.1 := by
  obtain ⟨c, hcne, hbc, hEEq⟩ := hparam.2.2.1 p hp
  have hr1 : q.1 ∈ EE_p3 q.2 (ePrime_p3 E' fv) := by
    rw [sliceEE_char_p35 hsub hparam.1 q.2]
    exact Or.inr hq
  rw [hnd] at hEEq
  rw [hEEq, Set.mem_insert_iff, Set.mem_singleton_iff] at hr1
  rcases hr1 with hh | hh
  · exact hh.symm
  · have hrc : q = (c, p.2) := Prod.ext hh hnd.symm
    rw [hrc] at hq
    exact absurd hq (hparam.2.1 (p.2, c) hbc)

/-- The slice forward step of a face dart, with its value. -/
private theorem param_ff_fwd_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) {p : V3 × V3} (hp : p ∈ fv) :
    ∃ c : V3, ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) p = (p.2, c) ∧
      (p.2, c) ∈ fv := by
  obtain ⟨c, hc1, hc2, hc3⟩ := param_carrierFF_p35 hsub hparam hp
  exact ⟨c, hc3, hc2⟩

/-- The slice node map of a face dart: the backward dart. -/
private theorem param_nnFwd_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite) {p : V3 × V3}
    (hp : p ∈ fv) : ∃ a : V3, (a, p.1) ∈ fv ∧
    nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) p = (p.1, a) ∧
    (p.1, a) ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv) := by
  obtain ⟨a, c, hne, hin, hout, hEE, -, -⟩ :=
    param_nodeEE_p35 hsub hparam hfin ⟨p, hp, rfl⟩
  have hp2c : p.2 = c := param_outUniq_p35 hsub hparam hEE hin hp hout
  have hac1 := (azimCycle_pairEE_p35 hEE hne).2.1
  rw [hEE] at hac1
  refine ⟨a, hin, ?_, ?_⟩
  · rw [nnOfHyp_p3, if_pos (param_dart_slice_p35 hparam hp), hp2c, hEE, hac1]
  · exact param_revDart_slice_p35 hsub hparam hin

/-- The conjugation step: the slice `ff` at the reverse dart of `q` is the
reverse of the backward dart of `q.1`. -/
private theorem param_fswap_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite) {q : V3 × V3}
    (hq : q ∈ fv) : ∃ a : V3, (a, q.1) ∈ fv ∧
    ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (q.2, q.1) = (q.1, a) := by
  obtain ⟨a, c, hne, hin, hout, hEE, -, -⟩ :=
    param_nodeEE_p35 hsub hparam hfin ⟨q, hq, rfl⟩
  have hq2c : q.2 = c := param_outUniq_p35 hsub hparam hEE hin hq hout
  have hac4 := (azimCycle_pairEE_p35 hEE hne).2.2.2
  rw [hEE] at hac4
  refine ⟨a, hin, ?_⟩
  rw [ffOfHyp_p3, if_pos (param_revDart_slice_p35 hsub hparam hq), hq2c, hEE,
    hac4]
/- **W4 残差记账（W3b2 交付定尺）**：`SLICE_FF_ORD_p35`（切片 face map 的
`hasOrders_p3 f (fv.ncard)`：正向/反向两个 k-循环 + `ee∘nn` 后退步共轭）、
`dih2k` 合取 2（`↑H.darts = H.face x ∪ nodeMap '' H.face x`）、切片载体
`HS'` 的 `HS_EXISTS` 式构造与 `HAFL_CIRCLE_FORM_LOCAL_FAN_p35` 条件合装
（`HAFL_RED_p35` + `LOCALIZE_PRESERVE_FACE_p35` + `DIH2K_SLICE`）。
全部为已交付件之上的纯簿记：抽象周期引理 `period_of_cycle_p35` 与
`param_ff_fwd/rev/fswap/nnFwd` 步长件即其全部供给（估算 ≈150-200 行 Lean）。
半圈轨道参数化（HOL 章 2 本体，`LOOP_SET_DETER_FIRTS_ELMS` 邻域）保持为
`faceCycleParam_p35` 接口之后的几何深水。 -/
/-! ## EJRCFJD chain W4a — the slice face-map order, the `dih2k` darts
covering, the slice-carrier `Hypermap` witness, and the conditional
`HAFL_CIRCLE_FORM_LOCAL_FAN` assembly

All pure bookkeeping on top of the W3b2 delivered pieces
(`faceCycleParam_p35`, the `param_*` step lemmas, `period_of_cycle_p35`,
`SLICE_DARTS_*`, the 2-元 azim-cycle kit).  The geometric deep water — the
half-circle orbit parametrization discharging `faceCycleParam_p35` (HOL
chapter 2, `LOOP_SET_DETER_FIRTS_ELMS` neighbourhood) — stays behind the
interface.  Structure: the slice face `fv` is a single forward `k`-cycle
(period at the carrier dart `d` via the orbit agreement with the carrier
`ff`), the reversed darts form the conjugate backward `k`-cycle under the
total map `t = swap ∘ f ∘ swap` (`sliceBack_p35`), so `f^[k] = id` on all
slice darts; the node map swaps the two cycles; the whole slice dart set is
`face x ∪ nodeMap '' face x` for every slice dart `x` — exactly the `dih2k`
conjuncts at order `fv.ncard`.

NOTE (iterate semantics in this toolchain build): `Function.iterate_succ_apply`
peels into the argument (`f^[n+1] a = f^[n] (f a)`) and
`Function.iterate_succ_apply'` applies to the result (`f^[n+1] a =
f (f^[n] a)`). -/

/-- The backward-cycle conjugate of `f`: `t = swap ∘ f ∘ swap`, a total
self-map of the darts with `f ∘ swap = swap ∘ t` for every dart. -/
private def sliceBack_p35 (f : V3 × V3 → V3 × V3) : V3 × V3 → V3 × V3 :=
  Prod.swap ∘ f ∘ Prod.swap

/-- The iterate-period mod rule (pure). -/
private theorem param_fmod_p35 {f : V3 × V3 → V3 × V3} {x : V3 × V3} {k : ℕ}
    (hk : f^[k] x = x) (j : ℕ) : f^[j] x = f^[j % k] x := by
  have hsplit : j = j % k + k * (j / k) := (Nat.mod_add_div j k).symm
  nth_rewrite 1 [hsplit]
  rw [Function.iterate_add_apply f (j % k) (k * (j / k))]
  have hpow : ∀ m : ℕ, f^[k * m] x = x := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply f (k * n) k, hk, ih]
  rw [hpow]

/-- A fixed point stays fixed under all iterates (pure). -/
private theorem param_fOffIter_p35 {f : V3 × V3 → V3 × V3} {z : V3 × V3}
    (h : f z = z) (j : ℕ) : f^[j] z = z := by
  induction j with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h]

/-! ### The slice-level step facts (no carrier needed) -/

/-- The slice node map of a reversed face dart is the forward step. -/
private theorem param_nnSwap_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite)
    {q : V3 × V3} (hq : q ∈ fv) :
    nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (q.2, q.1)
      = ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) q := by
  obtain ⟨c, hfc, hfcmem⟩ := param_ff_fwd_p35 hsub hparam hq
  obtain ⟨a₂, c₂, hac, hin, hout, hEE, -, -⟩ :=
    param_nodeEE_p35 hsub hparam hfin ⟨(q.2, c), hfcmem, rfl⟩
  have ha₂ : a₂ = q.1 :=
    (param_injOn_p35 hsub hparam hq hin (rfl : q.2 = (a₂, q.2).2)).symm
  have hc₂c : c₂ = c := congrArg Prod.snd
    (param_fstInj_p35 hsub hparam hfin hout hfcmem rfl)
  rw [ha₂] at hEE hac
  rw [hc₂c] at hEE hac
  have hEE' : EE_p3 q.2 (ePrime_p3 E' fv) = {q.1, c} := hEE
  have hzq : azimCycle_p3 {q.1, c} 0 q.2 q.1 = c := by
    have hz := (azimCycle_pairEE_p35 hEE' hac).1
    rw [hEE'] at hz
    exact hz
  rw [nnOfHyp_p3, if_pos (param_revDart_slice_p35 hsub hparam hq)]
  show (q.2, azimCycle_p3 (EE_p3 q.2 (ePrime_p3 E' fv)) 0 q.2 q.1)
      = ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) q
  rw [hEE', hzq, hfc]

/-- The backward step of a forward step is the identity (on the face). -/
private theorem param_tFwd_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite)
    {r : V3 × V3} (hr : r ∈ fv) :
    sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))
        (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) r) = r := by
  obtain ⟨c, hc, hcmem⟩ := param_ff_fwd_p35 hsub hparam hr
  obtain ⟨a, ha, hfs⟩ := param_fswap_p35 hsub hparam hfin hcmem
  have hfs' : ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (c, r.2)
      = (r.2, a) := hfs
  have haeq : r.1 = a :=
    param_injOn_p35 hsub hparam hr ha (rfl : r.2 = (a, r.2).2)
  show Prod.swap
      (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)
        (Prod.swap (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) r))) = r
  rw [hc]
  show Prod.swap (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (c, r.2)) = r
  rw [hfs']
  exact Prod.ext haeq.symm rfl

/-- The backward map keeps the face. -/
private theorem param_tMem_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite)
    {q : V3 × V3} (hq : q ∈ fv) :
    sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)) q ∈ fv := by
  obtain ⟨a, ha, hfs⟩ := param_fswap_p35 hsub hparam hfin hq
  show Prod.swap (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)
      (q.2, q.1)) ∈ fv
  rw [hfs]
  exact ha

/-- Forward iterates stay in the face. -/
private theorem param_fpowMem_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) {q : V3 × V3} (hq : q ∈ fv) (j : ℕ) :
    (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))^[j] q ∈ fv := by
  induction j with
  | zero => simpa using hq
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨c, hc, hcmem⟩ := param_ff_fwd_p35 hsub hparam ih
      rw [hc]
      exact hcmem

/-- Backward iterates stay in the face. -/
private theorem param_tpowMem_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite)
    {q : V3 × V3} (hq : q ∈ fv) (j : ℕ) :
    (sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)))^[j] q
      ∈ fv := by
  induction j with
  | zero => simpa using hq
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact param_tMem_p35 hsub hparam hfin ih

/-! ### The orbit agreement with the carrier (fv = HS.face d) -/

/-- The slice-carrier `ff` orbit of `d` agrees term-by-term with the
carrier `ff` orbit, which stays in the face. -/
private theorem param_orbitAgree_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hfv : fv = HS.face d) (j : ℕ) :
    (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))^[j] d
      = (ffOfHyp_p3 0 V E')^[j] d
    ∧ (ffOfHyp_p3 0 V E')^[j] d ∈ fv := by
  subst hfv
  have hstep : ∀ k : ℕ,
      (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)))^[k] d
        = (ffOfHyp_p3 0 V E')^[k] d
      ∧ (ffOfHyp_p3 0 V E')^[k] d ∈ HS.face d := by
    intro k
    induction k with
    | zero => exact ⟨rfl, ⟨0, rfl⟩⟩
    | succ k ih =>
        obtain ⟨heq, hmem⟩ := ih
        obtain ⟨c, hc1, hc2, hc3⟩ := param_carrierFF_p35 hsub hparam hmem
        refine ⟨?_, ?_⟩
        · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq,
            hc3, hc1]
        · rw [Function.iterate_succ_apply']
          exact fvStep_p35 HS hHS hmem
  exact hstep j

/-- The slice `ff` orbit of `d` covers the face. -/
private theorem param_orbitCover_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hfv : fv = HS.face d) (y : V3 × V3) (hy : y ∈ fv) :
    ∃ j : ℕ, (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))^[j] d = y := by
  subst hfv
  rw [DETERMINE_FV_p35 HS hHS d] at hy
  obtain ⟨k, hk⟩ := hy
  refine ⟨k, ?_⟩
  rw [(param_orbitAgree_p35 hsub hparam HS hHS rfl k).1]
  exact hk

/-- The slice `ff` map is injective on the face. -/
private theorem param_orbitInj_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) :
    Set.InjOn (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)) fv := by
  intro p hp q hq hpq
  obtain ⟨c₁, h₁, -⟩ := param_ff_fwd_p35 hsub hparam hp
  obtain ⟨c₂, h₂, -⟩ := param_ff_fwd_p35 hsub hparam hq
  rw [h₁, h₂] at hpq
  exact Prod.ext (param_injOn_p35 hsub hparam hp hq (congrArg Prod.fst hpq))
    (congrArg Prod.fst hpq)

/-- The period of the face cycle at the carrier dart. -/
private theorem param_periodD_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hfv : fv = HS.face d) :
    (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))^[fv.ncard] d = d
    ∧ ∀ i : ℕ, 0 < i → i < fv.ncard →
        (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))^[i] d ≠ d := by
  subst hfv
  have hmem : ∀ j : ℕ,
      (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
        (ePrime_p3 E' (HS.face d)))^[j] d ∈ HS.face d := by
    intro j
    obtain ⟨h1, h2⟩ := param_orbitAgree_p35 hsub hparam HS hHS rfl j
    rw [h1]
    exact h2
  refine period_of_cycle_p35 (param_orbitInj_p35 hsub hparam) hmem
    (fun y hy => param_orbitCover_p35 hsub hparam HS hHS rfl y hy)
    (fvFinite_p35 (V := V) (E := E') HS d)

/-! ### The face-cycle period bookkeeping -/

/-- `f^[k] q = q` for every face dart `q` (period propagates around). -/
private theorem param_fpowFix_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hfv : fv = HS.face d) {q : V3 × V3} (hq : q ∈ fv) :
    (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))^[fv.ncard] q = q := by
  subst hfv
  obtain ⟨hper, -⟩ := param_periodD_p35 hsub hparam HS hHS rfl
  have hk1 : 0 < (HS.face d).ncard := by
    by_contra h0
    have h0' : (HS.face d).ncard = 0 := by omega
    rw [Set.ncard_eq_zero (fvFinite_p35 (V := V) (E := E') HS d)] at h0'
    have hd0 : d ∈ HS.face d := ⟨0, rfl⟩
    rw [h0'] at hd0
    exact absurd hd0 (Set.notMem_empty d)
  obtain ⟨j, hj⟩ := param_orbitCover_p35 hsub hparam HS hHS rfl q hq
  have hj' := param_fmod_p35 hper j
  rw [← hj, hj']
  have hA : (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)))
      ^[(HS.face d).ncard + j % (HS.face d).ncard] d
      = (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)))
          ^[(HS.face d).ncard] ((ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
            (ePrime_p3 E' (HS.face d)))^[j % (HS.face d).ncard] d) :=
    Function.iterate_add_apply _ _ _ _
  rw [Nat.add_comm (HS.face d).ncard (j % (HS.face d).ncard)] at hA
  have hB : (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)))
      ^[j % (HS.face d).ncard + (HS.face d).ncard] d
      = (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)))
          ^[j % (HS.face d).ncard]
          ((ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
            (ePrime_p3 E' (HS.face d)))^[(HS.face d).ncard] d) :=
    Function.iterate_add_apply _ _ _ _
  rw [hB] at hA
  rw [hper] at hA
  rw [← hA]

/-- Cancel form: `t^[m] (f^[m] q) = q` on the face. -/
private theorem param_tCancel_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite) (m : ℕ)
    {q : V3 × V3} (hq : q ∈ fv) :
    (sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)))^[m]
        ((ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))^[m] q) = q := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply (f := sliceBack_p35 _),
        Function.iterate_succ_apply' (f := ffOfHyp_p3 0 (vPrime_p3 V fv)
          (ePrime_p3 E' fv)),
        param_tFwd_p35 hsub hparam hfin
          (param_fpowMem_p35 hsub hparam hq n), ih]

/-- `t^[m] q = f^[k-m] q` on the face (the backward cycle runs the
forward cycle in reverse). -/
private theorem param_tpowEq_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hfv : fv = HS.face d) {m : ℕ} (hm : m ≤ fv.ncard) {q : V3 × V3}
    (hq : q ∈ fv) :
    (sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)))^[m] q
      = (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))^[fv.ncard - m] q := by
  subst hfv
  have hfix := param_fpowFix_p35 hsub hparam HS hHS rfl hq
  have hmem : (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
        (ePrime_p3 E' (HS.face d)))^[(HS.face d).ncard - m] q
      ∈ HS.face d :=
    param_fpowMem_p35 hsub hparam hq _
  have hqeq : q = (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
        (ePrime_p3 E' (HS.face d)))^[m]
      ((ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
        (ePrime_p3 E' (HS.face d)))^[(HS.face d).ncard - m] q) := by
    rw [← Function.iterate_add_apply _ m ((HS.face d).ncard - m) q,
      show m + ((HS.face d).ncard - m) = (HS.face d).ncard from by omega, hfix]
  nth_rewrite 1 [hqeq]
  exact param_tCancel_p35 hsub hparam hfin m hmem

/-- `t^[k] q = q`: the backward cycle has the same period. -/
private theorem param_tpowFix_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hfv : fv = HS.face d) {q : V3 × V3} (hq : q ∈ fv) :
    (sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)))
        ^[fv.ncard] q = q := by
  subst hfv
  have hfin' : (HS.face d).Finite := fvFinite_p35 (V := V) (E := E') HS d
  rw [param_tpowEq_p35 hsub hparam hfin' HS hHS rfl (Nat.le_refl _) hq,
    show (HS.face d).ncard - (HS.face d).ncard = 0 from by omega]
  simp

/-- `f ∘ t = id` on the face. -/
private theorem param_ftMem_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hfv : fv = HS.face d) {q : V3 × V3} (hq : q ∈ fv) :
    ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)
        (sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)) q)
      = q := by
  subst hfv
  have hk1 : 1 ≤ (HS.face d).ncard := by
    have hd0 : d ∈ HS.face d := ⟨0, rfl⟩
    by_contra h0
    have h0' : (HS.face d).ncard = 0 := by omega
    rw [Set.ncard_eq_zero (fvFinite_p35 (V := V) (E := E') HS d)] at h0'
    rw [h0'] at hd0
    exact absurd hd0 (Set.notMem_empty d)
  have hfin' : (HS.face d).Finite := fvFinite_p35 (V := V) (E := E') HS d
  show (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)))^[1]
      ((sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
        (ePrime_p3 E' (HS.face d))))^[1] q) = q
  rw [param_tpowEq_p35 hsub hparam hfin' HS hHS rfl hk1 hq,
    ← Function.iterate_add_apply (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
      (ePrime_p3 E' (HS.face d))) 1 ((HS.face d).ncard - 1) q,
    show 1 + ((HS.face d).ncard - 1) = (HS.face d).ncard from by omega]
  exact param_fpowFix_p35 hsub hparam HS hHS rfl hq

/-- The forward map on a reversed face dart steps around the conjugate
cycle: `f^[j] (swap q) = swap (t^[j] q)`. -/
private theorem param_fSwapIter_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (j : ℕ) {q : V3 × V3}
    (hq : q ∈ fv) :
    (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))^[j] (q.2, q.1)
      = Prod.swap
          ((sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv)
            (ePrime_p3 E' fv)))^[j] q) := by
  induction j with
  | zero => simp [Prod.swap]
  | succ n ih =>
      rw [Function.iterate_succ_apply' (f := ffOfHyp_p3 0 (vPrime_p3 V fv)
          (ePrime_p3 E' fv)),
        Function.iterate_succ_apply' (f := sliceBack_p35 _), ih]
      show ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)
          (Prod.swap ((sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv)
            (ePrime_p3 E' fv)))^[n] q))
        = Prod.swap (sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv)
            (ePrime_p3 E' fv)) ((sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv)
              (ePrime_p3 E' fv)))^[n] q))
      simp only [sliceBack_p35, Function.comp_apply, Prod.swap_swap]

/-- `f^[k] (swap q) = swap q`: the conjugate cycle has the same period. -/
private theorem param_fSwapFix_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hfv : fv = HS.face d) {q : V3 × V3} (hq : q ∈ fv) :
    (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))^[fv.ncard] (q.2, q.1)
      = (q.2, q.1) := by
  subst hfv
  rw [param_fSwapIter_p35 hsub hparam _ hq,
    param_tpowFix_p35 hsub hparam HS hHS rfl hq]
  simp [Prod.swap]

/-! ### The face-map order and the orbit sets -/

/-- **EJRCFJD chain W4a** — the slice face map has order `fv.ncard`
(the `has_orders face_map k` conjunct of the sliced-carrier `dih2k`; HOL
chapter 3 order bookkeeping conditional on the chapter-2 interface
`faceCycleParam_p35`). -/
theorem SLICE_FF_ORD_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' (HS.face d)) :
    hasOrders_p3 (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
        (ePrime_p3 E' (HS.face d)) : V3 × V3 → V3 × V3) (HS.face d).ncard := by
  have hsub := fvSubsetDarts_p35 HS hHS hd
  refine ⟨?_, ?_⟩
  · intro i hi0 hilt hid
    exact (param_periodD_p35 hsub hparam HS hHS rfl).2 i hi0 hilt
      (congrFun hid d)
  · funext z
    by_cases hz : z ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face d))
        (vPrime_p3 V (HS.face d))
    · rw [SLICE_DARTS_EQ_p35 hsub hparam] at hz
      rcases hz with h | ⟨q, hq, rfl⟩
      · exact param_fpowFix_p35 hsub hparam HS hHS rfl h
      · exact param_fSwapFix_p35 hsub hparam HS hHS rfl hq
    · exact param_fOffIter_p35
        (show ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
              (ePrime_p3 E' (HS.face d)) z = z from by
          rw [ffOfHyp_p3, if_neg hz]) (HS.face d).ncard

/-- The face orbit set of a face dart is the whole face. -/
private theorem param_faceFv_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hfv : fv = HS.face d) {x : V3 × V3} (hx : x ∈ fv) :
    {z : V3 × V3 | ∃ n : ℕ,
        (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))^[n] x = z}
      = fv := by
  subst hfv
  obtain ⟨hper, -⟩ := param_periodD_p35 hsub hparam HS hHS rfl
  have hk1 : 0 < (HS.face d).ncard := by
    by_contra h0
    have h0' : (HS.face d).ncard = 0 := by omega
    rw [Set.ncard_eq_zero (fvFinite_p35 (V := V) (E := E') HS d)] at h0'
    have hd0 : d ∈ HS.face d := ⟨0, rfl⟩
    rw [h0'] at hd0
    exact absurd hd0 (Set.notMem_empty d)
  have hmodf := param_fmod_p35 (f := ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
    (ePrime_p3 E' (HS.face d))) (x := d) hper
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    exact param_fpowMem_p35 hsub hparam hx n
  · intro hz
    obtain ⟨i, hi⟩ := param_orbitCover_p35 hsub hparam HS hHS rfl z hz
    obtain ⟨i₀, hi₀⟩ := param_orbitCover_p35 hsub hparam HS hHS rfl x hx
    have hilt : i % (HS.face d).ncard < (HS.face d).ncard := Nat.mod_lt _ hk1
    have hi₀lt : i₀ % (HS.face d).ncard < (HS.face d).ncard :=
      Nat.mod_lt _ hk1
    have hi' := hmodf i
    have hi₀' := hmodf i₀
    have hx' : x = (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
        (ePrime_p3 E' (HS.face d)))^[i₀ % (HS.face d).ncard] d :=
      hi₀.symm.trans hi₀'
    have hz' : z = (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
        (ePrime_p3 E' (HS.face d)))^[i % (HS.face d).ncard] d :=
      hi.symm.trans hi'
    rcases Nat.lt_or_ge (i₀ % (HS.face d).ncard) (i % (HS.face d).ncard)
      with hcmp | hcmp
    · refine ⟨i % (HS.face d).ncard - i₀ % (HS.face d).ncard, ?_⟩
      rw [hx', ← Function.iterate_add_apply,
        show i % (HS.face d).ncard - i₀ % (HS.face d).ncard
          + i₀ % (HS.face d).ncard = i % (HS.face d).ncard from by omega, hz']
    · refine ⟨i % (HS.face d).ncard + (HS.face d).ncard
          - i₀ % (HS.face d).ncard, ?_⟩
      rw [hx', Nat.add_sub_assoc (show i₀ % (HS.face d).ncard
          ≤ (HS.face d).ncard from by omega), ← Function.iterate_add_apply,
        show i % (HS.face d).ncard + ((HS.face d).ncard
            - i₀ % (HS.face d).ncard) + i₀ % (HS.face d).ncard
          = i % (HS.face d).ncard + (HS.face d).ncard from by omega,
        Function.iterate_add_apply, hper, hz']

/-- The face orbit set of a reversed face dart is the reversed image. -/
private theorem param_faceSwap_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hfv : fv = HS.face d) {q : V3 × V3} (hq : q ∈ fv) :
    {z : V3 × V3 | ∃ n : ℕ,
        (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))^[n] (q.2, q.1) = z}
      = (fun q : V3 × V3 => (q.2, q.1)) '' fv := by
  subst hfv
  obtain ⟨hper, -⟩ := param_periodD_p35 hsub hparam HS hHS rfl
  have hk1 : 0 < (HS.face d).ncard := by
    by_contra h0
    have h0' : (HS.face d).ncard = 0 := by omega
    rw [Set.ncard_eq_zero (fvFinite_p35 (V := V) (E := E') HS d)] at h0'
    have hd0 : d ∈ HS.face d := ⟨0, rfl⟩
    rw [h0'] at hd0
    exact absurd hd0 (Set.notMem_empty d)
  have hmodf := param_fmod_p35 (f := ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
    (ePrime_p3 E' (HS.face d))) (x := d) hper
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    rw [param_fSwapIter_p35 hsub hparam n hq]
    exact ⟨(sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
      (ePrime_p3 E' (HS.face d))))^[n] q,
      param_tpowMem_p35 hsub hparam hfin hq n, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    show ∃ n : ℕ,
        (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
          (ePrime_p3 E' (HS.face d)))^[n] (q.2, q.1) = (r.2, r.1)
    obtain ⟨i, hi⟩ := param_orbitCover_p35 hsub hparam HS hHS rfl r hr
    obtain ⟨i₀, hi₀⟩ := param_orbitCover_p35 hsub hparam HS hHS rfl q hq
    have hilt : i % (HS.face d).ncard < (HS.face d).ncard := Nat.mod_lt _ hk1
    have hi₀lt : i₀ % (HS.face d).ncard < (HS.face d).ncard :=
      Nat.mod_lt _ hk1
    have hi' := hmodf i
    have hi₀' := hmodf i₀
    have hq' : q = (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
        (ePrime_p3 E' (HS.face d)))^[i₀ % (HS.face d).ncard] d :=
      hi₀.symm.trans hi₀'
    have hr' : r = (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
        (ePrime_p3 E' (HS.face d)))^[i % (HS.face d).ncard] d :=
      hi.symm.trans hi'
    rcases Nat.lt_or_ge (i₀ % (HS.face d).ncard) (i % (HS.face d).ncard)
      with hcmp | hcmp
    · refine ⟨(HS.face d).ncard
          - (i % (HS.face d).ncard - i₀ % (HS.face d).ncard), ?_⟩
      rw [param_fSwapIter_p35 hsub hparam _ hq,
        param_tpowEq_p35 hsub hparam hfin HS hHS rfl (by omega) hq, hq',
        ← Function.iterate_add_apply,
        show (HS.face d).ncard
            - ((HS.face d).ncard - (i % (HS.face d).ncard
              - i₀ % (HS.face d).ncard)) + i₀ % (HS.face d).ncard
          = i % (HS.face d).ncard from by omega]
      exact congrArg Prod.swap hr'.symm
    · refine ⟨i₀ % (HS.face d).ncard - i % (HS.face d).ncard, ?_⟩
      rw [param_fSwapIter_p35 hsub hparam _ hq,
        param_tpowEq_p35 hsub hparam hfin HS hHS rfl (by omega) hq, hq',
        ← Function.iterate_add_apply,
        show (HS.face d).ncard
            - (i₀ % (HS.face d).ncard - i % (HS.face d).ncard)
          + i₀ % (HS.face d).ncard
          = i % (HS.face d).ncard + (HS.face d).ncard from by omega,
        Function.iterate_add_apply, hper]
      exact congrArg Prod.swap hr'.symm

/-! ### The node-map image swaps the two cycles -/

/-- The node-map image of the face is the reversed image. -/
private theorem param_nnImageFv_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite) :
    nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) '' fv
      = (fun q : V3 × V3 => (q.2, q.1)) '' fv := by
  apply Set.Subset.antisymm
  · rintro z ⟨q, hq, rfl⟩
    obtain ⟨a, ha, hnn, -⟩ := param_nnFwd_p35 hsub hparam hfin hq
    rw [hnn]
    exact ⟨(a, q.1), ha, rfl⟩
  · rintro z ⟨q, hq, rfl⟩
    obtain ⟨c, hfc, hfcmem⟩ := param_ff_fwd_p35 hsub hparam hq
    obtain ⟨a, ha, hnn, -⟩ := param_nnFwd_p35 hsub hparam hfin hfcmem
    have hnn' : nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (q.2, c)
        = (q.2, a) := hnn
    have hq1 : q.1 = a :=
      param_injOn_p35 hsub hparam hq ha (rfl : q.2 = (a, q.2).2)
    refine ⟨(q.2, c), hfcmem, ?_⟩
    show nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (q.2, c)
      = (q.2, q.1)
    rw [hnn', hq1]

/-- The node-map image of the reversed image is the face. -/
private theorem param_nnImageSwap_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hfv : fv = HS.face d) :
    nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) ''
        (fun q : V3 × V3 => (q.2, q.1)) '' fv
      = fv := by
  ext z
  constructor
  · rintro ⟨z', ⟨q, hq, rfl⟩, hnn⟩
    rw [param_nnSwap_p35 hsub hparam hfin hq] at hnn
    obtain ⟨c, hc, hcmem⟩ := param_ff_fwd_p35 hsub hparam hq
    rw [← hnn, hc]
    exact hcmem
  · intro hz
    refine ⟨Prod.swap (sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv)
      (ePrime_p3 E' fv)) z),
      ⟨sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)) z,
        param_tMem_p35 hsub hparam hfin hz, rfl⟩, ?_⟩
    show nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)
        ((sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv)
          (ePrime_p3 E' fv)) z).2,
        (sliceBack_p35 (ffOfHyp_p3 0 (vPrime_p3 V fv)
          (ePrime_p3 E' fv)) z).1) = z
    rw [param_nnSwap_p35 hsub hparam hfin (param_tMem_p35 hsub hparam hfin hz)]
    exact param_ftMem_p35 hsub hparam HS hHS hfv hz

/-- **EJRCFJD chain W4a** — the `dih2k` darts-covering conjunct: every
slice dart's face together with its node-map image covers the whole slice
dart set (`↑darts = face x ∪ nodeMap '' face x`). -/
theorem SLICE_DARTS_COVER_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' (HS.face d)) (x : V3 × V3)
    (hx : x ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face d))
      (vPrime_p3 V (HS.face d))) :
    dartsOfHyp_p3 (ePrime_p3 E' (HS.face d)) (vPrime_p3 V (HS.face d))
      = {z : V3 × V3 | ∃ n : ℕ,
          (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
            (ePrime_p3 E' (HS.face d)))^[n] x = z}
        ∪ (nnOfHyp_p3 0 (vPrime_p3 V (HS.face d))
            (ePrime_p3 E' (HS.face d)) ''
          {z : V3 × V3 | ∃ n : ℕ,
            (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
              (ePrime_p3 E' (HS.face d)))^[n] x = z}) := by
  have hsub := fvSubsetDarts_p35 HS hHS hd
  have hfin := fvFinite_p35 (V := V) (E := E') HS d
  rw [SLICE_DARTS_EQ_p35 hsub hparam] at hx
  rcases hx with hxf | ⟨q, hq, rfl⟩
  · rw [param_faceFv_p35 hsub hparam HS hHS rfl hxf,
      param_nnImageFv_p35 hsub hparam hfin, SLICE_DARTS_EQ_p35 hsub hparam]
  · rw [param_faceSwap_p35 hsub hparam hfin HS hHS rfl hq,
      param_nnImageSwap_p35 hsub hparam hfin HS hHS rfl,
      SLICE_DARTS_EQ_p35 hsub hparam, Set.union_comm]

/-! ### The slice-carrier `Hypermap` witness -/

/-- **EJRCFJD chain W4a** — the slice carrier exists (the `HS_EXISTS`
construction localized to the slice vertex/edge sets): the `Hypermap`
whose maps are the slice `ee`/`nn`/`ff` pieces.  The three `PermutesOn`
fields are the off-dart identity branches; `comp_eq_one` is the per-dart
`edge ∘ node ∘ face = id` three-step computation. -/
theorem SLICE_HYP_EXISTS_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite)
    (hne : fv.Nonempty) :
    ∃ HS' : Hypermap (V3 × V3),
      IsHypE_p35 (vPrime_p3 V fv) (ePrime_p3 E' fv) HS' := by
  have hdarts : dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)
      = fv ∪ (fun q : V3 × V3 => (q.2, q.1)) '' fv :=
    SLICE_DARTS_EQ_p35 hsub hparam
  have hfinD : (dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)).Finite := by
    rw [hdarts]
    exact hfin.union (Set.Finite.image (fun q : V3 × V3 => (q.2, q.1)) hfin)
  have hmemD : ∀ z ∈ fv, z ∈ dartsOfHyp_p3 (ePrime_p3 E' fv)
      (vPrime_p3 V fv) := fun z hz => by rw [hdarts]; exact Set.mem_union_left _ hz
  have hmemDsw : ∀ z ∈ fv, (z.2, z.1) ∈ dartsOfHyp_p3 (ePrime_p3 E' fv)
      (vPrime_p3 V fv) := fun z hz => by
    rw [hdarts]; exact Set.mem_union_right _ ⟨z, hz, rfl⟩
  have hnn2 := (SLICE_NN_ORD2_p35 hsub hparam hfin hne).2
  have hnnfix : ∀ z : V3 × V3,
      nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)
        (nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) z) = z := by
    intro z
    simpa using congrFun hnn2 z
  have hmapNN : ∀ z ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv),
      nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) z
        ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv) := by
    intro z hz
    rw [hdarts] at hz
    rcases hz with h | ⟨q, hq, rfl⟩
    · obtain ⟨a, ha, hnn, -⟩ := param_nnFwd_p35 hsub hparam hfin h
      rw [hnn]
      exact hmemDsw (a, z.1) ha
    · rw [param_nnSwap_p35 hsub hparam hfin hq]
      obtain ⟨c, hc, hcmem⟩ := param_ff_fwd_p35 hsub hparam hq
      rw [hc]
      exact hmemD _ hcmem
  have hBijNN : Set.BijOn (nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))
      (dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv))
      (dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)) := by
    refine ⟨hmapNN, ?_, fun b hb => ⟨nnOfHyp_p3 0 (vPrime_p3 V fv)
      (ePrime_p3 E' fv) b, hmapNN b hb, hnnfix b⟩⟩
    intro a ha b hb hab
    have h1 := congrArg (nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)) hab
    rw [hnnfix a, hnnfix b] at h1
    exact h1
  have hmapFF : ∀ z ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv),
      ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) z
        ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv) := by
    intro z hz
    rw [hdarts] at hz
    rcases hz with h | ⟨q, hq, rfl⟩
    · obtain ⟨c, hc, hcmem⟩ := param_ff_fwd_p35 hsub hparam h
      rw [hc]
      exact hmemD _ hcmem
    · obtain ⟨a, ha, hfs⟩ := param_fswap_p35 hsub hparam hfin hq
      rw [hfs]
      exact hmemDsw (a, q.1) ha
  have hBijFF : Set.BijOn (ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv))
      (dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv))
      (dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)) := by
    refine ⟨hmapFF, ?_, ?_⟩
    · intro a ha b hb hab
      rw [hdarts] at ha hb
      rcases ha with hfa | ⟨p, hp, rfl⟩ <;> rcases hb with hfb | ⟨q, hq, rfl⟩
      · obtain ⟨c₁, hc₁, hcm₁⟩ := param_ff_fwd_p35 hsub hparam hfa
        obtain ⟨c₂, hc₂, hcm₂⟩ := param_ff_fwd_p35 hsub hparam hfb
        rw [hc₁, hc₂] at hab
        exact Prod.ext (param_injOn_p35 hsub hparam hfa hfb
          (congrArg Prod.fst hab)) (congrArg Prod.fst hab)
      · obtain ⟨c, hc, hcmem⟩ := param_ff_fwd_p35 hsub hparam hfa
        obtain ⟨a', ha', hfs⟩ := param_fswap_p35 hsub hparam hfin hq
        have hfs' : ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (q.2, q.1)
            = (q.1, a') := hfs
        rw [hc, hfs'] at hab
        have hfst : a.2 = q.1 := congrArg Prod.fst hab
        have hqeq : (a.2, c) = q :=
          param_fstInj_p35 hsub hparam hfin hcmem hq hfst
        rw [← hfst] at hab ha'
        have hc_eq : c = a' := congrArg Prod.snd hab
        rw [← hc_eq] at ha'
        exact absurd ha' (hparam.2.1 (a.2, c) hcmem)
      · obtain ⟨a', ha', hfs⟩ := param_fswap_p35 hsub hparam hfin hp
        obtain ⟨c, hc, hcmem⟩ := param_ff_fwd_p35 hsub hparam hfb
        have hfs' : ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (p.2, p.1)
            = (p.1, a') := hfs
        rw [hfs', hc] at hab
        have hfst : p.1 = b.2 := congrArg Prod.fst hab
        have hsnd : a' = c := congrArg Prod.snd hab
        rw [← hfst, ← hsnd] at hcmem
        exact absurd ha' (hparam.2.1 (p.1, a') hcmem)
      · obtain ⟨a', ha', hfs₁⟩ := param_fswap_p35 hsub hparam hfin hp
        obtain ⟨a'₂, ha'₂, hfs₂⟩ := param_fswap_p35 hsub hparam hfin hq
        have hfs₁' : ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (p.2, p.1)
            = (p.1, a') := hfs₁
        have hfs₂' : ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (q.2, q.1)
            = (q.1, a'₂) := hfs₂
        rw [hfs₁', hfs₂'] at hab
        have hp1q1 : p.1 = q.1 := by
          have h := congrArg Prod.fst hab
          simpa using h
        exact congrArg (fun r : V3 × V3 => (r.2, r.1))
          (param_fstInj_p35 hsub hparam hfin hp hq hp1q1)
    · intro b hb
      rw [hdarts] at hb
      rcases hb with hb' | ⟨q, hq, rfl⟩
      · obtain ⟨a, c, hac, hin, hout, hEE, -, -⟩ :=
          param_nodeEE_p35 hsub hparam hfin ⟨b, hb', rfl⟩
        have hac4 := (azimCycle_pairEE_p35 hEE hac).2.2.1
        have hval : ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (a, b.1)
            = (b.1, c) := by
          rw [ffOfHyp_p3, if_pos (hmemD _ hin), hac4]
        have hpre : (b.1, c) = b :=
          param_fstInj_p35 hsub hparam hfin hout hb' rfl
        exact ⟨(a, b.1), hmemD _ hin, by rw [hval]; exact hpre⟩
      · obtain ⟨c, hc, hcmem⟩ := param_ff_fwd_p35 hsub hparam hq
        obtain ⟨a', ha', hfs⟩ := param_fswap_p35 hsub hparam hfin hcmem
        have hfs' : ffOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (c, q.2)
            = (q.2, a') := hfs
        have ha'q : q.1 = a' := param_injOn_p35 hsub hparam hq ha' rfl
        exact ⟨(c, q.2), hmemDsw (q.2, c) hcmem, by
          rw [hfs']
          show (q.2, a') = (q.2, q.1)
          rw [ha'q]⟩
  refine ⟨⟨hfinD.toFinset, eePermOfHyp_p35 0 (vPrime_p3 V fv)
    (ePrime_p3 E' fv), permOfBijOn_p35 _ hBijNN, permOfBijOn_p35 _ hBijFF,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    exact eeOfHyp_apply_notmem_p35 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)
      (fun hc => hz ((hfinD.mem_toFinset).mpr hc))
  · intro z hz
    exact permOfBijOn_apply_notmem_p35
      (fun hc => hz ((hfinD.mem_toFinset).mpr hc))
  · intro z hz
    exact permOfBijOn_apply_notmem_p35
      (fun hc => hz ((hfinD.mem_toFinset).mpr hc))
  · refine Equiv.ext fun z => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    by_cases hz : z ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)
    · rw [hdarts] at hz
      rcases hz with h | ⟨q, hq, rfl⟩
      · obtain ⟨c, hc, hcmem⟩ := param_ff_fwd_p35 hsub hparam h
        obtain ⟨a₀, ha₀, hnn₀, -⟩ := param_nnFwd_p35 hsub hparam hfin hcmem
        have hnn₀' : nnOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (z.2, c)
            = (z.2, a₀) := hnn₀
        have ha₀z : z.1 = a₀ := param_injOn_p35 hsub hparam h ha₀
          (rfl : z.2 = (a₀, z.2).2)
        have hcmemD : (z.2, c) ∈ dartsOfHyp_p3 (ePrime_p3 E' fv)
            (vPrime_p3 V fv) := hmemD _ hcmem
        rw [permOfBijOn_apply_mem_p35 (hmemD _ h), hc,
          permOfBijOn_apply_mem_p35 hcmemD, hnn₀']
        show eeOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (z.2, a₀) = z
        rw [eeOfHyp_apply_mem_p35 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)
          (hmemDsw (a₀, z.2) ha₀)]
        show (a₀, z.2) = z
        rw [← ha₀z]
      · obtain ⟨a, ha, hfs⟩ := param_fswap_p35 hsub hparam hfin hq
        obtain ⟨a₂, c₂, hac, hin, hout, hEE, -, -⟩ :=
          param_nodeEE_p35 hsub hparam hfin ⟨q, hq, rfl⟩
        have ha₂ : a₂ = a := param_injOn_p35 hsub hparam hin ha rfl
        have hc₂ : c₂ = q.2 := congrArg Prod.snd
          (param_fstInj_p35 hsub hparam hfin hout hq rfl)
        rw [ha₂, hc₂] at hEE hac
        have hnnD : (q.1, a) ∈ dartsOfHyp_p3 (ePrime_p3 E' fv)
            (vPrime_p3 V fv) := hmemDsw (a, q.1) ha
        have hzq : azimCycle_p3 {a, q.2} 0 q.1 a = q.2 := by
          have hz := (azimCycle_pairEE_p35 hEE hac).1
          rw [hEE] at hz
          exact hz
        rw [permOfBijOn_apply_mem_p35 (hmemDsw q hq), hfs,
          permOfBijOn_apply_mem_p35 hnnD, nnOfHyp_p3, if_pos hnnD]
        show eeOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)
            (q.1, azimCycle_p3 (EE_p3 q.1 (ePrime_p3 E' fv)) 0 q.1 a)
          = (q.2, q.1)
        rw [hEE, hzq]
        show eeOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) (q.1, q.2)
          = (q.2, q.1)
        rw [eeOfHyp_apply_mem_p35 0 (vPrime_p3 V fv) (ePrime_p3 E' fv)
          (hmemD q hq)]
    · rw [permOfBijOn_apply_notmem_p35 hz, permOfBijOn_apply_notmem_p35 hz]
      show eeOfHyp_p3 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) z = z
      exact eeOfHyp_apply_notmem_p35 0 (vPrime_p3 V fv) (ePrime_p3 E' fv) hz
  · rw [IsHypE_p35]
    refine ⟨hfinD.coe_toFinset, rfl, ?_, ?_⟩
    · funext z
      by_cases hz : z ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)
      · rw [permOfBijOn_apply_mem_p35 hz, nnOfHyp_p3, if_pos hz]
      · rw [permOfBijOn_apply_notmem_p35 hz, nnOfHyp_p3, if_neg hz]
    · funext z
      by_cases hz : z ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)
      · rw [permOfBijOn_apply_mem_p35 hz, ffOfHyp_p3, if_pos hz]
      · rw [permOfBijOn_apply_notmem_p35 hz, ffOfHyp_p3, if_neg hz]

/-! ### The sliced-carrier `dih2k` and the conditional assembly -/

/-- **EJRCFJD chain W4a** — the sliced carrier is a `dih2k` hypermap of
order `fv.ncard` (HOL chapter 3, `LOCALIZE_PRESERVE_FACE` tail + order
bookkeeping): card `= 2k`, the darts covering, the face order `k`, and the
two order-2 maps — all conditional only on `faceCycleParam_p35`. -/
theorem SLICE_DIH2K_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' (HS.face d))
    (HS' : Hypermap (V3 × V3))
    (hHS' : IsHypE_p35 (vPrime_p3 V (HS.face d))
      (ePrime_p3 E' (HS.face d)) HS') :
    dih2k_p3 HS' (HS.face d).ncard := by
  have hsub := fvSubsetDarts_p35 HS hHS hd
  have hfin := fvFinite_p35 (V := V) (E := E') HS d
  have hd0 : d ∈ HS.face d := ⟨0, rfl⟩
  have hne : (HS.face d).Nonempty := ⟨d, hd0⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Set.ncard_coe_finset (s := HS'.darts), hHS'.1]
    exact SLICE_DARTS_CARD_p35 hsub hparam hfin
  · intro x hx
    have hmemD : x ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face d))
        (vPrime_p3 V (HS.face d)) := by
      rw [← hHS'.1]; exact Finset.mem_coe.mp hx
    have hface : HS'.face x = {z : V3 × V3 | ∃ n : ℕ,
        (ffOfHyp_p3 0 (vPrime_p3 V (HS.face d))
          (ePrime_p3 E' (HS.face d)))^[n] x = z} := by
      rw [Hypermap.face, orbitMap]
      ext z
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨n, hn⟩
        rw [faceIter_ff_p35 HS' hHS' n x] at hn
        exact ⟨n, hn⟩
      · rintro ⟨n, hn⟩
        rw [← faceIter_ff_p35 HS' hHS' n x] at hn
        exact ⟨n, hn⟩
    rw [hHS'.1, hface, hHS'.2.2.1,
      SLICE_DARTS_COVER_p35 HS hHS hd hparam x hmemD]
  · rw [hHS'.2.2.2]
    exact SLICE_FF_ORD_p35 HS hHS hd hparam
  · rw [hHS'.2.1]
    exact SLICE_EE_ORD2_p35 hsub hparam hne
  · rw [hHS'.2.2.1]
    exact SLICE_NN_ORD2_p35 hsub hparam hfin hne

/-- **EJRCFJD chain W4a** — HOL `HAFL_CIRCLE_FORM_LOCAL_FAN`
(local_lemmas1.hl:3077), conditional closed: given the carrier at the
slicing edge set, the FAN of the carrier (chapter 1,
`FAN_V_PRIME_E_PRIME_p35`), the face-cycle parametrization of the slice
face (chapter 2 interface, `faceCycleParam_p35` — the geometric deep
water), a sliced-carrier hypermap, and its membership dart, the slice face
is a local fan: `LOCALIZE_PRESERVE_FACE_p35` (face localization) +
`SLICE_DIH2K_p35` (the `dih2k` transfer) feed `HAFL_RED_p35`. -/
theorem HAFL_CIRCLE_FORM_LOCAL_FAN_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    (hfan : Kepler.Text.Fan.FAN 0 V E')
    {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' (HS.face d))
    (HS' : Hypermap (V3 × V3))
    (hHS' : IsHypE_p35 (vPrime_p3 V (HS.face d))
      (ePrime_p3 E' (HS.face d)) HS')
    (hd' : d ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face d))
      (vPrime_p3 V (HS.face d))) :
    localFan_p3 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d))
      (HS.face d) :=
  HAFL_RED_p35 HS hHS hfan hd HS' hHS' hd'
    (LOCALIZE_PRESERVE_FACE_p35 HS hHS hd hparam HS' hHS' hd')
    (SLICE_DIH2K_p35 HS hHS hd hparam HS' hHS')

/-- **EJRCFJD chain W4a** — HOL `HAFL_CIRCLE_FORM_LOCAL_FAN2`
(local_lemmas1.hl:3742): both half faces of the slicing are local fans at
their own sliced carriers — two `HAFL_CIRCLE_FORM_LOCAL_FAN_p35`
assemblies (the symmetric `INSERT_COMM` step of the HOL original). -/
theorem HAFL2_CIRCLE_FORM_LOCAL_FAN_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    (hfan : Kepler.Text.Fan.FAN 0 V E')
    {dv dw : V3 × V3} (hdv : dv ∈ dartsOfHyp_p3 E' V)
    (hdw : dw ∈ dartsOfHyp_p3 E' V)
    (hparamv : faceCycleParam_p35 V E' (HS.face dv))
    (hparamw : faceCycleParam_p35 V E' (HS.face dw))
    (HSv' : Hypermap (V3 × V3))
    (hHSv' : IsHypE_p35 (vPrime_p3 V (HS.face dv))
      (ePrime_p3 E' (HS.face dv)) HSv')
    (hdv' : dv ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face dv))
      (vPrime_p3 V (HS.face dv)))
    (HSw' : Hypermap (V3 × V3))
    (hHSw' : IsHypE_p35 (vPrime_p3 V (HS.face dw))
      (ePrime_p3 E' (HS.face dw)) HSw')
    (hdw' : dw ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face dw))
      (vPrime_p3 V (HS.face dw))) :
    localFan_p3 (vPrime_p3 V (HS.face dv)) (ePrime_p3 E' (HS.face dv))
        (HS.face dv)
      ∧ localFan_p3 (vPrime_p3 V (HS.face dw)) (ePrime_p3 E' (HS.face dw))
        (HS.face dw) :=
  ⟨HAFL_CIRCLE_FORM_LOCAL_FAN_p35 HS hHS hfan hdv hparamv HSv' hHSv' hdv',
    HAFL_CIRCLE_FORM_LOCAL_FAN_p35 HS hHS hfan hdw hparamw HSw' hHSw' hdw'⟩

/-! ## EJRCFJD chain W4b — the `faceCycleParam_p35` discharge (the half-circle
interface, layered)

HOL chapter 2 (the half-circle orbit parametrization, `LOOP_SET_DETER_FIRTS_ELMS`
neighbourhood, local_lemmas.hl:3100–3160 / local_lemmas1.hl:2698–3260) is here
reduced to its exact geometric residue.  The four conjuncts of the W3b2
interface close **purely** from:

1. `Graph E'` — kills every degenerate dart (the `ord_pairs` branch has an
   edge of cardinality one; the `self_pairs` branch is a fixed point of `ff`,
   dead against the step determination);
2. `hstep` — the carrier face step of every face dart is a genuine
   `(p.2, c)` pair with `c ≠ p.1` (no back-steps).  This is supplied
   dart-by-dart: at interior-head darts by the two-element kit
   (`param_stepTwo_p35`), at the two diagonal darts by the W3a
   `FACE_MAP_*_p35` items under their sector-placement premises — the
   wiring adapters `param_stepDiagIn_p35` / `param_stepDiagTurn_p35`;
3. `hvisit` — the face visits each node at most once (`Prod.fst` is
   injective on the face).  **This is the honest geometric residue**: the
   half-circle simple-cycle content of HOL chapter 2 (node-revisit is
   combinatorially consistent with the carrier hypermap, and is excluded
   only by the azim/sector analysis of the slicing wave).  From `hvisit`
   and the injectivity of the permutation `HS.faceMap` the in-dart
   uniqueness (and the reversed-dart exclusion) follow for free.

The in-dart uniqueness argument: two face darts with the same second
coordinate step (by `hstep`) to two face darts with the same first
coordinate, which coincide by `hvisit`; the carrier face map is a
permutation, hence injective, so the two darts coincide. -/

/-- **EJRCFJD chain W4b (main)** — the `faceCycleParam_p35` discharge: all
four conjuncts close purely from `Graph E'`, the per-dart step
determination `hstep` (two-element kit at interior darts, the W3a
`FACE_MAP_*_p35` sector placements at the two diagonal darts), and the
node-visit injectivity `hvisit` (the half-circle simple-cycle content,
the geometric residue of HOL chapter 2). -/
theorem FACE_CYCLE_PARAM_p35 {V : Set V3} {E' : Set (Set V3)}
    (hgraph : Kepler.Text.Fan.Graph E')
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V)
    (hstep : ∀ p ∈ HS.face d, ∃ c : V3, ffOfHyp_p3 0 V E' p = (p.2, c) ∧ c ≠ p.1)
    (hvisit : Set.InjOn Prod.fst (HS.face d)) :
    faceCycleParam_p35 V E' (HS.face d) := by
  have hsub : HS.face d ⊆ dartsOfHyp_p3 E' V := fvSubsetDarts_p35 HS hHS hd
  have hclose : ∀ p ∈ HS.face d, ffOfHyp_p3 0 V E' p ∈ HS.face d :=
    fun p hp => fvStep_p35 HS hHS hp
  have hfinj : Function.Injective (ffOfHyp_p3 0 V E') := by
    rw [← hHS.2.2.2]
    exact HS.faceMap.injective
  -- conjunct 1: no degenerate face dart
  have hnd : ∀ p ∈ HS.face d, p.1 ≠ p.2 := by
    intro p hp
    rcases hsub hp with hord | hself
    · exact graph_ne_diag_p35 hgraph hord
    · exfalso
      obtain ⟨c, hc, hcp⟩ := hstep p hp
      rw [ffOfHyp_p3, if_pos (hsub hp)] at hc
      have hEEe : EE_p3 p.2 E' = ∅ := by rw [← hself.1]; exact hself.2.2
      rw [hEEe] at hc
      rw [ivsAzimCycle_p3, if_pos rfl] at hc
      exact hcp (congrArg Prod.snd hc.symm)
  refine ⟨hnd, ?_, ?_, ?_⟩
  · -- conjunct 2: no reversed face dart
    intro q hq hrev
    obtain ⟨c, hc, hcp⟩ := hstep q hq
    have hfc : (q.2, c) ∈ HS.face d := by rw [← hc]; exact hclose q hq
    exact hcp (congrArg Prod.snd (hvisit hfc hrev rfl))
  · -- conjunct 3: the forward step and the two-element slice neighbour set
    intro p hp
    obtain ⟨c, hc, hcp⟩ := hstep p hp
    have hfc : (p.2, c) ∈ HS.face d := by rw [← hc]; exact hclose p hp
    refine ⟨c, Ne.symm hcp, hfc, ?_⟩
    rw [sliceEE_char_p35 hsub hnd p.2]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hz | hz)
      · exact Or.inr (congrArg Prod.snd (hvisit hfc hz rfl)).symm
      · -- in-dart uniqueness: both darts step to out-darts at `p.2`
        obtain ⟨c₂, hc₂, -⟩ := hstep (z, p.2) hz
        have hfc₂ : (p.2, c₂) ∈ HS.face d := by rw [← hc₂]; exact hclose _ hz
        have heq := hvisit hfc₂ hfc rfl
        exact Or.inl (congrArg Prod.fst
          (hfinj (hc₂.trans (heq.trans hc.symm))))
    · rintro (hz | hz)
      · exact Or.inr (by rw [hz]; exact hp)
      · exact Or.inl (by rw [hz]; exact hfc)
  · -- conjunct 4: the carrier face step is the pair-valued forward step
    intro p hp
    obtain ⟨c, hc, -⟩ := hstep p hp
    exact ⟨c, hc, by rw [← hc]; exact hclose p hp⟩

/-- **EJRCFJD chain W4b (corollary)** — the W4a conditional assembly with
the parametrization discharged from the half-circle interface: the slice
face of the augmented carrier is a local fan.  This closes the HAFL chain
up to the two named inputs of `FACE_CYCLE_PARAM_p35`. -/
theorem HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35 {V : Set V3} {E' : Set (Set V3)}
    (hgraph : Kepler.Text.Fan.Graph E')
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    (hfan : Kepler.Text.Fan.FAN 0 V E')
    {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V)
    (hstep : ∀ p ∈ HS.face d, ∃ c : V3, ffOfHyp_p3 0 V E' p = (p.2, c) ∧ c ≠ p.1)
    (hvisit : Set.InjOn Prod.fst (HS.face d))
    (HS' : Hypermap (V3 × V3))
    (hHS' : IsHypE_p35 (vPrime_p3 V (HS.face d))
      (ePrime_p3 E' (HS.face d)) HS')
    (hd' : d ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face d))
      (vPrime_p3 V (HS.face d))) :
    localFan_p3 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d))
      (HS.face d) :=
  HAFL_CIRCLE_FORM_LOCAL_FAN_p35 HS hHS hfan hd
    (FACE_CYCLE_PARAM_p35 hgraph HS hHS hd hstep hvisit) HS' hHS' hd'

end Kepler.Text
