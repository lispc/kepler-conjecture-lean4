/-
Kepler.Text.Local.LA35.Qknvmlb3Kit — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.EjrcfjdClosed

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## QKNVMLB2 step kit (source 5522-7735; the mkj = false branch)

Steps for the dsv superadditivity along the slice: 01 not-ear + negative-sign
dsv form; 02 the corner split of the J-sum; 03 nonnegativity of the J-sum
term; 04 the half-slice corner J-edge is the mkj flag; 05 re-indexing of the
half-slice interior J-sum to the s-frame (SUM_EQ_GENERAL); 06 the mkj =
false branch of QKNVMLB2 assembled from 01-05) and 07 the mkj = true branch
(HOL 6135-7735: ear / non-ear half dsv forms with the live diagonal corner
terms, the both-ears subcase via the DIST_DIAG argument under the live flag);
`QKNVMLB2_p35` below assembles both branches through the flag-mkj bridge
`q2flagEq`, all inside the standard three. -/


open scoped BigOperators

theorem QKNVMLB2_step06_mkjFalse_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv vv' vv'' : ℕ → V3)
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) (hd : s.d ≤ d' + d'')
    (hmkj : ¬mkj) :
    dsvV39 s vv ≤ dsvV39 s' vv' + dsvV39 s'' vv'' := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have h3k : 3 < s.k := SCS_K_PRIME_CASE_3_p35 s p q hscs hdiag
  have hge' := SCS_K_PRIME_LE_GE_p35 s p q d' mkj hscs hdiag s' hs'.symm
  have hdiag2 : scsDiag s.k q p :=
    ⟨fun e => hdiag.1 e.symm, fun e => hdiag.2.2 e.symm, fun e => hdiag.2.1 e.symm⟩
  have hge'' := SCS_K_PRIME_LE_GE_p35 s q p d'' mkj hscs hdiag2 s'' hs''.symm
  have hk'l : s'.k < s.k := hge'.2.2
  have hk''l : s''.k < s.k := hge''.2.2
  -- the two translated interior windows
  set T1 : Set ℕ :=
    {j | ∃ i, i < s'.k - 1 ∧ s'.J i (i + 1) ∧ j = (i + p % s.k) % s.k} with hT1def
  set T2 : Set ℕ :=
    {j | ∃ i, i < s''.k - 1 ∧ s''.J i (i + 1) ∧ j = (i + q % s.k) % s.k} with hT2def
  -- (a) both windows sit inside the J-index set of s
  have hT1J : T1 ⊆ {j | j < s.k ∧ s.J j (j + 1)} := by
    rintro j ⟨i, hi, hJi, hj⟩
    rw [hj]
    refine ⟨Nat.mod_lt _ hk0, ?_⟩
    exact SCS_J_PRIME_SUBSET_SCS_J_p35 s s' p q d' mkj hs' hscs hdiag i hi hJi
  have hT2J : T2 ⊆ {j | j < s.k ∧ s.J j (j + 1)} := by
    rintro j ⟨i, hi, hJi, hj⟩
    rw [hj]
    refine ⟨Nat.mod_lt _ hk0, ?_⟩
    exact SCS_J_PRIME_SUBSET_SCS_J_p35 s s'' q p d'' mkj hs'' hscs hdiag2 i hi hJi
  -- (c) the windows are disjoint (INTER_SLICE_SCS_EMPTY)
  have hdisj : T1 ∩ T2 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro j hj
    rw [Set.mem_inter_iff] at hj
    obtain ⟨⟨i1, hi1, hJ1, hj1⟩, ⟨i2, hi2, hJ2, hj2⟩⟩ := hj
    have hW := INTER_SLICE_SCS_EMPTY_p35 s s' s'' p q d' d'' mkj hs' hs'' hscs hdiag
    have hmem : j ∈ ({y | ∃ i, i < s'.k - 1 ∧ y = (i + p % s.k) % s.k} ∩
        {y | ∃ i, i < s''.k - 1 ∧ y = (i + q % s.k) % s.k} : Set ℕ) :=
      ⟨⟨i1, hi1, hj1⟩, ⟨i2, hi2, hj2⟩⟩
    rw [hW] at hmem
    exact hmem
  -- finiteness
  have hJsfin : ({j | j < s.k ∧ s.J j (j + 1)} : Set ℕ).Finite :=
    (Set.finite_lt_nat s.k).subset fun j hj => hj.1
  have hA0fin : ({i | i < s'.k - 1} : Set ℕ).Finite := Set.finite_lt_nat _
  have hA0fin2 : ({i | i < s''.k - 1} : Set ℕ).Finite := Set.finite_lt_nat _
  have hT1fin : T1.Finite := by
    refine (hA0fin.image (fun i => (i + p % s.k) % s.k)).subset ?_
    rintro j ⟨i, hi, hJi, hj⟩
    exact ⟨i, hi, hj.symm⟩
  have hT2fin : T2.Finite := by
    refine (hA0fin2.image (fun i => (i + q % s.k) % s.k)).subset ?_
    rintro j ⟨i, hi, hJi, hj⟩
    exact ⟨i, hi, hj.symm⟩
  -- (e) the window sums are bounded by the J-sum of s and nonnegative
  have hnonneg : setSum T1 (fun j => cstab - dist (vv j) (vv (j + 1)))
      + setSum T2 (fun j => cstab - dist (vv j) (vv (j + 1)))
      ≤ setSum {j | j < s.k ∧ s.J j (j + 1)}
          (fun j => cstab - dist (vv j) (vv (j + 1))) :=
    q2setSumGeUnion2 hJsfin hT1fin hT2fin (Set.union_subset hT1J hT2J) hdisj
      (fun j _ => QKNVMLB2_step03_p35 s p q vv hMM hscs hdiag j)
  have hS1pos : 0 ≤ setSum T1 (fun j => cstab - dist (vv j) (vv (j + 1))) := by
    refine q2setSumNonneg hT1fin ?_
    rintro j _
    exact QKNVMLB2_step03_p35 s p q vv hMM hscs hdiag j
  have hS2pos : 0 ≤ setSum T2 (fun j => cstab - dist (vv j) (vv (j + 1))) := by
    refine q2setSumNonneg hT2fin ?_
    rintro j _
    exact QKNVMLB2_step03_p35 s p q vv hMM hscs hdiag j
  -- the s-side dsv form (step01)
  have hstep1 := QKNVMLB2_step01_dsv_p35 s p q vv hscs hdiag
  -- the half-slice dsv forms: corner split (step02) + corner flag (step04)
  have hk'0 : 0 < s'.k := by omega
  have hk''0 : 0 < s''.k := by omega
  have hsplit' : setSum {i | i < s'.k ∧ s'.J i (i + 1)}
      (fun i => cstab - dist (vv (i % s'.k + p % s.k))
          (vv ((i + 1) % s'.k + p % s.k)))
      = setSum T1 (fun j => cstab - dist (vv j) (vv (j + 1))) := by
    rw [QKNVMLB2_step02_cornerSplit_p35 s'
      (fun i => cstab - dist (vv (i % s'.k + p % s.k))
          (vv ((i + 1) % s'.k + p % s.k))) hk'0,
      (QKNVMLB2_step04_corner_p35 s s' p q d' mkj hs' hscs hdiag).1,
      if_neg hmkj, add_zero]
    exact QKNVMLB2_step05_reindex_p35 s s' p q d' mkj vv hs' hscs hdiag hMM
  have hsplit'' : setSum {i | i < s''.k ∧ s''.J i (i + 1)}
      (fun i => cstab - dist (vv (i % s''.k + q % s.k))
          (vv ((i + 1) % s''.k + q % s.k)))
      = setSum T2 (fun j => cstab - dist (vv j) (vv (j + 1))) := by
    rw [QKNVMLB2_step02_cornerSplit_p35 s''
      (fun i => cstab - dist (vv (i % s''.k + q % s.k))
          (vv ((i + 1) % s''.k + q % s.k))) hk''0,
      (QKNVMLB2_step04_corner_p35 s s'' q p d'' mkj hs'' hscs hdiag2).1,
      if_neg hmkj, add_zero]
    exact QKNVMLB2_step05_reindex_p35 s s'' q p d'' mkj vv hs'' hscs hdiag2 hMM
  have hdsv' : dsvV39 s' vv'
      = s'.d + 0.1 * (if isEarV39 s' then (1:ℝ) else -1) *
        setSum {i | i < s'.k ∧ s'.J i (i + 1)}
          (fun i => cstab - dist (vv (i % s'.k + p % s.k))
              (vv ((i + 1) % s'.k + p % s.k))) := by
    unfold dsvV39
    rw [hvv']
  have hdsv'' : dsvV39 s'' vv''
      = s''.d + 0.1 * (if isEarV39 s'' then (1:ℝ) else -1) *
        setSum {i | i < s''.k ∧ s''.J i (i + 1)}
          (fun i => cstab - dist (vv (i % s''.k + q % s.k))
              (vv ((i + 1) % s''.k + q % s.k))) := by
    unfold dsvV39
    rw [hvv'']
  rw [hsplit'] at hdsv'
  rw [hsplit''] at hdsv''
  -- the ear-sign corner terms dominate the negative-sign forms
  have hb1 : -(0.1 * setSum T1 (fun j => cstab - dist (vv j) (vv (j + 1))))
      ≤ 0.1 * (if isEarV39 s' then (1:ℝ) else -1) *
        setSum T1 (fun j => cstab - dist (vv j) (vv (j + 1))) := by
    by_cases he : isEarV39 s'
    · rw [if_pos he]; linarith
    · rw [if_neg he]; linarith
  have hb2 : -(0.1 * setSum T2 (fun j => cstab - dist (vv j) (vv (j + 1))))
      ≤ 0.1 * (if isEarV39 s'' then (1:ℝ) else -1) *
        setSum T2 (fun j => cstab - dist (vv j) (vv (j + 1))) := by
    by_cases he : isEarV39 s''
    · rw [if_pos he]; linarith
    · rw [if_neg he]; linarith
  have hd'eq : s'.d = d' := by rw [← hs']; simp [scsHalfSliceV39]
  have hd''eq : s''.d = d'' := by rw [← hs'']; simp [scsHalfSliceV39]
  linarith

/-! ## q2g support: corner arithmetic, ear / non-ear half dsv forms, DIST_DIAG -/

/-- The flag-mkj bridge: `is_scs_slice`'s first conjunct pins both half
slices to the flag `s'.J 0 (s'.k-1)`, so comparing with `hs'` at the
override pair gives `mkj = flag`. -/
private theorem q2flagEq (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (hs' : scsHalfSliceV39 s p q d' mkj = s') (hscs : isScsV39 s)
    (hdiag : scsDiag s.k p q) (hsl : isScsSliceV39 s s' s'' p q) :
    mkj = (s'.J 0 (s'.k - 1)) := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hge := SCS_K_PRIME_LE_GE_p35 s p q d' mkj hscs hdiag s' hs'.symm
  have hK : s'.k = (q + 1 + (s.k - p % s.k)) % s.k := by
    rw [← hs']; simp only [scsHalfSliceV39]
  have hK0 : 0 < (q + 1 + (s.k - p % s.k)) % s.k := by omega
  have hm2 : ((q + 1 + (s.k - p % s.k)) % s.k - 1)
        % ((q + 1 + (s.k - p % s.k)) % s.k)
      = (q + 1 + (s.k - p % s.k)) % s.k - 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hcond : ({(0:ℕ) % ((q + 1 + (s.k - p % s.k)) % s.k),
      ((q + 1 + (s.k - p % s.k)) % s.k - 1) % ((q + 1 + (s.k - p % s.k)) % s.k)} : Set ℕ)
      = {0, (q + 1 + (s.k - p % s.k)) % s.k - 1} := by
    rw [Nat.zero_mod, hm2]
  -- s'.d = d' and s' = scsHalfSliceV39 s p q d' (s'.J 0 (s'.k-1))
  have hd'eq : s'.d = d' := by rw [← hs']; simp [scsHalfSliceV39]
  have hpair := hsl.1
  simp only [scsSliceV39, Prod.mk.injEq] at hpair
  obtain ⟨he1, -⟩ := hpair
  rw [hd'eq] at he1
  -- apply the J-projection at (0, k'-1) to the two equal half slices
  have heq : scsHalfSliceV39 s p q d' mkj = scsHalfSliceV39 s p q d' (s'.J 0 (s'.k - 1)) :=
    Eq.trans hs' he1
  have hJ := congrArg (fun t : ScsV39 => t.J 0 (t.k - 1)) heq
  simp only [scsHalfSliceV39] at hJ
  rw [if_pos hcond, if_pos hcond] at hJ
  exact hJ

/-- HOL `QKNVMLB2` (QKNVMLB.hl:5522, proof ~2215 ln — the giant).
RULING 2026-09-21 IV: this twin's `vv (i % s'.k + p % s.k)` /
`vv (i % s''.k + q % s.k)` convention is faithful (QKNVMLB.hl:5525/:5527);
the LA1 registry's `vv ((i+p) % s'.k)` form is the unproved
appendix.hl:1064 statement-let — see `QKNVMLB1_p35`. -/
theorem QKNVMLB2_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (vv vv' vv'' : ℕ → V3)
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) (hd : s.d ≤ d' + d'') :
    dsvV39 s vv ≤ dsvV39 s' vv' + dsvV39 s'' vv'' := by
  have hmeq : mkj = (s'.J 0 (s'.k - 1)) :=
    q2flagEq s s' s'' p q d' d'' mkj hs' hscs hdiag hsl
  subst hmeq
  rcases Classical.em (s'.J 0 (s'.k - 1)) with hflag | hflag
  · exact QKNVMLB2_step07_mkjTrue_p35 s s' s'' p q d' d'' (s'.J 0 (s'.k - 1)) vv vv'
      vv'' hs' hs'' hvv' hvv'' hMM hscs hdiag hsl hd hflag
  · exact QKNVMLB2_step06_mkjFalse_p35 s s' s'' p q d' d'' (s'.J 0 (s'.k - 1)) vv vv'
      vv'' hs' hs'' hvv' hvv'' hMM hscs hdiag hsl hd hflag
  -- DISCHARGES: source 5522-7735 complete.  The mkj = false branch is
  -- `QKNVMLB2_step06_mkjFalse_p35`, the mkj = true branch is
  -- `QKNVMLB2_step07_mkjTrue_p35` (ear / non-ear half dsv forms with the live
  -- diagonal corner terms cancelling by dist symmetry; the both-ears subcase
  -- via `q2distDiagLe` — the DIST_DIAG argument under the live flag), both
  -- assembled through the flag-mkj bridge `q2flagEq`.

/-- HOL `NUMSEG_3` (QKNVMLB.hl:8439). -/
theorem NUMSEG_3_p35 : {i : ℕ | i < 4} = {0, 1, 2, 3} := by
  ext i
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-! ## Slice tau bank, k' = 3 azimuth identity and the master arrows
      (source order: 8445-10699) -/

-- SUM_AZIM_EQ_ANGLE_EQ4_p35 (SF-86, lkgrqui-eq4-w3 2026-10-28): the frozen
-- statement dropped the `IsHypE_p35 V (E ∪ {{u, w}}) HS` carrier its HOL
-- original (QKNVMLB.hl:8445) pins via the canonical hypermap, so as stated
-- it has countermodels (HS := hypermapOfFan 0 V E). Ruled: + hHS. The
-- declaration now lives at EOF below (after its proved twin), closed by
-- `exact SUM_AZIM_EQ_ANGLE_EQ4_HS_p35 ..`.

-- ============================================================================
-- cardff-land-w1 landing block (inserted 2026-10-31).  Source: cardff line
-- tip LA35_stack35 (delta region verbatim) + the minimal transitive closure
-- of its stack31 dependencies (declaration order = original stack order;
-- items already present in HEAD are not duplicated).  Feeds the two CARD_FF
-- roots immediately below, whose sorries are replaced by the cardff master
-- assemblies (cardFF_EQ_main_p35 / cardFF_LE3_main_p35).  This block is
-- clean: zero sorry/admit/native_decide, no new `open`, no heartbeat bump.
-- ============================================================================

-- (a) stack31 dependency closure (front-section + EJRCFJD-region pieces
--     absent from HEAD)

/-- HOL `CARD_FF_EQ_SCS_K_3` (QKNVMLB.hl:9193): for k = 3 the fan has
exactly 3 darts. -/
theorem CARD_FF_EQ_SCS_K_3_p35 (s : ScsV39) (k : ℕ) (FF : Set (V3 × V3))
    (vv : ℕ → V3) (hk : s.k = k)
    (hFF : FF = Set.range fun i => (vv i, vv (i + 1)))
    (hscs : isScsV39 s) (hk3 : k = 3) (hBB : BBsV39 s vv) : Set.ncard FF = 3 := by
  have hks : s.k = 3 := by omega
  have hper : ∀ i, vv (i + 3) = vv i := by
    have hp := hBB.2.1
    rw [hks] at hp
    exact hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdiag2, -, -, -, -, -⟩ := hscs
  rw [hks] at hdiag2
  have hwin : ∀ i j : ℕ, i < 3 → j < 3 → i ≠ j → vv i ≠ vv j := by
    intro i j hi hj hne he
    have h2 : (2 : ℝ) ≤ s.a i j := hdiag2 i j ⟨hi, hj, hne⟩
    have h3 : s.a i j ≤ dist (vv i) (vv j) := (hBB.2.2.1 i j).1
    rw [he, dist_self] at h3
    linarith
  have hmod : ∀ i : ℕ, vv i = vv (i % 3) := by
    intro i
    have key : ∀ t : ℕ, vv (t * 3 + i % 3) = vv (i % 3) := by
      intro t
      induction t with
      | zero => simp
      | succ n ih =>
        have e : (n + 1) * 3 + i % 3 = (n * 3 + i % 3) + 3 := by ring
        rw [e, hper, ih]
    have e : i = i / 3 * 3 + i % 3 := by omega
    have h2 : (i / 3 * 3 + i % 3) % 3 = i % 3 := by omega
    rw [e, key, h2]
  have hFF' : FF = Set.range (fun i : Fin 3 => (vv (i : ℕ), vv ((i : ℕ) + 1))) := by
    rw [hFF]
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i % 3, by omega⟩, ?_⟩
      show (vv (i % 3), vv (i % 3 + 1)) = (vv i, vv (i + 1))
      have h1 := hmod i
      have h2 := hmod (i + 1)
      have h3 := hmod (i % 3 + 1)
      have e1 : (i + 1) % 3 = (i % 3 + 1) % 3 := by simp [Nat.add_mod]
      rw [h1, h2, e1, h3]
    · rintro ⟨j, rfl⟩
      exact ⟨(j : ℕ), rfl⟩
  have hinj : Function.Injective fun i : Fin 3 => (vv (i : ℕ), vv ((i : ℕ) + 1)) := by
    intro i j hij
    have he : vv (i : ℕ) = vv (j : ℕ) := by
      rw [Prod.mk.injEq] at hij
      exact hij.1
    by_contra hne
    have hie : (i : ℕ) ≠ (j : ℕ) := fun e => hne (Fin.ext e)
    exact hwin i j i.isLt j.isLt hie he
  rw [hFF', Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ## lkgrqui-le4eq4-fin-w2: the le4eq4-w2 helper kit (26 private pieces) inlined verbatim, plus the final bookkeeping assembly `tausplit_le4` and the window azimuth-sum identity `winSum_le4`. -/
/-! ## Azimuth three-point addition (verbatim port of TopologyFan.lean
`azim_sum_core` / `sum4_azim_fan`; only `Kepler.Geom` primitives of
`AzimLemmas.lean` are used, which are on this file's import face). -/

private theorem azimSplit_le4 {x v u w1 w2 : V3} (hxv : v ≠ x)
    (hncu : ¬ Collinear3 x v u) (hnc1 : ¬ Collinear3 x v w1)
    (hnc2 : ¬ Collinear3 x v w2)
    (hle : azim x v u w1 ≤ azim x v u w2) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  obtain ⟨n, hc3⟩ := azimSumCore_le4 hxv hncu hnc1 hnc2
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  have hr1'0 : (0:ℝ) ≤ azim x v u w1 := azim_nonneg x v u w1
  have hr2'0 : (0:ℝ) ≤ azim x v w1 w2 := azim_nonneg x v w1 w2
  have hr3'0 : (0:ℝ) ≤ azim x v u w2 := azim_nonneg x v u w2
  have hr3'1 : azim x v u w2 < 2 * Real.pi := azim_lt_two_pi x v u w2
  have hφ1 : azim x v w1 w2 < 2 * Real.pi := azim_lt_two_pi x v w1 w2
  rcases Int.lt_trichotomy n 0 with hneg | hzero | hpos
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

/-! ## Annulus chord separation, `dist < 4` variant (LocalAuto4
`nonparallel_ball_annulus_aux` with the bound generalized to `< 4`; the
`≤ cstab`/`≤ 3.62` variants are LocalAuto4, the `< 4` one only LocalAuto38). -/

theorem noncollAnnulus4_le4 {v w : V3} (hv : v ∈ ballAnnulus)
    (hw : w ∈ ballAnnulus) (h2 : 2 ≤ dist v w) (h4 : dist v w < 4) :
    ¬ Collinear3 (0:V3) v w := by
  obtain ⟨hv2, hvu⟩ := ballAnnulus_norm_bounds hv
  obtain ⟨hw2, hwu⟩ := ballAnnulus_norm_bounds hw
  have hvne : v ≠ 0 := by
    intro h; rw [h] at hv2; norm_num at hv2
  have h0126 : h0 = 1.26 := rfl
  intro hcol
  obtain ⟨c, hc⟩ := (collinear3_iff_smul hvne).mp hcol
  have hwv : w = c • v := by simpa using hc
  have e2 : ‖w‖ = |c| * ‖v‖ := by rw [hwv, norm_smul, Real.norm_eq_abs]
  by_cases hc0 : 0 ≤ c
  · have e3 : ‖w‖ = c * ‖v‖ := by rw [e2, abs_of_nonneg hc0]
    have e1 : ‖v - w‖ = |(1 - c) * ‖v‖| := by
      rw [hwv]
      have hs : v - c • v = (1 - c) • v := by module
      rw [hs, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by linarith : (0:ℝ) ≤ ‖v‖)]
    have habs : (1 - c) * ‖v‖ = ‖v‖ - c * ‖v‖ := by ring
    have e4 : ‖v - w‖ = |‖v‖ - ‖w‖| := by
      rw [e1, habs, e3]
    have hb : |‖v‖ - ‖w‖| ≤ 2 * h0 - 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h02 : h0 < 2 := by norm_num [h0126]
    rw [dist_eq_norm] at h2
    rw [e4] at h2
    linarith
  · have e1 : ‖v - w‖ = ‖v‖ + ‖w‖ := by
      rw [hwv]
      have hs : v - c • v = (1 - c) • v := by module
      rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < 1 - c)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith : c < 0)]
      ring
    rw [dist_eq_norm] at h4
    rw [e1] at h4
    linarith

/-! ## Cyclic-fan dart kit (the mid-w2 private helpers, duplicated here:
they are `private` in LocalAuto35 and not importable). -/

private theorem epsFixed_le4 {α : Type*} [Nonempty α] {pr : α → Prop} {a : α}
    (hpa : pr a) (huniq : ∀ y, pr y → y = a) : Classical.epsilon pr = a := by
  by_contra hne
  exact hne (huniq _ (Classical.epsilon_spec ⟨a, hpa⟩))

private theorem pairMem_le4 {a w b c : V3} (h : ({a, w} : Set V3) = {b, c}) :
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

private theorem modEqAddCancel_le4 {k i t : ℕ} (hk0 : 0 < k) (h : i % k = (i + t) % k) :
    t % k = 0 := by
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

private theorem modOneZero_le_le4 {k : ℕ} (h : (1:ℕ) % k = 0) : k ≤ 1 := by
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · omega
  · have h1 : (1:ℕ) % k = 1 := Nat.mod_eq_of_lt (by omega)
    omega

theorem vvAddK_le4 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k) (i : ℕ) :
    vv (i + k) = vv i := by
  rw [← periodic_mod_eq_p23 hper (i + k), Nat.add_mod_right]
  exact periodic_mod_eq_p23 hper i

theorem vvModEq_le4 {vv : ℕ → V3} {k : ℕ} (hk0 : 0 < k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j) {i j : ℕ} (h : vv i = vv j) :
    i % k = j % k := by
  by_contra hne
  have h1 : vv (i % k) = vv (j % k) := by
    rw [periodic_mod_eq_p23 hper i, periodic_mod_eq_p23 hper j, h]
  exact hinj (i % k) (j % k) (Nat.mod_lt i hk0) (Nat.mod_lt j hk0) hne h1

private theorem vvStep_le4 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k) {i j : ℕ}
    (h : i % k = j % k) : vv (i + 1) = vv (j + 1) := by
  have e1 : (i + 1) % k = (i % k + 1) % k := by simp [Nat.add_mod]
  have e2 : (j + 1) % k = (j % k + 1) % k := by simp [Nat.add_mod]
  rw [← periodic_mod_eq_p23 hper (i + 1), ← periodic_mod_eq_p23 hper (j + 1), e1, e2, h]

theorem vvModPred_le4 {k : ℕ} {i j : ℕ} (hk0 : 0 < k)
    (h : (i + 1) % k = (j + 1) % k) : i % k = j % k := by
  have hik : i % k < k := Nat.mod_lt i hk0
  have hjk : j % k < k := Nat.mod_lt j hk0
  have e1 : (i + 1) % k = (i % k + 1) % k := by simp [Nat.add_mod]
  have e2 : (j + 1) % k = (j % k + 1) % k := by simp [Nat.add_mod]
  rw [e1, e2] at h
  have hs : i % k + 1 = j % k + 1 ∨ (i % k + 1 = k ∧ j % k + 1 = k) := by
    rcases Nat.lt_or_ge (i % k + 1) k with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h
      rcases Nat.lt_or_ge (j % k + 1) k with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at h
        exact Or.inl h
      · have h2 : j % k + 1 = k := by omega
        rw [h2, Nat.mod_self] at h
        exact absurd h (by omega)
    · have h2 : i % k + 1 = k := by omega
      rw [h2, Nat.mod_self] at h
      rcases Nat.lt_or_ge (j % k + 1) k with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at h
        exact absurd h (by omega)
      · have h3 : j % k + 1 = k := by omega
        exact Or.inr ⟨h2, h3⟩
  omega

theorem modAddCancel_le4 {k a b c : ℕ} (h : (a + c) % k = (b + c) % k) :
    a % k = b % k := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0] at h ⊢
    simpa [Nat.mod_zero] using h
  have hak : a % k < k := Nat.mod_lt a hk0
  have hbk : b % k < k := Nat.mod_lt b hk0
  have hck : c % k < k := Nat.mod_lt c hk0
  have e1 : (a + c) % k = (a % k + c % k) % k := by rw [Nat.add_mod]
  have e2 : (b + c) % k = (b % k + c % k) % k := by rw [Nat.add_mod]
  rw [e1, e2] at h
  have d1 : (a % k + c % k) % k = a % k + c % k ∨
      (a % k + c % k) % k + k = a % k + c % k := by
    rcases Nat.lt_or_ge (a % k + c % k) k with hlt | hge
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · refine Or.inr (by
        have hX : a % k + c % k = (a % k + c % k - k) + k * 1 := by omega
        rw [hX, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (show a % k + c % k - k < k by omega)]
        omega)
  have d2 : (b % k + c % k) % k = b % k + c % k ∨
      (b % k + c % k) % k + k = b % k + c % k := by
    rcases Nat.lt_or_ge (b % k + c % k) k with hlt | hge
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · refine Or.inr (by
        have hY : b % k + c % k = (b % k + c % k - k) + k * 1 := by omega
        rw [hY, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (show b % k + c % k - k < k by omega)]
        omega)
  rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2 <;> omega

private theorem vvNeStep_le4 {vv : ℕ → V3} {k : ℕ} (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j) (i : ℕ) :
    vv i ≠ vv (i + 1) := by
  intro hh
  have hk0 : 0 < k := lt_of_le_of_lt (by norm_num) hk3
  have h := modEqAddCancel_le4 hk0 (i := i) (t := 1) (vvModEq_le4 hk0 hper hinj hh)
  exact absurd hk3 (by have := modOneZero_le_le4 h; omega)

private theorem vvMemEdge_le4 {vv : ℕ → V3} {E : Set (Set V3)} {k : ℕ} (hk3 : 3 ≤ k)
    (hper : Periodic vv k) (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E) (i : ℕ) (w : V3) :
    w ∈ ee (vv i) E ↔ w = vv (i + k - 1) ∨ w = vv (i + 1) := by
  have hk0 : 0 < k := lt_of_le_of_lt (by norm_num) hk3
  have hnosing : ∀ j : ℕ, vv j ≠ vv (j + 1) := fun j => vvNeStep_le4 hk3 hper hinj j
  show {vv i, w} ∈ E ↔ _
  constructor
  · intro hw
    rw [← hE] at hw
    obtain ⟨j, hj⟩ := hw
    obtain ⟨ha, hwbc⟩ := pairMem_le4 hj.symm
    rcases ha with hai | hai
    · have hmod : i % k = j % k := vvModEq_le4 hk0 hper hinj hai
      rcases hwbc with hw1 | hw1
      · exfalso
        have hsucc : vv j = vv (j + 1) := by
          have m : vv (j + 1) ∈ ({vv i, w} : Set V3) := by rw [← hj]; simp
          rw [hw1, hai] at m
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m
          exact m.elim (fun h => h.symm) (fun h => h.symm)
        exact absurd hsucc (hnosing j)
      · refine Or.inr ?_
        rw [hw1, vvStep_le4 hper hmod]
    · have hmod1 : i % k = (j + 1) % k := vvModEq_le4 hk0 hper hinj hai
      rcases hwbc with hw1 | hw1
      · refine Or.inl ?_
        have hpred : (i + k - 1) % k = j % k := by
          have hstep : (i + k - 1 + 1) % k = (j + 1) % k := by
            rw [show i + k - 1 + 1 = i + k from by omega, Nat.add_mod_right]
            exact hmod1
          exact vvModPred_le4 hk0 hstep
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
        rw [show i + k - 1 + 1 = i + k from by omega, vvAddK_le4 hper i]
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto⟩
    · show {vv i, vv (i + 1)} ∈ E
      rw [← hE]
      exact Set.mem_range.mpr ⟨i, rfl⟩

/-- The fan successor at a cyclic-fan dart is the cyclic predecessor. -/
private theorem sigmaFanVal_le4 {vv : ℕ → V3} {E : Set (Set V3)} {k : ℕ}
    (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E) (i : ℕ) :
    Kepler.Text.Fan.sigmaFan 0 Set.univ E (vv i) (vv (i + 1)) = vv (i + k - 1) := by
  have hk0 : 0 < k := lt_of_le_of_lt (by norm_num) hk3
  have hstep : vv (i + k - 1) ≠ vv (i + 1) := by
    intro hh
    have hmod := vvModEq_le4 hk0 hper hinj hh
    have hplus : ((i + k - 1) + 1) % k = ((i + 1) + 1) % k := by
      have g1 : ((i + k - 1) + 1) % k = ((i + k - 1) % k + 1 % k) % k := by
        rw [Nat.add_mod]
      have g2 : ((i + 1) + 1) % k = ((i + 1) % k + 1 % k) % k := by rw [Nat.add_mod]
      rw [g1, g2, hmod]
    rw [show (i + k - 1) + 1 = i + k from by omega, Nat.add_mod_right] at hplus
    have h3 := modEqAddCancel_le4 hk0 (i := i) (t := 2) hplus
    have h4 : (2:ℕ) % k = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  have hee : ee (vv i) E = {vv (i + k - 1), vv (i + 1)} := by
    ext w
    exact vvMemEdge_le4 hk3 hper hinj hE i w
  have hnc : (ee (vv i) E).ncard = 2 := by
    rw [hee, Set.ncard_insert_of_notMem
      (show vv (i + k - 1) ∉ ({vv (i + 1)} : Set V3) from by simp [hstep])]
    simp
  have hcond : 1 < (ee (vv i) E).ncard := by rw [hnc]; omega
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
  refine epsFixed_le4 ?_ ?_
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

/-- The fan azimuth of a cyclic dart is the three-point azimuth to the cyclic
predecessor (cyclic-fan specialization of HOL `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM`,
Nkezbfc.hl:39, via the two-point neighbour set). -/
theorem azimInFanVal_le4 {vv : ℕ → V3} {E : Set (Set V3)} {k : ℕ}
    (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E) (i : ℕ) :
    azimInFan (vv i, vv (i + 1)) E = azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) := by
  have hsucc := sigmaFanVal_le4 hk3 hper hinj hE i
  have hk0 : 0 < k := lt_of_le_of_lt (by norm_num) hk3
  have hstep : vv (i + k - 1) ≠ vv (i + 1) := by
    intro hh
    have hmod := vvModEq_le4 hk0 hper hinj hh
    have hplus : ((i + k - 1) + 1) % k = ((i + 1) + 1) % k := by
      have g1 : ((i + k - 1) + 1) % k = ((i + k - 1) % k + 1 % k) % k := by
        rw [Nat.add_mod]
      have g2 : ((i + 1) + 1) % k = ((i + 1) % k + 1 % k) % k := by rw [Nat.add_mod]
      rw [g1, g2, hmod]
    rw [show (i + k - 1) + 1 = i + k from by omega, Nat.add_mod_right] at hplus
    have h3 := modEqAddCancel_le4 hk0 (i := i) (t := 2) hplus
    have h4 : (2:ℕ) % k = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  have hee : ee (vv i) E = {vv (i + k - 1), vv (i + 1)} := by
    ext w
    exact vvMemEdge_le4 hk3 hper hinj hE i w
  have hnc : (ee (vv i) E).ncard = 2 := by
    rw [hee, Set.ncard_insert_of_notMem
      (show vv (i + k - 1) ∉ ({vv (i + 1)} : Set V3) from by simp [hstep])]
    simp
  have hcond : 1 < (ee (vv i) E).ncard := by rw [hnc]; omega
  rw [azimInFan, if_pos hcond, hsucc]

/-- The closed fan wedge at a cyclic dart, definitionally. -/
theorem wedgeMem_le4 {vv : ℕ → V3} {E : Set (Set V3)} {k : ℕ}
    (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E) {i : ℕ} {z : V3}
    (hz : z ∈ wedgeInFanGe (vv i, vv (i + 1)) E) :
    0 ≤ azim 0 (vv i) (vv (i + 1)) z ∧
      azim 0 (vv i) (vv (i + 1)) z ≤ azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) := by
  have hk0 : 0 < k := lt_of_le_of_lt (by norm_num) hk3
  have hstep : vv (i + k - 1) ≠ vv (i + 1) := by
    intro hh
    have hmod := vvModEq_le4 hk0 hper hinj hh
    have hplus : ((i + k - 1) + 1) % k = ((i + 1) + 1) % k := by
      have g1 : ((i + k - 1) + 1) % k = ((i + k - 1) % k + 1 % k) % k := by
        rw [Nat.add_mod]
      have g2 : ((i + 1) + 1) % k = ((i + 1) % k + 1 % k) % k := by rw [Nat.add_mod]
      rw [g1, g2, hmod]
    rw [show (i + k - 1) + 1 = i + k from by omega, Nat.add_mod_right] at hplus
    have h3 := modEqAddCancel_le4 hk0 (i := i) (t := 2) hplus
    have h4 : (2:ℕ) % k = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  have hee : ee (vv i) E = {vv (i + k - 1), vv (i + 1)} := by
    ext w
    exact vvMemEdge_le4 hk3 hper hinj hE i w
  have hnc : (ee (vv i) E).ncard = 2 := by
    rw [hee, Set.ncard_insert_of_notMem
      (show vv (i + k - 1) ∉ ({vv (i + 1)} : Set V3) from by simp [hstep])]
    simp
  have hcond : 1 < (ee (vv i) E).ncard := by rw [hnc]; omega
  have hsucc := sigmaFanVal_le4 hk3 hper hinj hE i
  have hw : wedgeInFanGe (vv i, vv (i + 1)) E
      = wedgeGe 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) := by
    rw [wedgeInFanGe, if_pos hcond, hsucc]
  rw [hw, wedgeGe, Set.mem_setOf_eq] at hz
  exact hz


/-! ## `setSum` / cardinality of the cyclic dart set, window periodicity and
injectivity, and the window-sum split (mid-w2 `setSum_FF_p35` /
`CARD_FF_EQ_SCS_K_3_p35` generalized to arbitrary `k ≥ 3`). -/

/-- The cyclic dart set folds to a `Finset.range k` sum. -/
private theorem setSumDarts_le4 (vv : ℕ → V3) (g : V3 × V3 → ℝ) (k : ℕ) (hk0 : 0 < k)
    (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j) :
    setSum (Set.range (fun i => (vv i, vv (i + 1)))) g
      = ∑ i ∈ Finset.range k, g (vv i, vv (i + 1)) := by
  have hperd : Periodic (fun i => (vv i, vv (i + 1))) k := by
    intro i
    show (vv (i + k), vv (i + k + 1)) = (vv i, vv (i + 1))
    rw [hper i, Nat.add_right_comm i k 1, hper (i + 1)]
  have hrange : Set.range (fun i => (vv i, vv (i + 1)))
      = (fun i => (vv i, vv (i + 1))) '' Set.Iio k :=
    range_periodic_image_p23 _ k hk0 hperd
  have hfin : ((fun i => (vv i, vv (i + 1))) '' Set.Iio k).Finite :=
    Set.Finite.image _ (Set.finite_Iio k)
  have hinj3 : ∀ x ∈ (Set.Finite.toFinset (Set.finite_Iio k)),
      ∀ y ∈ (Set.Finite.toFinset (Set.finite_Iio k)),
      (vv x, vv (x + 1)) = (vv y, vv (y + 1)) → x = y := by
    intro x hx y hy hxy
    have hxk : x < k := by simpa [Set.mem_toFinset, Set.mem_Iio] using hx
    have hyk : y < k := by simpa [Set.mem_toFinset, Set.mem_Iio] using hy
    by_contra hne
    have hfst : vv x = vv y := congrArg Prod.fst hxy
    exact hinj x y hxk hyk hne hfst
  have hEq2 : hfin.toFinset =
      (Set.Finite.toFinset (Set.finite_Iio k)).image (fun i => (vv i, vv (i + 1))) := by
    ext x
    simp [Set.mem_image, Set.Finite.mem_toFinset, Set.mem_Iio]
  have hEq3 : (Set.Finite.toFinset (Set.finite_Iio k)) = Finset.range k := by
    ext i
    simp [Set.mem_toFinset, Finset.mem_range]
  rw [hrange, setSum, dif_pos hfin, hEq2, Finset.sum_image hinj3, hEq3]

/-- The cyclic dart set has cardinality `k` (generalized
`CARD_FF_EQ_SCS_K_3_p35`). -/
private theorem ncardDarts_le4 (vv : ℕ → V3) (k : ℕ) (hk0 : 0 < k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j) :
    (Set.range fun i => (vv i, vv (i + 1))).ncard = k := by
  have hperd : Periodic (fun i => (vv i, vv (i + 1))) k := by
    intro i
    show (vv (i + k), vv (i + k + 1)) = (vv i, vv (i + 1))
    rw [hper i, Nat.add_right_comm i k 1, hper (i + 1)]
  rw [range_periodic_image_p23 _ k hk0 hperd, Set.InjOn.ncard_image]
  · rw [Set.ncard_Iio_nat]
  · intro i hi j hj hne
    have hik : i < k := hi
    have hjk : j < k := hj
    have hmod : i % k = j % k :=
      vvModEq_le4 hk0 hper hinj (congrArg Prod.fst hne)
    rw [Nat.mod_eq_of_lt hik, Nat.mod_eq_of_lt hjk] at hmod
    exact hmod

/-- The half-slice vertex map is `k'`-periodic. -/
theorem perWin_le4 {vv : ℕ → V3} {k k' p : ℕ} (hk'0 : 0 < k')
    (hper : Periodic vv k) : Periodic (fun i => vv (i % k' + p % k)) k' := by
  intro i
  show vv ((i + k') % k' + p % k) = vv (i % k' + p % k)
  rw [Nat.add_mod_right]

/-- The half-slice vertex map is injective on the window (`k' < k`). -/
theorem injWin_le4 {vv : ℕ → V3} {k k' p : ℕ} (hk0 : 0 < k) (hk'0 : 0 < k')
    (hk'k : k' < k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    {i j : ℕ} (hi : i < k') (hj : j < k')
    (h : vv (i % k' + p % k) = vv (j % k' + p % k)) : i = j := by
  have hmod : (i % k' + p % k) % k = (j % k' + p % k) % k := vvModEq_le4 hk0 hper hinj h
  have h1 : i % k' % k = j % k' % k := modAddCancel_le4 hmod
  have hik : i % k' < k' := Nat.mod_lt i hk'0
  have hjk : j % k' < k' := Nat.mod_lt j hk'0
  have e1 : i % k' % k = i % k' :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le hik (Nat.le_of_lt hk'k))
  have e2 : j % k' % k = j % k' :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le hjk (Nat.le_of_lt hk'k))
  rw [e1, e2, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
  exact h1

/-- A window sum starts with its first term (`m ≥ 1`). -/
private theorem windowSumSucc_le4 (G : ℕ → ℝ) (c : ℕ) : ∀ m, 0 < m →
    ∑ t ∈ Finset.range m, G (c + t) = G c + ∑ t ∈ Finset.range (m - 1), G (c + 1 + t) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ n ih =>
    intro hm
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      simp
    · have hm1 : n + 1 - 1 = n := by omega
      rw [hm1, Finset.sum_range_succ']
      have hcongr : ∑ t ∈ Finset.range n, G (c + (t + 1))
          = ∑ t ∈ Finset.range n, G (c + 1 + t) :=
        Finset.sum_congr rfl fun t _ => by ring
      have hz : G (c + 0) = G c := by rw [Nat.add_zero]
      linarith

/-- The two window arcs of a cycle cover it with exactly the two endpoints
double-counted. -/
theorem sumSplit_le4 (G : ℕ → ℝ) (k a b : ℕ) (hk0 : 0 < k)
    (hGper : Periodic G k) (hab : a < b) (hbk : b < k) :
    ∑ i ∈ Finset.range k, G i + G a + G b
      = ∑ i ∈ Finset.range (b + 1 - a), G (a + i)
        + ∑ j ∈ Finset.range (k + a + 1 - b), G (b + j) := by
  have hkb1 : 0 < k - b := by omega
  have hL1 : ∑ i ∈ Finset.range k, G i
      = ∑ i ∈ Finset.range (b + 1), G i + ∑ i ∈ Finset.range (k - b - 1), G (b + 1 + i) := by
    have hk : k = (b + 1) + (k - b - 1) := by omega
    conv_lhs => rw [hk]
    rw [Finset.sum_range_add]
  have hL2 : ∑ i ∈ Finset.range (b + 1), G i
      = ∑ i ∈ Finset.range a, G i
        + (G a + ∑ i ∈ Finset.range (b - a), G (a + 1 + i)) := by
    have h1 : b + 1 = a + (b + 1 - a) := by omega
    conv_lhs => rw [h1]
    rw [Finset.sum_range_add, windowSumSucc_le4 G a (b + 1 - a) (by omega)]
    have h2 : b - a = b + 1 - a - 1 := by omega
    rw [h2]
  have hR1 : ∑ i ∈ Finset.range (b + 1 - a), G (a + i)
      = G a + ∑ i ∈ Finset.range (b - a), G (a + 1 + i) := by
    have h := windowSumSucc_le4 G a (b + 1 - a) (by omega)
    have hba : b + 1 - a - 1 = b - a := by omega
    rw [h, hba]
  have hR2 : ∑ j ∈ Finset.range (k + a + 1 - b), G (b + j)
      = ∑ t ∈ Finset.range (k - b), G (b + t) + ∑ j ∈ Finset.range (a + 1), G j := by
    have hk2 : k + a + 1 - b = (k - b) + (a + 1) := by omega
    conv_lhs => rw [hk2]
    rw [Finset.sum_range_add]
    have hR2b : ∑ x ∈ Finset.range (a + 1), G (b + ((k - b) + x))
        = ∑ x ∈ Finset.range (a + 1), G x := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hje : b + ((k - b) + j) = k + j := by omega
      rw [hje, Nat.add_comm k j, hGper j]
    rw [hR2b]
  have hR3 : ∑ t ∈ Finset.range (k - b), G (b + t)
      = G b + ∑ t ∈ Finset.range (k - b - 1), G (b + 1 + t) :=
    windowSumSucc_le4 G b (k - b) hkb1
  have hR4 : ∑ j ∈ Finset.range (a + 1), G j = ∑ j ∈ Finset.range a, G j + G a :=
    Finset.sum_range_succ _ a
  linarith

/-- On `azim ≤ π` the azimuth equals the geometric dihedral (copy of
LocalAuto38 `p38_azim_eq_dihV`). -/
theorem azimEqDihv_le4 {v w v1 v2 : V3} (h1 : ¬ Collinear3 v w v1)
    (h2 : ¬ Collinear3 v w v2) (hp : azim v w v1 v2 ≤ Real.pi) :
    azim v w v1 v2 = dihV v w v1 v2 := by
  rcases lt_or_eq_of_le hp with hlt | heq
  · exact azim_dihv_same h1 h2 hlt
  · have hle : Real.pi ≤ azim v w v1 v2 := by rw [heq]
    have hc := azim_dihv_compl h1 h2 hle
    rw [heq]
    linarith

/-- Edge-adjacent window vertices are at distance `≤ cstab` (the `3 < k`
`b`-bound of `isScsV39` transported through `BBs`). -/
theorem distPairCstab_le4 {s : ScsV39} {vv : ℕ → V3} {k : ℕ} (hk : s.k = k)
    (hscs : isScsV39 s) (hBB : BBsV39 s vv) (hk3 : 3 < k) (i : ℕ) :
    dist (vv i) (vv (i + 1)) ≤ cstab := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hchain, -, -, -, hbc, -, -, -⟩ := hscs
  have hk3s : 3 < s.k := by rw [hk]; exact hk3
  have hd1 : dist (vv i) (vv (i + 1)) ≤ s.b i (i + 1) := (hBB.2.2.1 i (i + 1)).2
  have hbb : s.b i (i + 1) ≤ cstab := hbc i hk3s
  exact hd1.trans hbb

/-- Residue form of the edge distance bound. -/
private theorem distPairCstabMod_le4 {s : ScsV39} {vv : ℕ → V3} {k : ℕ} (hk : s.k = k)
    (hscs : isScsV39 s) (hBB : BBsV39 s vv) (hk3 : 3 < k) (hper : Periodic vv k) (i : ℕ) :
    dist (vv (i % k)) (vv ((i + 1) % k)) ≤ cstab := by
  have hd := distPairCstab_le4 hk hscs hBB hk3 (i % k)
  have hcong : ((i % k) + 1) % k = (i + 1) % k := by
    rw [@Nat.add_mod i 1 k, show (1:ℕ) % k = 1 from Nat.mod_eq_of_lt (show (1:ℕ) < k from by omega)]
  have he : vv ((i % k) + 1) = vv ((i + 1) % k) := by
    rw [← periodic_mod_eq_p23 hper (i % k + 1), ← hcong]
  rw [he] at hd
  exact hd

/-- The diagonal pair of the slice is at distance `< 4` (`bm p q < 4` of
`isScsSliceV39` + the `MMs` `bm`-upper bound, transported to the residues). -/
theorem distDiag4_le4 {s : ScsV39} {vv : ℕ → V3} {k p q : ℕ} (hk : s.k = k)
    (hscs : isScsV39 s) (hMM : vv ∈ MMsV39 s) (hk0 : 0 < k) (hbm : s.bm p q < 4) :
    dist (vv (p % k)) (vv (q % k)) < 4 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpbm, -, -, -, -, -, -, -, -, -, -, -⟩ := hscs
  rw [hk] at hpbm
  simp only [MMsV39, Set.mem_setOf_eq] at hMM
  obtain ⟨-, -, -, -, -, hbmle⟩ := hMM
  have hp' : p % k < k := Nat.mod_lt _ hk0
  have hq' : q % k < k := Nat.mod_lt _ hk0
  have hres : s.bm (p % k) (q % k) = s.bm p q := by
    have hper1 : Periodic (fun z => s.bm z (q % k)) k := fun t => (hpbm t (q % k)).1
    have hper2 : Periodic (fun z => s.bm p z) k := fun t => (hpbm p t).2
    calc s.bm (p % k) (q % k) = s.bm p (q % k) := periodic_mod_eq_p23 hper1 p
      _ = s.bm p q := periodic_mod_eq_p23 hper2 q
  have hd : dist (vv (p % k)) (vv (q % k)) ≤ s.bm (p % k) (q % k) :=
    hbmle (p % k) (q % k)
  rw [hres] at hd
  exact lt_of_le_of_lt hd hbm

/-- The taustar of a `k'`-window system, in azimuth-sum form (`k' ≥ 3`; the
`k' = 3` branch consumes the tau3-azimuth transport `hslot`). -/
theorem halfTau_le4 (w : ℕ → V3) (k' : ℕ) (E' : Set (Set V3)) (FF' : Set (V3 × V3))
    (s' : ScsV39) (hk's' : s'.k = k')
    (hk'3 : 3 ≤ k') (hper' : Periodic w k')
    (hinj' : ∀ i j, i < k' → j < k' → i ≠ j → w i ≠ w j)
    (hE' : Set.range (fun i => {w i, w (i + 1)}) = E')
    (hFF' : Set.range (fun i => (w i, w (i + 1))) = FF')
    (hslot : k' = 3 → tau3 (w 0) (w 1) (w 2)
      = ∑ i ∈ Finset.range k', rhoFun (norm (w i)) * azimInFan (w i, w (i + 1)) E'
        - (Real.pi + sol0)) :
    taustarV39 s' w = ∑ i ∈ Finset.range k', rhoFun (norm (w i)) * azimInFan (w i, w (i + 1)) E'
      - (Real.pi + sol0) * ((k' - 2 : ℕ) : ℝ) - dsvV39 s' w := by
  rcases Nat.eq_or_lt_of_le hk'3 with h3 | h3
  · rw [taustarV39, if_pos (by rw [hk's']; omega), hslot h3.symm, h3.symm]
    simp
  · have hk'0 : 0 < k' := by omega
    have hns : ¬(s'.k ≤ 3) := Nat.not_le.mpr (by rw [hk's']; omega)
    rw [taustarV39, if_neg hns, tauFun,
      setSumDarts_le4 w _ k' hk'0 hper' hinj',
      ncardDarts_le4 w k' hk'0 hper' hinj', hE']


/-- A nonzero residue-step separates residues (wrapper). -/
theorem stepNe_le4 {k i t : ℕ} (hk3 : 3 ≤ k) (ht : t % k ≠ 0) :
    ¬(i % k = (i + t) % k) := fun hh => ht (modEqAddCancel_le4 (by omega) hh)

/-! ## The diagonal azimuth split at a dart (the corner identity closing the
window bookkeeping: the fan azimuth at `(i, i+1)` splits at the diagonal ray
`j` because the wedge at the dart contains every vertex — the definitional
convexity conjunct of `ConvexLocalFan`). -/

theorem splitDart_le4 {s : ScsV39} {vv : ℕ → V3} {k i j : ℕ}
    (hk : s.k = k) (hscs : isScsV39 s) (hBB : BBsV39 s vv) (hk3 : 3 < k)
    (hconv : ConvexLocalFan (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))))
    (hper : Periodic vv k)
    (hinjM : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hij4 : dist (vv i) (vv j) < 4) (hij2 : 2 ≤ dist (vv i) (vv j))
    (hijne : ¬(i % k = j % k)) :
    azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1))
      = azim 0 (vv i) (vv (i + 1)) (vv j)
        + azim 0 (vv i) (vv j) (vv (i + k - 1)) := by
  have hk0 : 0 < k := by omega
  have hsub : Set.range vv ⊆ ballAnnulus := hBB.1
  have hvne : ∀ x, vv x ≠ 0 := by
    intro x hx
    obtain ⟨h2, -⟩ := ballAnnulus_norm_bounds (hsub (Set.mem_range_self x))
    rw [hx, norm_zero] at h2
    exact absurd h2 (by norm_num)
  have hlem : (1:ℕ) % k = 1 := Nat.mod_eq_of_lt (by omega)
  have hne1 : ¬(i % k = (i + 1) % k) :=
    stepNe_le4 (k := k) (i := i) (t := 1) (by omega)
      (by
        intro hh
        rw [Nat.mod_eq_of_lt (by omega)] at hh
        omega)
  have hnekm1 : ¬(i % k = (i + k - 1) % k) := by
    have h := stepNe_le4 (k := k) (i := i) (t := k - 1) (by omega)
      (by
        have hkm1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hkm1]
        omega)
    exact fun hh =>
      h (hh.trans (congrArg (fun n : ℕ => n % k)
        (show i + k - 1 = i + (k - 1) from by omega)))
  have twoLe : ∀ x y : ℕ, ¬(x % k = y % k) → 2 ≤ dist (vv x) (vv y) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdiag2, -, -, -, -, -⟩ := hscs
    rw [hk] at hdiag2
    intro x y hne
    have hxk : x % k < k := Nat.mod_lt x hk0
    have hyk : y % k < k := Nat.mod_lt y hk0
    have h1 : (2 : ℝ) ≤ s.a (x % k) (y % k) := hdiag2 (x % k) (y % k) ⟨hxk, hyk, hne⟩
    have h2 : s.a (x % k) (y % k) ≤ dist (vv (x % k)) (vv (y % k)) :=
      (hBB.2.2.1 (x % k) (y % k)).1
    have h3 : dist (vv (x % k)) (vv (y % k)) = dist (vv x) (vv y) := by
      rw [periodic_mod_eq_p23 hper x, periodic_mod_eq_p23 hper y]
    rw [← h3]
    exact h1.trans h2
  have ann : ∀ x : ℕ, vv x ∈ ballAnnulus := fun x => hsub (Set.mem_range_self x)
  have dist362 : ∀ x : ℕ, ‖vv x - vv (x + 1)‖ ≤ 3.62 := by
    intro x
    have hd := distPairCstab_le4 hk hscs hBB hk3 x
    rw [dist_eq_norm] at hd
    have hc : (cstab:ℝ) = 3.01 := rfl
    exact le_trans (hd.trans (by rw [hc])) (by norm_num)
  have hxv : vv i ≠ 0 := hvne i
  have hncu : ¬ Collinear3 0 (vv i) (vv (i + 1)) :=
    NONPARALLEL_BALL_ANNULUS362 (ann i) (ann (i + 1)) (twoLe i (i + 1) hne1) (dist362 i)
  have hnc1 : ¬ Collinear3 0 (vv i) (vv j) :=
    noncollAnnulus4_le4 (ann i) (ann j) hij2 hij4
  have hd2 : dist (vv (i + k - 1)) (vv (i + k)) ≤ cstab := by
    have hd := distPairCstabMod_le4 hk hscs hBB hk3 hper (i + k - 1)
    rw [show i + k - 1 + 1 = i + k from by omega,
      periodic_mod_eq_p23 hper (i + k - 1), periodic_mod_eq_p23 hper (i + k)] at hd
    exact hd
  have hvk : vv (i + k) = vv i := vvAddK_le4 hper i
  have hd2' : dist (vv i) (vv (i + k - 1)) ≤ cstab := by
    rw [dist_comm] at hd2
    rw [hvk] at hd2
    exact hd2
  have hnc2 : ¬ Collinear3 0 (vv i) (vv (i + k - 1)) :=
    NONPARALLEL_BALL_ANNULUS362 (ann i) (ann (i + k - 1)) (twoLe i (i + k - 1) hnekm1)
      (by
        rw [dist_eq_norm] at hd2'
        exact le_trans hd2' (by norm_num [cstab]))
  have hdart : (vv i, vv (i + 1)) ∈ (Set.range fun i => (vv i, vv (i + 1))) :=
    Set.mem_range.mpr ⟨i, rfl⟩
  have hwedge := by
    rcases hconv with ⟨-, hconv2⟩
    have hm := hconv2 (vv i, vv (i + 1)) hdart
    have hm2 := hm.2 (Set.mem_range_self j)
    exact wedgeMem_le4 (hk3 := by omega) hper hinjM rfl (hz := hm2)
  exact azimSplit_le4 hxv hncu hnc1 hnc2 hwedge.2

/-- `Collinear3` argument swap (the underlying set is the same). -/
theorem coll3_swap_le4 {a b c : V3} (h : Collinear3 a b c) : Collinear3 a c b := by
  unfold Collinear3 at h ⊢
  have hset : ({a, c, b} : Set V3) = {a, b, c} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset]
  exact h

end Kepler.Text
