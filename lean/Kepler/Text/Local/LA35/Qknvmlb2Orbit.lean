/-
Kepler.Text.Local.LA35.Qknvmlb2Orbit — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.GraphRelabel

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## q2a (step01): the negative-sign dsv form of `s` -/

/-- `s` is not an ear: `DIAG_IS_NOT_EAR_p35` at the QKNVMLB2 context. -/
theorem QKNVMLB2_step01_notEar_p35 (s : ScsV39) (p q : ℕ) (hscs : isScsV39 s)
    (hdiag : scsDiag s.k p q) : ¬ isEarV39 s :=
  DIAG_IS_NOT_EAR_p35 s p q hscs hdiag

/-- HOL `dsv_v39` with the ear branch resolved to the `-1` sign. -/
theorem QKNVMLB2_step01_dsv_p35 (s : ScsV39) (p q : ℕ) (vv : ℕ → V3)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) :
    dsvV39 s vv = s.d - 0.1 *
      setSum {i | i < s.k ∧ s.J i (i + 1)} (fun i => cstab - dist (vv i) (vv (i + 1))) := by
  have hne := QKNVMLB2_step01_notEar_p35 s p q hscs hdiag
  unfold dsvV39
  rw [if_neg hne]
  ring

/-! ## q2b (step02): the corner split of the J-sum -/

/-- The J-index set of a system `t` splits into the interior indices
`i < t.k - 1` plus the corner `t.k - 1` (whose J-edge is `(t.k-1, t.k)`). -/
theorem QKNVMLB2_step02_cornerSplit_p35 (t : ScsV39) (f : ℕ → ℝ) (ht : 0 < t.k) :
    setSum {i | i < t.k ∧ t.J i (i + 1)} f =
      setSum {i | i < t.k - 1 ∧ t.J i (i + 1)} f +
        (if t.J (t.k - 1) (t.k - 1 + 1) then f (t.k - 1) else 0) := by
  by_cases hJ : t.J (t.k - 1) (t.k - 1 + 1)
  · have hset : {i | i < t.k ∧ t.J i (i + 1)}
        = {i | i < t.k - 1 ∧ t.J i (i + 1)} ∪ {t.k - 1} := by
      ext i
      by_cases hik : i = t.k - 1
      · subst hik
        simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨-, hJi⟩
          exact Or.inr trivial
        · rintro (⟨hlt, hJi⟩ | hin)
          · exact (Nat.lt_irrefl (t.k - 1) hlt).elim
          · exact ⟨by omega, hJ⟩
      · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hlt, hJi⟩
          exact Or.inl ⟨by omega, hJi⟩
        · rintro (⟨hlt, hJi⟩ | hin)
          · exact ⟨by omega, hJi⟩
          · omega
    have hfin1 : ({i | i < t.k - 1 ∧ t.J i (i + 1)} : Set ℕ).Finite :=
      (Set.finite_lt_nat t.k).subset fun i hi => by
        simp only [Set.mem_setOf_eq] at hi ⊢
        omega
    have hfin2 : ({t.k - 1} : Set ℕ).Finite := Set.finite_singleton _
    have hd : ({i | i < t.k - 1 ∧ t.J i (i + 1)} : Set ℕ) ∩ {t.k - 1} = ∅ := by
      ext i
      constructor
      · rintro ⟨⟨hlt, hJi⟩, hi⟩
        simp only [Set.mem_singleton_iff] at hi
        subst hi
        omega
      · rintro hmem
        exact absurd hmem (by simp)
    rw [hset, q2setSumUnion hfin1 hfin2 hd, q2setSumSingleton, if_pos hJ]
  · have hset : {i | i < t.k ∧ t.J i (i + 1)}
        = {i | i < t.k - 1 ∧ t.J i (i + 1)} := by
      ext i
      by_cases hik : i = t.k - 1
      · subst hik
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨-, hJi⟩
          exact absurd hJi hJ
        · rintro ⟨hlt, hJi⟩
          omega
      · simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨hlt, hJi⟩
          exact ⟨by omega, hJi⟩
        · rintro ⟨hlt, hJi⟩
          exact ⟨by omega, hJi⟩
    rw [hset, if_neg hJ, add_zero]

/-! ## q2c (step03): nonnegativity of the J-sum term -/

/-- `cstab - dist (vv i) (vv (i+1)) ≥ 0`: MMs gives `dist ≤ bm`, `is_scs`
chains `bm ≤ b` and, for `3 < k`, `b i (i+1) ≤ cstab`. -/
theorem QKNVMLB2_step03_p35 (s : ScsV39) (p q : ℕ) (vv : ℕ → V3) (hMM : vv ∈ MMsV39 s)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (i : ℕ) :
    0 ≤ cstab - dist (vv i) (vv (i + 1)) := by
  have hk3 : 3 < s.k := SCS_K_PRIME_CASE_3_p35 s p q hscs hdiag
  simp only [MMsV39, Set.mem_setOf_eq] at hMM
  obtain ⟨-, -, -, -, -, hbmle⟩ := hMM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hch, -, -, -, hbc, -, -, -⟩ := hscs
  have h1 : dist (vv i) (vv (i + 1)) ≤ s.bm i (i + 1) := hbmle i (i + 1)
  have h2 : s.bm i (i + 1) ≤ s.b i (i + 1) := (hch i (i + 1)).2.2
  have h3 : s.b i (i + 1) ≤ cstab := hbc i hk3
  linarith

/-! ## q2d (step04): the corner J-edge of a half slice is the mkj flag -/

/-- On the override pair `(k'-1, k')` the half slice carries exactly the
`mkj` flag (and the override bound `s.bm p q`). -/
theorem QKNVMLB2_step04_corner_p35 (s s' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (hs' : scsHalfSliceV39 s p q d' mkj = s') (hscs : isScsV39 s)
    (hdiag : scsDiag s.k p q) :
    s'.J (s'.k - 1) (s'.k - 1 + 1) = mkj ∧
      s'.b (s'.k - 1) (s'.k - 1 + 1) = s.bm p q := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hge := SCS_K_PRIME_LE_GE_p35 s p q d' mkj hscs hdiag s' hs'.symm
  have hK : s'.k = (q + 1 + (s.k - p % s.k)) % s.k := by
    rw [← hs']
    simp only [scsHalfSliceV39]
  have hk3 : 3 ≤ (q + 1 + (s.k - p % s.k)) % s.k := by omega
  have hk'1 : 1 ≤ (q + 1 + (s.k - p % s.k)) % s.k := by omega
  -- the override-pair test at (k'-1, k')
  have hmod1 : ((q + 1 + (s.k - p % s.k)) % s.k - 1) % ((q + 1 + (s.k - p % s.k)) % s.k)
      = (q + 1 + (s.k - p % s.k)) % s.k - 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hmod2 : ((q + 1 + (s.k - p % s.k)) % s.k - 1 + 1) % ((q + 1 + (s.k - p % s.k)) % s.k)
      = 0 := by
    have heq : (q + 1 + (s.k - p % s.k)) % s.k - 1 + 1
        = (q + 1 + (s.k - p % s.k)) % s.k := by omega
    rw [heq]
    simp
  have hcond : ({((q + 1 + (s.k - p % s.k)) % s.k - 1)
        % ((q + 1 + (s.k - p % s.k)) % s.k),
      ((q + 1 + (s.k - p % s.k)) % s.k - 1 + 1) % ((q + 1 + (s.k - p % s.k)) % s.k)} : Set ℕ)
      = {0, (q + 1 + (s.k - p % s.k)) % s.k - 1} := by
    rw [hmod1, hmod2]
    ext yy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h
  constructor
  · rw [← hs']
    simp only [scsHalfSliceV39]
    exact if_pos hcond
  · rw [← hs']
    simp only [scsHalfSliceV39]
    exact if_pos hcond

/-- The T-window translated from the half-slice interior J-set (the set
whose `setSum` is the `s`-frame form of the half's interior J-sum). -/
private def q2T1set (s : ScsV39) (p : ℕ) (s' : ScsV39) : Set ℕ :=
  {j | ∃ i, i < s'.k - 1 ∧ s'.J i (i + 1) ∧ j = (i + p % s.k) % s.k}

/-- step05 (HOL 5725-5830, SUM_EQ_GENERAL): the half-slice interior J-sum
equals the `s`-frame sum over the translated window `q2T1set`. -/
theorem QKNVMLB2_step05_reindex_p35 (s s' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (vv : ℕ → V3) (hs' : scsHalfSliceV39 s p q d' mkj = s') (hscs : isScsV39 s)
    (hdiag : scsDiag s.k p q) (hMM : vv ∈ MMsV39 s) :
    setSum {i | i < s'.k - 1 ∧ s'.J i (i + 1)}
        (fun i => cstab - dist (vv (i % s'.k + p % s.k))
            (vv ((i + 1) % s'.k + p % s.k))) =
      setSum (q2T1set s p s') (fun j => cstab - dist (vv j) (vv (j + 1))) := by
  -- periodicity of vv from the MMs → BBs membership
  have hBB : BBsV39 s vv := hMM.1.1.1
  have hper : Periodic vv s.k := hBB.2.1
  have hge := SCS_K_PRIME_LE_GE_p35 s p q d' mkj hscs hdiag s' hs'.symm
  have hk3 : 3 ≤ s'.k := hge.1
  have hkl : s'.k < s.k := hge.2.2
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  -- A = the interior J-index set, g = the translation
  set A : Set ℕ := {i | i < s'.k - 1 ∧ s'.J i (i + 1)} with hAdef
  set g : ℕ → ℕ := fun i => (i + p % s.k) % s.k with hgdef
  -- the translated window is the image g '' A
  have himg : q2T1set s p s' = g '' A := by
    ext j
    simp only [q2T1set, Set.mem_image, hAdef, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, hi, hJi, hj⟩
      exact ⟨i, ⟨hi, hJi⟩, hj.symm⟩
    · rintro ⟨i, ⟨hi, hJi⟩, hj⟩
      exact ⟨i, hi, hJi, hj.symm⟩
  -- g is injective on A (as s'.k ≤ s.k)
  have hinj : ∀ x ∈ A, ∀ y ∈ A, g x = g y → x = y := by
    intro x hx y hy hxy
    obtain ⟨hxl, -⟩ := hx
    obtain ⟨hyl, -⟩ := hy
    have hxy2 : (x + p % s.k) % s.k = (y + p % s.k) % s.k := hxy
    have hmod : x ≡ y [MOD s.k] := Nat.ModEq.add_right_cancel' (p % s.k) hxy2
    have h3 : x % s.k = y % s.k := hmod
    have h1 : x % s.k = x := Nat.mod_eq_of_lt (by omega)
    have h2 : y % s.k = y := Nat.mod_eq_of_lt (by omega)
    omega
  -- finiteness
  have hAfin : A.Finite := (Set.finite_lt_nat (s'.k - 1)).subset fun i hi => hi.1
  have hBfin : (g '' A).Finite := hAfin.image g
  -- summand congruence on A (interior indices are mod-free)
  have hcongr : ∀ i ∈ A,
      cstab - dist (vv (i % s'.k + p % s.k)) (vv ((i + 1) % s'.k + p % s.k))
        = cstab - dist (vv (g i)) (vv (g i + 1)) := by
    rintro i ⟨hi, -⟩
    have him : i % s'.k = i := Nat.mod_eq_of_lt (by omega)
    have him2 : (i + 1) % s'.k = i + 1 := Nat.mod_eq_of_lt (by omega)
    -- periodicity translates the g-form back
    have hp1 : vv (g i) = vv (i + p % s.k) := by
      show vv ((i + p % s.k) % s.k) = vv (i + p % s.k)
      exact periodic_mod_eq_p23 hper (i + p % s.k)
    have hp2 : vv (g i + 1) = vv (i + 1 + p % s.k) := by
      show vv ((i + p % s.k) % s.k + 1) = vv (i + 1 + p % s.k)
      rw [← periodic_mod_eq_p23 hper ((i + p % s.k) % s.k + 1), Nat.mod_add_mod,
        show i + p % s.k + 1 = i + 1 + p % s.k by omega,
        periodic_mod_eq_p23 hper (i + 1 + p % s.k)]
    rw [him, him2, hp1, hp2]
  -- the sum re-indexing (Finset.sum_image) after pointwise congruence
  rw [himg, q2setSumCongr hcongr]
  have hinj2 : Set.InjOn g (hAfin.toFinset : Set ℕ) := by
    intro x hx y hy hxy
    exact hinj x ((Set.Finite.mem_toFinset hAfin) |>.mp hx) y
      ((Set.Finite.mem_toFinset hAfin) |>.mp hy) hxy
  unfold setSum
  rw [dif_pos hBfin, dif_pos hAfin,
    Set.Finite.toFinset_image g hAfin hBfin,
    Finset.sum_image (f := fun j => cstab - dist (vv j) (vv (j + 1))) hinj2]


/-! ## q2f (step06): the mkj = false branch of QKNVMLB2 (HOL 5600-6135)

dsv superadditivity along the slice when the override flag is off: the
J-sum of `s` dominates the two translated interior windows (SCS_J_PRIME_
SUBSET_SCS_J + INTER_SLICE_SCS_EMPTY + SUM_DIFF/SUM_POS_LE in HOL), each
each half's dsv is at least `d - 0.1 * S`, and `s.d <= d' + d''` finishes
the arithmetic.  Consumes only CLEAN kit + the lane's step01-05. -/

/-- new plumbing: single-window domination (subset + nonnegativity). -/
private theorem q2setSumSub {A B : Set ℕ} {f : ℕ → ℝ} (hA : A.Finite) (hB : B.Finite)
    (hsub : B ⊆ A) (hf : ∀ a ∈ A, 0 ≤ f a) : setSum B f ≤ setSum A f := by
  unfold setSum
  rw [dif_pos hB, dif_pos hA]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro a ha
    exact (Set.Finite.mem_toFinset hA) |>.mpr (hsub ((Set.Finite.mem_toFinset hB) |>.mp ha))
  · exact fun a ha _ => hf a ((Set.Finite.mem_toFinset hA) |>.mp ha)

/-- mod-shift: `q` may be absorbed into its residue inside a sum mod `n`. -/
private theorem q2modShift (q r X n : ℕ) : (q + r + X) % n = (q % n + r + X) % n := by
  have h : (q + (r + X)) % n = (q % n + (r + X)) % n :=
    (Nat.mod_modEq q n).symm.add_right (r + X)
  rwa [← Nat.add_assoc, ← Nat.add_assoc] at h

/-- With `k' = (q + 1 + (k - p % k)) % k` and `3 ≤ k'`, the corner vertex
index `k' - 1 + p % k` reduces to `q % k` modulo `k`. -/
private theorem q2cornerIdx (k p q : ℕ) (hk6 : k ≤ 6) (hk3 : 3 < k)
    (hp : p % k < k) (hq : q % k < k)
    (hk' : 3 ≤ (q + 1 + (k - p % k)) % k) :
    ((q + 1 + (k - p % k)) % k - 1 + p % k) % k = q % k := by
  rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6) with h | h | h
  · rw [h] at hp hq hk' ⊢
    rw [q2modShift q 1 (4 - p % 4) 4] at hk' ⊢
    interval_cases p % 4 <;> interval_cases q % 4 <;> omega
  · rw [h] at hp hq hk' ⊢
    rw [q2modShift q 1 (5 - p % 5) 5] at hk' ⊢
    interval_cases p % 5 <;> interval_cases q % 5 <;> omega
  · rw [h] at hp hq hk' ⊢
    rw [q2modShift q 1 (6 - p % 6) 6] at hk' ⊢
    interval_cases p % 6 <;> interval_cases q % 6 <;> omega

/-! ## the flag-override lemma: the (0, k'-1) J-pair carries exactly mkj -/

private theorem q2flagOverride (s s' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (hs' : scsHalfSliceV39 s p q d' mkj = s') (hscs : isScsV39 s)
    (hdiag : scsDiag s.k p q) :
    s'.J 0 (s'.k - 1) = mkj := by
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
  rw [← hs']
  simp only [scsHalfSliceV39]
  rw [if_pos hcond]

/-! ## the DIST_DIAG argument with flag-true hypothesis -/

/-- `DIST_DIAG_LE_CSTAB` (QKNVMLB.hl:7736) with `hj` resolved by the live
override flag (mkj = true makes the flag `s'.J 0 (s'.k-1)` true, which is
exactly what the `s.k = 4` ear case needs). -/
private theorem q2distDiagLe (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv : ℕ → V3)
    (hJ' : s'.J 0 (s'.k - 1))
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) :
    dist (vv (p % s.k)) (vv (q % s.k)) ≤ cstab := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  obtain ⟨-, -, -, -, -, -, -, -, -, hpbm, -, -, hsym, -, -, -, -, -, -, -, -⟩ := hscs
  simp only [MMsV39, Set.mem_setOf_eq] at hMM
  obtain ⟨-, -, -, -, -, hbmle⟩ := hMM
  have hbmres : s.bm (p % s.k) (q % s.k) = s.bm p q := by
    have hP : p % s.k < s.k := Nat.mod_lt _ hk0
    have hQ : q % s.k < s.k := Nat.mod_lt _ hk0
    have hper1 : Periodic (fun z => s.bm z (q % s.k)) s.k := fun t => (hpbm t (q % s.k)).1
    have hper2 : Periodic (fun z => s.bm p z) s.k := fun t => (hpbm p t).2
    calc s.bm (p % s.k) (q % s.k) = s.bm p (q % s.k) := periodic_mod_eq_p23 hper1 p
      _ = s.bm p q := periodic_mod_eq_p23 hper2 q
  have hsl0 := hsl
  simp only [isScsSliceV39] at hsl
  obtain ⟨-, -, -, -, -, hk4, -⟩ := hsl
  rcases hk4 with hk4 | hbm
  · simp only [isScsSliceV39] at hsl0
    obtain ⟨hpair, -, -, -, -, -, hear'⟩ := hsl0
    simp only [scsSliceV39, Prod.mk.injEq] at hpair
    obtain ⟨he1, he2⟩ := hpair
    rcases hear' hJ' with he | he
    · obtain ⟨-, -, hk3, -, -, hJset⟩ := he
      obtain ⟨i, hseti, -, hbcst, -⟩ := hJset
      have hk3c : (q + 1 + (s.k - p % s.k)) % s.k = 3 := by
        have h3e : s'.k = (q + 1 + (s.k - p % s.k)) % s.k := by
          rw [he1]; simp only [scsHalfSliceV39]
        omega
      have hJ2 : s'.J 2 3 := by
        rw [he1]
        simp only [scsHalfSliceV39]
        have hcond : ({(2:ℕ) % ((q + 1 + (s.k - p % s.k)) % s.k),
            (3 % ((q + 1 + (s.k - p % s.k)) % s.k))} : Set ℕ)
            = {0, ((q + 1 + (s.k - p % s.k)) % s.k) - 1} := by
          rw [hk3c]
          simp only [Nat.reduceMod, Nat.reduceSub]
          ext yy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        rw [if_pos hcond]
        exact hJ'
      have hi2 : i = 2 := by
        have hmem : (2:ℕ) ∈ ({i} : Set ℕ) := by rw [← hseti]; exact ⟨by omega, hJ2⟩
        simp only [Set.mem_singleton_iff] at hmem
        exact hmem.symm
      have hbcstab : s'.b 2 3 = cstab := by
        rw [hi2] at hbcst
        exact hbcst
      have hbov : s'.b 2 3 = s.bm p q := by
        rw [he1]
        simp only [scsHalfSliceV39]
        have hcond : ({(2:ℕ) % ((q + 1 + (s.k - p % s.k)) % s.k),
            (3 % ((q + 1 + (s.k - p % s.k)) % s.k))} : Set ℕ)
            = {0, ((q + 1 + (s.k - p % s.k)) % s.k) - 1} := by
          rw [hk3c]
          simp only [Nat.reduceMod, Nat.reduceSub]
          ext yy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        rw [if_pos hcond]
      have hbmfin : s.bm p q = cstab := hbov.symm.trans hbcstab
      have hdle : dist (vv (p % s.k)) (vv (q % s.k)) ≤ s.bm (p % s.k) (q % s.k) :=
        hbmle _ _
      rw [hbmres, hbmfin] at hdle
      exact hdle
    · obtain ⟨-, -, hk3, -, -, hJset⟩ := he
      obtain ⟨i, hseti, -, hbcst, -⟩ := hJset
      have hk3c : (p + 1 + (s.k - q % s.k)) % s.k = 3 := by
        have h3e : s''.k = (p + 1 + (s.k - q % s.k)) % s.k := by
          rw [he2]; simp only [scsHalfSliceV39]
        omega
      have hJ2 : s''.J 2 3 := by
        rw [he2]
        simp only [scsHalfSliceV39]
        have hcond : ({(2:ℕ) % ((p + 1 + (s.k - q % s.k)) % s.k),
            (3 % ((p + 1 + (s.k - q % s.k)) % s.k))} : Set ℕ)
            = {0, ((p + 1 + (s.k - q % s.k)) % s.k) - 1} := by
          rw [hk3c]
          simp only [Nat.reduceMod, Nat.reduceSub]
          ext yy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        rw [if_pos hcond]
        exact hJ'
      have hi2 : i = 2 := by
        have hmem : (2:ℕ) ∈ ({i} : Set ℕ) := by rw [← hseti]; exact ⟨by omega, hJ2⟩
        simp only [Set.mem_singleton_iff] at hmem
        exact hmem.symm
      have hbcstab : s''.b 2 3 = cstab := by
        rw [hi2] at hbcst
        exact hbcst
      have hbov : s''.b 2 3 = s.bm q p := by
        rw [he2]
        simp only [scsHalfSliceV39]
        have hcond : ({(2:ℕ) % ((p + 1 + (s.k - q % s.k)) % s.k),
            (3 % ((p + 1 + (s.k - q % s.k)) % s.k))} : Set ℕ)
            = {0, ((p + 1 + (s.k - q % s.k)) % s.k) - 1} := by
          rw [hk3c]
          simp only [Nat.reduceMod, Nat.reduceSub]
          ext yy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        rw [if_pos hcond]
      have hsyml : s.bm q p = s.bm p q := (hsym q p).2.2.1
      have hbmfin : s.bm p q = cstab :=
        Eq.trans hsyml.symm (hbov.symm.trans hbcstab)
      have hdle : dist (vv (p % s.k)) (vv (q % s.k)) ≤ s.bm (p % s.k) (q % s.k) :=
        hbmle _ _
      rw [hbmres, hbmfin] at hdle
      exact hdle
  · have hdle : dist (vv (p % s.k)) (vv (q % s.k)) ≤ s.bm (p % s.k) (q % s.k) :=
      hbmle _ _
    rw [hbmres] at hdle
    exact hdle.trans hbm

/-! ## the ear-half dsv form -/

/-- An ear half with the live override flag: its full J-set is the corner
singleton, so its dsv is `d' + 0.1 * (cstab - dist(u,w))` with `u = vv (p % k)`,
`w = vv (q % k)` (HOL 6330-6400, the `is_ear` expansion). -/
private theorem q2earDsv (s s' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (vv vv' : ℕ → V3)
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hea : isEarV39 s') (hmkj : mkj) :
    dsvV39 s' vv' = d' + 0.1 * (cstab - dist (vv (p % s.k)) (vv (q % s.k))) := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hk6 : s.k ≤ 6 := hscs.2.2.1
  have h3k : 3 < s.k := SCS_K_PRIME_CASE_3_p35 s p q hscs hdiag
  have hBB : BBsV39 s vv := hMM.1.1.1
  have hper : Periodic vv s.k := hBB.2.1
  obtain ⟨-, -, hk3, -, -, ⟨i, hJset, -, -, -⟩⟩ := id hea
  -- the override J-pair (k'-1, k') = (2, 3) carries mkj = true
  have hK : s'.k = (q + 1 + (s.k - p % s.k)) % s.k := by
    rw [← hs']; simp only [scsHalfSliceV39]
  have hstep4 := QKNVMLB2_step04_corner_p35 s s' p q d' mkj hs' hscs hdiag
  rw [hk3] at hstep4
  simp only [Nat.reduceSub, Nat.reduceAdd] at hstep4
  have hJ2p : s'.J 2 3 := by rw [hstep4.1]; exact hmkj
  -- hence the ear's J-index is 2 and its J-set is {2}
  have hmem : (2:ℕ) ∈ ({i} : Set ℕ) := by rw [← hJset]; exact ⟨by omega, hJ2p⟩
  simp only [Set.mem_singleton_iff] at hmem
  have hi2 : i = 2 := hmem.symm
  rw [hi2] at hJset
  -- the corner-index arithmetic: (2 + p % s.k) reduces to q % s.k
  have hK3 : (q + 1 + (s.k - p % s.k)) % s.k = 3 := by rw [← hK]; exact hk3
  have hci := q2cornerIdx s.k p q hk6 h3k (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0)
    (le_of_eq hK3.symm)
  rw [hK3] at hci
  simp only [Nat.reduceSub] at hci
  have hp1 : vv (2 + p % s.k) = vv (q % s.k) := by
    rw [show vv (2 + p % s.k) = vv ((2 + p % s.k) % s.k) from
      (periodic_mod_eq_p23 hper (2 + p % s.k)).symm, hci]
  -- the dsv unfolding
  have hd'eq : s'.d = d' := by rw [← hs']; simp [scsHalfSliceV39]
  unfold dsvV39
  rw [hvv', if_pos hea, hk3, hJset, q2setSumSingleton]
  simp only [Nat.reduceMod, Nat.reduceAdd, Nat.zero_add]
  rw [hp1, dist_comm (vv (q % s.k)) (vv (p % s.k)), hd'eq]
  ring

/-! ## the non-ear-half dsv form -/

/-- A non-ear half with the live override flag: corner split (step02) +
interior re-index (step05) + the diagonal corner term. -/
private theorem q2nonEarDsv (s s' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (vv vv' : ℕ → V3)
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hne' : ¬ isEarV39 s') (hmkj : mkj) :
    dsvV39 s' vv' = d' - 0.1 * (setSum (q2T1set s p s')
        (fun j => cstab - dist (vv j) (vv (j + 1)))
      + (cstab - dist (vv (p % s.k)) (vv (q % s.k)))) := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hge := SCS_K_PRIME_LE_GE_p35 s p q d' mkj hscs hdiag s' hs'.symm
  have hk'0 : 0 < s'.k := by omega
  have hBB : BBsV39 s vv := hMM.1.1.1
  have hper : Periodic vv s.k := hBB.2.1
  have hfl : s'.J (s'.k - 1) (s'.k - 1 + 1) := by
    rw [(QKNVMLB2_step04_corner_p35 s s' p q d' mkj hs' hscs hdiag).1]; exact hmkj
  -- the corner-index arithmetic: (s'.k - 1 + p % s.k) reduces to q % s.k
  have hK : s'.k = (q + 1 + (s.k - p % s.k)) % s.k := by
    rw [← hs']; simp only [scsHalfSliceV39]
  have hk'K : 3 ≤ (q + 1 + (s.k - p % s.k)) % s.k := by omega
  have hci := q2cornerIdx s.k p q hscs.2.2.1 (SCS_K_PRIME_CASE_3_p35 s p q hscs hdiag)
    (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) hk'K
  rw [← hK] at hci
  have hmod1 : (s'.k - 1) % s'.k = s'.k - 1 := Nat.mod_eq_of_lt (by omega)
  have hmod2 : (s'.k - 1 + 1) % s'.k = 0 := by
    have h1 : s'.k - 1 + 1 = s'.k := by omega
    rw [h1, Nat.mod_self]
  have hp1 : vv (s'.k - 1 + p % s.k) = vv (q % s.k) := by
    rw [show vv (s'.k - 1 + p % s.k) = vv ((s'.k - 1 + p % s.k) % s.k) from
      (periodic_mod_eq_p23 hper (s'.k - 1 + p % s.k)).symm, hci]
  -- the full J-sum: interior window + live corner
  have hfull : setSum {i | i < s'.k ∧ s'.J i (i + 1)}
        (fun i => cstab - dist (vv (i % s'.k + p % s.k))
            (vv ((i + 1) % s'.k + p % s.k)))
      = setSum (q2T1set s p s') (fun j => cstab - dist (vv j) (vv (j + 1)))
        + (cstab - dist (vv (p % s.k)) (vv (q % s.k))) := by
    rw [QKNVMLB2_step02_cornerSplit_p35 s'
      (fun i => cstab - dist (vv (i % s'.k + p % s.k))
          (vv ((i + 1) % s'.k + p % s.k))) hk'0,
      if_pos hfl,
      QKNVMLB2_step05_reindex_p35 s s' p q d' mkj vv hs' hscs hdiag hMM]
    simp only [hmod1, hmod2, Nat.zero_add]
    rw [hp1, dist_comm (vv (q % s.k)) (vv (p % s.k))]
  -- assemble
  have hd'eq : s'.d = d' := by rw [← hs']; simp [scsHalfSliceV39]
  unfold dsvV39
  rw [hvv', if_neg hne', hfull, hd'eq]
  ring

/-! ## q2g (step07): the mkj = true branch of QKNVMLB2 (HOL 6135-7735) -/

theorem QKNVMLB2_step07_mkjTrue_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv vv' vv'' : ℕ → V3)
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) (hd : s.d ≤ d' + d'')
    (hmkj : mkj) :
    dsvV39 s vv ≤ dsvV39 s' vv' + dsvV39 s'' vv'' := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  -- the slice unpacking (keep an intact copy for q2distDiagLe)
  have hsl0 := hsl
  simp only [isScsSliceV39] at hsl
  obtain ⟨hpair, -, -, -, -, hk4, hear'⟩ := hsl
  -- the live flags at (0, k'-1) / (0, k''-1)
  have hflag0' : s'.J 0 (s'.k - 1) := by
    rw [q2flagOverride s s' p q d' mkj hs' hscs hdiag]; exact hmkj
  have hdiag2 : scsDiag s.k q p :=
    ⟨fun e => hdiag.1 e.symm, fun e => hdiag.2.2 e.symm, fun e => hdiag.2.1 e.symm⟩
  have hflag0'' : s''.J 0 (s''.k - 1) := by
    rw [q2flagOverride s s'' q p d'' mkj hs'' hscs hdiag2]; exact hmkj
  rcases hear' hflag0' with hea | hea
  · -- ear s'
    rcases Classical.em (isEarV39 s'') with heb | hnb
    · -- both ears: the two corner terms are +0.1 each; need dist(u,w) ≤ cstab
      have hstep1 := QKNVMLB2_step01_dsv_p35 s p q vv hscs hdiag
      have hfin : ({j | j < s.k ∧ s.J j (j + 1)} : Set ℕ).Finite :=
        (Set.finite_lt_nat s.k).subset fun j hj => hj.1
      have hS0 : 0 ≤ setSum {j | j < s.k ∧ s.J j (j + 1)}
          (fun j => cstab - dist (vv j) (vv (j + 1))) :=
        q2setSumNonneg hfin (fun j _ => QKNVMLB2_step03_p35 s p q vv hMM hscs hdiag j)
      have hd'1 := q2earDsv s s' p q d' mkj vv vv' hs' hvv' hMM hscs hdiag hea hmkj
      have hd'2 := q2earDsv s s'' q p d'' mkj vv vv'' hs'' hvv'' hMM hscs hdiag2 heb hmkj
      have hdist := q2distDiagLe s s' s'' p q d' d'' mkj vv hflag0' hs' hs'' hMM hscs
        hdiag hsl0
      have hdsymm : dist (vv (p % s.k)) (vv (q % s.k))
          = dist (vv (q % s.k)) (vv (p % s.k)) := dist_comm _ _
      linarith
    · -- ear s' + non-ear s'': corner terms cancel; window T2 dominates
      have hstep1 := QKNVMLB2_step01_dsv_p35 s p q vv hscs hdiag
      have hfin : ({j | j < s.k ∧ s.J j (j + 1)} : Set ℕ).Finite :=
        (Set.finite_lt_nat s.k).subset fun j hj => hj.1
      have hd'1 := q2earDsv s s' p q d' mkj vv vv' hs' hvv' hMM hscs hdiag hea hmkj
      have hd'2 := q2nonEarDsv s s'' q p d'' mkj vv vv'' hs'' hvv'' hMM hscs hdiag2
        hnb hmkj
      have hA0fin : ({i | i < s''.k - 1} : Set ℕ).Finite := Set.finite_lt_nat _
      have hT2fin : (q2T1set s q s'').Finite := by
        refine (hA0fin.image (fun i => (i + q % s.k) % s.k)).subset ?_
        rintro j ⟨i, hi, hJi, hj⟩
        exact ⟨i, hi, hj.symm⟩
      have hT2sub : q2T1set s q s'' ⊆ {j | j < s.k ∧ s.J j (j + 1)} := by
        rintro j ⟨i, hi, hJi, hj⟩
        rw [hj]
        refine ⟨Nat.mod_lt _ hk0, ?_⟩
        exact SCS_J_PRIME_SUBSET_SCS_J_p35 s s'' q p d'' mkj hs'' hscs hdiag2 i hi hJi
      have hge2 := q2setSumSub hfin hT2fin hT2sub
        (fun j _ => QKNVMLB2_step03_p35 s p q vv hMM hscs hdiag j)
      have hdsymm : dist (vv (p % s.k)) (vv (q % s.k))
          = dist (vv (q % s.k)) (vv (p % s.k)) := dist_comm _ _
      linarith
  · -- ear s''
    rcases Classical.em (isEarV39 s') with heb | hnb
    · -- both ears (mirror)
      have hstep1 := QKNVMLB2_step01_dsv_p35 s p q vv hscs hdiag
      have hfin : ({j | j < s.k ∧ s.J j (j + 1)} : Set ℕ).Finite :=
        (Set.finite_lt_nat s.k).subset fun j hj => hj.1
      have hS0 : 0 ≤ setSum {j | j < s.k ∧ s.J j (j + 1)}
          (fun j => cstab - dist (vv j) (vv (j + 1))) :=
        q2setSumNonneg hfin (fun j _ => QKNVMLB2_step03_p35 s p q vv hMM hscs hdiag j)
      have hd'1 := q2earDsv s s' p q d' mkj vv vv' hs' hvv' hMM hscs hdiag heb hmkj
      have hd'2 := q2earDsv s s'' q p d'' mkj vv vv'' hs'' hvv'' hMM hscs hdiag2 hea hmkj
      have hdist := q2distDiagLe s s' s'' p q d' d'' mkj vv hflag0' hs' hs'' hMM hscs
        hdiag hsl0
      have hdsymm : dist (vv (p % s.k)) (vv (q % s.k))
          = dist (vv (q % s.k)) (vv (p % s.k)) := dist_comm _ _
      linarith
    · -- non-ear s' + ear s'': mirror of the mixed case with window T1
      have hstep1 := QKNVMLB2_step01_dsv_p35 s p q vv hscs hdiag
      have hfin : ({j | j < s.k ∧ s.J j (j + 1)} : Set ℕ).Finite :=
        (Set.finite_lt_nat s.k).subset fun j hj => hj.1
      have hd'1 := q2nonEarDsv s s' p q d' mkj vv vv' hs' hvv' hMM hscs hdiag hnb hmkj
      have hd'2 := q2earDsv s s'' q p d'' mkj vv vv'' hs'' hvv'' hMM hscs hdiag2 hea hmkj
      have hA0fin : ({i | i < s'.k - 1} : Set ℕ).Finite := Set.finite_lt_nat _
      have hT1fin : (q2T1set s p s').Finite := by
        refine (hA0fin.image (fun i => (i + p % s.k) % s.k)).subset ?_
        rintro j ⟨i, hi, hJi, hj⟩
        exact ⟨i, hi, hj.symm⟩
      have hT1sub : q2T1set s p s' ⊆ {j | j < s.k ∧ s.J j (j + 1)} := by
        rintro j ⟨i, hi, hJi, hj⟩
        rw [hj]
        refine ⟨Nat.mod_lt _ hk0, ?_⟩
        exact SCS_J_PRIME_SUBSET_SCS_J_p35 s s' p q d' mkj hs' hscs hdiag i hi hJi
      have hge1 := q2setSumSub hfin hT1fin hT1sub
        (fun j _ => QKNVMLB2_step03_p35 s p q vv hMM hscs hdiag j)
      have hdsymm : dist (vv (p % s.k)) (vv (q % s.k))
          = dist (vv (q % s.k)) (vv (p % s.k)) := dist_comm _ _
      linarith

/-! ## q2h: the flag↔mkj bridge -/

/-- HOL `DIST_DIAG_LE_CSTAB` (QKNVMLB.hl:7736). -/
theorem DIST_DIAG_LE_CSTAB_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv : ℕ → V3)
    (hj : ¬(s.k = 4 ∧ ¬s'.J 0 (s'.k - 1)))
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) :
    norm (vv (p % s.k) - vv (q % s.k)) ≤ cstab := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  obtain ⟨-, -, -, -, -, -, -, -, -, hpbm, -, -, hsym, -, -, -, -, -, -, -, -⟩ := hscs
  simp only [MMsV39, Set.mem_setOf_eq] at hMM
  obtain ⟨-, -, -, -, -, hbmle⟩ := hMM
  have hbmres : s.bm (p % s.k) (q % s.k) = s.bm p q := by
    have hP : p % s.k < s.k := Nat.mod_lt _ hk0
    have hQ : q % s.k < s.k := Nat.mod_lt _ hk0
    have hper1 : Periodic (fun z => s.bm z (q % s.k)) s.k := fun t => (hpbm t (q % s.k)).1
    have hper2 : Periodic (fun z => s.bm p z) s.k := fun t => (hpbm p t).2
    calc s.bm (p % s.k) (q % s.k) = s.bm p (q % s.k) := periodic_mod_eq_p23 hper1 p
      _ = s.bm p q := periodic_mod_eq_p23 hper2 q
  rw [← dist_eq_norm]
  have hsl0 := hsl
  simp only [isScsSliceV39] at hsl
  obtain ⟨-, -, -, -, -, hk4, -⟩ := hsl
  rcases hk4 with hk4 | hbm
  · simp only [isScsSliceV39] at hsl0
    obtain ⟨hpair, -, -, -, -, -, hear'⟩ := hsl0
    simp only [scsSliceV39, Prod.mk.injEq] at hpair
    obtain ⟨he1, he2⟩ := hpair
    have hJ' : s'.J 0 (s'.k - 1) := by
      rcases Classical.em (s'.J 0 (s'.k - 1)) with h | h
      · exact h
      · exact absurd ⟨hk4, h⟩ hj
    rcases hear' hJ' with he | he
    · obtain ⟨-, -, hk3, -, -, hJset⟩ := he
      obtain ⟨i, hseti, -, hbcst, -⟩ := hJset
      have hk3c : (q + 1 + (s.k - p % s.k)) % s.k = 3 := by
        have h3e : s'.k = (q + 1 + (s.k - p % s.k)) % s.k := by
          rw [he1]; simp only [scsHalfSliceV39]
        omega
      have hJ2 : s'.J 2 3 := by
        rw [he1]
        simp only [scsHalfSliceV39]
        have hcond : ({(2:ℕ) % ((q + 1 + (s.k - p % s.k)) % s.k),
            (3 % ((q + 1 + (s.k - p % s.k)) % s.k))} : Set ℕ)
            = {0, ((q + 1 + (s.k - p % s.k)) % s.k) - 1} := by
          rw [hk3c]
          simp only [Nat.reduceMod, Nat.reduceSub]
          ext yy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        rw [if_pos hcond]
        exact hJ'
      have hi2 : i = 2 := by
        have hmem : (2:ℕ) ∈ ({i} : Set ℕ) := by rw [← hseti]; exact ⟨by omega, hJ2⟩
        simp only [Set.mem_singleton_iff] at hmem
        exact hmem.symm
      have hbcstab : s'.b 2 3 = cstab := by
        rw [hi2] at hbcst
        exact hbcst
      have hbov : s'.b 2 3 = s.bm p q := by
        rw [he1]
        simp only [scsHalfSliceV39]
        have hcond : ({(2:ℕ) % ((q + 1 + (s.k - p % s.k)) % s.k),
            (3 % ((q + 1 + (s.k - p % s.k)) % s.k))} : Set ℕ)
            = {0, ((q + 1 + (s.k - p % s.k)) % s.k) - 1} := by
          rw [hk3c]
          simp only [Nat.reduceMod, Nat.reduceSub]
          ext yy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        rw [if_pos hcond]
      have hbmfin : s.bm p q = cstab := hbov.symm.trans hbcstab
      have hdle : dist (vv (p % s.k)) (vv (q % s.k)) ≤ s.bm (p % s.k) (q % s.k) :=
        hbmle _ _
      rw [hbmres, hbmfin] at hdle
      exact hdle
    · obtain ⟨-, -, hk3, -, -, hJset⟩ := he
      obtain ⟨i, hseti, -, hbcst, -⟩ := hJset
      have hk3c : (p + 1 + (s.k - q % s.k)) % s.k = 3 := by
        have h3e : s''.k = (p + 1 + (s.k - q % s.k)) % s.k := by
          rw [he2]; simp only [scsHalfSliceV39]
        omega
      have hJ2 : s''.J 2 3 := by
        rw [he2]
        simp only [scsHalfSliceV39]
        have hcond : ({(2:ℕ) % ((p + 1 + (s.k - q % s.k)) % s.k),
            (3 % ((p + 1 + (s.k - q % s.k)) % s.k))} : Set ℕ)
            = {0, ((p + 1 + (s.k - q % s.k)) % s.k) - 1} := by
          rw [hk3c]
          simp only [Nat.reduceMod, Nat.reduceSub]
          ext yy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        rw [if_pos hcond]
        exact hJ'
      have hi2 : i = 2 := by
        have hmem : (2:ℕ) ∈ ({i} : Set ℕ) := by rw [← hseti]; exact ⟨by omega, hJ2⟩
        simp only [Set.mem_singleton_iff] at hmem
        exact hmem.symm
      have hbcstab : s''.b 2 3 = cstab := by
        rw [hi2] at hbcst
        exact hbcst
      have hbov : s''.b 2 3 = s.bm q p := by
        rw [he2]
        simp only [scsHalfSliceV39]
        have hcond : ({(2:ℕ) % ((p + 1 + (s.k - q % s.k)) % s.k),
            (3 % ((p + 1 + (s.k - q % s.k)) % s.k))} : Set ℕ)
            = {0, ((p + 1 + (s.k - q % s.k)) % s.k) - 1} := by
          rw [hk3c]
          simp only [Nat.reduceMod, Nat.reduceSub]
          ext yy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        rw [if_pos hcond]
      have hsyml : s.bm q p = s.bm p q := (hsym q p).2.2.1
      have hbmfin : s.bm p q = cstab :=
        Eq.trans hsyml.symm (hbov.symm.trans hbcstab)
      have hdle : dist (vv (p % s.k)) (vv (q % s.k)) ≤ s.bm (p % s.k) (q % s.k) :=
        hbmle _ _
      rw [hbmres, hbmfin] at hdle
      exact hdle
  · have hdle : dist (vv (p % s.k)) (vv (q % s.k)) ≤ s.bm (p % s.k) (q % s.k) :=
      hbmle _ _
    rw [hbmres] at hdle
    exact hdle.trans hbm

/-! ## Section B helpers (patch: insert after LA35:1017, before :1019) -/

/-- Unordered-pair equality splits into the two pairings. -/
private theorem pairMem_p35 {a w b c : V3} (h : ({a, w} : Set V3) = {b, c}) :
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

/-- `k ∣ t` from `i ≡ i + t (mod k)`. -/
private theorem modEqAddCancel_p35 {k i t : ℕ} (hk0 : 0 < k) (h : i % k = (i + t) % k) :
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

/-- `k`-shifted indices carry the same `vv`-value. -/
private theorem vvAddK_p35 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k) (i : ℕ) :
    vv (i + k) = vv i := by
  rw [← periodic_mod_eq_p23 hper (i + k), Nat.add_mod_right]
  exact periodic_mod_eq_p23 hper i

/-- A `1 % k = 0` hypothesis forces `k ≤ 1`. -/
private theorem modOneZero_le_p35 {k : ℕ} (h : (1:ℕ) % k = 0) : k ≤ 1 := by
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · omega
  · have h1 : (1:ℕ) % k = 1 := Nat.mod_eq_of_lt (by omega)
    omega

/-- The vertex and its cyclic successor differ once `3 ≤ k`. -/
private theorem vvNeStep_p35 {vv : ℕ → V3} {k : ℕ} (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j) (i : ℕ) :
    vv i ≠ vv (i + 1) := by
  intro hh
  have hk0 : 0 < k := lt_of_le_of_lt (by norm_num) hk3
  have h := modEqAddCancel_p35 hk0 (i := i) (t := 1) (vvModEq_p35 hk0 hper hinj hh)
  exact absurd hk3 (by have := modOneZero_le_p35 h; omega)

/-- Edge membership in the cyclic edge set: the two neighbours. -/
private theorem vvMemEdge_p35 {vv : ℕ → V3} {E : Set (Set V3)} {k : ℕ} (hk3 : 3 ≤ k)
    (hper : Periodic vv k) (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E) (i : ℕ) (w : V3) :
    w ∈ ee (vv i) E ↔ w = vv (i + k - 1) ∨ w = vv (i + 1) := by
  have hk0 : 0 < k := lt_of_le_of_lt (by norm_num) hk3
  -- singleton-edge contradiction: vv j = vv (j + 1) is impossible for k ≥ 3
  have hnosing : ∀ j : ℕ, vv j ≠ vv (j + 1) := fun j => vvNeStep_p35 hk3 hper hinj j
  show {vv i, w} ∈ E ↔ _
  constructor
  · intro hw
    rw [← hE] at hw
    obtain ⟨j, hj⟩ := hw
    obtain ⟨ha, hwbc⟩ := pairMem_p35 hj.symm
    rcases ha with hai | hai
    · have hmod : i % k = j % k := vvModEq_p35 hk0 hper hinj hai
      rcases hwbc with hw1 | hw1
      · exfalso
        -- w = vv j: the pair {vv j, vv (j+1)} must be the singleton {vv i}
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
      · -- w = vv j = the cyclic predecessor of vv i
        refine Or.inl ?_
        have hpred : (i + k - 1) % k = j % k := by
          have hstep : (i + k - 1 + 1) % k = (j + 1) % k := by
            rw [show i + k - 1 + 1 = i + k from by omega, Nat.add_mod_right]
            exact hmod1
          exact vvModPred_p35 hk0 hstep
        rw [hw1, ← periodic_mod_eq_p23 hper j, ← hpred,
          periodic_mod_eq_p23 hper (i + k - 1)]
      · exfalso
        -- w = vv (j + 1) = vv i: singleton edge again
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
        rw [show i + k - 1 + 1 = i + k from by omega, vvAddK_p35 hper i]
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto⟩
    · show {vv i, vv (i + 1)} ∈ E
      rw [← hE]
      exact Set.mem_range.mpr ⟨i, rfl⟩

/-- The interior angle at a cyclic vertex equals the fan azimuth of its dart
(cyclic-fan specialization of HOL `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM`,
Nkezbfc.hl:39, via the two-point neighbour set). -/
private theorem vvInangleEq_p35 {vv : ℕ → V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {k : ℕ} (hk3 : 3 ≤ k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF) (i : ℕ) :
    interiorAngle1 0 FF (vv i) = azimInFan (vv i, vv (i + 1)) E := by
  have hk0 : 0 < k := lt_of_le_of_lt (by norm_num) hk3
  have hstep : vv (i + k - 1) ≠ vv (i + 1) := by
    intro hh
    have hmod := vvModEq_p35 hk0 hper hinj hh
    have hplus : ((i + k - 1) + 1) % k = ((i + 1) + 1) % k := by
      have g1 : ((i + k - 1) + 1) % k = ((i + k - 1) % k + 1 % k) % k := by
        rw [Nat.add_mod]
      have g2 : ((i + 1) + 1) % k = ((i + 1) % k + 1 % k) % k := by rw [Nat.add_mod]
      rw [g1, g2, hmod]
    rw [show (i + k - 1) + 1 = i + k from by omega, Nat.add_mod_right] at hplus
    have h3 := modEqAddCancel_p35 hk0 (i := i) (t := 2) hplus
    have h4 : (2:ℕ) % k = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  have hee : ee (vv i) E = {vv (i + k - 1), vv (i + 1)} := by
    ext w
    exact vvMemEdge_p35 hk3 hper hinj hE i w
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
  have hsucc : Kepler.Text.Fan.sigmaFan 0 Set.univ E (vv i) (vv (i + 1)) =
      vv (i + k - 1) := by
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
  show azim 0 (vv i) (rhoNode1 FF (vv i)) (ivsRhoNode1 FF (vv i))
    = azimInFan (vv i, vv (i + 1)) E
  have hrho : rhoNode1 FF (vv i) = vv (i + 1) :=
    vvRhoDet_p35 hk0 hper hinj hFF (by rw [← hFF]; exact Set.mem_range.mpr ⟨i, rfl⟩)
  have hivs : ivsRhoNode1 FF (vv i) = vv (i + k - 1) :=
    vvIvsDet_p35 hk0 hper hinj hFF (by
      rw [← hFF]
      refine Set.mem_range.mpr ⟨i + k - 1, ?_⟩
      show (vv (i + k - 1), vv (i + k - 1 + 1)) = (vv (i + k - 1), vv i)
      rw [show i + k - 1 + 1 = i + k from by omega, vvAddK_p35 hper i])
  rw [hrho, hivs, ← hsucc, azimInFan, if_pos hcond]

/-- `setSum` over `{i | i < k}` folds to a `Finset.range k` sum. -/
theorem setSum_Iio_p35 (f : ℕ → ℝ) (k : ℕ) :
    setSum {i | i < k} f = ∑ i ∈ Finset.range k, f i := by
  rw [setSum]
  have hfin : {i | i < k}.Finite := Set.finite_Iio k
  rw [dif_pos hfin]
  have hEq : hfin.toFinset = Finset.range k := by
    ext i
    simp [Set.mem_toFinset, Finset.mem_range]
  rw [hEq]

/-- The cyclic dart set folds to a `Finset.range k` sum. -/
private theorem setSum_FF_p35 (vv : ℕ → V3) (g : V3 × V3 → ℝ) (k : ℕ) (hk0 : 0 < k)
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

/-- Cyclic shift of a `range k` sum. -/
private theorem sum_shift_p35 (G : ℕ → ℝ) (k c : ℕ) (hk0 : 0 < k)
    (hper : Periodic G k) :
    ∑ i ∈ Finset.range k, G (i + c) = ∑ i ∈ Finset.range k, G i := by
  have hstep : ∀ i ∈ Finset.range k, G (i + c) = G ((i + c) % k) := fun i _ =>
    (periodic_mod_eq_p23 hper (i + c)).symm
  refine Finset.sum_bij (fun i _ => (i + c) % k)
    (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ hk0))
    (fun i hi j hj hij =>
      have h1 : i % k = j % k := modAddCancel_p35 (c := c) hij
      have h2 : i = j := by
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at h1
        exact h1
      h2)
    (fun t ht =>
      have htk : t < k := Finset.mem_range.mp ht
      have hck : c % k < k := Nat.mod_lt c hk0
      have hck2 : c % k ≤ c := Nat.mod_le c k
      ⟨(t + k - c % k) % k, Finset.mem_range.mpr (Nat.mod_lt _ hk0),
        by
          have e1 : Nat.ModEq k ((t + k - c % k) % k) (t + k - c % k) :=
            Nat.mod_mod_of_dvd _ (Nat.dvd_refl k)
          have e2 : Nat.ModEq k ((t + k - c % k) % k + c) ((t + k - c % k) + c) :=
            Nat.ModEq.add_right c e1
          have e4 : Nat.ModEq k (t + k) t := Nat.add_mod_right t k
          have gc : Nat.ModEq k c (c % k) :=
            Nat.ModEq.symm (Nat.mod_mod_of_dvd c (Nat.dvd_refl k))
          have ee : Nat.ModEq k ((t + k - c % k) + c) ((t + k - c % k) + c % k) :=
            Nat.ModEq.add_left _ gc
          have g2 : (t + k - c % k) + c % k = t + k := by omega
          rw [g2] at ee
          have hchain : Nat.ModEq k ((t + k - c % k) % k + c) t := e2.trans (ee.trans e4)
          rw [hchain]
          exact Nat.mod_eq_of_lt htk⟩)
    (fun a ha => hstep a ha)

/-- HOL `VV_SUC_EQ_RHO_NODE_PRIME` (QKNVMLB.hl:8054). -/
theorem VV_SUC_EQ_RHO_NODE_PRIME_p35 (s : ScsV39) (k p1 p q : ℕ) (u : V3)
    (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) (vv : ℕ → V3)
    (hk : s.k = k) (hp1 : vv p1 = u)
    (hV : Set.range vv = V)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hscs : isScsV39 s) (hk3 : ¬(k ≤ 3)) (hBB : BBsV39 s vv) :
    ∀ m, (rhoNode1 FF)^[m] u = vv (m + p1) := by

  have hk0 : 0 < k := by have := hscs.2.1; omega
  have hper : Periodic vv k := by rw [← hk]; exact hBB.2.1
  have hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j := by
    intro i j hi hj hne he
    have i' : i < s.k := by rw [hk]; exact hi
    have j' : j < s.k := by rw [hk]; exact hj
    exact vvInjAux_p35 s vv hscs hBB i j i' j' hne he
  exact vvOrbit_p35 hk0 hper hinj hFF u p1 hp1
  -- DISCHARGES (lkgrqui-mid-w2 2026-10-28): source 8054-8089; k > 3 twin of
  -- VV_SUC_EQ_RHO_NODE_p35 — same vvOrbit_p35 route (hk3 unused).

/-- HOL `SUM_AZIM_EQ_ANGLE_LE4` (QKNVMLB.hl:8089). -/
theorem SUM_AZIM_EQ_ANGLE_LE4_p35 (s : ScsV39) (p q : ℕ) (u : V3) (V : Set V3)
    (E : Set (Set V3)) (FF : Set (V3 × V3)) (vv : ℕ → V3)
    (hk3 : ¬(s.k ≤ 3)) (hBB : BBsV39 s vv) (hscs : isScsV39 s)
    (hp : vv (p % s.k) = u)
    (hV : Set.range vv = V)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF) :
    setSum {i | i < s.k}
        (fun i => rhoFun (norm (vv (i + p % s.k))) *
          interiorAngle1 0 FF ((rhoNode1 FF)^[i] u)) =
      setSum FF (fun e => rhoFun (norm e.1) * azimInFan e E) := by

  have hkle : 3 ≤ s.k := by omega
  have hk0 : 0 < s.k := lt_of_le_of_lt (by norm_num) hkle
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have horbit := vvOrbit_p35 hk0 hper hinj hFF u (p % s.k) hp
  have hAng := vvInangleEq_p35 hkle hper hinj hE hFF
  have hGper : Periodic
      (fun j => rhoFun (norm (vv j)) * azimInFan (vv j, vv (j + 1)) E) s.k := by
    intro j
    show rhoFun (norm (vv (j + s.k))) * azimInFan (vv (j + s.k), vv (j + s.k + 1)) E
      = rhoFun (norm (vv j)) * azimInFan (vv j, vv (j + 1)) E
    rw [hper j, Nat.add_right_comm j s.k 1, hper (j + 1)]
  have hL : setSum {i | i < s.k}
      (fun i => rhoFun (norm (vv (i + p % s.k))) *
        interiorAngle1 0 FF ((rhoNode1 FF)^[i] u))
      = ∑ i ∈ Finset.range s.k,
          (fun j => rhoFun (norm (vv j)) * azimInFan (vv j, vv (j + 1)) E)
            (i + p % s.k) := by
    rw [setSum_Iio_p35]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [horbit i, hAng]
  have hR : setSum FF (fun e => rhoFun (norm e.1) * azimInFan e E)
      = ∑ i ∈ Finset.range s.k,
          (fun j => rhoFun (norm (vv j)) * azimInFan (vv j, vv (j + 1)) E) i := by
    rw [← hFF, setSum_FF_p35 vv (fun e => rhoFun (norm e.1) * azimInFan e E) s.k hk0 hper hinj]
  rw [hL, hR]
  exact sum_shift_p35 _ s.k (p % s.k) hk0 hGper
  -- DISCHARGES (lkgrqui-mid-w2 2026-10-28): source 8089-8202; per-face azimuth
  -- split of the vertex sum — vvOrbit_p35 (replacing VV_SUC_EQ_RHO_NODE_PRIME)
  -- + the cyclic-fan interiorAngle1 = azimInFan identity (vvInangleEq_p35, the
  -- two-point-neighbour specialization of CONVEX_LOFA_IMP_INANGLE_EQ_AZIM)
  -- + the setSum re-index (setSum_Iio_p35 / setSum_FF_p35 / sum_shift_p35).

/-- HOL `V_SLICE_EQ_NUMSEG` (QKNVMLB.hl:8202). -/
theorem V_SLICE_EQ_NUMSEG_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' : ℝ)
    (mkj : Prop) (k k' : ℕ) (u : V3) (FF : Set (V3 × V3)) (vv : ℕ → V3)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hk : s.k = k) (hk' : s'.k = k') (hp : vv (p % k) = u)
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) :
    {i | i < k ∧ (rhoNode1 FF)^[i] u ∈ Set.range (fun j => vv (j % k' + p % k))} =
      {i | i < k'} := by

  have hk0 : 0 < k := by have := hscs.2.1; omega
  have hBB : BBsV39 s vv := hMM.1.1.1
  have hge := SCS_K_PRIME_LE_GE_p35 s p q d' mkj hscs hdiag s' hs'.symm
  have hk'0 : 0 < k' := by have := hge.1; rw [hk'] at this; omega
  have hk'k : k' < k := by rw [← hk', ← hk]; exact hge.2.2
  have hper : Periodic vv k := by rw [← hk]; exact hBB.2.1
  have hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j := by
    intro i j hi hj hne he
    have i' : i < s.k := by rw [hk]; exact hi
    have j' : j < s.k := by rw [hk]; exact hj
    exact vvInjAux_p35 s vv hscs hBB i j i' j' hne he
  have horbit := vvOrbit_p35 hk0 hper hinj hFF u (p % k) hp
  ext i
  simp only [Set.mem_setOf_eq, Set.mem_Iio, Set.mem_range]
  constructor
  · rintro ⟨hik, j, hj⟩
    rw [horbit i] at hj
    have hmodEq : (j % k' + p % k) % k = (i + p % k) % k :=
      vvModEq_p35 hk0 hper hinj hj
    have h1 : j % k' % k = i % k := modAddCancel_p35 (c := p % k) hmodEq
    have hjk : j % k' < k' := Nat.mod_lt j hk'0
    have hjk2 : j % k' < k := lt_of_lt_of_le hjk (Nat.le_of_lt hk'k)
    rw [Nat.mod_eq_of_lt hjk2, Nat.mod_eq_of_lt hik] at h1
    omega
  · intro hik
    refine ⟨lt_of_lt_of_le hik (Nat.le_of_lt hk'k), i, ?_⟩
    rw [horbit i, Nat.mod_eq_of_lt hik]
  -- DISCHARGES (lkgrqui-mid-w2 2026-10-28): source 8202-8319; the slice's
  -- vertex orbit is exactly the k'-window — vvOrbit_p35 + SCS_K_PRIME_LE_GE
  -- (3 ≤ k' < k) + residue arithmetic (i ≡ j % k' mod k, both < k ⇒ i = j % k').

/-- Sandbox helper: the slice condition is swap-symmetric (the mkj flags
agree by SCS_J_DIAG_EQ_p35, the numeric conjuncts reorder trivially). -/
private theorem slice_sym_aux_p35 (s s' s'' : ScsV39) (p q : ℕ) (hscs : isScsV39 s)
    (hdiag : scsDiag s.k p q) (hsl : isScsSliceV39 s s' s'' p q) :
    isScsSliceV39 s s'' s' q p := by
  have hscs0 := hscs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsym, -, -, -, -, -, -, -, -⟩ := hscs
  have hsyml : s.bm q p = s.bm p q := (hsym q p).2.2.1
  have hsl0 := hsl
  simp only [isScsSliceV39] at hsl ⊢
  obtain ⟨hpair, hd1, hd2, hd3, hbm, hk4, hear⟩ := hsl
  simp only [scsSliceV39, Prod.mk.injEq] at hpair
  obtain ⟨he1, he2⟩ := hpair
  have hj := SCS_J_DIAG_EQ_p35 s s' s'' p q s'.d s''.d (s'.J 0 (s'.k - 1)) he1 he2
    hscs0 hdiag hsl0
  rw [← hj]
  refine ⟨?_, hd2, hd1, (by linarith : s.d ≤ s''.d + s'.d),
    (by rw [hsyml]; exact hbm), (by rw [hsyml]; exact hk4),
    fun hm => Or.symm (hear hm)⟩
  rw [Prod.mk.injEq]
  exact ⟨he2, he1⟩

/-- HOL `SCS_SLICE_SYM` (QKNVMLB.hl:8319). -/
theorem SCS_SLICE_SYM_p35 (s s' s'' : ScsV39) (p q : ℕ) (hscs : isScsV39 s)
    (hdiag : scsDiag s.k p q) :
    isScsSliceV39 s s' s'' p q ↔ isScsSliceV39 s s'' s' q p := by
  constructor
  · exact slice_sym_aux_p35 s s' s'' p q hscs hdiag
  · intro hsl
    exact slice_sym_aux_p35 s s'' s' q p hscs
      ⟨fun e => hdiag.1 e.symm, fun e => hdiag.2.2 e.symm, fun e => hdiag.2.1 e.symm⟩ hsl

/-! ## Small sum/numseg bank (source order: 8422-8445) -/

/-- HOL `SUM_NUMSEG2` (QKNVMLB.hl:8422). -/
theorem SUM_NUMSEG2_p35 (t : ℕ → ℝ) :
    ∑ i ∈ Finset.range 3, t i = t 0 + t 1 + t 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  simp

/-- HOL `NUMSEG_2` (QKNVMLB.hl:8428). -/
theorem NUMSEG_2_p35 : {i : ℕ | i < 3} = {0, 1, 2} := by
  ext i
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- HOL `SUM_NUMSEG3` (QKNVMLB.hl:8433). -/
theorem SUM_NUMSEG3_p35 (t : ℕ → ℝ) :
    ∑ i ∈ Finset.range 4, t i = t 0 + t 1 + t 2 + t 3 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ]
  simp

/-- `Kepler.Geom.wedge` membership unpacked (flyspeck.ml:3714): off the
axis plane, with the azimuth sandwiched strictly inside the dart angle. -/
theorem wedgeMem_p35 {v0 v1 w1 w2 y : V3} (hy : y ∈ Kepler.Geom.wedge v0 v1 w1 w2) :
    ¬ Collinear3 v0 v1 y ∧ 0 < azim v0 v1 w1 y ∧ azim v0 v1 w1 y < azim v0 v1 w1 w2 :=
  hy

/-- Strict affine combination over the two-point target set lands in the
open cone `aff_gt {v0} {v1, v2}` (1-2 membership brick for the z=v / z=w
halves; `Affsign.of_triple` already carries the finite-sum witness). -/
theorem affGt_two_mem_p35 {v0 v1 v2 y : V3} {c1 c2 : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hsum : c1 + c2 = 1)
    (hy : y = (1 - c1 - c2) • v0 + c1 • v1 + c2 • v2)
    (hv01 : v0 ≠ v1) (hv02 : v0 ≠ v2) (hv12 : v1 ≠ v2) :
    y ∈ affGt {v0} {v1, v2} :=
  Affsign.of_triple c1 c2 hc1 hc2 hy hv01 hv02 hv12

/-- Two-neighbour `wedge_in_fan_gt` expansion (the orbit-free core of HOL
`WEDGE_IN_FAN_LOFA_DETER`, local_lemmas1.hl:2422): at a dart whose tail has
exactly the two neighbours `{a, b}`, the fan wedge is the open geometric
wedge over the dart and the azimuth-cycle successor `b`. The identification
of `a` with `rho_node1`/`b` with `ivs_rho_node1` is the orbit content left
to the W2 wave. -/
theorem wedgeInFanGt_two_p35 {d : V3 × V3} {E : Set (Set V3)} {a b : V3}
    (hEE : EE_p3 d.1 E = insert a {b}) (hab : a ≠ b) (hd : d.2 = a) :
    wedgeInFanGt_p3 d E = Kepler.Geom.wedge 0 d.1 d.2 b := by
  have hncard : 1 < (EE_p3 d.1 E).ncard := by
    rw [hEE, Set.ncard_insert_of_notMem (show a ∉ ({b} : Set V3) from by
      intro hc; exact hab hc)]
    simp
  have hW : EE_p3 d.1 E = {b, a} := by
    rw [hEE]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [wedgeInFanGt_p3, if_pos hncard, hd,
    wedgeAzimCycle2_p35 (v := 0) (w := d.1) (a := b) (p := a) (Ne.symm hab) hW]

/-! ## Local-fan orbit kit, wave W2 (ejrcfjd-w2-w3)

The orbit facts that HOL draws from its HYP-layer node bijection
(`Wrgcvdr_cizmrrh.BIJ_BETWEEN_FF_AND_V`, unreachable from the LA35 import
face) are rebuilt here directly on the `Fan.hypermapOfFan` surface
(`Fan.lean:1169`): the dart set is `Fan.dart1OfFan V E` (the true darts), the
three maps act as the restricted `eFanPair`/`nFanPair`/`fFanPair`, and
`LocalFan`'s `Dih2k` component carries the `edge ∘ node ∘ face = id`
coherence plus the two involutions.
Surface-deviation note (tracked by the lane DELIVERY): `LocalFan` as
encoded does not force the graph to be 2-regular on all of `V` (an
isolated vertex is invisible to `Fan.dart1OfFan`), so the per-vertex facts
carry the explicit two-neighbour hypothesis `hEE2`; folding it into
`LocalFan` is the HOL-faithful residual (W3a). -/

/-- The dart set of `Fan.hypermapOfFan x V E hfan` coerces to `Fan.dart1OfFan V E`
(the AzimBridge `dartsLA1` technique; AzimBridge itself is off the LA35
import face, so the one-line derivation is repeated here). -/
theorem hypermapOfFan_darts_p35 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN x V E) :
    ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan x V E hfan)) : Set (V3 × V3)) = Fan.dart1OfFan V E :=
  (Fan.finite_dart1_fan hfan).coe_toFinset

/-- `Fan.hypermapOfFan`'s edge map is the restricted dart swap. -/
private theorem hypermapOfFan_edge_apply_p35 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN x V E) (d : V3 × V3) :
    (@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan x V E hfan)) d =
      if d ∈ Fan.dart1OfFan V E then (d.2, d.1) else d := by
  unfold Fan.hypermapOfFan Fan.extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Kepler.Text.Fan.res
  rw [(Fan.finite_dart1_fan hfan).coe_toFinset]
  by_cases hd : d ∈ Fan.dart1OfFan V E
  · rw [if_pos hd, if_pos hd]
    rfl
  · rw [if_neg hd, if_neg hd]

/-- `Fan.hypermapOfFan`'s node map is the restricted `nFanPair`. -/
theorem hypermapOfFan_node_apply_p35 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN x V E) (d : V3 × V3) :
    (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan x V E hfan)) d =
      if d ∈ Fan.dart1OfFan V E then (d.1, Fan.sigmaFan x V E d.1 d.2) else d := by
  unfold Fan.hypermapOfFan Fan.extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Kepler.Text.Fan.res
  rw [(Fan.finite_dart1_fan hfan).coe_toFinset]
  by_cases hd : d ∈ Fan.dart1OfFan V E
  · rw [if_pos hd, if_pos hd]
    rfl
  · rw [if_neg hd, if_neg hd]

/-- `Fan.hypermapOfFan`'s face map is the restricted `fFanPair`. -/
theorem hypermapOfFan_face_apply_p35 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN x V E) (d : V3 × V3) :
    (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan x V E hfan)) d =
      if d ∈ Fan.dart1OfFan V E then (d.2, Fan.inverseSigmaFan x V E d.2 d.1) else d := by
  unfold Fan.hypermapOfFan Fan.extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Kepler.Text.Fan.res
  rw [(Fan.finite_dart1_fan hfan).coe_toFinset]
  by_cases hd : d ∈ Fan.dart1OfFan V E
  · rw [if_pos hd, if_pos hd]
    rfl
  · rw [if_neg hd, if_neg hd]

/-- A two-element set read off `Set.ncard = 2`: any element admits a
distinct partner that exhausts the set. -/
theorem exists_other_p35 {b : V3} {S : Set V3} (hfin : S.Finite)
    (h2 : S.ncard = 2) (hb : b ∈ S) :
    ∃ c : V3, c ∈ S ∧ c ≠ b ∧ S = {b, c} := by
  have hc : ∃ c ∈ S, c ≠ b := by
    by_contra hall
    push_neg at hall
    rw [Set.eq_singleton_iff_unique_mem.mpr ⟨hb, hall⟩, Set.ncard_singleton] at h2
    exact absurd h2 (by decide)
  obtain ⟨c, hcm, hcb⟩ := hc
  refine ⟨c, hcm, hcb, ?_⟩
  ext z
  have hex : ∀ z ∈ S, z = b ∨ z = c := by
    intro z hz
    by_contra hp
    push_neg at hp
    have hSf2 : (hfin.toFinset : Finset V3).card = 2 := by
      have h1 := Set.ncard_coe_finset hfin.toFinset
      rw [hfin.coe_toFinset, h2] at h1
      exact h1.symm
    have hsub3 : ({b, c, z} : Set V3) ⊆ ↑hfin.toFinset := by
      intro w hw
      rw [show ({b, c, z} : Set V3) = insert b (insert c {z}) from rfl] at hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | hw
      · exact hfin.mem_toFinset.mpr hb
      · exact hfin.mem_toFinset.mpr hcm
      · rw [hw]
        exact hfin.mem_toFinset.mpr hz
    have hfin3 : (({b, c, z} : Set V3)).Finite :=
      Set.Finite.insert b (Set.Finite.insert c (Set.finite_singleton z))
    have hcard3 : ({b, c, z} : Set V3).ncard = 3 := by
      rw [show ({b, c, z} : Set V3) = insert b (insert c {z}) from rfl,
        Set.ncard_insert_of_notMem (by
          intro hh
          simp at hh
          rcases hh with h | h
          · exact hcb h.symm
          · exact hp.1 h.symm),
        Set.ncard_insert_of_notMem (by
          intro hh
          simp at hh
          exact hp.2 hh.symm),
        Set.ncard_singleton]
    have hle : ({b, c, z} : Set V3).ncard ≤ ((↑hfin.toFinset : Set V3)).ncard :=
      Set.ncard_le_ncard hsub3 hfin.toFinset.finite_toSet
    rw [hfin.coe_toFinset, h2] at hle
    rw [hcard3] at hle
    exact absurd hle (by decide)
  constructor
  · intro hz
    rcases hex z hz with h | h <;> simp [h]
  · intro hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · exact h ▸ hb
    · exact h ▸ hcm

/-- On a two-neighbour vertex the fan successor swaps the two neighbours
(`Fan.sigmaFan` localized to a two-point neighbour set). -/
theorem sigmaFan_two_p35 {x : V3} {V : Set V3} {E : Set (Set V3)}
    {v b c : V3} (hVE : ⋃₀ E ⊆ V) (hEE : EE_p3 v E = {b, c}) (hab : b ≠ c) :
    Fan.sigmaFan x V E v b = c ∧ Fan.sigmaFan x V E v c = b := by
  have hsoe : Fan.setOfEdge v V E = {b, c} := by
    ext z
    simp only [Fan.setOfEdge, Set.mem_setOf_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro hz
      have hzE : ({v, z} : Set V3) ∈ E := hz.1
      have hzEE : z ∈ EE_p3 v E := by
        show ({v, z} : Set V3) ∈ E
        exact hzE
      rw [hEE] at hzEE
      rcases Set.mem_insert_iff.mp hzEE with h | h
      · simp [h]
      · simp only [Set.mem_singleton_iff] at h
        simp [h]
    · intro hz
      rcases hz with rfl | rfl
      · exact ⟨(show ({v, z} : Set V3) ∈ E by
          have := (show z ∈ EE_p3 v E by rw [hEE]; simp)
          exact this),
          hVE (Set.mem_sUnion_of_mem
            ((by simp : z ∈ ({v, z} : Set V3)))
            (show ({v, z} : Set V3) ∈ E by
              have := (show z ∈ EE_p3 v E by rw [hEE]; simp)
              exact this))⟩
      · exact ⟨(show ({v, z} : Set V3) ∈ E by
          have := (show z ∈ EE_p3 v E by rw [hEE]; simp)
          exact this),
          hVE (Set.mem_sUnion_of_mem
            (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl))
            (show ({v, z} : Set V3) ∈ E by
              have := (show z ∈ EE_p3 v E by rw [hEE]; simp)
              exact this))⟩
  have hbc' : ¬(c = b) := Ne.symm hab
  constructor
  · unfold Fan.sigmaFan
    rw [hsoe]
    have hnb : ¬(({b, c} : Set V3) = {b}) := by
      intro h
      have hcb' : c ∈ ({b} : Set V3) := by rw [← h]; simp
      exact hbc' (Set.mem_singleton_iff.mp hcb')
    rw [if_neg hnb]
    have hwit : c ∈ ({b, c} : Set V3) ∧ c ≠ b ∧
        ∀ w1 ∈ ({b, c} : Set V3), w1 ≠ b → azim x v b c ≤ azim x v b w1 := by
      refine ⟨by simp, Ne.symm hab, ?_⟩
      intro w1 hw1 hw1ne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1
      rcases hw1 with rfl | rfl
      · exact absurd rfl hw1ne
      · exact le_refl _
    refine epsFixed_p35 hwit ?_
    · intro y hy
      obtain ⟨hy1, hy2, -⟩ := hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy1 hy2
      rcases hy1 with h | h
      · exact absurd h hy2
      · exact h
  · unfold Fan.sigmaFan
    rw [hsoe]
    have hnc : ¬(({b, c} : Set V3) = {c}) := by
      intro h
      have hb' : b ∈ ({c} : Set V3) := by rw [← h]; simp
      exact hab (Set.mem_singleton_iff.mp hb')
    rw [if_neg hnc]
    have hwit : b ∈ ({b, c} : Set V3) ∧ b ≠ c ∧
        ∀ w1 ∈ ({b, c} : Set V3), w1 ≠ c → azim x v c b ≤ azim x v c w1 := by
      refine ⟨by simp, hab, ?_⟩
      intro w1 hw1 hw1ne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1
      rcases hw1 with rfl | rfl
      · exact le_refl _
      · exact absurd rfl hw1ne
    refine epsFixed_p35 hwit ?_
    · intro y hy
      obtain ⟨hy1, hy2, -⟩ := hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy1 hy2
      rcases hy1 with h | h
      · exact h
      · exact absurd h hy2

/-- Neighbour-set finiteness from `⋃₀ E ⊆ V` and `V.Finite`. -/
theorem eeFiniteOfSubVDart_p35 {V : Set V3} {E : Set (Set V3)} {v : V3}
    (hVE : ⋃₀ E ⊆ V) (hV : V.Finite) : (EE_p3 v E).Finite := by
  have hsub : EE_p3 v E ⊆ V := by
    intro z hz
    exact hVE (Set.mem_sUnion_of_mem
      (Set.mem_insert_of_mem v (Set.mem_singleton_iff.mpr rfl)) hz)
  exact hV.subset hsub

/-- **Orbit-kit core**: under `LocalFan` + the two-neighbour condition,
every vertex is the first coordinate of exactly one face dart, and the
face orbit is closed under `faceMap.symm`. -/
theorem lfUniqueFirst_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v : V3}
    (hfan : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) :
    (∃ X : V3 × V3, X ∈ FF ∧ X.1 = v ∧ ∀ y ∈ FF, y.1 = v → y = X) ∧
      (∀ d ∈ FF,
        (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
              (Fan.hypermapOfFan 0 V E hfan.1)).symm d ∈ FF) := by
  obtain ⟨hF, x, hx, hFF, hdih, -⟩ := hfan
  obtain ⟨hcard, horb, hof, hoe, hon⟩ := hdih
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  set H := Fan.hypermapOfFan 0 V E hF with hHdef
  -- edge involution (from `HasOrders edgeMap 2`)
  have hoe2 : H.edgeMap ^ 2 = 1 := hoe.2
  have heinv : ∀ d : V3 × V3, H.edgeMap.symm d = H.edgeMap d := by
    intro d
    have h2 := congrArg (fun g : Equiv.Perm (V3 × V3) => g d) hoe2
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h2
    calc H.edgeMap.symm d = H.edgeMap.symm (H.edgeMap (H.edgeMap d)) := by rw [h2]
      _ = H.edgeMap d := Equiv.symm_apply_apply H.edgeMap (H.edgeMap d)
  -- coherence: n ∘ f = e
  have hnf : ∀ d : V3 × V3, H.nodeMap (H.faceMap d) = H.edgeMap d := by
    intro d
    have h1 := congrArg (fun g : Equiv.Perm (V3 × V3) => g d) H.comp_eq_one
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h1
    have h2 := congrArg H.edgeMap.symm h1
    rw [Equiv.symm_apply_apply] at h2
    rw [h2, heinv]
  -- dart layer
  have hcoe : (↑H.darts : Set (V3 × V3)) = Fan.dart1OfFan V E := hypermapOfFan_darts_p35 hF
  have hFFsub : FF ⊆ Fan.dart1OfFan V E := by
    rw [hFF, ← hcoe]
    exact orbitMap_subset_of_permutesOn H.faceMap_permutes hx
  have hdarts_eq : Fan.dart1OfFan V E = FF ∪ H.nodeMap '' FF := by
    have h1 := horb x hx
    rw [← hFF] at h1
    rw [← hcoe, ← h1]
  -- disjointness of the face orbit and its node image (finite counting)
  have hVE : (⋃₀ E) ⊆ V := hF.1
  have hfinD1 : (Fan.dart1OfFan V E).Finite := by
    have hsub : Fan.dart1OfFan V E ⊆ V ×ˢ V := by
      intro d hd
      simp only [Fan.dart1OfFan, Set.mem_setOf_eq] at hd
      exact ⟨hVE (Set.mem_sUnion_of_mem
          (Set.mem_insert_iff.mpr (Or.inl rfl)) hd),
        hVE (Set.mem_sUnion_of_mem
          (Set.mem_insert_of_mem _ (Set.mem_singleton d.2)) hd)⟩
    exact (hF.2.2.1.1.prod hF.2.2.1.1).subset hsub
  have hfinFF : FF.Finite := hfinD1.subset hFFsub
  have hfinEE : (EE_p3 v E).Finite :=
    eeFiniteOfSubVDart_p35 hVE hF.2.2.1.1
  have hdisj : Disjoint FF (H.nodeMap '' FF) := by
    rw [Set.disjoint_iff]
    have hfinI : (H.nodeMap '' FF).Finite :=
      hfinD1.subset (by
        rintro y ⟨z, hz, rfl⟩
        rw [← hcoe]
        have hz2 : z ∈ Fan.dart1OfFan V E := hFFsub hz
        rw [← hypermapOfFan_darts_p35 hF] at hz2
        exact Finset.mem_coe.mpr (H.nodeMap_permutes.apply_mem (Finset.mem_coe.mp hz2)))
    have hIinj : Set.InjOn (⇑H.nodeMap) FF :=
      fun a _ b _ hab => H.nodeMap.injective hab
    have hfinI' : (H.nodeMap '' FF).ncard = FF.ncard := hIinj.ncard_image
    have hcard1 : (↑H.darts : Set (V3 × V3)).ncard = H.darts.card :=
      Set.ncard_coe_finset _
    rintro a haFII
    have hne : ¬ Disjoint FF (H.nodeMap '' FF) := by
      intro hc
      rw [Set.disjoint_iff] at hc
      exact hc haFII
    have hlt := Set.ncard_union_lt hfinFF hfinI hne
    rw [← hdarts_eq] at hlt
    rw [hfinI'] at hlt
    rw [← hcoe, hcard1, hcard] at hlt
    rw [two_mul] at hlt
    exact lt_irrefl _ hlt
  -- node preserves the first coordinate on darts
  have hfirst_node : ∀ d ∈ Fan.dart1OfFan V E, (H.nodeMap d).1 = d.1 := by
    intro d hd
    rw [hypermapOfFan_node_apply_p35 hF d, if_pos hd]
  -- one neighbour b of v, hence one true dart (v, b)
  have h2v : (EE_p3 v E).ncard = 2 := hEE2 v hv
  obtain ⟨b, hb⟩ : ∃ b, b ∈ EE_p3 v E := by
    by_contra hz
    push_neg at hz
    rw [Set.eq_empty_of_forall_notMem hz, Set.ncard_empty] at h2v
    exact absurd h2v (by decide)
  have hdb : ({v, b} : Set V3) ∈ E := by show ({v, b} : Set V3) ∈ E; exact hb
  -- locate one face dart over v
  have hfound : ∃ d ∈ FF, d.1 = v := by
    have m1 : (v, b) ∈ Fan.dart1OfFan V E := hdb
    rw [hdarts_eq] at m1
    rcases m1 with m1 | m1
    · exact ⟨(v, b), m1, rfl⟩
    · obtain ⟨d, hdFF, hdE⟩ := m1
      have hdd : d.1 = v := by
        have hcc := congrArg Prod.fst hdE
        rw [hfirst_node d (hFFsub hdFF)] at hcc
        exact hcc
      exact ⟨d, hdFF, hdd⟩
  obtain ⟨X, hXFF, hX1⟩ := hfound
  -- the other dart over v is not in FF
  have hxb : X.2 ∈ EE_p3 v E := by
    show ({v, X.2} : Set V3) ∈ E
    rw [← hX1]
    exact hFFsub hXFF
  obtain ⟨c', hcm', hcb', hEEf'⟩ := exists_other_p35 hfinEE h2v hxb
  have hDC2 : ({v, c'} : Set V3) ∈ E := by
    show ({v, c'} : Set V3) ∈ E
    have := (show c' ∈ EE_p3 v E by rw [hEEf']; simp)
    exact this
  have hDC2m : (v, c') ∈ Fan.dart1OfFan V E := hDC2
  obtain ⟨-, hsig2⟩ := sigmaFan_two_p35 (x := 0) hVE hEEf' (Ne.symm hcb')
  have hnbD : (v, c') ∉ FF := by
    intro hmem
    have hmem2 : X ∈ H.nodeMap '' FF :=
      ⟨(v, c'), hmem, by
        rw [hypermapOfFan_node_apply_p35 hF (v, c'), if_pos hDC2m,
          (sigmaFan_two_p35 hVE hEEf' (Ne.symm hcb')).2]
        exact Prod.ext hX1.symm rfl⟩
    exact Set.disjoint_left.mp hdisj hXFF hmem2
  refine ⟨⟨X, hXFF, hX1, ?_⟩, ?_⟩
  · intro y hy hyv
    by_contra hne
    have hyb : y.2 ≠ X.2 := fun hcc => hne (Prod.ext (hyv.trans hX1.symm) hcc)
    have hd : ({y.1, y.2} : Set V3) ∈ E := hFFsub hy
    rw [hyv] at hd
    have hyc : y.2 ∈ EE_p3 v E := by
      show ({v, y.2} : Set V3) ∈ E
      exact hd
    rw [hEEf'] at hyc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyc
    rcases hyc with hz | hz
    · exact hyb hz
    · rw [show y = ⟨v, c'⟩ from Prod.ext hyv hz] at hy
      exact hnbD hy
  · intro d hd
    rw [hFF] at hd ⊢
    obtain ⟨m, hm⟩ := hd
    have h1 : d = H.faceMap (H.faceMap.symm d) :=
      (Equiv.apply_symm_apply H.faceMap d).symm
    obtain ⟨k, hk⟩ := H.faceMap_permutes.exists_pow_apply_eq h1
    refine ⟨k + m, ?_⟩
    rw [hk, pow_add, Equiv.Perm.mul_apply, hm]

/-- **Orbit-kit master**: under `LocalFan` + the two-neighbour condition,
the epsilon-defined `rho_node1`/`ivs_rho_node1` are realized by the face
orbit at every vertex (the per-vertex form of HOL `LOCAL_FAN_RHO_NODE_PROS`,
`LOCAL_FAN_IVS_IN_V`, `LOCAL_FAN_RHO_NODE_IVS`, `LOFA_IMP_EE_TWO_ELMS`). -/
theorem lfVertKit_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v : V3} (hfan : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) :
    (v, rhoNode1 FF v) ∈ FF ∧
      (ivsRhoNode1 FF v, v) ∈ FF ∧
      rhoNode1 FF (ivsRhoNode1 FF v) = v ∧
      ivsRhoNode1 FF v ∈ V ∧
      EE_p3 v E = {rhoNode1 FF v, ivsRhoNode1 FF v} ∧
      rhoNode1 FF v ≠ ivsRhoNode1 FF v := by
  have hfan0 := hfan
  obtain ⟨hF, x, hx, hFF, hdih, -⟩ := hfan
  obtain ⟨hcard, horb, hof, hoe, hon⟩ := hdih
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  set H := Fan.hypermapOfFan 0 V E hF with hHdef
  have hVE : (⋃₀ E) ⊆ V := hF.1
  -- coherence pieces
  have hoe2 : H.edgeMap ^ 2 = 1 := hoe.2
  have heinv : ∀ d : V3 × V3, H.edgeMap.symm d = H.edgeMap d := by
    intro d
    have h2 := congrArg (fun g : Equiv.Perm (V3 × V3) => g d) hoe2
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h2
    calc H.edgeMap.symm d = H.edgeMap.symm (H.edgeMap (H.edgeMap d)) := by rw [h2]
      _ = H.edgeMap d := Equiv.symm_apply_apply H.edgeMap (H.edgeMap d)
  have hnf : ∀ d : V3 × V3, H.nodeMap (H.faceMap d) = H.edgeMap d := by
    intro d
    have h1 := congrArg (fun g : Equiv.Perm (V3 × V3) => g d) H.comp_eq_one
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h1
    have h2 := congrArg H.edgeMap.symm h1
    rw [Equiv.symm_apply_apply] at h2
    rw [h2, heinv]
  have hen : ∀ d : V3 × V3, H.edgeMap (H.nodeMap d) = H.faceMap.symm d := by
    intro d
    have h2 := congrArg (fun g : Equiv.Perm (V3 × V3) => g d) H.edgeMap_mul_nodeMap
    rw [Equiv.Perm.mul_apply] at h2
    exact h2
  -- the unique first-coordinate face dart X over v
  have hlf := lfUniqueFirst_p35 hfan0 hEE2 hv
  obtain ⟨X, hXFF, hX1, hXuniq⟩ := hlf.1
  have hfsymm := hlf.2
  have hcoe : (↑H.darts : Set (V3 × V3)) = Fan.dart1OfFan V E := hypermapOfFan_darts_p35 hF
  have hFFsub : FF ⊆ Fan.dart1OfFan V E := by
    rw [hFF, ← hcoe]
    exact orbitMap_subset_of_permutesOn H.faceMap_permutes hx
  have hdarts_eq : Fan.dart1OfFan V E = FF ∪ H.nodeMap '' FF := by
    have h1 := horb x hx
    rw [← hFF] at h1
    rw [← hcoe, ← h1]
  have hfirst_node : ∀ d ∈ Fan.dart1OfFan V E, (H.nodeMap d).1 = d.1 := by
    intro d hd
    rw [hypermapOfFan_node_apply_p35 hF d, if_pos hd]
  -- node image of the face orbit over v is the single dart (v, sigma_v X.2)
  have hI_at_v : ∀ w ∈ H.nodeMap '' FF, w.1 = v → w = H.nodeMap X := by
    intro w hw hwv
    obtain ⟨d, hdFF, hdw⟩ := hw
    have hdd : d.1 = v := by
      have hcc := congrArg Prod.fst hdw
      rw [hfirst_node d (hFFsub hdFF)] at hcc
      exact hcc.trans hwv
    rw [← hdw, hXuniq d hdFF hdd]
  -- the two neighbours of v around X
  have hxb : X.2 ∈ EE_p3 v E := by
    show ({v, X.2} : Set V3) ∈ E
    rw [← hX1]
    exact hFFsub hXFF
  have hfinEE : (EE_p3 v E).Finite :=
    eeFiniteOfSubVDart_p35 hVE hF.2.2.1.1
  obtain ⟨c', hcm', hcb', hEEf'⟩ := exists_other_p35 hfinEE (hEE2 v hv) hxb
  have hDC2 : ({v, c'} : Set V3) ∈ E := by
    show ({v, c'} : Set V3) ∈ E
    have := (show c' ∈ EE_p3 v E by rw [hEEf']; simp)
    exact this
  have hDC2' : (v, c') ∈ Fan.dart1OfFan V E := hDC2
  obtain ⟨hsig, -⟩ := sigmaFan_two_p35 (x := 0) hVE hEEf' (Ne.symm hcb')
  have hnx : H.nodeMap X = (v, c') := by
    rw [hypermapOfFan_node_apply_p35 hF X, if_pos (hFFsub hXFF), hX1]
    exact congrArg (fun w => ((v : V3), w)) hsig
  -- the partner dart Z = (c', v) lies in FF via faceMap.symm
  have hZmem : H.faceMap.symm X ∈ FF := hfsymm X hXFF
  have hZeq : H.faceMap.symm X = (c', v) := by
    rw [← hen X, hnx, hypermapOfFan_edge_apply_p35 hF (v, c'), if_pos hDC2']
  have hZmem' : (c', v) ∈ FF := by rw [← hZeq]; exact hZmem
  -- second-coordinate uniqueness (via the node image at v)
  have hZuniq : ∀ y ∈ FF, y.2 = v → y = H.faceMap.symm X := by
    intro y hy hy2v
    have hfy : H.faceMap y ∈ FF := by
      rw [hFF] at hy ⊢
      obtain ⟨m, hm⟩ := hy
      exact ⟨m + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hm]⟩
    have he_y : H.edgeMap y = (v, y.1) := by
      rw [hypermapOfFan_edge_apply_p35 hF y, if_pos (hFFsub hy), hy2v]
    have hmemI : (v, y.1) ∈ H.nodeMap '' FF :=
      ⟨H.faceMap y, hfy, by rw [hnf y, he_y]⟩
    have h1 := hI_at_v _ hmemI rfl
    have hyc := congrArg Prod.snd h1
    rw [hnx] at hyc
    rw [hZeq]
    exact Prod.ext hyc hy2v
  -- the epsilons are realized
  have hXeq : X = (v, X.2) := Prod.ext hX1 rfl
  have hrhoX : rhoNode1 FF v = X.2 := by
    rw [rhoNode1]
    refine epsFixed_p35 (by rw [show (v, X.2) = X from hXeq.symm]; exact hXFF) ?_
    intro y hy
    exact congrArg Prod.snd (hXuniq (v, y) hy rfl)
  have hivs : ivsRhoNode1 FF v = c' := by
    rw [ivsRhoNode1]
    refine epsFixed_p35 hZmem' ?_
    intro y hy
    have hyn := hZuniq (y, v) hy rfl
    rw [hZeq] at hyn
    exact congrArg Prod.fst hyn
  -- the six outputs
  have hP1 : (v, rhoNode1 FF v) ∈ FF := by rw [hrhoX]; exact hXeq ▸ hXFF
  have hP2 : (ivsRhoNode1 FF v, v) ∈ FF := by rw [hivs]; exact hZmem'
  have hP4 : ivsRhoNode1 FF v ∈ V := by
    rw [hivs]
    exact hVE (Set.mem_sUnion_of_mem
      (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)) hDC2)
  have hP3 : rhoNode1 FF (ivsRhoNode1 FF v) = v := by
    rw [hivs]
    have hc'V : c' ∈ V := hVE (Set.mem_sUnion_of_mem
      (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)) hDC2)
    have hlf := lfUniqueFirst_p35 hfan0 hEE2 hc'V
    obtain ⟨Y, hYFF, hY1, hYuniq⟩ := hlf.1
    rw [rhoNode1]
    refine epsFixed_p35 hZmem' ?_
    intro w hw
    have hw1 := congrArg Prod.snd (hYuniq (c', w) hw rfl)
    have hw2 := congrArg Prod.snd (hYuniq (c', v) hZmem' rfl)
    exact hw1.trans hw2.symm
  have hP5 : EE_p3 v E = {rhoNode1 FF v, ivsRhoNode1 FF v} := by
    have hivs' : c' = ivsRhoNode1 FF v := hivs.symm
    ext w
    simp only [EE_p3, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hw
      have hdart : (v, w) ∈ Fan.dart1OfFan V E := by
        show ({v, w} : Set V3) ∈ E
        exact hw
      rw [hdarts_eq] at hdart
      rcases hdart with hd | hd
      · exact Or.inl (by rw [hrhoX]; exact congrArg Prod.snd (hXuniq (v, w) hd rfl))
      · have h1 := hI_at_v _ hd rfl
        have hwc := congrArg Prod.snd h1
        rw [hnx] at hwc
        exact Or.inr (hwc.trans hivs')
    · intro hw
      rcases hw with h | h
      · show ({v, w} : Set V3) ∈ E
        rw [h]
        show ({v, rhoNode1 FF v} : Set V3) ∈ E
        exact hFFsub hP1
      · show ({v, w} : Set V3) ∈ E
        rw [h, ← hivs']
        exact hDC2
  have hP6 : rhoNode1 FF v ≠ ivsRhoNode1 FF v := by
    intro hEq
    have h2v : (EE_p3 v E).ncard = 2 := hEE2 v hv
    rw [hP5, hEq] at h2v
    rw [Set.insert_eq_of_mem (Set.mem_singleton_iff.mpr rfl)] at h2v
    rw [Set.ncard_singleton] at h2v
    exact absurd h2v (by decide)
  exact ⟨hP1, hP2, hP3, hP4, hP5, hP6⟩

/-! ### Orbit-kit consumers (the per-vertex HOL orbit facts) -/

/-- The partner of `w` at the two-regular vertex `v`: on `(v, w) ∈ darts`
the neighbour set is `{w, c}` with `c ≠ w`, the partner is unique, and
`(v, c)` is a dart.  (The isolated-vertex self-pair branch of
`dartsOfHyp_p3` dies against `hEE2`.) -/
theorem dartOther_p35 {V : Set V3} {E : Set (Set V3)}
    (hVE : ⋃₀ E ⊆ V) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {v w : V3} (hd : (v, w) ∈ dartsOfHyp_p3 E V) :
    ∃ c : V3, (EE_p3 v E) = {w, c} ∧ c ≠ w ∧ (v, c) ∈ dartsOfHyp_p3 E V ∧
      ∀ z : V3, (EE_p3 v E) = {w, z} → z = c := by
  simp only [dartsOfHyp_p3, Set.mem_union, ordPairs_p3, selfPairs_p3,
    Set.mem_setOf_eq] at hd
  rcases hd with hord | hself
  · have hvV : v ∈ V := hVE (Set.mem_sUnion_of_mem
      (Set.mem_insert_iff.mpr (Or.inl rfl)) hord)
    have hwEE : w ∈ EE_p3 v E := hord
    obtain ⟨a, b, hab, hS'⟩ := Set.ncard_eq_two.mp (hEE2 v hvV)
    have hfinEE : (EE_p3 v E).Finite := by
      rw [hS']
      exact Set.Finite.insert a (Set.finite_singleton b)
    obtain ⟨c, hcm, hcb, hS⟩ := exists_other_p35 hfinEE (hEE2 v hvV) hwEE
    refine ⟨c, hS, hcb,
      Set.mem_union_left _ (by show ({v, c} : Set V3) ∈ E; exact hcm), ?_⟩
    intro z hz
    have hcz : c ∈ ({w, z} : Set V3) := by rw [← hz]; exact hcm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcz
    rcases hcz with hc | hc
    · exact absurd hc hcb
    · exact hc.symm
  · have hvV : v ∈ V := hself.2.1
    have h2v := hEE2 v hvV
    rw [hself.2.2, Set.ncard_empty] at h2v
    simp at h2v

/-- The inverse-cycle step: `ivs_azim_cycle` at a two-element neighbour set
picks the partner. -/
private theorem ivsAzimDart_p35 {V : Set V3} {E : Set (Set V3)}
    {v w c : V3} (hd : (v, w) ∈ dartsOfHyp_p3 E V) (hEE : (EE_p3 w E) = {v, c})
    (hcv : c ≠ v) : ivsAzimCycle_p3 (EE_p3 w E) 0 w v = c := by
  have hne : ¬(EE_p3 w E = ∅) := by
    intro he
    rw [hEE] at he
    have hv : v ∈ ({v, c} : Set V3) := Set.mem_insert_iff.mpr (Or.inl rfl)
    rw [he] at hv
    exact Set.notMem_empty v hv
  rw [ivsAzimCycle_p3, if_neg hne]
  refine epsFixed_p35 ⟨by rw [hEE]; exact Set.mem_insert_iff.mpr (Or.inr rfl), ?_⟩ ?_
  · exact azimCycle2_p35 (v := (0:V3)) (w := w) (a := v) (p := c) (Ne.symm hcv) hEE
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [hEE] at hy1 hy2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy1
    rcases hy1 with h | h
    · rw [h] at hy2
      rw [azimCycle2_p35 (v := (0:V3)) (w := w) (a := c) (p := v) hcv
        (pairSwap_p35 v c)] at hy2
      exact h.trans hy2.symm
    · exact h

/-- The face map on a dart: the inverse-cycle step at the head. -/
theorem ffDart_p35 {V : Set V3} {E : Set (Set V3)}
    {v w c : V3} (hd : (v, w) ∈ dartsOfHyp_p3 E V) (hEE : (EE_p3 w E) = {v, c})
    (hcv : c ≠ v) : ffOfHyp_p3 0 V E (v, w) = (w, c) := by
  rw [ffOfHyp_p3, if_pos hd, ivsAzimDart_p35 hd hEE hcv]

/-- A diagonal-free edge set: `Graph E` forbids the degenerate `{u, u}` edge. -/
theorem graph_ne_diag_p35 {E : Set (Set V3)} {a b : V3}
    (hg : Kepler.Text.Fan.Graph E) (hE : {a, b} ∈ E) : a ≠ b := by
  obtain ⟨hf, hcard⟩ := hg {a, b} hE
  have h2 : ({a, b} : Set V3).ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card _ hf]
    exact hcard
  intro hab
  subst hab
  have hset : ({a, a} : Set V3) = {a} := by simp
  rw [hset] at h2
  simp at h2

/-! ### The face-orbit kit (HOL `LOCAL_FAN_ORBIT_MAP_VITERFF` chapter) -/

/-- The carrier face-map powers are `ff_of_hyp` iterates. -/
theorem faceIter_ff_p35 {V : Set V3} {E : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E HS) (k : ℕ) (x : V3 × V3) :
    ⇑(HS.faceMap ^ k) x = (ffOfHyp_p3 0 V E)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hstep : ⇑(HS.faceMap ^ (k + 1)) x
          = ⇑HS.faceMap (⇑(HS.faceMap ^ k) x) := by
        rw [pow_succ' HS.faceMap k, Equiv.Perm.mul_apply]
      rw [hstep, ih, hHS.2.2.2, Function.iterate_succ_apply']

/-- **EJRCFJD chain W3a** — the orbit characterization of the slice face
(HOL `DETERMINE_FV`, local_lemmas1.hl:2672, two-regular rendering): the face
of the HYP carrier at `d` is exactly the set of `ff`-iterates of `d`.  The
HOL original writes the same set through the `ITER (rho_node1 FF)`
parametrization of the fan cycle; bridging the two parametrizations needs
the three-element cycle kit at the diagonal nodes (downstream wave). -/
theorem DETERMINE_FV_p35 {V : Set V3} {E : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E HS) (d : V3 × V3) :
    HS.face d = {y | ∃ k : ℕ, (ffOfHyp_p3 0 V E)^[k] d = y} := by
  ext y
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← faceIter_ff_p35 HS hHS k d, hk]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [faceIter_ff_p35 HS hHS k d, hk]⟩

/-- The face step at the diagonal dart crosses to the fan successor of `w`
(HOL :2443): `ff (v, w) = (w, rho_node1 FF w)`. -/
theorem FACE_MAP_SLICING_HYP_TRANS_POINT_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v w : V3} (hvw : v ≠ w)
    (hd : (v, w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hEE : EE_p3 w (E ∪ {{v, w}}) = {ivsRhoNode1 FF w, rhoNode1 FF w, v})
    (hnc1 : ¬ Collinear3 0 w (rhoNode1 FF w))
    (hncp : ¬ Collinear3 0 w (ivsRhoNode1 FF w))
    (hsp : ivsRhoNode1 FF w ≠ rhoNode1 FF w)
    (hsv : v ≠ rhoNode1 FF w) (hvp : v ≠ ivsRhoNode1 FF w)
    (hnca : ¬ Collinear3 0 w v)
    (hpos : 0 < azim 0 w (rhoNode1 FF w) v)
    (hlt : azim 0 w (rhoNode1 FF w) v
      < azim 0 w (rhoNode1 FF w) (ivsRhoNode1 FF w)) :
    ffOfHyp_p3 0 V (E ∪ {{v, w}}) (v, w) = (w, rhoNode1 FF w) := by
  obtain ⟨-, -, -, h4, -, -⟩ := sigmaTableDiag_p35 (u := w)
    (s := rhoNode1 FF w) (pr := ivsRhoNode1 FF w) (a := v)
    hnc1 hncp hsp hsv hvp hnca hpos hlt
  rw [ffOfHyp_p3, if_pos hd]
  dsimp only
  rw [hEE, h4]

/-- The face step at the turning dart enters the diagonal (HOL :2233):
`ff (x, v) = (v, w)` for the dart coming into `v` along the fan cycle
(`x` the fan predecessor of `v`; the HOL `(x, v) ∈ FF` premise pins the same
identification through the face-cycle property of `FF`). -/
theorem FACE_MAP_AT_TURNING_DART_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v w x : V3} (hvw : v ≠ w)
    (hd : (x, v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hx : x = ivsRhoNode1 FF v)
    (hEE : EE_p3 v (E ∪ {{v, w}}) = {ivsRhoNode1 FF v, rhoNode1 FF v, w})
    (hnc1 : ¬ Collinear3 0 v (rhoNode1 FF v))
    (hncp : ¬ Collinear3 0 v (ivsRhoNode1 FF v))
    (hsp : ivsRhoNode1 FF v ≠ rhoNode1 FF v)
    (hsw : w ≠ rhoNode1 FF v) (hwp : w ≠ ivsRhoNode1 FF v)
    (hnca : ¬ Collinear3 0 v w)
    (hpos : 0 < azim 0 v (rhoNode1 FF v) w)
    (hlt : azim 0 v (rhoNode1 FF v) w
      < azim 0 v (rhoNode1 FF v) (ivsRhoNode1 FF v)) :
    ffOfHyp_p3 0 V (E ∪ {{v, w}}) (x, v) = (v, w) := by
  obtain ⟨-, -, -, -, -, h6⟩ := sigmaTableDiag_p35 (u := v)
    (s := rhoNode1 FF v) (pr := ivsRhoNode1 FF v) (a := w)
    hnc1 hncp hsp hsw hwp hnca hpos hlt
  subst hx
  rw [ffOfHyp_p3, if_pos hd]
  dsimp only
  rw [hEE, h6]

end Kepler.Text
