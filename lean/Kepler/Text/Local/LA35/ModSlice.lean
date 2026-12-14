/-
Kepler.Text.Local.LA35.ModSlice — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-- The `hypermap (HYP (vec 0, V, E'))` carrier predicate: the LocalAuto2
`IsHyp_p2` pattern rendered over the LocalAuto3 `_p3` HYP pieces (LocalAuto2
is not importable here — see encoding notes). `E'` is the edge set of the
hypermap (`E UNION {{u, w}}` at the call sites). -/
def IsHypE_p35 (V : Set V3) (E : Set (Set V3)) (HS : Hypermap (V3 × V3)) : Prop :=
  (↑HS.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
    (HS.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 0 V E ∧
    (HS.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 0 V E ∧
    (HS.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 0 V E

/-! ## Mod-arithmetic and the `scs_k` case bank -/

/-- HOL `MOD_EQ_IMP_MOD_EQ_0` (QKNVMLB.hl:70). -/
theorem MOD_EQ_IMP_MOD_EQ_0_p35 {k p q : ℕ} (hk : k ≠ 0) (hmod : p % k = q % k)
    (hle : q ≤ p) : (p - q) % k = 0 := by
  have hp : p = q + (p - q) := by omega
  have h1 : (q % k + (p - q) % k) % k = q % k := by
    rw [hp, Nat.add_mod] at hmod
    exact hmod
  have htk : q % k < k := Nat.mod_lt _ (by omega)
  have hsk : (p - q) % k < k := Nat.mod_lt _ (by omega)
  rcases Nat.lt_or_ge (q % k + (p - q) % k) k with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h1
    omega
  · have h2 : q % k + (p - q) % k = (q % k + (p - q) % k - k) + k * 1 := by omega
    rw [h2, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show q % k + (p - q) % k - k < k by omega)] at h1
    omega

/-- HOL `SCS_K_PRIME_CASE_4` (QKNVMLB.hl:96): cutting a k = 4 system along
a diagonal leaves a k' = 3 half slice. -/
theorem SCS_K_PRIME_CASE_4_p35 (s s' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (hs' : s' = scsHalfSliceV39 s p q d' mkj) (hscs : isScsV39 s)
    (hk : s.k = 4) (hdiag : scsDiag s.k p q) : s'.k = 3 := by
  rw [hs']
  simp only [scsHalfSliceV39]
  rw [hk]
  rw [hk] at hdiag
  obtain ⟨h1, h2, h3⟩ := hdiag
  have e1 : (p + 1) % 4 = (p % 4 + 1) % 4 := by simp [Nat.add_mod]
  have e2 : (q + 1) % 4 = (q % 4 + 1) % 4 := by simp [Nat.add_mod]
  rw [e1] at h2
  rw [e2] at h3
  have hb1 : p % 4 < 4 := Nat.mod_lt _ (by omega)
  have hb2 : q % 4 < 4 := Nat.mod_lt _ (by omega)
  interval_cases p % 4 <;> interval_cases q % 4 <;> omega

/-- HOL `SCS_K_PRIME_CASE_5` (QKNVMLB.hl:138). -/
theorem SCS_K_PRIME_CASE_5_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (hs' : s' = scsHalfSliceV39 s p q d' mkj)
    (hs'' : s'' = scsHalfSliceV39 s q p d' mkj) (hscs : isScsV39 s)
    (hk : s.k = 5) (hdiag : scsDiag s.k p q) :
    (s'.k = 3 ∧ s''.k = 4) ∨ (s'.k = 4 ∧ s''.k = 3) := by
  rw [hs', hs'']
  simp only [scsHalfSliceV39]
  rw [hk]
  rw [hk] at hdiag
  obtain ⟨h1, h2, h3⟩ := hdiag
  have e1 : (p + 1) % 5 = (p % 5 + 1) % 5 := by simp [Nat.add_mod]
  have e2 : (q + 1) % 5 = (q % 5 + 1) % 5 := by simp [Nat.add_mod]
  rw [e1] at h2
  rw [e2] at h3
  have hb1 : p % 5 < 5 := Nat.mod_lt _ (by omega)
  have hb2 : q % 5 < 5 := Nat.mod_lt _ (by omega)
  interval_cases p % 5 <;> interval_cases q % 5 <;> omega

/-- HOL `SCS_K_PRIME_CASE_6` (QKNVMLB.hl:189). -/
theorem SCS_K_PRIME_CASE_6_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (hs' : s' = scsHalfSliceV39 s p q d' mkj)
    (hs'' : s'' = scsHalfSliceV39 s q p d' mkj) (hscs : isScsV39 s)
    (hk : s.k = 6) (hdiag : scsDiag s.k p q) :
    (s'.k = 3 ∧ s''.k = 5) ∨ (s'.k = 5 ∧ s''.k = 3) ∨ (s'.k = 4 ∧ s''.k = 4) := by
  rw [hs', hs'']
  simp only [scsHalfSliceV39]
  rw [hk]
  rw [hk] at hdiag
  obtain ⟨h1, h2, h3⟩ := hdiag
  have e1 : (p + 1) % 6 = (p % 6 + 1) % 6 := by simp [Nat.add_mod]
  have e2 : (q + 1) % 6 = (q % 6 + 1) % 6 := by simp [Nat.add_mod]
  rw [e1] at h2
  rw [e2] at h3
  have hb1 : p % 6 < 6 := Nat.mod_lt _ (by omega)
  have hb2 : q % 6 < 6 := Nat.mod_lt _ (by omega)
  interval_cases p % 6 <;> interval_cases q % 6 <;> omega

/-- HOL `SCS_K_PRIME_CASE_3` (QKNVMLB.hl:245): a diagonal of a conforming
system forces `3 < k` (so `k = 3` systems have no diagonals). -/
theorem SCS_K_PRIME_CASE_3_p35 (s : ScsV39) (p q : ℕ) (hscs : isScsV39 s)
    (hdiag : scsDiag s.k p q) : 3 < s.k := by
  have hk1 : 3 ≤ s.k := hscs.2.1
  by_contra h
  have h3 : s.k = 3 := by omega
  rw [h3] at hdiag
  obtain ⟨h1, h2, h3'⟩ := hdiag
  have e1 : (p + 1) % 3 = (p % 3 + 1) % 3 := by simp [Nat.add_mod]
  have e2 : (q + 1) % 3 = (q % 3 + 1) % 3 := by simp [Nat.add_mod]
  rw [e1] at h2
  rw [e2] at h3'
  have hb1 : p % 3 < 3 := Nat.mod_lt _ (by omega)
  have hb2 : q % 3 < 3 := Nat.mod_lt _ (by omega)
  interval_cases p % 3 <;> interval_cases q % 3 <;> omega

/-- HOL `SCS_K_PRIME_LE_GE` (QKNVMLB.hl:272). -/
theorem SCS_K_PRIME_LE_GE_p35 (s : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (s' : ScsV39)
    (hs' : s' = scsHalfSliceV39 s p q d' mkj) :
    3 ≤ s'.k ∧ s'.k ≤ 6 ∧ s'.k < s.k := by
  have hk3 := SCS_K_PRIME_CASE_3_p35 s p q hscs hdiag
  have hk6 : s.k ≤ 6 := hscs.2.2.1
  rw [hs']
  simp only [scsHalfSliceV39]
  have hbP : p % s.k < s.k := Nat.mod_lt _ (by have := hscs.2.1; omega)
  have hbQ : q % s.k < s.k := Nat.mod_lt _ (by have := hscs.2.1; omega)
  rcases (by have := hscs.2.1; have := hscs.2.2.1; omega : s.k = 4 ∨ s.k = 5 ∨ s.k = 6) with h | h | h
  · rw [h] at hdiag hbP hbQ ⊢
    obtain ⟨h1, h2, h3⟩ := hdiag
    have e1 : (p + 1) % 4 = (p % 4 + 1) % 4 := by simp [Nat.add_mod]
    have e2 : (q + 1) % 4 = (q % 4 + 1) % 4 := by simp [Nat.add_mod]
    rw [e1] at h2
    rw [e2] at h3
    interval_cases p % 4 <;> interval_cases q % 4 <;> omega
  · rw [h] at hdiag hbP hbQ ⊢
    obtain ⟨h1, h2, h3⟩ := hdiag
    have e1 : (p + 1) % 5 = (p % 5 + 1) % 5 := by simp [Nat.add_mod]
    have e2 : (q + 1) % 5 = (q % 5 + 1) % 5 := by simp [Nat.add_mod]
    rw [e1] at h2
    rw [e2] at h3
    interval_cases p % 5 <;> interval_cases q % 5 <;> omega
  · rw [h] at hdiag hbP hbQ ⊢
    obtain ⟨h1, h2, h3⟩ := hdiag
    have e1 : (p + 1) % 6 = (p % 6 + 1) % 6 := by simp [Nat.add_mod]
    have e2 : (q + 1) % 6 = (q % 6 + 1) % 6 := by simp [Nat.add_mod]
    rw [e1] at h2
    rw [e2] at h3
    interval_cases p % 6 <;> interval_cases q % 6 <;> omega

/-! ## Generic helpers (mirror of the E2 per_mod/pair_cases bank) -/

/-- A `k`-periodic one-argument function is `mod k`-blind. -/
theorem FFBD_PER1_p35 {α : Sort u} {f : ℕ → α} {k : ℕ} (hper : Periodic f k)
    (i : ℕ) : f i = f (i % k) := by
  have key : ∀ t x, f (t * k + x) = f x := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ n ih =>
        intro x
        have e : (n + 1) * k + x = n * k + x + k := by ring
        rw [e, hper, ih]
  have e : i = i / k * k + i % k := (Nat.div_add_mod' i k).symm
  conv_lhs => rw [e]
  exact key (i / k) (i % k)

/-- A `k`-periodic two-argument function is `mod k`-blind in both arguments. -/
theorem FFBD_PER2_p35 {α : Sort u} {f : ℕ → ℕ → α} {k : ℕ}
    (hper : Periodic2 f k) (i j : ℕ) : f i j = f (i % k) (j % k) := by
  have key1 : ∀ t x y, f (t * k + x) y = f x y := by
    intro t
    induction t with
    | zero => intro x y; simp
    | succ n ih =>
        intro x y
        have e : (n + 1) * k + x = n * k + x + k := by ring
        rw [e, (hper (n * k + x) y).1, ih]
  have key2 : ∀ t x y, f x (t * k + y) = f x y := by
    intro t
    induction t with
    | zero => intro x y; simp
    | succ n ih =>
        intro x y
        have e : (n + 1) * k + y = n * k + y + k := by ring
        rw [e, (hper x (n * k + y)).2, ih]
  conv_lhs => rw [← (Nat.div_add_mod' i k)]
  rw [key1 (i / k) (i % k) j]
  conv_lhs => rw [← (Nat.div_add_mod' j k)]
  rw [key2 (j / k) (i % k) (j % k)]

/-- Two-element set of naturals with distinct sides: two pairings only. -/
theorem FFBD_PAIR_CASES_p35 {a b c d : ℕ} (hab : a ≠ b)
    (h : ({a, b} : Set ℕ) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hmem1 : a ∈ ({c, d} : Set ℕ) := by rw [← h]; simp
  have hmem2 : b ∈ ({c, d} : Set ℕ) := by rw [← h]; simp
  rcases Set.mem_insert_iff.mp hmem1 with hac | hac
  · rcases Set.mem_insert_iff.mp hmem2 with hbc | hbc
    · exact absurd (by rw [hac, hbc]) hab
    · exact Or.inl ⟨hac, hbc⟩
  · rcases Set.mem_insert_iff.mp hmem2 with hbc | hbc
    · exact Or.inr ⟨hac, hbc⟩
    · exact absurd (by rw [hac, hbc]) hab

/-- Two-element set commutes. -/
theorem FFBD_PAIR_COMM_p35 (a b : ℕ) : ({a, b} : Set ℕ) = {b, a} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Cancelling a common summand inside a mod-equality. -/
theorem FFBD_MOD_CANCEL_p35 {k c x y : ℕ} (h : (x + c) % k = (y + c) % k) :
    x % k = y % k := by
  have h1 : (x % k + c % k) % k = (y % k + c % k) % k := by
    rw [← Nat.add_mod, ← Nat.add_mod]; exact h
  have hres : Nat.ModEq k (x % k) (y % k) :=
    Nat.ModEq.add_right_cancel' (c := c % k) (a := x % k) (b := y % k) h1
  simpa [Nat.ModEq] using hres

/-- Equal remainders below the modulus are equal. -/
theorem FFBD_MODEQ_EQ_p35 {k a b : ℕ} (h : a % k = b % k) (ha : a < k) (hb : b < k) :
    a = b := by
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- The successor only advances the residue: `(i+1) % k = (i % k + 1) % k`. -/
theorem FFBD_ADD1_MOD_p35 {k i : ℕ} :
    (i + 1) % k = (i % k + 1) % k := by
  have key : ∀ t x, (x + t * k) % k = x % k := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ n ih =>
        intro x
        have e : x + (n + 1) * k = (x + n * k) + k := by ring
        rw [e, Nat.add_mod_right]
        exact ih x
  have e : i + 1 = (i % k + 1) + (i / k) * k := by
    have hdm : i / k * k + i % k = i := Nat.div_add_mod' i k
    omega
  rw [e, key]

/-- The successor advances the residue unless the residue sits at `k - 1`. -/
theorem FFBD_SUC_MOD_p35 {k i : ℕ} (hk0 : 0 < k) (hne : i % k ≠ k - 1) :
    (i + 1) % k = i % k + 1 := by
  have hlt : i % k < k := Nat.mod_lt i hk0
  rw [FFBD_ADD1_MOD_p35, Nat.mod_eq_of_lt (by omega)]

/-- The `{0, k'-1}` override fires on the edge `(i, i+1)` exactly at the
wrap vertex `i = k'-1` (needs `2 < k'`, i.e. `k' ≥ 3`). -/
theorem FFBD_OVERRIDE_EDGE_p35 {k' : ℕ} (hk'3 : 2 < k') (i : ℕ) :
    ({i % k', (i + 1) % k'} : Set ℕ) = {0, k' - 1} ↔ i % k' = k' - 1 := by
  have hk'0 : 0 < k' := by omega
  constructor
  · intro hov
    by_cases h : i % k' = k' - 1
    · exact h
    · exfalso
      have hsuc : (i + 1) % k' = i % k' + 1 := FFBD_SUC_MOD_p35 hk'0 h
      have hne : i % k' ≠ (i + 1) % k' := by omega
      rcases FFBD_PAIR_CASES_p35 hne hov with ⟨hi0, hjk⟩ | ⟨hik, hj0⟩
      · omega
      · omega
  · intro hov
    have hz : (i + 1) % k' = 0 := by
      rw [FFBD_ADD1_MOD_p35, hov]
      have e : k' - 1 + 1 = k' := by omega
      rw [e, Nat.mod_self]
    have heq : ({i % k', (i + 1) % k'} : Set ℕ) = {k' - 1, 0} := by
      rw [hov, hz]
    rw [heq, FFBD_PAIR_COMM_p35 (k' - 1) 0]

/-! ## The shared field-by-field core (QKNVMLB.hl:305-3309, discharged once) -/

/-- The field-by-field core: `is_scs_v39` propagates through the half-slice
constructor `scsHalfSliceV39`.  The four `SCS_HALF_SLICE_IS_SCS*` twins of
QKNVMLB.hl:305-3309 are this one proof modulo the J-diagonal override being
fed by `¬mkj` (non-PRIME twins, override vacuous) vs `is_ear s''` (PRIME
twins, override fed by the ear — see `FFBD_EAR_HOVJ_p35`); the `k = 4`
specialisation twins need nothing extra (their `hcstab` side condition is
discharged vacuously since `4 < 4` is false).  Proof follows the HOL source
conjunct-by-conjunct: the four `Periodic` components are trivial (the
half slice is unadorned), the five `Periodic2` components ride the `mod2`
re-indexing, the diagonal override `{0, k'-1}` is handled per field, and the
final heavy-edge count injects `x ↦ (x + p%k)%k` into the source heavy set
plus the single wrap-vertex image (QKNVMLB.hl:850-870). -/
theorem SCS_HALF_SLICE_FF_CORE_p35 (s : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hd' : d' < 0.9) (hbm4 : s.bm p q < 4)
    (hcstab : 4 < s.k → s.bm p q ≤ cstab)
    (hovJ : mkj → s.am p q = Real.sqrt 8 ∧ s.bm p q = cstab) :
    isScsV39 (scsHalfSliceV39 s p q d' mkj) := by
  -- k'-bounds first (QKNVMLB.hl:272, SCS_K_PRIME_LE_GE — in-library CLEAN piece)
  obtain ⟨hk'3, hk'6, hk'lt⟩ :=
    SCS_K_PRIME_LE_GE_p35 s p q d' mkj hscs hdiag (scsHalfSliceV39 s p q d' mkj) rfl
  obtain ⟨hd, hk3, hk6, hlo, hhi, hstr, hstr2, hpa, hpam, hpbm, hpb, hpJ, hsym, hch,
    hdiag0, hdiag2, hb3, hbc, hJ, hJ2, hcard⟩ := hscs
  have hk0 : 0 < s.k := by omega
  have hp'lt : p % s.k < s.k := Nat.mod_lt _ hk0
  have hq'lt : q % s.k < s.k := Nat.mod_lt _ hk0
  obtain ⟨k', hk'eq⟩ : ∃ k', (q + 1 + (s.k - p % s.k)) % s.k = k' := ⟨_, rfl⟩
  rw [show (scsHalfSliceV39 s p q d' mkj).k = k' from by
    simp only [scsHalfSliceV39]; rw [hk'eq]] at hk'3 hk'6 hk'lt
  have hk'0 : 0 < k' := by omega
  -- name the three re-indexed field functions of the half slice
  set a1 : ℕ → ℕ → ℝ := fun x y =>
    if ({x % k', y % k'} : Set ℕ) = {0, k' - 1} then s.am p q
    else s.a (x % k' + p % s.k) (y % k' + p % s.k) with ha1def
  set b1 : ℕ → ℕ → ℝ := fun x y =>
    if ({x % k', y % k'} : Set ℕ) = {0, k' - 1} then s.bm p q
    else s.b (x % k' + p % s.k) (y % k' + p % s.k) with hb1def
  set J1 : ℕ → ℕ → Prop := fun x y =>
    if ({x % k', y % k'} : Set ℕ) = {0, k' - 1} then mkj
    else s.J (x % k' + p % s.k) (y % k' + p % s.k) with hJ1def
  have hunf : scsHalfSliceV39 s p q d' mkj =
      ScsV39.mk k' d' a1 a1 b1 b1 J1 (fun _ => False) (fun _ => False)
        (fun _ => False) := by
    simp only [scsHalfSliceV39, ha1def, hb1def, hJ1def]
    rw [hk'eq]
  have hA1 : ∀ x y, a1 x y =
      if ({x % k', y % k'} : Set ℕ) = {0, k' - 1} then s.am p q
      else s.a (x % k' + p % s.k) (y % k' + p % s.k) := fun _ _ => rfl
  have hB1 : ∀ x y, b1 x y =
      if ({x % k', y % k'} : Set ℕ) = {0, k' - 1} then s.bm p q
      else s.b (x % k' + p % s.k) (y % k' + p % s.k) := fun _ _ => rfl
  have hJ1 : ∀ x y, J1 x y =
      if ({x % k', y % k'} : Set ℕ) = {0, k' - 1} then mkj
      else s.J (x % k' + p % s.k) (y % k' + p % s.k) := fun _ _ => rfl
  rw [hunf]
  -- the heavy-edge counting map used by the last component
  have edge_norm : ∀ (f : ℕ → ℕ → ℝ), Periodic2 f s.k →
      ∀ u : ℕ, f u (u + 1) = f (u % s.k) (u % s.k + 1) := by
    intro f hf u
    rw [FFBD_PER2_p35 hf u (u + 1), FFBD_ADD1_MOD_p35]
    rcases Nat.lt_or_ge (u % s.k + 1) s.k with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
    · have he : u % s.k + 1 = s.k := by have := Nat.mod_lt u hk0; omega
      rw [he, Nat.mod_self]
      have h2 := (hf (u % s.k) 0).2
      rw [Nat.zero_add] at h2
      rw [h2]
  have emod : ∀ t : ℕ, (t + k') % k' = t % k' := by
    intro t
    rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod_of_dvd _ (Nat.dvd_refl k')]
  -- the 21 components of HOL is_scs_v39, each proved for the half slice
  have c8 : ∀ i j, a1 (i + k') j = a1 i j ∧ a1 i (j + k') = a1 i j := by
    intro i j
    simp only [hA1]
    rw [emod i, emod j]
    exact ⟨rfl, rfl⟩
  have c9 : ∀ i j, a1 (i + k') j = a1 i j ∧ a1 i (j + k') = a1 i j := c8
  have c10 : ∀ i j, b1 (i + k') j = b1 i j ∧ b1 i (j + k') = b1 i j := by
    intro i j
    simp only [hB1]
    rw [emod i, emod j]
    exact ⟨rfl, rfl⟩
  have c11 : ∀ i j, b1 (i + k') j = b1 i j ∧ b1 i (j + k') = b1 i j := c10
  have c12 : ∀ i j, J1 (i + k') j = J1 i j ∧ J1 i (j + k') = J1 i j := by
    intro i j
    simp only [hJ1]
    rw [emod i, emod j]
    exact ⟨rfl, rfl⟩
  have c13 : ∀ i j, a1 i j = a1 j i ∧ a1 i j = a1 j i ∧ b1 i j = b1 j i ∧
      b1 i j = b1 j i ∧ J1 i j = J1 j i := by
    intro i j
    simp only [hA1, hB1, hJ1]
    have hswap' : ({i % k', j % k'} : Set ℕ) = {0, k' - 1} ↔
        ({j % k', i % k'} : Set ℕ) = {0, k' - 1} := by
      constructor <;> intro hc
      · rw [FFBD_PAIR_COMM_p35 (i % k') (j % k')] at hc
        exact hc
      · rw [FFBD_PAIR_COMM_p35 (j % k') (i % k')] at hc
        exact hc
    by_cases hov : ({i % k', j % k'} : Set ℕ) = {0, k' - 1}
    · simp only [if_pos hov, if_pos (hswap'.mp hov)]
      trivial
    · simp only [if_neg hov, if_neg (fun hc => hov (hswap'.mpr hc))]
      have H := hsym (i % k' + p % s.k) (j % k' + p % s.k)
      exact ⟨H.1, H.1, H.2.2.2.1, H.2.2.2.1, H.2.2.2.2⟩
  have c14 : ∀ i j, a1 i j ≤ a1 i j ∧ a1 i j ≤ b1 i j ∧ b1 i j ≤ b1 i j := by
    intro i j
    simp only [hA1, hB1]
    by_cases hov : ({i % k', j % k'} : Set ℕ) = {0, k' - 1}
    · simp only [if_pos hov]
      exact ⟨le_refl _, (hch p q).2.1, le_refl _⟩
    · simp only [if_neg hov]
      exact ⟨le_refl _,
        (hch (i % k' + p % s.k) (j % k' + p % s.k)).1.trans
          ((hch (i % k' + p % s.k) (j % k' + p % s.k)).2.1.trans
            (hch (i % k' + p % s.k) (j % k' + p % s.k)).2.2),
        le_refl _⟩
  have c15 : ∀ i, a1 i i = 0 := by
    intro i
    simp only [hA1]
    by_cases hov : ({i % k', i % k'} : Set ℕ) = {0, k' - 1}
    · exfalso
      have hs : ({i % k', i % k'} : Set ℕ) = {i % k'} := by simp
      rw [hs] at hov
      have m1 : (0 : ℕ) ∈ ({i % k'} : Set ℕ) := by rw [hov]; simp
      have m2 : (k' - 1 : ℕ) ∈ ({i % k'} : Set ℕ) := by rw [hov]; simp
      simp only [Set.mem_singleton_iff] at m1 m2
      omega
    · rw [if_neg hov]
      exact hdiag0 _
  have c16 : ∀ i j, i < k' ∧ j < k' ∧ i ≠ j → 2 ≤ a1 i j := by
    intro i j his
    obtain ⟨hi, hj, hne⟩ := his
    simp only [hA1]
    by_cases hov : ({i % k', j % k'} : Set ℕ) = {0, k' - 1}
    · rw [if_pos hov]
      have h1' : 2 ≤ s.a (p % s.k) (q % s.k) := hdiag2 _ _ ⟨hp'lt, hq'lt, hdiag.1⟩
      have h3 : s.a (p % s.k) (q % s.k) ≤ s.am (p % s.k) (q % s.k) := (hch _ _).1
      have h4 : s.am (p % s.k) (q % s.k) ≤ s.am p q := by
        conv_rhs => rw [FFBD_PER2_p35 hpam p q]
      exact h1'.trans (h3.trans h4)
    · rw [if_neg hov, FFBD_PER2_p35 hpa (i % k' + p % s.k) (j % k' + p % s.k)]
      have hik' : i % k' < k' := Nat.mod_lt i hk'0
      have hjk' : j % k' < k' := Nat.mod_lt j hk'0
      have hb1' : (i % k' + p % s.k) % s.k < s.k := Nat.mod_lt _ hk0
      have hb2' : (j % k' + p % s.k) % s.k < s.k := Nat.mod_lt _ hk0
      have hne2 : (i % k' + p % s.k) % s.k ≠ (j % k' + p % s.k) % s.k := by
        intro he
        have red1 : (i % k') % s.k = i % k' := Nat.mod_eq_of_lt (by omega)
        have red2 : (j % k') % s.k = j % k' := Nat.mod_eq_of_lt (by omega)
        have red3 : i % k' = i := Nat.mod_eq_of_lt hi
        have red4 : j % k' = j := Nat.mod_eq_of_lt hj
        have h1 := FFBD_MOD_CANCEL_p35 he
        rw [red1, red2, red3, red4] at h1
        exact hne h1
      exact hdiag2 _ _ ⟨hb1', hb2', hne2⟩
  have c17 : ∀ i, k' = 3 → b1 i (i + 1) < 4 := by
    intro i hk'3e
    simp only [hB1]
    rw [show k' = 3 from hk'3e]
    have hOV := FFBD_OVERRIDE_EDGE_p35 (k' := 3) (by omega) i
    by_cases hik' : i % 3 = 3 - 1
    · rw [if_pos (hOV.mpr hik')]
      exact hbm4
    · rw [if_neg (fun hc => hik' (hOV.mp hc))]
      have hsuc : (i + 1) % 3 = i % 3 + 1 := FFBD_SUC_MOD_p35 (by omega) hik'
      have e : i % 3 + 1 + p % s.k = i % 3 + p % s.k + 1 := by omega
      rw [hsuc, e]
      have hc4 : (cstab : ℝ) < 4 := by norm_num [cstab]
      exact lt_of_le_of_lt (hbc _ (by omega)) hc4
  have c18 : ∀ i, 3 < k' → b1 i (i + 1) ≤ cstab := by
    intro i hk'gt
    simp only [hB1]
    have hOV := FFBD_OVERRIDE_EDGE_p35 (k' := k') (by omega) i
    by_cases hik' : i % k' = k' - 1
    · rw [if_pos (hOV.mpr hik')]
      rcases Nat.lt_or_ge s.k 4 with h4 | h4
      · omega
      · exact hcstab (by omega)
    · rw [if_neg (fun hc => hik' (hOV.mp hc))]
      have hsuc : (i + 1) % k' = i % k' + 1 := FFBD_SUC_MOD_p35 hk'0 hik'
      have e : i % k' + 1 + p % s.k = i % k' + p % s.k + 1 := by omega
      rw [hsuc, e]
      exact hbc _ (by omega)
  have c19 : ∀ i j, J1 i j → j % k' = (i + 1) % k' ∨ i % k' = (j + 1) % k' := by
    intro i j hJij
    rw [hJ1] at hJij
    by_cases hov : ({i % k', j % k'} : Set ℕ) = {0, k' - 1}
    · rw [if_pos hov] at hJij
      have hne : i % k' ≠ j % k' := by
        intro he
        rw [he] at hov
        have hsing : ({j % k', j % k'} : Set ℕ) = {j % k'} := by simp
        rw [hsing] at hov
        have m1 : (0 : ℕ) ∈ ({j % k'} : Set ℕ) := by rw [hov]; simp
        have m2 : (k' - 1 : ℕ) ∈ ({j % k'} : Set ℕ) := by rw [hov]; simp
        simp only [Set.mem_singleton_iff] at m1 m2
        omega
      rcases FFBD_PAIR_CASES_p35 hne hov with ⟨hi0, hjk⟩ | ⟨hik, hj0⟩
      · right
        rw [hi0, FFBD_ADD1_MOD_p35, hjk, show k' - 1 + 1 = k' from by omega,
          Nat.mod_self]
      · left
        rw [hj0, FFBD_ADD1_MOD_p35, hik, show k' - 1 + 1 = k' from by omega,
          Nat.mod_self]
    · rw [if_neg hov] at hJij
      have hik'lt : i % k' < k' := Nat.mod_lt i hk'0
      have hjk'lt : j % k' < k' := Nat.mod_lt j hk'0
      rcases hJ (i % k' + p % s.k) (j % k' + p % s.k) hJij with hA1' | hA2'
      · left
        have e0 : i % k' + p % s.k + 1 = i % k' + 1 + p % s.k := by omega
        rw [e0] at hA1'
        have e3 : j % k' = i % k' + 1 := by
          have hcancel := FFBD_MOD_CANCEL_p35 hA1'
          have red1 : (j % k') % s.k = j % k' := Nat.mod_eq_of_lt (by omega)
          have red2 : (i % k' + 1) % s.k = i % k' + 1 := Nat.mod_eq_of_lt (by omega)
          rw [red1, red2] at hcancel
          exact hcancel
        rw [FFBD_ADD1_MOD_p35, e3]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      · right
        have e0 : j % k' + p % s.k + 1 = j % k' + 1 + p % s.k := by omega
        rw [e0] at hA2'
        have e3 : i % k' = j % k' + 1 := by
          have hcancel := FFBD_MOD_CANCEL_p35 hA2'
          have red1 : (i % k') % s.k = i % k' := Nat.mod_eq_of_lt (by omega)
          have red2 : (j % k' + 1) % s.k = j % k' + 1 := Nat.mod_eq_of_lt (by omega)
          rw [red1, red2] at hcancel
          exact hcancel
        rw [FFBD_ADD1_MOD_p35, e3]
        exact (Nat.mod_eq_of_lt (by omega)).symm
  have c20 : ∀ i j, J1 i j → a1 i j = Real.sqrt 8 ∧ b1 i j = cstab := by
    intro i j hJij
    rw [hJ1] at hJij
    by_cases hov : ({i % k', j % k'} : Set ℕ) = {0, k' - 1}
    · rw [if_pos hov] at hJij
      obtain ⟨e1, e2⟩ := hovJ hJij
      rw [hA1, hB1, if_pos hov, if_pos hov]
      exact ⟨e1, e2⟩
    · rw [if_neg hov] at hJij
      obtain ⟨e1, e2⟩ := hJ2 _ _ hJij
      rw [hA1, hB1, if_neg hov, if_neg hov]
      exact ⟨e1, e2⟩
  have c21 : {i | i < k' ∧ (2 * h0 < b1 i (i + 1) ∨ 2 < a1 i (i + 1))}.ncard + k' ≤ 6 := by
    set H : Set ℕ := {i | i < s.k ∧ (2 * h0 < s.b i (i + 1) ∨ 2 < s.a i (i + 1))} with hHdef
    have hHfin : H.Finite := (Finset.range s.k).finite_toSet.subset (by
      intro x hx
      obtain ⟨h1, -⟩ := hx
      exact Finset.mem_range.mpr h1)
    have hcf : (H ∪ {(k' - 1 + p % s.k) % s.k}).Finite := hHfin.union (Set.finite_singleton _)
    have key : ∀ i ∈ {i | i < k' ∧ (2 * h0 < b1 i (i + 1) ∨ 2 < a1 i (i + 1))},
        (i + p % s.k) % s.k ∈ H ∪ {(k' - 1 + p % s.k) % s.k} := by
      intro i hi
      obtain ⟨hik, hheavy⟩ := hi
      have hik'lt : i % k' < k' := Nat.mod_lt i hk'0
      have hik'eq : i % k' = i := Nat.mod_eq_of_lt hik
      by_cases hov : i % k' = k' - 1
      · -- wrap vertex: the edge carries the cut-diagonal am/bm pair
        have hov' : ({i % k', (i + 1) % k'} : Set ℕ) = {0, k' - 1} :=
          (FFBD_OVERRIDE_EDGE_p35 (by omega) i).mpr hov
        rw [hB1 i (i + 1), hA1 i (i + 1), if_pos hov', if_pos hov'] at hheavy
        refine Or.inr ?_
        rw [show i = k' - 1 from by omega]
        exact Set.mem_singleton_iff.mpr rfl
      · -- plain vertex: the heavy edge is an honest source edge
        have hovn : ({i % k', (i + 1) % k'} : Set ℕ) ≠ {0, k' - 1} := by
          intro hc
          exact hov ((FFBD_OVERRIDE_EDGE_p35 (by omega) i).mp hc)
        rw [hB1 i (i + 1), hA1 i (i + 1), if_neg hovn, if_neg hovn] at hheavy
        refine Or.inl ⟨Nat.mod_lt _ hk0, ?_⟩
        have hi1 : (i + 1) % k' = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hi1, hik'eq] at hheavy
        have e : i + 1 + p % s.k = i + p % s.k + 1 := by omega
        rw [e] at hheavy
        rcases hheavy with h1 | h1
        · refine Or.inl ?_
          rw [edge_norm s.b hpb (i + p % s.k)] at h1
          exact h1
        · refine Or.inr ?_
          rw [edge_norm s.a hpa (i + p % s.k)] at h1
          exact h1
    have hinj : Set.InjOn (fun x => (x + p % s.k) % s.k)
        {i | i < k' ∧ (2 * h0 < b1 i (i + 1) ∨ 2 < a1 i (i + 1))} := by
      intro i1 hi1 i2 hi2 he
      obtain ⟨h1, -⟩ := hi1
      obtain ⟨h2, -⟩ := hi2
      have h12 := FFBD_MOD_CANCEL_p35 (show (i1 + p % s.k) % s.k = (i2 + p % s.k) % s.k from he)
      rw [show (i1 : ℕ) % s.k = i1 from Nat.mod_eq_of_lt (by omega),
          show (i2 : ℕ) % s.k = i2 from Nat.mod_eq_of_lt (by omega)] at h12
      exact h12
    have hsub : {i | i < k' ∧ (2 * h0 < b1 i (i + 1) ∨ 2 < a1 i (i + 1))}.ncard
        ≤ (H ∪ {(k' - 1 + p % s.k) % s.k}).ncard :=
      Set.ncard_le_ncard_of_injOn (fun x => (x + p % s.k) % s.k) key hinj hcf
    have hc3 : (H ∪ {(k' - 1 + p % s.k) % s.k}).ncard ≤ H.ncard + 1 := by
      refine le_trans (Set.ncard_union_le H {(k' - 1 + p % s.k) % s.k}) ?_
      rw [Set.ncard_singleton]
    have hc4 : H.ncard + s.k ≤ 6 := hcard
    omega
  exact ⟨hd', hk'3, hk'6, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21⟩

/-! ## The PRIME J-override feeder and the four frozen twins -/

/-- The PRIME twins' J-diagonal override feeder: `is_ear s''` (the other half
slice of the same cut) forces the `sqrt8/cstab` pair at the cut diagonal
`(p, q)`.  Wiring of QKNVMLB.hl:1765-3309: if `mkj` fires then `s''.J 2 3`
holds, so the ear's unique `J`-witness on the `k'' = 3` cycle must be the
wrap vertex `2`, whose edge `{2, 0}` is the cut diagonal and carries
`s.am q p` / `s.bm q p`; symmetry of `s` swaps the arguments. -/
theorem FFBD_EAR_HOVJ_p35 (s s'' : ScsV39) (p q : ℕ) (d'' : ℝ) (mkj : Prop)
    (hscs : isScsV39 s) (hs'' : s'' = scsHalfSliceV39 s q p d'' mkj)
    (hear : isEarV39 s'') :
    mkj → s.am p q = Real.sqrt 8 ∧ s.bm p q = cstab := by
  obtain ⟨hd, hk3, hk6, hlo, hhi, hstr, hstr2, hpa, hpam, hpbm, hpb, hpJ, hsym, hch,
    hdiag0, hdiag2, hb3, hbc, hJ, hJ2, hcard⟩ := hscs
  intro hmkj
  have hk''3 : s''.k = 3 := hear.2.2.1
  have hE3 : (p + 1 + (s.k - q % s.k)) % s.k = 3 := by
    rw [hs''] at hk''3
    simpa only [scsHalfSliceV39] using hk''3
  have hset : ({2 % 3, 3 % 3} : Set ℕ) = {0, 3 - 1} := by
    rw [show (2 % 3 : ℕ) = 2 from by decide, show (3 % 3 : ℕ) = 0 from by decide,
      show (3 - 1 : ℕ) = 2 from by decide, FFBD_PAIR_COMM_p35 2 0]
  have hJ23 : s''.J 2 3 = mkj := by
    rw [hs'']
    simp only [scsHalfSliceV39]
    rw [hE3, if_pos hset]
  have hJ23t : s''.J 2 3 := by rw [hJ23]; exact hmkj
  obtain ⟨i, hset3, hsqrt, hcst, -⟩ := hear.2.2.2.2.2
  have h2in : (2 : ℕ) ∈ ({i} : Set ℕ) := by rw [← hset3]; exact ⟨by decide, hJ23t⟩
  have hi2 : i = 2 := by
    have h := (Set.mem_singleton_iff.mp h2in)
    omega
  rw [hi2] at hsqrt hcst
  have hA23 : s''.a 2 3 = s.am q p := by
    rw [hs'']
    simp only [scsHalfSliceV39]
    rw [hE3, if_pos hset]
  have hB23 : s''.b 2 3 = s.bm q p := by
    rw [hs'']
    simp only [scsHalfSliceV39]
    rw [hE3, if_pos hset]
  constructor
  · rw [← (hsym q p).2.1, ← hA23]
    exact hsqrt
  · rw [← (hsym q p).2.2.1, ← hB23]
    exact hcst


/-! ## Slice `is_scs` propagation (source order: 305-3398) -/

/-- HOL `SCS_HALF_SLICE_IS_SCS` (QKNVMLB.hl:305, proof ~830 ln). -/
theorem SCS_HALF_SLICE_IS_SCS_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv vv' : ℕ → V3)
    (hs' : s' = scsHalfSliceV39 s p q d' mkj)
    (hs'' : s'' = scsHalfSliceV39 s q p d'' mkj)
    (hmj : s'.J 0 (s'.k - 1) = mkj)
    (hmj' : ¬s'.J 0 (s'.k - 1))
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hd' : d' < 0.9)
    (hbm : s.bm p q < 4) (hcstab : 4 < s.k → s.bm p q ≤ cstab) :
    isScsV39 s' := by

  have hmkj : ¬mkj := by rw [← hmj]; exact hmj'
  rw [hs']
  exact SCS_HALF_SLICE_FF_CORE_p35 s p q d' mkj hscs hdiag hd' hbm hcstab
    (fun h => absurd h hmkj)
  -- DISCHARGES: field-by-field `isScsV39` verification of the half slice
  -- (source 305-1134): Periodic/Periodic2 transport through the `mod2`
  -- re-indexing of `scsHalfSliceV39`, the `a1`/`b1` diagonal override
  -- `{0, k'-1}` cases and the `scsM`-cardinality drop; needs the
  -- CASE_4/5/6 `k'`-calculus and the slice BBprime minimality lemmas.

/-- HOL `SCS_HALF_SLICE_IS_SCS_4` (QKNVMLB.hl:1134, proof ~620 ln). -/
theorem SCS_HALF_SLICE_IS_SCS_4_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv vv' : ℕ → V3)
    (hs' : s' = scsHalfSliceV39 s p q d' mkj)
    (hs'' : s'' = scsHalfSliceV39 s q p d'' mkj)
    (hmj : s'.J 0 (s'.k - 1) = mkj)
    (hmj' : ¬s'.J 0 (s'.k - 1))
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hd' : d' < 0.9)
    (hbm : s.bm p q < 4) (hk : s.k = 4) :
    isScsV39 s' := by

  have hmkj : ¬mkj := by rw [← hmj]; exact hmj'
  rw [hs']
  exact SCS_HALF_SLICE_FF_CORE_p35 s p q d' mkj hscs hdiag hd' hbm
    (fun h => absurd h (by omega)) (fun h => absurd h hmkj)
  -- DISCHARGES: k = 4 instance of SCS_HALF_SLICE_IS_SCS (source 1134-1758).

/-- HOL `IS_EAR_IS_SCS` (QKNVMLB.hl:1758). -/
theorem IS_EAR_IS_SCS_p35 (s : ScsV39) (h : isEarV39 s) : isScsV39 s := h.1

/-- HOL `SCS_HALF_SLICE_IS_SCS_4_PRIME` (QKNVMLB.hl:1765, proof ~670 ln). -/
theorem SCS_HALF_SLICE_IS_SCS_4_PRIME_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv vv' : ℕ → V3)
    (hs' : s' = scsHalfSliceV39 s p q d' mkj)
    (hs'' : s'' = scsHalfSliceV39 s q p d'' mkj)
    (hmj : s'.J 0 (s'.k - 1) = mkj)
    (hear : isEarV39 s'')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hd' : d' < 0.9)
    (hbm : s.bm p q < 4) (hk : s.k = 4) :
    isScsV39 s' := by

  rw [hs']
  refine SCS_HALF_SLICE_FF_CORE_p35 s p q d' mkj hscs hdiag hd' hbm
    (fun h => absurd h (by omega)) ?_
  exact FFBD_EAR_HOVJ_p35 s s'' p q d'' mkj hscs hs'' hear
  -- DISCHARGES: as SCS_HALF_SLICE_IS_SCS_4 with `is_ear s''` swapped for
  -- the negated `J` conjunct (source 1765-2438).

/-- HOL `SCS_HALF_SLICE_IS_SCS_PRIME` (QKNVMLB.hl:2438, proof ~870 ln). -/
theorem SCS_HALF_SLICE_IS_SCS_PRIME_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv vv' : ℕ → V3)
    (hs' : s' = scsHalfSliceV39 s p q d' mkj)
    (hs'' : s'' = scsHalfSliceV39 s q p d'' mkj)
    (hmj : s'.J 0 (s'.k - 1) = mkj)
    (hear : isEarV39 s'')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hd' : d' < 0.9)
    (hbm : s.bm p q < 4) (hcstab : 4 < s.k → s.bm p q ≤ cstab) :
    isScsV39 s' := by

  rw [hs']
  refine SCS_HALF_SLICE_FF_CORE_p35 s p q d' mkj hscs hdiag hd' hbm hcstab ?_
  exact FFBD_EAR_HOVJ_p35 s s'' p q d'' mkj hscs hs'' hear
  -- DISCHARGES: general-k twin of SCS_HALF_SLICE_IS_SCS_4_PRIME
  -- (source 2438-3309).

/-- HOL `SCS_HALF_SLICE_IS_A_SCS` (QKNVMLB.hl:3309). -/
theorem SCS_HALF_SLICE_IS_A_SCS_p35 (s s' s'' : ScsV39) (p q : ℕ)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) : isScsV39 s' := by

  simp only [isScsSliceV39, scsSliceV39, Prod.mk.injEq] at hsl
  obtain ⟨⟨hs', hs''⟩, hd'lt, hd''lt, hdle, hbm4, hdisj, hmkj⟩ := hsl
  have h3k : 3 < s.k := SCS_K_PRIME_CASE_3_p35 s p q hscs hdiag
  have hkcase : s.k = 4 ∨ 4 < s.k := by omega
  rcases hkcase with hk4 | hkgt
  · have hk'3 : s'.k = 3 :=
      SCS_K_PRIME_CASE_4_p35 s s' p q s'.d (s'.J 0 (s'.k - 1)) hs' hscs hk4 hdiag
    rcases Classical.em (s'.J 0 (s'.k - 1)) with hmjt | hmjf
    · rcases hmkj hmjt with hear' | hear''
      · exact IS_EAR_IS_SCS_p35 s' hear'
      · exact SCS_HALF_SLICE_IS_SCS_4_PRIME_p35 s s' s'' p q s'.d s''.d
          (s'.J 0 (s'.k - 1)) (fun _ => (0 : V3)) (fun _ => (0 : V3))
          hs' hs'' rfl hear'' rfl hscs hdiag hd'lt hbm4 hk4
    · exact SCS_HALF_SLICE_IS_SCS_4_p35 s s' s'' p q s'.d s''.d
        (s'.J 0 (s'.k - 1)) (fun _ => (0 : V3)) (fun _ => (0 : V3))
        hs' hs'' rfl hmjf rfl hscs hdiag hd'lt hbm4 hk4
  · have hcstab : 4 < s.k → s.bm p q ≤ cstab := by
      intro _
      rcases hdisj with he | hc
      · omega
      · exact hc
    rcases Classical.em (s'.J 0 (s'.k - 1)) with hmjt | hmjf
    · rcases hmkj hmjt with hear' | hear''
      · exact IS_EAR_IS_SCS_p35 s' hear'
      · exact SCS_HALF_SLICE_IS_SCS_PRIME_p35 s s' s'' p q s'.d s''.d
          (s'.J 0 (s'.k - 1)) (fun _ => (0 : V3)) (fun _ => (0 : V3))
          hs' hs'' rfl hear'' rfl hscs hdiag hd'lt hbm4 hcstab
    · exact SCS_HALF_SLICE_IS_SCS_p35 s s' s'' p q s'.d s''.d
        (s'.J 0 (s'.k - 1)) (fun _ => (0 : V3)) (fun _ => (0 : V3))
        hs' hs'' rfl hmjf rfl hscs hdiag hd'lt hbm4 hcstab
  -- DISCHARGES: source 3309-3398; follows the is_scs_slice_v39 unfolding
  -- (mkj-choice + SCS_HALF_SLICE_IS_SCS/_4/_PRIME case tree).

/-! ## Diag-vs-edge kit (source order: 3398-4024) -/

/-- HOL `NOT_EQ_DIAG` (QKNVMLB.hl:3398): a diagonal of a conforming system
has strictly positive separation, hence `u ≠ w`. -/
theorem NOT_EQ_DIAG_p35 (s : ScsV39) (p q : ℕ) (u w : V3) (vv : ℕ → V3)
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (_hdist : dist u w ≤ cstab)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w) (hBB : BBsV39 s vv) :
    u ≠ w := by
  have hk3 : 0 < s.k := by have := hscs.2.1; omega
  have hp' : p % s.k < s.k := Nat.mod_lt _ hk3
  have hq' : q % s.k < s.k := Nat.mod_lt _ hk3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdiag2, -, -, -, -, -⟩ := hscs
  intro he
  have h2 : (2 : ℝ) ≤ s.a (p % s.k) (q % s.k) :=
    hdiag2 (p % s.k) (q % s.k) ⟨hp', hq', fun e => hdiag.1 e⟩
  have h3 : s.a (p % s.k) (q % s.k) ≤ dist u w := by
    have hb := (hBB.2.2.1 (p % s.k) (q % s.k)).1
    rwa [hp, hq] at hb
  rw [he, dist_self] at h3
  linarith

/-- HOL `IN_IMAGE_VV` (QKNVMLB.hl:3424). -/
theorem IN_IMAGE_VV_p35 (vv : ℕ → V3) (p : ℕ) : vv p ∈ Set.range vv := ⟨p, rfl⟩

/-- HOL `SUC_MOD_NOT_EQ` (QKNVMLB.hl:3431). -/
theorem SUC_MOD_NOT_EQ_p35 {k : ℕ} (hk : 1 < k) (i : ℕ) : i % k ≠ (i + 1) % k := by
  have e1 : (i + 1) % k = (i % k + 1) % k := by simp [Nat.add_mod]
  have hik : i % k < k := Nat.mod_lt _ (by omega)
  rcases Nat.lt_or_ge (i % k + 1) k with h | h
  · rw [e1, Nat.mod_eq_of_lt (by omega : i % k + 1 < k)]
    omega
  · have hk1 : i % k + 1 = k := by omega
    rw [e1, hk1, Nat.mod_self]
    omega

/-- HOL `IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_PRIME_3` (QKNVMLB.hl:3447). -/
theorem IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_PRIME_3_p35 (s : ScsV39) (vv : ℕ → V3)
    (i : ℕ) (hk : 3 < s.k) (hscs : isScsV39 s) (hBB : BBsV39 s vv) :
    ¬ Collinear ℝ {(0:V3), vv (i % s.k), vv ((i + 1) % s.k)} := by
  have hk0 : 0 < s.k := by omega
  have hP : i % s.k < s.k := Nat.mod_lt _ hk0
  have hQ : (i + 1) % s.k < s.k := Nat.mod_lt _ hk0
  have hne : i % s.k ≠ (i + 1) % s.k := SUC_MOD_NOT_EQ_p35 (by omega) i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpb, -, -, -, -, hd2, -, hbc, -, -, -⟩ := hscs
  have hp1 : Periodic (fun z => s.b (i % s.k) z) s.k := fun t => (hpb (i % s.k) t).2
  have h2' : (i % s.k + 1) % s.k = (i + 1) % s.k := Nat.mod_add_mod i s.k 1
  have hbb : s.b (i % s.k) ((i + 1) % s.k) ≤ cstab := by
    have h1 := periodic_mod_eq_p23 hp1 (i % s.k + 1)
    conv_lhs => rw [← h2']
    rw [h1]
    exact hbc (i % s.k) hk
  have hv1 : vv (i % s.k) ∈ ballAnnulus := hBB.1 ⟨i % s.k, rfl⟩
  have hv2 : vv ((i + 1) % s.k) ∈ ballAnnulus := hBB.1 ⟨(i + 1) % s.k, rfl⟩
  have h2le : (2:ℝ) ≤ s.a (i % s.k) ((i + 1) % s.k) := hd2 _ _ ⟨hP, hQ, hne⟩
  have hge2 : (2 : ℝ) ≤ ‖vv (i % s.k) - vv ((i + 1) % s.k)‖ := by
    have h2 := (hBB.2.2.1 (i % s.k) ((i + 1) % s.k)).1
    rw [dist_eq_norm] at h2
    linarith
  have hup : ‖vv (i % s.k) - vv ((i + 1) % s.k)‖ ≤ cstab := by
    have h3 := (hBB.2.2.1 (i % s.k) ((i + 1) % s.k)).2
    rw [dist_eq_norm] at h3
    linarith
  exact NONPARALLEL_BALL_ANNULUS hv1 hv2 hge2 hup

/-- HOL `DIAG_NOT_IN_EDGES` (QKNVMLB.hl:3610). -/
theorem DIAG_NOT_IN_EDGES_p35 (s : ScsV39) (p q : ℕ) (u w : V3) (E : Set (Set V3))
    (vv : ℕ → V3) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (_hdist : dist u w ≤ cstab) (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hE : E = Set.range fun i => {vv i, vv (i + 1)}) (hBB : BBsV39 s vv) :
    {u, w} ∉ E := by
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hP : p % s.k < s.k := Nat.mod_lt _ hk0
  have hQ : q % s.k < s.k := Nat.mod_lt _ hk0
  have hper : Periodic vv s.k := hBB.2.1
  have hscs0 := hscs
  have hdiag0 := hdiag
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd2, -, -, -, -, -⟩ := hscs
  obtain ⟨h1, h2, h3⟩ := hdiag
  have hvvinj : ∀ a b : ℕ, a < s.k → b < s.k → a ≠ b → vv a ≠ vv b := by
    intro a b ha hb hab
    have h2 := hd2 a b ⟨ha, hb, hab⟩
    have h3 := (hBB.2.2.1 a b).1
    intro he
    rw [he, dist_self] at h3
    linarith
  have hpe : ∀ n : ℕ, vv (n % s.k) = vv n := periodic_mod_eq_p23 hper
  intro hmem
  rw [hE, Set.mem_range] at hmem
  obtain ⟨x, hx⟩ := hmem
  have hu : u = vv x ∨ u = vv (x + 1) := by
    have h1' : (u:V3) ∈ ({u, w} : Set V3) := Set.mem_insert u _
    have h2' : u ∈ ({vv x, vv (x + 1)} : Set V3) := hx ▸ h1'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2'
    exact h2'
  have hw : w = vv x ∨ w = vv (x + 1) := by
    have h1' : (w:V3) ∈ ({u, w} : Set V3) := Set.mem_insert_of_mem u (Set.mem_singleton w)
    have h2' : w ∈ ({vv x, vv (x + 1)} : Set V3) := hx ▸ h1'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2'
    rcases h2' with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hres : ∀ n : ℕ, (n + 1) % s.k = (n % s.k + 1) % s.k := fun n =>
    (Nat.mod_add_mod n s.k 1).symm
  have huw : u ≠ w := NOT_EQ_DIAG_p35 s p q u w vv hscs0 hdiag0 _hdist hp hq hBB
  rcases hu with hu | hu
  · rcases hw with hw | hw
    · -- u = vv x, w = vv x → u = w
      exact huw (hu.trans hw.symm)
    · -- u = vv x, w = vv (x + 1)
      have hxP : vv (x % s.k) = u := by rw [hpe, hu]
      have hxQ : vv ((x + 1) % s.k) = w := by rw [hpe, hw]
      by_cases hxp : x % s.k = p % s.k
      · have h1x : vv ((x + 1) % s.k) = vv (q % s.k) := hxQ.trans hq.symm
        have h2x : (x + 1) % s.k = q % s.k := by
          by_contra hne2
          exact absurd h1x (hvvinj ((x + 1) % s.k) (q % s.k)
            (Nat.mod_lt _ hk0) hQ hne2)
        exact h2 (by rw [hres p, ← hxp, ← hres x, h2x])
      · have hdx : vv (x % s.k) = u := by rw [hpe, hu]
        have hAb := (hBB.2.2.1 (x % s.k) (p % s.k)).1
        rw [hdx, hp, dist_self] at hAb
        have h2le := hd2 (x % s.k) (p % s.k) ⟨Nat.mod_lt _ hk0, hP, hxp⟩
        linarith
  · rcases hw with hw | hw
    · -- u = vv (x + 1), w = vv x
      have hxP : vv ((x + 1) % s.k) = u := by rw [hpe, hu]
      have hxQ : vv (x % s.k) = w := by rw [hpe, hw]
      by_cases hxq : x % s.k = q % s.k
      · have h1x : vv ((x + 1) % s.k) = vv (p % s.k) := hxP.trans hp.symm
        have h2x : (x + 1) % s.k = p % s.k := by
          by_contra hne2
          exact absurd h1x (hvvinj ((x + 1) % s.k) (p % s.k)
            (Nat.mod_lt _ hk0) hP hne2)
        exact h3 (by rw [hres q, ← hxq, ← hres x, h2x])
      · have hdx : vv (x % s.k) = w := by rw [hpe, hw]
        have hAb := (hBB.2.2.1 (x % s.k) (q % s.k)).1
        rw [hdx, hq, dist_self] at hAb
        have h2le := hd2 (x % s.k) (q % s.k) ⟨Nat.mod_lt _ hk0, hQ, hxq⟩
        linarith
    · -- u = vv (x + 1), w = vv (x + 1) → u = w
      exact huw (hu.trans hw.symm)

/-- HOL `SCS_K_LE_6` (QKNVMLB.hl:3724). -/
theorem SCS_K_LE_6_p35 (s : ScsV39) (h : isScsV39 s) : s.k ≤ 6 := h.2.2.1

/-! ## Section A helpers (patch: insert after LA35:453, before :455) -/

/-- `Classical.epsilon` collapse under a uniqueness hypothesis (LA5
`epsilonFixed` pattern; local copy — LA5 not importable here). -/
theorem epsFixed_p35 {α : Type*} [Nonempty α] {pr : α → Prop} {a : α}
    (hpa : pr a) (huniq : ∀ y, pr y → y = a) : Classical.epsilon pr = a := by
  by_contra hne
  exact hne (huniq _ (Classical.epsilon_spec ⟨a, hpa⟩))

/-- Window injectivity of `vv` (twin of `VV_INJ_p35`, LA35:517; duplicated as
a private helper because the orbit lemma is needed before :517). -/
theorem vvInjAux_p35 (s : ScsV39) (vv : ℕ → V3) (hscs : isScsV39 s)
    (hBB : BBsV39 s vv) : ∀ i j, i < s.k → j < s.k → i ≠ j → vv i ≠ vv j := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdiag2, -, -, -, -, -⟩ := hscs
  intro i j hi hj hne he
  have h2 : (2 : ℝ) ≤ s.a i j := hdiag2 i j ⟨hi, hj, hne⟩
  have h3 : s.a i j ≤ dist (vv i) (vv j) := (hBB.2.2.1 i j).1
  rw [he, dist_self] at h3
  linarith

/-- Equal `vv`-values have equal residues (periodicity + window injectivity). -/
theorem vvModEq_p35 {vv : ℕ → V3} {k : ℕ} (hk0 : 0 < k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j) {i j : ℕ} (h : vv i = vv j) :
    i % k = j % k := by
  by_contra hne
  have h1 : vv (i % k) = vv (j % k) := by
    rw [periodic_mod_eq_p23 hper i, periodic_mod_eq_p23 hper j, h]
  exact hinj (i % k) (j % k) (Nat.mod_lt i hk0) (Nat.mod_lt j hk0) hne h1

/-- Successor respects residue equality (periodicity). -/
theorem vvStep_p35 {vv : ℕ → V3} {k : ℕ} (hper : Periodic vv k) {i j : ℕ}
    (h : i % k = j % k) : vv (i + 1) = vv (j + 1) := by
  have e1 : (i + 1) % k = (i % k + 1) % k := by simp [Nat.add_mod]
  have e2 : (j + 1) % k = (j % k + 1) % k := by simp [Nat.add_mod]
  rw [← periodic_mod_eq_p23 hper (i + 1), ← periodic_mod_eq_p23 hper (j + 1), e1, e2, h]

/-- Predecessor respects successor-residue equality. -/
theorem vvModPred_p35 {k : ℕ} {i j : ℕ} (hk0 : 0 < k)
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

/-- Mod-k cancellation of a common summand. -/
theorem modAddCancel_p35 {k a b c : ℕ} (h : (a + c) % k = (b + c) % k) :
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

/-- Cyclic-fan dart determinism: the rho-successor of a first coordinate is
unique (`vv`-fan specialization of HOL `DETER_RHO_NODE`, local_lemmas.hl:3093;
the local-fan detour is replaced by periodicity + injectivity). -/
theorem vvRhoDet_p35 {vv : ℕ → V3} {FF : Set (V3 × V3)} {k : ℕ}
    (hk0 : 0 < k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    {a b : V3} (hab : (a, b) ∈ FF) : rhoNode1 FF a = b := by
  refine epsFixed_p35 hab ?_
  intro y hy
  rw [← hFF] at hab hy
  obtain ⟨i, hi⟩ := hab
  obtain ⟨j, hj⟩ := hy
  have hia : vv i = a := congrArg Prod.fst hi
  have hib : vv (i + 1) = b := congrArg Prod.snd hi
  have hja : vv j = a := congrArg Prod.fst hj
  have hjy : vv (j + 1) = y := congrArg Prod.snd hj
  have hmod := vvModEq_p35 hk0 hper hinj (hia.trans hja.symm)
  have hstep := vvStep_p35 hper hmod
  rw [← hjy, ← hstep]
  exact hib

/-- Cyclic-fan dart determinism, mirror direction (`ivs_rho_node1`). -/
theorem vvIvsDet_p35 {vv : ℕ → V3} {FF : Set (V3 × V3)} {k : ℕ}
    (hk0 : 0 < k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    {a b : V3} (hab : (a, b) ∈ FF) : ivsRhoNode1 FF b = a := by
  refine epsFixed_p35 hab ?_
  intro c hc
  rw [← hFF] at hab hc
  obtain ⟨i, hi⟩ := hab
  obtain ⟨j, hj⟩ := hc
  have hia : vv i = a := congrArg Prod.fst hi
  have hib : vv (i + 1) = b := congrArg Prod.snd hi
  have hjc : vv j = c := congrArg Prod.fst hj
  have hjb : vv (j + 1) = b := congrArg Prod.snd hj
  have hmod1 := vvModEq_p35 hk0 hper hinj (hib.trans hjb.symm)
  have hmod2 := vvModPred_p35 hk0 hmod1
  rw [← hjc, ← periodic_mod_eq_p23 hper j, ← hmod2, periodic_mod_eq_p23 hper i]
  exact hia

/-- The rho-orbit follows the cyclic `vv` ordering (HOL `VV_SUC_EQ_RHO_NODE`
conclusion, QKNVMLB.hl:4024). -/
theorem vvOrbit_p35 {vv : ℕ → V3} {FF : Set (V3 × V3)} {k : ℕ}
    (hk0 : 0 < k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (a : V3) (p1 : ℕ) (hp1 : vv p1 = a) :
    ∀ m, (rhoNode1 FF)^[m] a = vv (m + p1) := by
  intro m
  induction m with
  | zero => simpa using hp1.symm
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hdart : (vv (n + p1), vv (n + 1 + p1)) ∈ FF := by
        rw [← hFF]
        refine Set.mem_range.mpr ⟨n + p1, ?_⟩
        show (vv (n + p1), vv (n + p1 + 1)) = (vv (n + p1), vv (n + 1 + p1))
        rw [Nat.add_right_comm n p1 1]
      exact vvRhoDet_p35 hk0 hper hinj hFF hdart

end Kepler.Text
