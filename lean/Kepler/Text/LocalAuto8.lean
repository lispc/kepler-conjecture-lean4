/-
  Kepler.Text.LocalAuto8 — Local Fan chapter: the `stable_sy` covering kit.
  HOL provenance: HDPLYGY.hl, Local_lemmas.hl, MTUWLUN.hl, dih2k.hl, localization.hl/NKEZBFC.hl
-/

import Kepler.Text.Polytope
import Kepler.Text.Fan
import Kepler.Text.PackingAuto2
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto4
import Mathlib

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

/-! ## `_p8` substrate: torsor / constraint / stable systems (dih2k.hl:48-70) -/

/-- HOL `torsor` (dih2k.hl:48); `s HAS_SIZE k` ↦ `Nat.card s = k`. -/
def torsor_p8 {α : Type*} (s : Set α) (k : ℕ) (f : α → α) : Prop :=
  (∀ x ∈ s, f x ∈ s) ∧ (∀ x₁ ∈ s, ∀ x₂ ∈ s, f x₁ = f x₂ → x₁ = x₂) ∧
    (∀ i x, 0 < i → i < k → x ∈ s → f^[i] x ≠ x) ∧
    (∀ x ∈ s, f^[k] x = x) ∧ Nat.card s = k

/-- HOL `constraint_system` (dih2k.hl:52); `d` is the (unused) HOL dummy. -/
def constraintSystem_p8 (k d : ℕ) (s : Set ℕ) (a b : ℕ → ℕ → ℝ)
    (J : Set (Set ℕ)) (f : ℕ → ℕ) : Prop :=
  3 ≤ k ∧ k ≤ 6 ∧ torsor_p8 s k f ∧
    (∀ i j, a i j = a j i ∧ b i j = b j i ∧ a i j ≤ b i j) ∧
    (∀ i j, a i j = a i (f^[k] j) ∧ b i j = b i (f^[k] j)) ∧
    J ⊆ {e | ∃ i ∈ s, e = {i, f i}} ∧ Nat.card J + k ≤ 6

/-- HOL `stable_system` (dih2k.hl:61). -/
def stableSystem_p8 (k d : ℕ) (s : Set ℕ) (a b : ℕ → ℕ → ℝ)
    (J : Set (Set ℕ)) (f : ℕ → ℕ) : Prop :=
  constraintSystem_p8 k d s a b J f ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 ≤ a i j) ∧
    (∀ i ∈ s, a i i = 0 ∧ b i (f i) ≤ cstab) ∧
    (∀ i j, {i, j} ∈ J → a i j = Real.sqrt 8 ∧ b i j = cstab)

/-- HOL `stable_sy` (HDPLYGY.hl:204): the subtype of 7-tuples satisfying
`stable_system`; projections are the fields (`stable_sy_lemma` = `stable`). -/
structure StableSy where
  k : ℕ
  d : ℕ
  I : Set ℕ
  a : ℕ → ℕ → ℝ
  b : ℕ → ℕ → ℝ
  J : Set (Set ℕ)
  f : ℕ → ℕ
  stable : stableSystem_p8 k d I a b J f

/-! ## `_p8` substrate: the ear kit (HDPLYGY.hl:35-238) -/

/-! ## `_p8` substrate: slice kit and EJRCFJD (localization.hl, NKEZBFC.hl) -/

/-! ## The 14 MTUWLUN definitions (MTUWLUN.hl:45-178) -/

/-! ## Row helpers -/

/-! ## Mechanical theorems (proved) -/

/-! ## The row-slicing matrices (MTUWLUN.hl:2101-2209) -/

/-! ## The `rho_node1` row-cycle kit (MTUWLUN.hl:2214-2274) -/

end Kepler.Text
