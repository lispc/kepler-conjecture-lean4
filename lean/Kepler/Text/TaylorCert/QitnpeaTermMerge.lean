/-
Kepler.Text.TaylorCert.QitnpeaTermMerge — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

**The g4 + rad2 merge**: a KD-tree over the 4,270 final cover leaves
(513 g4 + 3,757 rad2 boxes) whose path-box invariant is kernel-decidable, and
the two functions the assembly needs:

* `MTree` — binary cover tree: g4 leaves are indices into `g4Leaves`, rad2
  leaves carry their box and their `yOfX rad2X > 2` bank; internal nodes carry
  the split axis;
* `MTree.okB` / `ok` / `ok_of_okB` — the split invariant (children agree on the
  non-split coordinates, touch on the split one), `decide`-checkable;
* `MTree.covers_point` — the invariant implies point coverage;
* `MTree.rad2_bank` — the rad2 disjunct from a leaf's bank;
* `mergeTree`, `rad2`, `h2`, `hcov`, `merge_bank_QITNPEA1_1_2` — **in the
  companion module `QitnpeaTermMergeTree`**: the generated 4,270-leaf tree
  (root = the pilot cover root), its rad2 box list, and the two hypotheses of
  `QitnpeaTermCover.assembly_bank_of_cover` discharged.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaTermCover
import Kepler.Text.TaylorCert.QitnpeaRad2Common

namespace Kepler.Text.QitnpeaTermMerge

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.QitnpeaAlign (QBox boxMem stmtBox G4Leaf
  coverRootLo coverRootHi stmtBox_subset_coverRoot)
open Kepler.Text.QitnpeaTerm (g4Leaves assembly_bank_of_cover)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-! ## 1. The cover tree -/

/-- Binary cover tree: `leafG4 i h` is `g4Leaves[i]`, `leafR2 lo hi bank` is a
rad2 leaf box with its bank, `node d l r` splits the parent box at `d`. -/
inductive MTree where
| leafG4 (i : Nat) (h : i < g4Leaves.length)
| leafR2 (lo hi : Fin 6 → ℚ)
    (bank : ∀ x, boxMem lo hi x → yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
| node (d : Fin 6) (l r : MTree)

namespace MTree

/-- Lower corner of the tree's box (leftmost leaf). -/
noncomputable def boxLo : MTree → Fin 6 → ℚ
  | .leafG4 i h => (g4Leaves.get ⟨i, h⟩).lo
  | .leafR2 l0 _ _ => l0
  | .node _ l _ => boxLo l

/-- Upper corner of the tree's box (rightmost leaf). -/
noncomputable def boxHi : MTree → Fin 6 → ℚ
  | .leafG4 i h => (g4Leaves.get ⟨i, h⟩).hi
  | .leafR2 _ h0 _ => h0
  | .node _ _ r => boxHi r

/-- The rad2 boxes of a tree, in leaf order. -/
noncomputable def rad2Of : MTree → List QBox
  | .leafG4 _ _ => []
  | .leafR2 l0 h0 _ => [⟨l0, h0⟩]
  | .node _ l r => rad2Of l ++ rad2Of r

/-- Decidable split invariant: the children agree on the non-split coordinates
and touch on the split one. -/
noncomputable def okB : MTree → Bool
  | .leafG4 _ _ => true
  | .leafR2 _ _ _ => true
  | .node d l r =>
      (List.finRange 6).all (fun i =>
        if i = d then decide (boxHi l i = boxLo r i)
        else decide (boxLo l i = boxLo r i) && decide (boxHi l i = boxHi r i)) &&
      okB l && okB r

/-- Propositional split invariant. -/
def ok : MTree → Prop
  | .leafG4 _ _ => True
  | .leafR2 _ _ _ => True
  | .node d l r =>
      (∀ i, i ≠ d → boxLo l i = boxLo r i ∧ boxHi l i = boxHi r i) ∧
      boxHi l d = boxLo r d ∧ ok l ∧ ok r

theorem ok_of_okB : ∀ (t : MTree), t.okB = true → t.ok
  | .leafG4 _ _, _ => trivial
  | .leafR2 _ _ _, _ => trivial
  | .node d l r, h => by
      simp only [okB, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨hprev, hl⟩, hr⟩ := h
      refine ⟨?_, ?_, ok_of_okB l hl, ok_of_okB r hr⟩
      · intro i hi
        have hh := hprev i (List.mem_finRange i)
        simpa [hi] using hh
      · simpa using hprev d (List.mem_finRange d)

/-- **Point coverage**: every point of the root box lies in a g4 leaf box or a
rad2 leaf box of the tree. -/
theorem covers_point : ∀ (t : MTree), t.ok → ∀ (x : Fin 6 → ℝ),
    boxMem t.boxLo t.boxHi x →
    (∃ b ∈ g4Leaves, boxMem b.lo b.hi x) ∨ (∃ c ∈ rad2Of t, boxMem c.lo c.hi x)
  | .leafG4 i h, _, x, hx => Or.inl ⟨g4Leaves.get ⟨i, h⟩, List.get_mem _ _, hx⟩
  | .leafR2 l0 h0 bank, _, x, hx => Or.inr ⟨⟨l0, h0⟩, by simp [rad2Of], hx⟩
  | .node dc l r, hok, x, hx => by
      obtain ⟨hother, htouch, hokl, hokr⟩ := hok
      by_cases hc : x dc ≤ (((boxLo r) dc : ℚ) : ℝ)
      · rcases covers_point l hokl x (by
          intro i
          obtain ⟨hil, hih⟩ := hx i
          refine ⟨hil, ?_⟩
          by_cases hid : i = dc
          · subst hid
            rw [htouch]
            exact hc
          · have := hother i hid
            rw [this.2]
            exact hih) with h | h
        · exact Or.inl h
        · obtain ⟨c, hc', hx'⟩ := h
          exact Or.inr ⟨c, List.mem_append_left _ hc', hx'⟩
      · rcases covers_point r hokr x (by
          intro i
          obtain ⟨hil, hih⟩ := hx i
          refine ⟨?_, hih⟩
          by_cases hid : i = dc
          · subst hid
            exact le_of_lt (not_le.mp hc)
          · have := hother i hid
            rw [← this.1]
            exact hil) with h | h
        · exact Or.inl h
        · obtain ⟨c, hc', hx'⟩ := h
          exact Or.inr ⟨c, List.mem_append_right _ hc', hx'⟩

/-- **The rad2 bank on the tree's rad2 boxes.** -/
theorem rad2_bank : ∀ (t : MTree) (x : Fin 6 → ℝ),
    (∃ c ∈ rad2Of t, boxMem c.lo c.hi x) →
      yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2
  | .leafG4 _ _, _, ⟨c, hc, _⟩ => by simp [rad2Of] at hc
  | .leafR2 l0 h0 bank, x, ⟨c, hc, hx⟩ => by
      simp only [rad2Of, List.mem_singleton] at hc
      subst hc
      exact bank x hx
  | .node _ l r, x, ⟨c, hc, hx⟩ => by
      simp only [rad2Of, List.mem_append] at hc
      rcases hc with hc | hc
      · exact rad2_bank l x ⟨c, hc, hx⟩
      · exact rad2_bank r x ⟨c, hc, hx⟩

end MTree

end Kepler.Text.QitnpeaTermMerge
