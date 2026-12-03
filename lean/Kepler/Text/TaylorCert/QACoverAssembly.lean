/-
Kepler.Text.TaylorCert.QACoverAssembly — lane `qitnpea-align-assembly-w1` (2026-12-03).

**Cover-tree assembly skeleton** for `bank_QITNPEA1_1_2` (γ4 disjunct):

* `stmtBox` — the statement box of `bank_QITNPEA1tmpl 1 2`;
* `G4Leaf` — one cover leaf: a rational box, its containment in the statement
  box, and the γ4 conclusion `γ4/2 > 0.0057` on it (what the per-leaf exact
  `checkNLI6M` + alignment deliver, cf. `QAL0000Leaf.L0000LocalBank`);
* `CoverTree` + `okB`/`ok` — midpoint bisection tree with a `decide`-checkable
  split invariant (the cover search's `Cover6.splitOKB` shape);
* `covers_point` — every point of the root box lies in some leaf;
* `assembly_stmt` / `assembly_bank` — a valid tree whose root contains
  `stmtBox` proves `bank_QITNPEA1tmpl 1 2`;
* `stmtBox_subset_coverRoot` — the pilot cover root
  `(2.4635,2,2.4635,2.6508,2,2)..(2.6508,2.46352,2.6508,2.8284272,2.46352,2.46352)`
  contains `stmtBox` (the only non-`rfl` inputs are
  `NliBanks17.nb17_two_hminus_bounds` and `√8 ≤ 2.8284272`).

The **remaining obligation** for the full γ4 assembly is exactly one `G4Leaf`
per cover box (513 for the tag-10 fleet's certified g4 cover): 1 proved here
(`L0000`), 512 pending (each needs its own exact `checkNLI6M`-style kernel
run or the packed-terminal route; see `GAP.md` §5 and `DELIVERY.md`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaAlignKit
import Kepler.Nli.Banks.Rest.NliBanks17
import Kepler.Text.PackingAuto21

namespace Kepler.Text.QitnpeaAlign

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. Leaves (the statement box / box membership live in `QitnpeaAlignKit`) -/

/-- One cover leaf: a rational box and the γ4 disjunct on the intersection of
that box with the statement box (the cover root is a superset of `stmtBox`, so
leaf boxes may stick out and the statement hypotheses must be carried). -/
structure G4Leaf where
  lo : Fin 6 → ℚ
  hi : Fin 6 → ℚ
  hpos : ∀ x, boxMem lo hi x → stmtBox x →
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057

/-! ## 2. Midpoint bisection cover tree -/

/-- Left child's lower corner. -/
def splitLo (lo _hi : Fin 6 → ℚ) (_d : Fin 6) : Fin 6 → ℚ := lo

/-- Left child's upper corner (midpoint on `d`). -/
def splitHi (lo hi : Fin 6 → ℚ) (d : Fin 6) : Fin 6 → ℚ :=
  fun i => if i = d then (lo i + hi i) / 2 else hi i

/-- Right child's lower corner (midpoint on `d`). -/
def splitLoR (lo hi : Fin 6 → ℚ) (d : Fin 6) : Fin 6 → ℚ :=
  fun i => if i = d then (lo i + hi i) / 2 else lo i

/-- Right child's upper corner. -/
def splitHiR (_lo hi : Fin 6 → ℚ) (_d : Fin 6) : Fin 6 → ℚ := hi

/-- A bisection cover tree over rational boxes. -/
inductive CoverTree where
  | leaf (b : G4Leaf)
  | node (lo hi : Fin 6 → ℚ) (d : Fin 6) (l r : CoverTree)

namespace CoverTree

/-- The tree's own box (lower corner). -/
def boxLo : CoverTree → Fin 6 → ℚ
  | .leaf b => b.lo
  | .node lo _ _ _ _ => lo

/-- The tree's own box (upper corner). -/
def boxHi : CoverTree → Fin 6 → ℚ
  | .leaf b => b.hi
  | .node _ hi _ _ _ => hi

/-- Boolean split invariant (kernel-decidable on the stored rationals). -/
def okB : CoverTree → Bool
  | .leaf _ => true
  | .node lo hi d l r =>
      decide (boxLo l = splitLo lo hi d) && decide (boxHi l = splitHi lo hi d) &&
      decide (boxLo r = splitLoR lo hi d) && decide (boxHi r = splitHiR lo hi d) &&
      okB l && okB r

/-- Propositional split invariant. -/
def ok : CoverTree → Prop
  | .leaf _ => True
  | .node lo hi d l r =>
      boxLo l = splitLo lo hi d ∧ boxHi l = splitHi lo hi d ∧
      boxLo r = splitLoR lo hi d ∧ boxHi r = splitHiR lo hi d ∧ ok l ∧ ok r

theorem ok_of_okB : ∀ (t : CoverTree), t.okB = true → t.ok
  | .leaf _, _ => trivial
  | .node lo hi d l r, h => by
    simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨h1, h2, h3, h4, ok_of_okB l h5, ok_of_okB r h6⟩

/-- Point coverage: every point of the root box lies in some leaf, with that
leaf's positivity evidence. -/
theorem covers_point (t : CoverTree) (hok : t.ok) (x : Fin 6 → ℝ)
    (hx : boxMem t.boxLo t.boxHi x) :
    ∃ b : G4Leaf, boxMem b.lo b.hi x ∧
      ∀ y, boxMem b.lo b.hi y → stmtBox y →
        gamma4fgcy (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun / 2 > 0.0057 := by
  induction t generalizing x with
  | leaf b => exact ⟨b, by simpa [boxLo, boxHi] using hx, b.hpos⟩
  | node lo hi d l r ihl ihr =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
    by_cases hc : x d ≤ (((lo d + hi d) / 2 : ℚ) : ℝ)
    · refine ihl h5 x ?_
      intro i
      obtain ⟨hil, hih⟩ := hx i
      by_cases hid : i = d
      · subst hid
        refine ⟨?_, ?_⟩
        · show (boxLo l i : ℝ) ≤ x i
          rw [h1]; simp only [splitLo]
          exact hil
        · show x i ≤ (boxHi l i : ℝ)
          rw [h2]; simp only [splitHi, if_pos rfl]
          exact hc
      · refine ⟨?_, ?_⟩
        · show (boxLo l i : ℝ) ≤ x i
          rw [h1]; simp only [splitLo]
          exact hil
        · show x i ≤ (boxHi l i : ℝ)
          rw [h2]; simp only [splitHi, if_neg hid]
          exact hih
    · refine ihr h6 x ?_
      intro i
      obtain ⟨hil, hih⟩ := hx i
      by_cases hid : i = d
      · subst hid
        refine ⟨?_, ?_⟩
        · show (boxLo r i : ℝ) ≤ x i
          rw [h3]; simp only [splitLoR, if_pos rfl]
          exact le_of_lt (not_le.mp hc)
        · show x i ≤ (boxHi r i : ℝ)
          rw [h4]; simp only [splitHiR]
          exact hih
      · refine ⟨?_, ?_⟩
        · show (boxLo r i : ℝ) ≤ x i
          rw [h3]; simp only [splitLoR, if_neg hid]
          exact hil
        · show x i ≤ (boxHi r i : ℝ)
          rw [h4]; simp only [splitHiR]
          exact hih

end CoverTree

/-! ## 3. Assembly -/

/-- A valid covering tree whose root contains `stmtBox` proves the γ4 disjunct
on the whole statement box. -/
theorem assembly_stmt (t : CoverTree) (hok : t.ok)
    (hsub : ∀ x, stmtBox x → boxMem t.boxLo t.boxHi x) :
    ∀ x, stmtBox x →
      gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 := by
  intro x hx
  obtain ⟨b, hb, hpos⟩ := t.covers_point hok x (hsub x hx)
  exact hpos x hb hx

/-- The γ4 disjunct on the statement box implies `bank_QITNPEA1tmpl 1 2`. -/
theorem assembly_bank
    (h : ∀ x, stmtBox x →
      gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057) :
    bank_QITNPEA1tmpl 1 2 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  left
  have hb := h ![y1, y2, y3, y4, y5, y6]
    ⟨h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h⟩
  have e : (1 : ℝ) + bankGenMid 1 + bankGenMid 2 = 2 := by norm_num [bankGenMid]
  simpa [e] using hb

/-! ## 4. The pilot cover root contains the statement box -/

/-- The pilot cover root box (112-pilot `cover_single_float.json`), lower corner. -/
def coverRootLo : Fin 6 → ℚ := fun i =>
  if i = 0 then (4927 : ℚ) / 2000 else if i = 1 then (2 : ℚ) else if i = 2 then (4927 : ℚ) / 2000 else if i = 3 then (6627 : ℚ) / 2500 else if i = 4 then (2 : ℚ) else (2 : ℚ)

/-- The pilot cover root box, upper corner. -/
def coverRootHi : Fin 6 → ℚ := fun i =>
  if i = 0 then (6627 : ℚ) / 2500 else if i = 1 then (15397 : ℚ) / 6250 else if i = 2 then (6627 : ℚ) / 2500 else if i = 3 then (1767767 : ℚ) / 625000 else if i = 4 then (15397 : ℚ) / 6250 else (15397 : ℚ) / 6250

theorem coverRootLo_0 : ((coverRootLo 0 : ℚ) : ℝ) = (2.4635 : ℝ) := by
  have h : coverRootLo 0 = (4927 : ℚ) / 2000 := by decide +kernel
  rw [h]; norm_num
theorem coverRootHi_0 : ((coverRootHi 0 : ℚ) : ℝ) = (2.6508 : ℝ) := by
  have h : coverRootHi 0 = (6627 : ℚ) / 2500 := by decide +kernel
  rw [h]; norm_num
theorem coverRootLo_1 : ((coverRootLo 1 : ℚ) : ℝ) = (2 : ℝ) := by
  have h : coverRootLo 1 = (2 : ℚ) := by decide +kernel
  rw [h]; norm_num
theorem coverRootHi_1 : ((coverRootHi 1 : ℚ) : ℝ) = (2.46352 : ℝ) := by
  have h : coverRootHi 1 = (15397 : ℚ) / 6250 := by decide +kernel
  rw [h]; norm_num
theorem coverRootLo_2 : ((coverRootLo 2 : ℚ) : ℝ) = (2.4635 : ℝ) := by
  have h : coverRootLo 2 = (4927 : ℚ) / 2000 := by decide +kernel
  rw [h]; norm_num
theorem coverRootHi_2 : ((coverRootHi 2 : ℚ) : ℝ) = (2.6508 : ℝ) := by
  have h : coverRootHi 2 = (6627 : ℚ) / 2500 := by decide +kernel
  rw [h]; norm_num
theorem coverRootLo_3 : ((coverRootLo 3 : ℚ) : ℝ) = (2.6508 : ℝ) := by
  have h : coverRootLo 3 = (6627 : ℚ) / 2500 := by decide +kernel
  rw [h]; norm_num
theorem coverRootHi_3 : ((coverRootHi 3 : ℚ) : ℝ) = (2.8284272 : ℝ) := by
  have h : coverRootHi 3 = (1767767 : ℚ) / 625000 := by decide +kernel
  rw [h]; norm_num
theorem coverRootLo_4 : ((coverRootLo 4 : ℚ) : ℝ) = (2 : ℝ) := by
  have h : coverRootLo 4 = (2 : ℚ) := by decide +kernel
  rw [h]; norm_num
theorem coverRootHi_4 : ((coverRootHi 4 : ℚ) : ℝ) = (2.46352 : ℝ) := by
  have h : coverRootHi 4 = (15397 : ℚ) / 6250 := by decide +kernel
  rw [h]; norm_num
theorem coverRootLo_5 : ((coverRootLo 5 : ℚ) : ℝ) = (2 : ℝ) := by
  have h : coverRootLo 5 = (2 : ℚ) := by decide +kernel
  rw [h]; norm_num
theorem coverRootHi_5 : ((coverRootHi 5 : ℚ) : ℝ) = (2.46352 : ℝ) := by
  have h : coverRootHi 5 = (15397 : ℚ) / 6250 := by decide +kernel
  rw [h]; norm_num

/-- **Containment**: the pilot cover root box contains the statement box. -/
theorem stmtBox_subset_coverRoot {x : Fin 6 → ℝ} (hx : stmtBox x) :
    boxMem coverRootLo coverRootHi x := by
  obtain ⟨h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h⟩ := hx
  have hm := two_hminus_bounds
  have hp : hplus = (1.3254 : ℝ) := hplus_eq
  have hs8 : Real.sqrt 8 ≤ (2.8284272 : ℝ) := sqrt8_le_cover
  intro i
  fin_cases i <;> refine ⟨?_, ?_⟩
  · change ((coverRootLo 0 : ℚ) : ℝ) ≤ x 0
    rw [coverRootLo_0]; linarith [hm.1]
  · change x 0 ≤ ((coverRootHi 0 : ℚ) : ℝ)
    rw [coverRootHi_0]; linarith [hp]
  · change ((coverRootLo 1 : ℚ) : ℝ) ≤ x 1
    rw [coverRootLo_1]; linarith
  · change x 1 ≤ ((coverRootHi 1 : ℚ) : ℝ)
    rw [coverRootHi_1]; linarith [hm.2]
  · change ((coverRootLo 2 : ℚ) : ℝ) ≤ x 2
    rw [coverRootLo_2]; linarith [hm.1]
  · change x 2 ≤ ((coverRootHi 2 : ℚ) : ℝ)
    rw [coverRootHi_2]; linarith [hp]
  · change ((coverRootLo 3 : ℚ) : ℝ) ≤ x 3
    rw [coverRootLo_3]; linarith [hp]
  · change x 3 ≤ ((coverRootHi 3 : ℚ) : ℝ)
    rw [coverRootHi_3]; linarith [hs8]
  · change ((coverRootLo 4 : ℚ) : ℝ) ≤ x 4
    rw [coverRootLo_4]; linarith
  · change x 4 ≤ ((coverRootHi 4 : ℚ) : ℝ)
    rw [coverRootHi_4]; linarith [hm.2]
  · change ((coverRootLo 5 : ℚ) : ℝ) ≤ x 5
    rw [coverRootLo_5]; linarith
  · change x 5 ≤ ((coverRootHi 5 : ℚ) : ℝ)
    rw [coverRootHi_5]; linarith [hm.2]

#print axioms CoverTree.ok_of_okB
#print axioms CoverTree.covers_point
#print axioms assembly_stmt
#print axioms assembly_bank
#print axioms stmtBox_subset_coverRoot

end Kepler.Text.QitnpeaAlign
