/-
Kepler.Text.TaylorSecond.NLI6.Cover6 — lane `c549-cover6-checker-w1`
(C549 G3, 2026-11-30).  Zero-landing pilot.

`QR`-endpoint 6D cover tree with a Bool coverage checker, plus a synthetic
16-leaf pilot.

Why a new tree: the existing cover layers (`Kepler.Interval.PosTree`,
`HullTreeC`, `NliKit.BoxTree`) are dyadic (`DInterval` / `DC`), but the C549
target box `[4, 6.3504]^6` has `6.3504 = 3969/625`, whose denominator is not a
power of two, so those types cannot carry it exactly.  `Box6` stores exact
rationals as `QR` offset-denominator pairs (`Wt0JetKit:30`), so every endpoint
comparison is an `Int`/`Nat` structural equality: no `Dyadic.ble` recomputing
`2^(Δe)`, no real arithmetic, no `Rat` normalization.

`PosTree6` carries at each leaf the already-proven pointwise theorem
`∀ x, b.mem x → P x`; `coversB` checks that every internal node's two children
are its exact split at the `QR` cut point (all other coordinates equal); and
`covers_point` returns the leaf theorem by structural induction.  This is the
`PosTree` pattern with `QR` boxes and no `IExpr` dependence; it never touches
`sRoot` or any leaf certificate (G3 boundary: coverage checker + pilot only).

Pilot: the depth-4 midpoint split of `[2, 63/25]^6 = [2, 2.52]^6` (the
`lpIneqStatement_089` y-box) along dimensions 0..3 at the exact midpoint
`113/50`, 16 leaves, every endpoint an exact `QR` literal; the 16 leaf
theorems are abstract hypotheses over an arbitrary `P`.  One kernel reduction
checks the whole tree (`rfl`; `decide +kernel` also passes on a closed copy);
the root theorem returns the leaf theorem through `covers_point`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; the only evaluation is
the kernel reduction of `coversB` in `Pilot.pilot_coversB`.  Audit at the tail.
-/
import Kepler.Text.TaylorSecond.Wt0W.Wt0JetKit
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text.TaylorSecond.Wt0Jet

/-! ## 1. Boxes with exact rational (`QR`) endpoints -/

/-- Axis-aligned 6D box; endpoints are exact rationals in `QR` form
(`n / (d + 1)`), so all endpoint comparisons are structural on `Int`/`Nat`. -/
structure Box6 where
  lo : Fin 6 → QR
  hi : Fin 6 → QR

namespace Box6

/-- Real membership: both `QR.toQ` endpoints, coerced to `ℝ`, bound each
coordinate. -/
def mem (b : Box6) (x : Fin 6 → ℝ) : Prop :=
  ∀ i, ((b.lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((b.hi i).toQ : ℝ)

end Box6

/-! ## 2. Exact split certificate and its Bool checker -/

/-- Prop-level split certificate: `bl`/`br` differ from the parent `b` only
on the cut coordinate `d`, where they are exactly `[lo, c]` and `[c, hi]`
(closed at the shared cut). -/
def splitOK (b bl br : Box6) (d : Fin 6) (c : QR) : Prop :=
  (∀ i, i ≠ d → bl.lo i = b.lo i ∧ bl.hi i = b.hi i ∧
                br.lo i = b.lo i ∧ br.hi i = b.hi i) ∧
  (bl.lo d = b.lo d ∧ bl.hi d = c ∧ br.lo d = c ∧ br.hi d = b.hi d)

/-- Bool-valued split checker (mirrors `splitOK`; every comparison is a
decidable `QR` equality). -/
def splitOKB (b bl br : Box6) (d : Fin 6) (c : QR) : Bool :=
  ((List.finRange 6).all fun i =>
      decide (i ≠ d → bl.lo i = b.lo i ∧ bl.hi i = b.hi i ∧
                        br.lo i = b.lo i ∧ br.hi i = b.hi i)) &&
    decide (bl.lo d = b.lo d ∧ bl.hi d = c ∧ br.lo d = c ∧ br.hi d = b.hi d)

/-- **Soundness of `splitOKB`** (same bridge pattern as `CertBool`). -/
theorem splitOKB_sound {b bl br : Box6} {d : Fin 6} {c : QR}
    (h : splitOKB b bl br d c = true) : splitOK b bl br d c := by
  simp only [splitOKB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨fun i hi => of_decide_eq_true (h1 i (List.mem_finRange i)) hi,
    of_decide_eq_true h2⟩

/-! ## 3. Leaf-carrying cover tree -/

/-- Bisection tree whose leaves carry the pointwise theorem `P` on their box.
A node stores the parent box, the split dimension and the exact `QR` cut. -/
inductive PosTree6 (P : (Fin 6 → ℝ) → Prop) where
  | leaf (b : Box6) (h : ∀ x, b.mem x → P x) : PosTree6 P
  | node (b : Box6) (d : Fin 6) (c : QR) (l r : PosTree6 P) : PosTree6 P

namespace PosTree6

/-- The box of a node (root included). -/
def box {P : (Fin 6 → ℝ) → Prop} : PosTree6 P → Box6
  | .leaf b _ => b
  | .node b _ _ _ _ => b

/-- Bool-valued cover checker: every internal node's children are its exact
split at the cut point, recursively. -/
def coversB {P : (Fin 6 → ℝ) → Prop} : PosTree6 P → Bool
  | .leaf _ _ => true
  | .node b d c l r =>
      Bool.and (splitOKB b l.box r.box d c) (Bool.and l.coversB r.coversB)

/-- **Point coverage**: a passing Bool check places every real point of the
root box inside some leaf, returning that leaf's theorem.  Structural
induction; no `List.all` of per-leaf facts (contrast `CellSound.checkCell`). -/
theorem covers_point {P : (Fin 6 → ℝ) → Prop} (t : PosTree6 P)
    (hcov : t.coversB = true) {x : Fin 6 → ℝ} (hx : t.box.mem x) : P x := by
  induction t with
  | leaf b hb => exact hb x hx
  | node b d c l r ihl ihr =>
    have h' : Bool.and (splitOKB b l.box r.box d c)
        (Bool.and l.coversB r.coversB) = true := hcov
    simp only [Bool.and_eq_true] at h'
    obtain ⟨hs, hl, hr⟩ := h'
    have hs' := splitOKB_sound hs
    by_cases hcase : x d ≤ (c.toQ : ℝ)
    · refine ihl hl ?_
      intro i
      by_cases hid : i = d
      · subst hid
        exact ⟨by rw [hs'.2.1]; exact (hx i).1,
          by rw [hs'.2.2.1]; exact hcase⟩
      · obtain ⟨h1, h2, _, _⟩ := hs'.1 i hid
        exact ⟨by rw [h1]; exact (hx i).1, by rw [h2]; exact (hx i).2⟩
    · refine ihr hr ?_
      intro i
      by_cases hid : i = d
      · subst hid
        exact ⟨by rw [hs'.2.2.2.1]; exact le_of_lt (not_le.mp hcase),
          by rw [hs'.2.2.2.2]; exact (hx i).2⟩
      · obtain ⟨_, _, h3, h4⟩ := hs'.1 i hid
        exact ⟨by rw [h3]; exact (hx i).1, by rw [h4]; exact (hx i).2⟩

end PosTree6

/-! ## 4. Pilot: depth-4 midpoint split of `[2, 63/25]^6` (16 leaves)

The root box is `[2, 2.52]^6` (`2.52 = 63/25`, the `lpIneqStatement_089`
y-box).  Splitting dimensions 0,1,2,3 in turn at the exact midpoint
`(2 + 63/25)/2 = 113/50` yields the 16 depth-4 shards (dims 4,5 stay whole);
every endpoint is an exact `QR` literal: `2/1`, `113/50`, `63/25`.  The 16
leaf theorems are abstract hypotheses over an arbitrary `P`. -/

namespace Pilot

/-- `2 / 1`. -/
def q2 : QR := ⟨2, 0⟩

/-- `113 / 50`, the exact midpoint of `2` and `63/25`. -/
def qc : QR := ⟨113, 49⟩

/-- `63 / 25 = 2.52`. -/
def qH : QR := ⟨63, 24⟩

/-- A box from its twelve `QR` endpoint literals (`lo` 0..5, then `hi` 0..5). -/
def mkBox (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) : Box6 :=
  ⟨![l0, l1, l2, l3, l4, l5], ![h0, h1, h2, h3, h4, h5]⟩

/-! ### The 31 boxes (root, 14 internal nodes, 16 leaves) -/

/-- Root box `[2, 63/25]^6`. -/
def boxR : Box6 := mkBox q2 q2 q2 q2 q2 q2 qH qH qH qH qH qH
def box0 : Box6 := mkBox q2 q2 q2 q2 q2 q2 qc qH qH qH qH qH
def box1 : Box6 := mkBox qc q2 q2 q2 q2 q2 qH qH qH qH qH qH
def box00 : Box6 := mkBox q2 q2 q2 q2 q2 q2 qc qc qH qH qH qH
def box01 : Box6 := mkBox q2 qc q2 q2 q2 q2 qc qH qH qH qH qH
def box10 : Box6 := mkBox qc q2 q2 q2 q2 q2 qH qc qH qH qH qH
def box11 : Box6 := mkBox qc qc q2 q2 q2 q2 qH qH qH qH qH qH
def box000 : Box6 := mkBox q2 q2 q2 q2 q2 q2 qc qc qc qH qH qH
def box001 : Box6 := mkBox q2 q2 qc q2 q2 q2 qc qc qH qH qH qH
def box010 : Box6 := mkBox q2 qc q2 q2 q2 q2 qc qH qc qH qH qH
def box011 : Box6 := mkBox q2 qc qc q2 q2 q2 qc qH qH qH qH qH
def box100 : Box6 := mkBox qc q2 q2 q2 q2 q2 qH qc qc qH qH qH
def box101 : Box6 := mkBox qc q2 qc q2 q2 q2 qH qc qH qH qH qH
def box110 : Box6 := mkBox qc qc q2 q2 q2 q2 qH qH qc qH qH qH
def box111 : Box6 := mkBox qc qc qc q2 q2 q2 qH qH qH qH qH qH
def box0000 : Box6 := mkBox q2 q2 q2 q2 q2 q2 qc qc qc qc qH qH
def box0001 : Box6 := mkBox q2 q2 q2 qc q2 q2 qc qc qc qH qH qH
def box0010 : Box6 := mkBox q2 q2 qc q2 q2 q2 qc qc qH qc qH qH
def box0011 : Box6 := mkBox q2 q2 qc qc q2 q2 qc qc qH qH qH qH
def box0100 : Box6 := mkBox q2 qc q2 q2 q2 q2 qc qH qc qc qH qH
def box0101 : Box6 := mkBox q2 qc q2 qc q2 q2 qc qH qc qH qH qH
def box0110 : Box6 := mkBox q2 qc qc q2 q2 q2 qc qH qH qc qH qH
def box0111 : Box6 := mkBox q2 qc qc qc q2 q2 qc qH qH qH qH qH
def box1000 : Box6 := mkBox qc q2 q2 q2 q2 q2 qH qc qc qc qH qH
def box1001 : Box6 := mkBox qc q2 q2 qc q2 q2 qH qc qc qH qH qH
def box1010 : Box6 := mkBox qc q2 qc q2 q2 q2 qH qc qH qc qH qH
def box1011 : Box6 := mkBox qc q2 qc qc q2 q2 qH qc qH qH qH qH
def box1100 : Box6 := mkBox qc qc q2 q2 q2 q2 qH qH qc qc qH qH
def box1101 : Box6 := mkBox qc qc q2 qc q2 q2 qH qH qc qH qH qH
def box1110 : Box6 := mkBox qc qc qc q2 q2 q2 qH qH qH qc qH qH
def box1111 : Box6 := mkBox qc qc qc qc q2 q2 qH qH qH qH qH qH

/-- The 16 depth-4 leaf boxes, in binary order `0000 … 1111`. -/
def leafBox : Fin 16 → Box6 :=
  ![box0000, box0001, box0010, box0011, box0100, box0101, box0110, box0111,
    box1000, box1001, box1010, box1011, box1100, box1101, box1110, box1111]

/-- The depth-4 tree: dimension `k` is split at depth `k` (0..3), cut
`113/50` everywhere, dims 4,5 whole. -/
def pilotTree {P : (Fin 6 → ℝ) → Prop}
    (h : ∀ j : Fin 16, ∀ x, (leafBox j).mem x → P x) : PosTree6 P :=
  (.node boxR 0 qc
    (.node box0 1 qc
      (.node box00 2 qc
        (.node box000 3 qc
          (.leaf box0000 (h 0))
          (.leaf box0001 (h 1)))
        (.node box001 3 qc
          (.leaf box0010 (h 2))
          (.leaf box0011 (h 3))))
      (.node box01 2 qc
        (.node box010 3 qc
          (.leaf box0100 (h 4))
          (.leaf box0101 (h 5)))
        (.node box011 3 qc
          (.leaf box0110 (h 6))
          (.leaf box0111 (h 7)))))
    (.node box1 1 qc
      (.node box10 2 qc
        (.node box100 3 qc
          (.leaf box1000 (h 8))
          (.leaf box1001 (h 9)))
        (.node box101 3 qc
          (.leaf box1010 (h 10))
          (.leaf box1011 (h 11))))
      (.node box11 2 qc
        (.node box110 3 qc
          (.leaf box1100 (h 12))
          (.leaf box1101 (h 13)))
        (.node box111 3 qc
          (.leaf box1110 (h 14))
          (.leaf box1111 (h 15))))))

/-- One kernel reduction checks the whole 16-leaf tree.  (`decide` itself is
unavailable here: the tactic rejects goals with free variables — the abstract
leaf hypothesis `h` — even with `+kernel`; `rfl` performs the same kernel
reduction of `coversB`.) -/
theorem pilot_coversB {P : (Fin 6 → ℝ) → Prop}
    (h : ∀ j : Fin 16, ∀ x, (leafBox j).mem x → P x) :
    (pilotTree h).coversB = true := by
  rfl

/-- Root theorem: every point of the root box `[2, 63/25]^6` lies in some
leaf, so the leaf theorem `P` holds there. -/
theorem pilot_root {P : (Fin 6 → ℝ) → Prop}
    (h : ∀ j : Fin 16, ∀ x, (leafBox j).mem x → P x)
    (x : Fin 6 → ℝ) (hx : boxR.mem x) : P x :=
  PosTree6.covers_point (pilotTree h) (pilot_coversB h) (x := x) hx

end Pilot

/-! ## 5. Axiom audit -/

#print axioms splitOKB_sound
#print axioms PosTree6.covers_point
#print axioms Pilot.pilot_coversB
#print axioms Pilot.pilot_root
