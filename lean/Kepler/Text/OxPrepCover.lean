/-
Kepler.Text.OxPrepCover — lane `ox-prep-cover-pilot-w1` (2026-12-04).

**The HOL `prep` box-splitting layer, transplanted (x space).**

HOL builds each Ox inequality on a *rational box split tree*
(`reference/flyspeck/azure/flyspeck-nat/definitions.hl:34-48`):

```
bisect_left  i d = subat i (pathL (EL i d)) d      -- [a, (a+b)/2]
bisect_right i d = subat i (pathR (EL i d)) d      -- [(a+b)/2, b]
frac_left  i r d = let (a,b) = EL i d in subat i (a, a*(1-r) + b*r) d
frac_right i r d = let (a,b) = EL i d in subat i (a*(1-r) + b*r, b) d
pathL (a,b) = (a,(a+b)/2)      pathR (a,b) = ((a+b)/2,b)
```

(`EL` is 0-based, so `bisect_right 1` acts on the *second* coordinate, `x2`.)
Each `ineqm` line of `azure/results/ineqs/ineqs0.txt` carries one root→leaf path
of these ops, and the reconstruction lane `ox-xspace-prep-recon-w1` verified
230/230 trees exactly (`out/inventory_107.tsv`).

This module is the *op-level* abstraction: a `PrepOp` is the operation, and the
cut point is **computed** from the box by exact `QR` arithmetic
(`QR.half`/`QR.lerp`), so a translated tree carries no cut data at all.  That is
the difference to `Cover6`'s `PosTree6`, where the cut is supplied as data and
checked by `splitOKB`; here the only data that needs checking is that the leaf
boxes written by the emitter *are* the computed splits (`boxEqB`).

Design notes (pilot `ox-prep-cover-pilot-w1`, DELIVERY §2):
* the box endpoints are the **rationalized outer** endpoints: HOL's root box is
  a polynomial in `hminus` (`x_i = (rational in hminus)^2`), whose upper bounds
  `4 hminus^2` are irrational, so the tree is built on a rational outer box and
  every leaf is an outer enclosure of the exact leaf (the `y`-side transfer
  `y in B_y => y*y in B_x` is done pointwise, see `OxPrepCoverInstances`).
* `Split[...]` does **not** occur in the Oxl corpus (`grep -c 'Split\[' ineqs0.txt`
  = 0, 2026-12-04) and has no semantics here: `PrepOp.splitIdx` is an interface
  marker whose `supported` flag is `false`, and `coverB` rejects it.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond
`autoImplicit false`; the only evaluation is kernel reduction of `coverB` on
concrete trees (instances) plus the structural `QR` arithmetic.
-/
import Kepler.Text.TaylorSecond.NLI6.Cover6

set_option autoImplicit false

/-! ## 1. Exact rational helpers for the two split rules -/

namespace Kepler.Text.TaylorSecond.Wt0Jet

/-- Halve a `QR` (`n/(d+1)` ↦ `n/(2(d+1))`), the exact midpoint of `pathL`/`pathR`. -/
def QR.half (a : QR) : QR := ⟨a.n, 2 * a.d + 1⟩

/-- The real value of `QR.half` is half the real value. -/
theorem toQ_half (a : QR) : (QR.half a).toQ = a.toQ / 2 := by
  unfold QR.half QR.toQ
  push_cast
  rw [div_div]
  congr 1
  ring

/-- HOL `a*(1-r) + b*r`: the `frac_left`/`frac_right` cut point. -/
def QR.lerp (a b r : QR) : QR := (a.mul (dOne.sub r)).add (b.mul r)

/-- The real value of `QR.lerp` is `a*(1-r) + b*r`. -/
theorem toQ_lerp (a b r : QR) :
    (QR.lerp a b r).toQ = a.toQ * (1 - r.toQ) + b.toQ * r.toQ := by
  unfold QR.lerp
  rw [toQ_add, toQ_mul, toQ_sub, toQ_mul, toQ_dOne]

end Kepler.Text.TaylorSecond.Wt0Jet

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text.TaylorSecond.Wt0Jet

/-! ## 2. The four prep operations (`definitions.hl:34-48`) -/

/-- A HOL prep split operation on the six x-space coordinates
(`EL` indices are 0-based, `Fin 6` mirrors that).  `splitIdx` is the interface
marker for HOL's `Split[...]` operation, which has **no** semantics here
(UNRESOLVED, and absent from the Oxl corpus). -/
inductive PrepOp where
  | bisectL (i : Fin 6)
  | bisectR (i : Fin 6)
  | fracL (i : Fin 6) (r : QR)
  | fracR (i : Fin 6) (r : QR)
  | splitIdx (i : Fin 6) (k m : Nat)
  deriving Repr, DecidableEq

namespace PrepOp

/-- The split axis. -/
def axis : PrepOp → Fin 6
  | .bisectL i => i
  | .bisectR i => i
  | .fracL i _ => i
  | .fracR i _ => i
  | .splitIdx i _ _ => i

/-- Whether the op has a cut semantics at all (`splitIdx` has none). -/
def supported : PrepOp → Bool
  | .splitIdx _ _ _ => false
  | _ => true

/-- **The exact cut point** the op makes on `B`, in `QR` arithmetic
(`pathL/pathR` for `bisect_*`, `a*(1-r)+b*r` for `frac_*`). -/
def cutQR (B : Box6) (op : PrepOp) : QR :=
  match op with
  | .bisectL i => QR.half ((B.lo i).add (B.hi i))
  | .bisectR i => QR.half ((B.lo i).add (B.hi i))
  | .fracL i r => QR.lerp (B.lo i) (B.hi i) r
  | .fracR i r => QR.lerp (B.lo i) (B.hi i) r
  | .splitIdx _ _ _ => dZero

/-- The real value of the cut. -/
def cutR (B : Box6) (op : PrepOp) : ℝ := ((op.cutQR B).toQ : ℝ)

/-- The lower child box `[lo, cut]` on the op's axis (HOL `pathL`/`frac_left` side). -/
def childL (B : Box6) (op : PrepOp) : Box6 :=
  ⟨B.lo, Function.update B.hi op.axis (op.cutQR B)⟩

/-- The upper child box `[cut, hi]` on the op's axis (HOL `pathR`/`frac_right` side). -/
def childR (B : Box6) (op : PrepOp) : Box6 :=
  ⟨Function.update B.lo op.axis (op.cutQR B), B.hi⟩

/-- `bisect_*` cuts at the exact midpoint. -/
theorem toQ_cutQR_bisect (B : Box6) (i : Fin 6) :
    (cutQR B (.bisectL i)).toQ = ((B.lo i).toQ + (B.hi i).toQ) / 2 := by
  simp only [cutQR]
  rw [toQ_half, toQ_add]

/-- `frac_*` cuts at `a*(1-r) + b*r` (HOL `frac_left`/`frac_right`). -/
theorem toQ_cutQR_frac (B : Box6) (i : Fin 6) (r : QR) :
    (cutQR B (.fracL i r)).toQ = (B.lo i).toQ * (1 - r.toQ) + (B.hi i).toQ * r.toQ := by
  simp only [cutQR]
  rw [toQ_lerp]

end PrepOp

/-! ## 3. Half-space membership (the two cover lemmas) -/

/-- A box point at or below the computed cut lies in the lower child. -/
theorem mem_childL {B : Box6} {op : PrepOp} {x : Fin 6 → ℝ}
    (hx : B.mem x) (h : x op.axis ≤ ((op.cutQR B).toQ : ℝ)) : (op.childL B).mem x := by
  intro k
  by_cases hk : k = op.axis
  · have hxk := hx k
    rw [hk] at hxk ⊢
    simp only [PrepOp.childL, Function.update_self]
    exact ⟨hxk.1, h⟩
  · simp only [PrepOp.childL, Function.update_apply, if_neg hk]
    exact hx k

/-- A box point at or above the computed cut lies in the upper child. -/
theorem mem_childR {B : Box6} {op : PrepOp} {x : Fin 6 → ℝ}
    (hx : B.mem x) (h : ((op.cutQR B).toQ : ℝ) ≤ x op.axis) : (op.childR B).mem x := by
  intro k
  by_cases hk : k = op.axis
  · have hxk := hx k
    rw [hk] at hxk ⊢
    simp only [PrepOp.childR, Function.update_self]
    exact ⟨h, hxk.2⟩
  · simp only [PrepOp.childR, Function.update_apply, if_neg hk]
    exact hx k

/-- **The one-step cover**: every point of the parent box lies in one of the two
computed children.  (The cut is `QR`-exact, so this is a plain `le_total`; no
data is trusted.  Note this holds even for `splitIdx`, which is why `coverB`
gates support separately.) -/
theorem mem_childL_or_childR {B : Box6} {op : PrepOp} {x : Fin 6 → ℝ}
    (hx : B.mem x) : (op.childL B).mem x ∨ (op.childR B).mem x := by
  rcases le_total (x op.axis) ((op.cutQR B).toQ : ℝ) with h | h
  · exact Or.inl (mem_childL hx h)
  · exact Or.inr (mem_childR hx h)

/-! ## 4. The translated cover tree -/

/-- A prep cover tree: leaves carry the pointwise theorem `P` on their box,
internal nodes carry only the **operation** (the cut is recomputed from the
parent box, so a translated tree has no cut-data channel to trust). -/
inductive PrepCover (P : (Fin 6 → ℝ) → Prop) where
  | leaf (B : Box6) (h : ∀ x, B.mem x → P x)
  | node (B : Box6) (op : PrepOp) (l r : PrepCover P)

namespace PrepCover

/-- The box of a node (root included). -/
def box {P : (Fin 6 → ℝ) → Prop} : PrepCover P → Box6
  | .leaf B _ => B
  | .node B _ _ _ => B

/-- Endpoint equality of two boxes as a `Bool` (`Box6` has no `DecidableEq`
instance and this keeps the comparison structural on the `QR` data). -/
def boxEqB (b1 b2 : Box6) : Bool :=
  (List.finRange 6).all (fun i => decide (b1.lo i = b2.lo i) && decide (b1.hi i = b2.hi i))

/-- `boxEqB` is exact. -/
theorem boxEqB_eq_true {b1 b2 : Box6} : boxEqB b1 b2 = true ↔ b1 = b2 := by
  constructor
  · intro h
    simp only [boxEqB, List.all_eq_true, List.mem_finRange, Bool.and_eq_true,
      decide_eq_true_eq] at h
    have hl : b1.lo = b2.lo := funext (fun i => (h i trivial).1)
    have hh : b1.hi = b2.hi := funext (fun i => (h i trivial).2)
    cases b1; cases b2
    simp only at hl hh
    rw [hl, hh]
  · intro h
    subst h
    simp [boxEqB]

/-- **The translated-tree checker**: every internal node's children are exactly
the computed split of the parent, the op is supported, and both subtrees pass.
No cut value is read from the tree — it is recomputed by `cutQR`. -/
def coverB {P : (Fin 6 → ℝ) → Prop} : PrepCover P → Bool
  | .leaf _ _ => true
  | .node B op l r =>
      op.supported && boxEqB l.box (op.childL B) && boxEqB r.box (op.childR B)
        && l.coverB && r.coverB

/-- **Coverage**: a passing check places every real point of the root box in a
leaf, returning that leaf's theorem.  The case split is on the *computed* cut
(`x axis ≤ cut` vs `cut ≤ x axis`), so no data is trusted beyond the leaf
theorems themselves. -/
theorem cover_point {P : (Fin 6 → ℝ) → Prop} :
    ∀ (t : PrepCover P), t.coverB = true → ∀ x, t.box.mem x → P x
  | .leaf B h, _, x, hx => h x hx
  | .node B op l r, hcov, x, hx => by
      simp only [coverB, Bool.and_eq_true] at hcov
      obtain ⟨⟨⟨⟨_hsup, hbl⟩, hbr⟩, hcl⟩, hcr⟩ := hcov
      have hbl' : l.box = op.childL B := boxEqB_eq_true.mp hbl
      have hbr' : r.box = op.childR B := boxEqB_eq_true.mp hbr
      rcases mem_childL_or_childR (B := B) (op := op) hx with hm | hm
      · exact cover_point l hcl x (by rw [hbl']; exact hm)
      · exact cover_point r hcr x (by rw [hbr']; exact hm)

end PrepCover

/-! ## 5. Axiom audit -/

#print axioms Kepler.Text.TaylorSecond.Wt0Jet.toQ_half
#print axioms Kepler.Text.TaylorSecond.Wt0Jet.toQ_lerp
#print axioms PrepOp.toQ_cutQR_bisect
#print axioms PrepOp.toQ_cutQR_frac
#print axioms mem_childL
#print axioms mem_childR
#print axioms mem_childL_or_childR
#print axioms PrepCover.boxEqB_eq_true
#print axioms PrepCover.cover_point

end NLI6
end Kepler.Text.TaylorSecond
