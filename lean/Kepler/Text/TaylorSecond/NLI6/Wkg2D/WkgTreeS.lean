/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgTreeS — lane `tsk-wkguesb-2d-close-w1`
(2026-12-09).

Dimension-generic exact-rational cover trees with strict-upper-bound tracking
(the `G3Common.Box3`/`PosTree3` pattern, generalised to any `n`):

* `BoxS n` — closed exact-`QR` box + `memS shi` membership with per-axis
  strict-upper flags (a left child is strict on its cut axis);
* `splitOKB`/`shiSplitOKB` — Bool checkers for the two node invariants, with
  `splitOKB_sound`;
* `PosTreeS n P` — leaf-carrying bisection tree, `coversB` checker, and
  `covers_point` (strict-left routing: `x d < c → left`, else right);
* `boxOkBS` — single-decision box/centre/width checker + its `NLCtx` adapter.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Sound
import Kepler.Text.TaylorCert.NliBridge
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace Wkg2D

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ toQ_le toQ_lt toQ_sub toQ_dZero)

set_option autoImplicit false

/-! ## 1. Strict boxes -/

/-- Axis-aligned `n`-box with exact `QR` endpoints. -/
structure BoxS (n : Nat) where
  lo : Fin n → QR
  hi : Fin n → QR

namespace BoxS

/-- Closed membership. -/
def mem {n : Nat} (b : BoxS n) (x : Fin n → ℝ) : Prop :=
  ∀ i, ((b.lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((b.hi i).toQ : ℝ)

/-- Membership with per-axis strict upper flags. -/
def memS {n : Nat} (b : BoxS n) (shi : Fin n → Bool) (x : Fin n → ℝ) : Prop :=
  ∀ i, ((b.lo i).toQ : ℝ) ≤ x i ∧
    (if shi i then x i < ((b.hi i).toQ : ℝ) else x i ≤ ((b.hi i).toQ : ℝ))

theorem mem_of_memS {n : Nat} {b : BoxS n} {shi : Fin n → Bool} {x : Fin n → ℝ}
    (h : b.memS shi x) : b.mem x := by
  intro i
  obtain ⟨hl, hr⟩ := h i
  refine ⟨hl, ?_⟩
  by_cases hs : shi i = true
  · rw [if_pos hs] at hr; exact le_of_lt hr
  · rw [if_neg hs] at hr; exact hr

end BoxS

/-! ## 2. Split checkers -/

def splitOKB {n : Nat} (b bl br : BoxS n) (d : Fin n) (c : QR) : Bool :=
  ((List.finRange n).all fun i =>
      decide (i ≠ d → bl.lo i = b.lo i ∧ bl.hi i = b.hi i ∧
                        br.lo i = b.lo i ∧ br.hi i = b.hi i)) &&
    decide (bl.lo d = b.lo d ∧ bl.hi d = c ∧ br.lo d = c ∧ br.hi d = b.hi d)

theorem splitOKB_sound {n : Nat} {b bl br : BoxS n} {d : Fin n} {c : QR}
    (h : splitOKB b bl br d c = true) :
    (∀ i, i ≠ d → bl.lo i = b.lo i ∧ bl.hi i = b.hi i ∧
                br.lo i = b.lo i ∧ br.hi i = b.hi i) ∧
    (bl.lo d = b.lo d ∧ bl.hi d = c ∧ br.lo d = c ∧ br.hi d = b.hi d) := by
  simp only [splitOKB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun i hi => h.1 i (List.mem_finRange i) hi, h.2⟩

/-- Strict-flag propagation: the left child is strict on the cut axis. -/
def shiSplitOKB {n : Nat} (shi shil shir : Fin n → Bool) (d : Fin n) : Bool :=
  (List.finRange n).all fun i =>
    decide (shil i = (if i = d then true else shi i) ∧ shir i = shi i)

/-! ## 3. The leaf-carrying strict tree -/

/-- Bisection tree whose leaves carry `P` on their (strict-flagged) box. -/
inductive PosTreeS (n : Nat) (P : (Fin n → ℝ) → Prop) where
  | leaf (b : BoxS n) (shi : Fin n → Bool) (h : ∀ x, b.memS shi x → P x) : PosTreeS n P
  | node (b : BoxS n) (shi : Fin n → Bool) (d : Fin n) (c : QR)
      (l r : PosTreeS n P) : PosTreeS n P

namespace PosTreeS

def box {n : Nat} {P : (Fin n → ℝ) → Prop} : PosTreeS n P → BoxS n
  | .leaf b _ _ => b
  | .node b _ _ _ _ _ => b

def shi {n : Nat} {P : (Fin n → ℝ) → Prop} : PosTreeS n P → (Fin n → Bool)
  | .leaf _ s _ => s
  | .node _ s _ _ _ _ => s

/-- Bool cover checker: exact box splits + strict-flag propagation, recursive. -/
def coversB {n : Nat} {P : (Fin n → ℝ) → Prop} : PosTreeS n P → Bool
  | .leaf _ _ _ => true
  | .node b s d c l r =>
      splitOKB b l.box r.box d c && shiSplitOKB s l.shi r.shi d &&
        l.coversB && r.coversB

/-- **Point coverage** (strict-left routing). -/
theorem covers_point {n : Nat} {P : (Fin n → ℝ) → Prop} (t : PosTreeS n P)
    (hcov : t.coversB = true) {x : Fin n → ℝ} (hx : t.box.memS t.shi x) : P x := by
  induction t with
  | leaf b s hb => exact hb x hx
  | node b s d c l r ihl ihr =>
    have h' : (splitOKB b l.box r.box d c && shiSplitOKB s l.shi r.shi d &&
        l.coversB && r.coversB) = true := hcov
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨hs, hshi⟩, hl⟩, hr⟩ := h'
    have hs' := splitOKB_sound hs
    have hshi' : ∀ i, l.shi i = (if i = d then true else s i) ∧ r.shi i = s i := fun i =>
      of_decide_eq_true (List.all_eq_true.mp hshi i (List.mem_finRange i))
    by_cases hcase : x d < (c.toQ : ℝ)
    · refine ihl hl ?_
      intro i
      rw [(hshi' i).1]
      by_cases hid : i = d
      · subst hid
        simp only [↓reduceIte]
        exact ⟨by rw [hs'.2.1]; exact (hx i).1, by rw [hs'.2.2.1]; exact hcase⟩
      · simp only [if_neg hid]
        obtain ⟨h1, h2, _, _⟩ := hs'.1 i hid
        rw [h1, h2]; exact hx i
    · refine ihr hr ?_
      intro i
      rw [(hshi' i).2]
      by_cases hid : i = d
      · subst hid
        exact ⟨by rw [hs'.2.2.2.1]; exact le_of_not_gt hcase,
          by rw [hs'.2.2.2.2]; exact (hx i).2⟩
      · obtain ⟨_, _, h3, h4⟩ := hs'.1 i hid
        rw [h3, h4]; exact hx i

end PosTreeS

/-! ## 4. Single-decision box checker and `NLCtx` adapter -/

def boxOkBS {n : Nat} (lo hi cq wq : Fin n → QR) : Bool :=
  (List.finRange n).all (fun i =>
    (lo i).le (cq i) && (cq i).le (hi i) &&
    ((cq i).sub (lo i)).le (wq i) && ((hi i).sub (cq i)).le (wq i) &&
    dZero.le (wq i))

theorem boxOkBS_all {n : Nat} {lo hi cq wq : Fin n → QR}
    (h : boxOkBS lo hi cq wq = true) (i : Fin n) :
    (lo i).toQ ≤ (cq i).toQ ∧ (cq i).toQ ≤ (hi i).toQ ∧
    (cq i).toQ - (lo i).toQ ≤ (wq i).toQ ∧ (hi i).toQ - (cq i).toQ ≤ (wq i).toQ ∧
    (0 : ℚ) ≤ (wq i).toQ := by
  have hi_b := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at hi_b
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hi_b
  refine ⟨(toQ_le _ _).mp h1, (toQ_le _ _).mp h2, ?_, ?_, ?_⟩
  · have h3' := (toQ_le _ _).mp h3; rwa [toQ_sub] at h3'
  · have h4' := (toQ_le _ _).mp h4; rwa [toQ_sub] at h4'
  · have h5' := (toQ_le _ _).mp h5; rwa [toQ_dZero] at h5'

theorem dBoxOK_of_boxOkBS {n : Nat} (cert : NLICert n)
    (h : boxOkBS cert.lo cert.hi cert.cq cert.wq = true) :
    NLI6.dBoxOK cert = true := by
  unfold NLI6.dBoxOK
  apply List.all_eq_true.mpr
  intro i _
  have ha := boxOkBS_all h i
  exact (toQ_le _ _).mpr (le_trans ha.1 ha.2.1)

/-- Membership conversion: the certificate-box set is the `BoxS` membership. -/
theorem memCert_iff {n : Nat} (cert : NLICert n) (x : Fin n → ℝ) :
    x ∈ (Kepler.Text.TaylorCert.NliKit.nliBox cert).toSet ↔
      ∀ i, ((cert.lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((cert.hi i).toQ : ℝ) :=
  Kepler.Text.TaylorCert.NliKit.nliBox_toSet cert ▸ Iff.rfl

end Wkg2D
end NLI6
end Kepler.Text.TaylorSecond
