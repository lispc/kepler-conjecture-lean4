/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DCommon — lane
`tsk-wkguesb-2d-close-w1` (2026-12-09).

2D base-face leaf-terminal layer on top of `WkgBase2DAlign`:

* `WkgGoal2 x := 0 < fDAG2F x ∨ x 0 < x 1` — the face goal (the second
  disjunct is exactly the bank statement's fifth ordering disjunct on the face);
* `diagPrunedB` / `pruneTri` — the pruned-tile terminal for the `y1 < y4`
  region (every pruned tile goes left on its final axis-0 branch);
* `mkCert2` / `mkCtx2` / `leafQ2` — the per-leaf packed-K2 terminal.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DAlign
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgTreeS
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond.NLI6.Wkg2D

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR toQ_lt)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit (mkCtx nliBox nliBox_toSet)
open Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DAlign
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. The face goal and the pruned-tile terminal -/

/-- The 2D face goal: positivity of the DAG face function, or the strict
`y1 < y4` ordering (the bank's fifth disjunct). -/
def WkgGoal2 (x : Fin 2 → ℝ) : Prop := 0 < fDAG2F x ∨ x 0 < x 1

/-- Decidable pruned-tile check: `hi(y1) < lo(y4)`, or `hi(y1) = lo(y4)` with
the strict axis-0 flag (left-routing). -/
def diagPrunedB (b : BoxS 2) (shi : Fin 2 → Bool) : Bool :=
  (b.hi 0).lt (b.lo 1) || ((b.hi 0) == (b.lo 1) && shi 0)

theorem pruneTri (b : BoxS 2) (shi : Fin 2 → Bool)
    (hsep : diagPrunedB b shi = true) :
    ∀ x, b.memS shi x → WkgGoal2 x := by
  intro x hx
  simp only [diagPrunedB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsep
  have h0 := hx 0
  have h1m := hx 1
  have h0u : x 0 ≤ ((b.hi 0).toQ : ℝ) := by
    by_cases hs : shi 0 = true
    · rw [if_pos hs] at h0; exact le_of_lt h0.2
    · rw [if_neg hs] at h0; exact h0.2
  rcases hsep with hlt | ⟨heq, hs0⟩
  · have hq : ((b.hi 0).toQ : ℝ) < ((b.lo 1).toQ : ℝ) := by
      exact_mod_cast (toQ_lt _ _).mp hlt
    exact Or.inr (lt_of_lt_of_le (lt_of_le_of_lt h0u hq) h1m.1)
  · have hq : ((b.hi 0).toQ : ℝ) = ((b.lo 1).toQ : ℝ) := by rw [heq]
    rw [if_pos hs0] at h0
    exact Or.inr (by linarith)

/-- Leaf-carrier form of `pruneTri` (the `PosTreeS.leaf` proof field). -/
theorem pruneMk2 (b : BoxS 2) (shi : Fin 2 → Bool)
    (hsep : diagPrunedB b shi = true) :
    ∀ x, b.memS shi x → WkgGoal2 x := pruneTri b shi hsep


/-! ## 2. The per-leaf certificate terminal -/

/-- Build the 2D certificate from the leaf box with the shared `nodes2D`
template (the sqrt node's four exact brackets are per-leaf). -/
def mkCert2 (lo hi cq wq : Fin 2 → QR) (s0 s1 s2 s3 : QR) : NLICert 2 where
  lo := lo
  hi := hi
  cq := cq
  wq := wq
  nodes := WkgBase2DAlign.nodesW s0 s1 s2 s3

/-- The `NLCtx` from the single-decision box check. -/
noncomputable def mkCtx2 (cert : NLICert 2)
    (h : boxOkBS cert.lo cert.hi cert.cq cert.wq = true) : NLCtx cert :=
  mkCtx cert
    (fun i => by exact_mod_cast (boxOkBS_all h i).1)
    (fun i => by exact_mod_cast (boxOkBS_all h i).2.1)
    (fun i => by exact_mod_cast (boxOkBS_all h i).2.2.1)
    (fun i => by exact_mod_cast (boxOkBS_all h i).2.2.2.1)

theorem memCtx2_of_mem {lo hi cq wq : Fin 2 → QR} {s0 s1 s2 s3 : QR}
    (h : boxOkBS lo hi cq wq = true) (x : Fin 2 → ℝ)
    (hx : ∀ i, ((lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((hi i).toQ : ℝ)) :
    x ∈ (mkCtx2 (mkCert2 lo hi cq wq s0 s1 s2 s3) h).D := by
  show x ∈ {x : Fin 2 → ℝ | ∀ i, ((lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((hi i).toQ : ℝ)}
  exact hx

/-- **The 2D certified-leaf terminal**: kernel-decided box + packed check give
`fDAG2F > 0` on the leaf box. -/
theorem leafQ2 (lo hi cq wq : Fin 2 → QR) (s0 s1 s2 s3 : QR)
    (hok : boxOkBS lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7PW (wpW (mkCert2 lo hi cq wq s0 s1 s2 s3))
      (mkCert2 lo hi cq wq s0 s1 s2 s3) = true) :
    ∀ x, (BoxS.mk lo hi).mem x → 0 < fDAG2F x := by
  intro x hx
  have hw : ∀ i, 0 ≤ ((mkCert2 lo hi cq wq s0 s1 s2 s3).wq i).toQ :=
    fun i => by exact_mod_cast (boxOkBS_all hok i).2.2.2.2
  have hpre : ((mkCert2 lo hi cq wq s0 s1 s2 s3).nodes.all preW) = true :=
    WkgBase2DAlign.nodesW_preW s0 s1 s2 s3
  obtain ⟨fs, hfold⟩ := fold_nodesW s0 s1 s2 s3
  refine checkW_pos (mkCert2 lo hi cq wq s0 s1 s2 s3)
    (mkCtx2 (mkCert2 lo hi cq wq s0 s1 s2 s3) hok) hw
    hpre (dBoxOK_of_boxOkBS (mkCert2 lo hi cq wq s0 s1 s2 s3) hok) hpack hfold x
    (memCtx2_of_mem hok x hx)

#print axioms leafQ2
#print axioms pruneTri

end Kepler.Text.TaylorSecond.NLI6.Wkg2D
