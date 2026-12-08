/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivCommon — lane
`tsk-wkguesb-2d-close-w1` (2026-12-09).

6D derivative-Q leaf-terminal layer on top of `WkgDerivAlign`:

* `WkgGoal6 x := (x 4 ≤ x 0) → 0 < QexprF x` — the half-domain goal
  (τ2-symmetric mirror is handled by the bank's `y1 < y4` disjunct);
* `tau2PrunedB` / `pruneTau2` — the strict pruned-tile terminal
  (every pruned tile goes left on its final axis-0 branch, so `x 0 < hi 0 ≤ lo 4 ≤ x 4`);
* `mkCertQ` / `mkCtxQ` / `leafQ6` — the per-leaf packed-K2 terminal
  (`boxOkBS` + `pCheckFuseSymK2` decide → `0 < QexprF` on the leaf box).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivAlign
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgTreeS
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond.NLI6.Wkg2D

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR toQ_lt)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit (mkCtx nliBox nliBox_toSet)
open Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivAlign
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. The half-domain goal and the pruned-tile terminal -/

/-- The 6D goal on the tree: on the half-domain `y4 ≤ y1`, `Q > 0`
(`x 3` is `y4` in the 0-based coordinate indexing). -/
def WkgGoal6 (x : Fin 6 → ℝ) : Prop := (x 3 ≤ x 0) → 0 < QexprF x

/-- Decidable pruned-tile check: `hi(y1) < lo(y4)`, or `hi(y1) = lo(y4)` with
the strict axis-0 flag (left-routing).  Axis 3 carries `y4`. -/
def tau2PrunedB (b : BoxS 6) (shi : Fin 6 → Bool) : Bool :=
  (b.hi 0).lt (b.lo 3) || ((b.hi 0) == (b.lo 3) && shi 0)

theorem pruneTau2 (b : BoxS 6) (shi : Fin 6 → Bool)
    (hsep : tau2PrunedB b shi = true) :
    ∀ x, b.memS shi x → WkgGoal6 x := by
  intro x hx h4
  simp only [tau2PrunedB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsep
  have h0 := hx 0
  have h4m := hx 3
  have h0u : x 0 ≤ ((b.hi 0).toQ : ℝ) := by
    by_cases hs : shi 0 = true
    · rw [if_pos hs] at h0; exact le_of_lt h0.2
    · rw [if_neg hs] at h0; exact h0.2
  rcases hsep with hlt | ⟨heq, hs0⟩
  · have hq : ((b.hi 0).toQ : ℝ) < ((b.lo 3).toQ : ℝ) := by
      exact_mod_cast (toQ_lt _ _).mp hlt
    linarith
  · have hq : ((b.hi 0).toQ : ℝ) = ((b.lo 3).toQ : ℝ) := by rw [heq]
    rw [if_pos hs0] at h0
    linarith

/-- Leaf-carrier form of `pruneTau2` (the `PosTreeS.leaf` proof field). -/
theorem pruneMk6 (b : BoxS 6) (shi : Fin 6 → Bool)
    (hsep : tau2PrunedB b shi = true) :
    ∀ x, b.memS shi x → WkgGoal6 x := pruneTau2 b shi hsep


/-! ## 2. The per-leaf certificate terminal -/

/-- Build the 6D certificate from the leaf box (`cq`/`wq` exact) with the
shared `nodesQ` template. -/
def mkCertQ (lo hi cq wq : Fin 6 → QR) : NLICert 6 where
  lo := lo
  hi := hi
  cq := cq
  wq := wq
  nodes := WkgDerivAlign.nodesW

/-- The `NLCtx` from the single-decision box check. -/
noncomputable def mkCtxQ (cert : NLICert 6)
    (h : boxOkBS cert.lo cert.hi cert.cq cert.wq = true) : NLCtx cert :=
  mkCtx cert
    (fun i => by exact_mod_cast (boxOkBS_all h i).1)
    (fun i => by exact_mod_cast (boxOkBS_all h i).2.1)
    (fun i => by exact_mod_cast (boxOkBS_all h i).2.2.1)
    (fun i => by exact_mod_cast (boxOkBS_all h i).2.2.2.1)

theorem memCtxQ_of_mem {lo hi cq wq : Fin 6 → QR}
    (h : boxOkBS lo hi cq wq = true) (x : Fin 6 → ℝ)
    (hx : ∀ i, ((lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((hi i).toQ : ℝ)) :
    x ∈ (mkCtxQ (mkCertQ lo hi cq wq) h).D := by
  show x ∈ {x : Fin 6 → ℝ | ∀ i, ((lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((hi i).toQ : ℝ)}
  exact hx

/-- **The 6D certified-leaf terminal**: kernel-decided box + packed check give
`Q > 0` on the leaf box. -/
theorem leafQ6 (lo hi cq wq : Fin 6 → QR)
    (hok : boxOkBS lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7PW (wpW (mkCertQ lo hi cq wq))
      (mkCertQ lo hi cq wq) = true) :
    ∀ x, (BoxS.mk lo hi).mem x → 0 < QexprF x := by
  intro x hx
  have hw : ∀ i, 0 ≤ ((mkCertQ lo hi cq wq).wq i).toQ :=
    fun i => by exact_mod_cast (boxOkBS_all hok i).2.2.2.2
  obtain ⟨fs, hfold⟩ := fold_nodesW
  refine checkW_pos (mkCertQ lo hi cq wq)
    (mkCtxQ (mkCertQ lo hi cq wq) hok) hw
    WkgDerivAlign.nodesW_preW (dBoxOK_of_boxOkBS (mkCertQ lo hi cq wq) hok) hpack hfold x
    (memCtxQ_of_mem hok x hx)

#print axioms leafQ6
#print axioms pruneTau2

end Kepler.Text.TaylorSecond.NLI6.Wkg2D
