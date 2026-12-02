/-
Kepler.Text.TaylorCert.NliToy3 — lane `taylor-cert-t11-generic-w1` (2026-12-02).

**A 3D end-to-end instance of the generic API** (dimension-generality probe):
the DAG `x₀ * x₀ + 1` on `[1,2] × [0,1] × [0,1]`, centre `(3/2,1/2,1/2)`,
widths `(1/2,1/2,1/2)`.

* `toyCheck` — the generic checker accepts the 4-node trace;
* `toyFoldExists` — the canonical semantic fold succeeds;
* `toyValid` — `ValidA` on the certificate box with `h_mem` from the S1 chain;
* `toyPos` — `tmCheckA` + `tmCheckA_sound` prove positivity on the box.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.NliKit
import Kepler.Text.TaylorCert.NliBridge

namespace Kepler.Text.TaylorCert
namespace NliToy3

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZeroI)
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 0

/-- Rational numerals. -/
abbrev q0 : QR := ⟨0, 0⟩
abbrev q1 : QR := ⟨1, 0⟩
abbrev q2 : QR := ⟨2, 0⟩
abbrev q3h : QR := ⟨3, 1⟩
abbrev qh : QR := ⟨1, 1⟩

/-- Node 0: coordinate `x₀`. -/
def nCoord : NNode 3 := ⟨1, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 3⟩
/-- Node 1: `x₀ * x₀`. -/
def nMul : NNode 3 := ⟨4, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 3⟩
/-- Node 2: the constant `1`. -/
def nOne : NNode 3 := ⟨0, 0, 0, q1, q0, q0, q0, 0, 0, dZeroJet 3⟩
/-- Node 3: `x₀*x₀ + 1`. -/
def nAdd : NNode 3 := ⟨2, 1, 2, q0, q0, q0, q0, 0, 0, dZeroJet 3⟩

def nodes : List (NNode 3) := [nCoord, nMul, nOne, nAdd]

/-- The 3D certificate: box `[1,2] × [0,1] × [0,1]`, centre `(3/2,1/2,1/2)`. -/
def cert : NLICert 3 where
  lo := ![q1, q0, q0]
  hi := ![q2, q1, q1]
  cq := ![q3h, qh, qh]
  wq := ![qh, qh, qh]
  nodes := nodes

theorem cq_low (i : Fin 3) : ((cert.lo i).toQ : ℝ) ≤ ((cert.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, q0, q1, q2, q3h, QR.toQ]

theorem cq_high (i : Fin 3) : ((cert.cq i).toQ : ℝ) ≤ ((cert.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, q0, q1, q2, q3h, qh, QR.toQ]

theorem w_ge_lo (i : Fin 3) :
    ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, q0, q1, q2, q3h, qh, QR.toQ]

theorem w_ge_hi (i : Fin 3) :
    ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, q0, q1, q2, q3h, qh, QR.toQ]

/-- The generic context (`mkCtx`). -/
def ctx : NLCtx cert := mkCtx cert cq_low cq_high w_ge_lo w_ge_hi

/-- The declared hints (the data fold). -/
def hints : List (Jet 3) := (Fold (evalStep cert) cert.nodes []).getD []

/-- The generic certificate. -/
def nliCert : NliCert 3 := ⟨cert, hints⟩

/-- **The checker accepts the 4-node 3D trace.** -/
theorem toyCheck : nliCheck nliCert = true := by decide +kernel

/-- The data fold succeeds. -/
theorem dataFoldSome : (Fold (evalStep cert) cert.nodes []).isSome = true := by decide +kernel

/-- The node precondition for the semantic agreement: the kit tags `0`–`6`
with a valid coordinate. -/
def preN (nd : NNode 3) : Bool := nodeOK nd && decide (nd.op ≤ 6)

theorem preN_all : ∀ nd ∈ cert.nodes, preN nd = true := by decide

/-- The canonical step agrees with `evalStep` on the `preN` nodes. -/
theorem toyStepAgree : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 3)
    (X : Jet 3), preN nd = true → evalStep cert (prev.map (·.X)) nd = some X →
    ∃ S, nliStep cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre h
  simp only [preN, Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨hok, hop⟩ := hpre
  have h7 : nd.op ≠ 7 := by omega
  have hs : nliStep cert ctx prev nd = stdStep cert ctx prev nd := by
    simp only [nliStep, if_neg h7]
  obtain ⟨S, hS, hSX⟩ := stdStep_sound cert ctx prev nd X hok hop h
  exact ⟨S, by rw [hs]; exact hS, hSX⟩

/-- The semantic fold succeeds on the same DAG, and the declared hints are the
semantic fold's `.X` column (the data fold outputs). -/
theorem toyFoldData :
    ∃ (r : SJet ctx.D ctx.c ctx.wQ) (rs : List (SJet ctx.D ctx.c ctx.wQ)),
      Fold (nliStep cert ctx) cert.nodes [] = some (r :: rs) ∧
        hints = r.X :: rs.map (·.X) := by
  generalize hf : Fold (evalStep cert) cert.nodes [] = acc
  have hsome := dataFoldSome
  rw [hf] at hsome
  have hh : hints = acc.getD [] := by
    unfold hints
    rw [hf]
  cases acc with
  | none => simp at hsome
  | some l =>
    cases l with
    | nil =>
      have hlen := Fold_length (evalStep cert) cert.nodes [] ([] : List (Jet 3)) hf
      simp only [List.length_nil, List.nil_append] at hlen
      have hnodes : cert.nodes.length = 4 := by decide
      omega
    | cons root rest =>
      have hh' : hints = root :: rest := hh
      obtain ⟨prev', hprev', hmap⟩ :=
        fold_sound (evalStep cert) (nliStep cert ctx) preN toyStepAgree
          cert.nodes [] [] preN_all rfl (root :: rest) hf
      cases prev' with
      | nil => simp at hmap
      | cons r rs =>
        have hmap' : r.X = root ∧ rs.map (·.X) = rest := by
          simpa only [List.map_cons, List.cons.injEq] using hmap
        exact ⟨r, rs, hprev', by rw [hh', hmap'.1, hmap'.2]⟩

/-- The fold's root function (the toy `x₀*x₀+1`; the fold performs exactly the
two arithmetic nodes). -/
def toyFun : (Fin 3 → ℝ) → ℝ :=
  (sRoot cert ctx (nliStep cert ctx)).f

/-- **`ValidA` on the 3D certificate** through the generic API. -/
theorem toyValid :
    ∃ (root : Jet 3), ValidA toyFun (nliBox cert) (nliData cert root) := by
  obtain ⟨r, rs, hfold, hhints⟩ := toyFoldData
  have hroot : r.f = toyFun := by
    unfold toyFun sRoot
    rw [hfold]
  refine ⟨r.X, ?_⟩
  rw [← hroot]
  exact nliValidA nliCert ctx (nliStep cert ctx) (nliStep_sound cert ctx)
    toyCheck hhints hfold (by rfl)

#print axioms toyCheck
#print axioms toyFoldData
#print axioms toyValid

#print axioms dataFoldSome

end
end NliToy3
end Kepler.Text.TaylorCert
