/-
Ox gamma4 cell — `nliValidAWithX` instance (lane `ox-atan2-bridge-w1`, 2026-12-03).

The semantic `sStepX` fold over the 413-node certificate exists (`cellFoldLen`,
one kernel decision) and its root function is `ValidA` on the cell box via the
landed `nliValidAWithX`.  No new mathematics: the `Lit7` witnesses are in
`OxGamma4Cell0Check`, the semantic step is the landed `sStepX`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.OxGamma4Cell0Check

namespace Kepler.Text.OxGamma4Cell

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI QR.toQ)
open Kepler.Text.TaylorCert
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Fold existence from a `Nat` length (avoids `Jet` decidable equality). -/
theorem fold_exists_len {n : Nat} (c : NLICert n) {m : Nat}
    (h : (Fold (evalStep c) c.nodes []).map List.length = some (m + 1)) :
    ∃ root rest, Fold (evalStep c) c.nodes [] = some (root :: rest) := by
  cases hf : Fold (evalStep c) c.nodes [] with
  | none => simp only [hf, Option.map_none] at h; exact absurd h (by simp)
  | some acc =>
    rw [hf, Option.map_some, Option.some.injEq] at h
    cases acc with
    | nil => simp at h
    | cons r rs => exact ⟨r, rs, rfl⟩

theorem fold_exists_lenS {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (step : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    {m : Nat} (h : (Fold step cert.nodes []).map List.length = some (m + 1)) :
    ∃ r rs, Fold step cert.nodes [] = some (r :: rs) := by
  cases hf : Fold step cert.nodes [] with
  | none => simp only [hf, Option.map_none] at h; exact absurd h (by simp)
  | some acc =>
    rw [hf, Option.map_some, Option.some.injEq] at h
    cases acc with
    | nil => simp at h
    | cons r rs => exact ⟨r, rs, rfl⟩

/-- The data fold has 414 entries. -/
theorem cellHintsLen : hints.length = 413 := by
  decide +kernel

/-- **The semantic `sStepX` fold exists** (one kernel decision). -/
theorem cellFoldLen :
    (Fold (sStepX L cert ctxC) cert.nodes []).map List.length = some 413 := by
  decide +kernel

/-- `hints` is non-empty (413 entries). -/
theorem hints_ne_nil : hints ≠ [] := by
  intro h
  have hlen := cellHintsLen
  rw [h] at hlen
  simp at hlen

/-- **`ValidA` at the cell through the unified checker** (for a cons
decomposition of the declared hints): the root semantic function is `ValidA`
on the certificate box with the root hint's data. -/
theorem cellValidA_of_hints (root : Jet 6) (rest : List (Jet 6))
    (hh : hints = root :: rest) :
    ∃ (r : SJet ctxC.D ctxC.c ctxC.wQ) (rs : List (SJet ctxC.D ctxC.c ctxC.wQ)),
      Fold (sStepX L cert ctxC) cert.nodes [] = some (r :: rs) ∧
      ValidA r.f (nliBox nliCert.kit) (nliData nliCert.kit root) := by
  obtain ⟨r, rs, hfold⟩ := fold_exists_lenS cert ctxC (sStepX L cert ctxC) cellFoldLen
  exact ⟨r, rs, hfold, nliValidAWithX (c := nliCert) L ctxC cellNliCheck hh hfold (by rfl)⟩

/-- **`cellValidA`**: there is a root hint whose data is `ValidA` for the
semantic root function on the cell box. -/
theorem cellValidA :
    ∃ (root : Jet 6) (rest : List (Jet 6))
      (r : SJet ctxC.D ctxC.c ctxC.wQ) (rs : List (SJet ctxC.D ctxC.c ctxC.wQ)),
      hints = root :: rest ∧ Fold (sStepX L cert ctxC) cert.nodes [] = some (r :: rs) ∧
      ValidA r.f (nliBox nliCert.kit) (nliData nliCert.kit root) := by
  obtain ⟨root, rest, hh⟩ := List.exists_cons_of_ne_nil hints_ne_nil
  obtain ⟨r, rs, hfold, hV⟩ := cellValidA_of_hints root rest hh
  exact ⟨root, rest, r, rs, hh, hfold, hV⟩

#print axioms cellHintsLen
#print axioms hints_ne_nil
#print axioms cellValidA_of_hints
#print axioms cellFoldLen
#print axioms cellValidA

end Kepler.Text.OxGamma4Cell
