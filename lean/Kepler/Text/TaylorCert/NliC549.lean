/-
Kepler.Text.TaylorCert.NliC549 — lane `taylor-cert-t11-generic-w1` (2026-12-02).

**C549 regression of the generic `NliCert` API.**

The landed `S1C549` instance is re-derived through the generic interface:
`NliCert` with `hints := S1C549.s1Hints` (the leaf's own `dataFold`),
`nliCheck` accepted by one kernel decision, and `ValidA r.f pilotBox
(pilotData r)` from `nliValidA` — the same statement as `S1C549.s1C549Valid_pilot`,
with `h_mem` from the S1 chain and **no** `r.J.e_mem`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.NliKit
import Kepler.Text.TaylorCert.NliBridge
import Kepler.Text.TaylorCert.S1C549

namespace Kepler.Text.TaylorCert
namespace NliC549

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.C549NLI0
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.S1C549

set_option autoImplicit false

/-- The C549 leaf as a generic `NliCert`: the landed kit certificate plus the
leaf's own data-fold hints (fold order, root first). -/
noncomputable def cert : NliCert 6 := ⟨c549Cert, s1Hints⟩

/-- **The generic checker accepts the C549 leaf** (one kernel decision over the
93 nodes: the hint fold, the local S1 recalculations, the containments). -/
theorem nliCheckC549 : nliCheck cert = true := by decide +kernel

/-- The landed C549 semantic step satisfies the generic per-node hypothesis. -/
theorem nliStepC_holds :
    ∀ (preS : List (SJet ctxC.D ctxC.c ctxC.wQ)) (preD : List (Jet 6))
      (nd : NNode 6) (R Z : Jet 6) (S : SJet ctxC.D ctxC.c ctxC.wQ),
      (∀ (a : Nat) (A' : SJet ctxC.D ctxC.c ctxC.wQ) (A : Jet 6),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctxC.D ctxC.c ctxC.wQ A'.f A) →
      nliRule c549Cert preD nd = some R → sStepC preS nd = some S →
      coversJet Z R = true → S1Encl ctxC.D ctxC.c ctxC.wQ S.f Z := by
  intro preS preD nd R Z S hen hrule hS hcov
  exact S1C549.s1stepC_holds preS preD nd R Z S hen
    (nliRule_s1rule c549Cert preD nd hrule) hS hcov

/-- The declared hints are the leaf's data fold, so a successful data fold gives
the root-first hint decomposition. -/
theorem hints_eq (root : Jet 6) (rest : List (Jet 6))
    (hdata : PilotC549.dataFold = some (root :: rest)) :
    cert.hints = root :: rest := by
  simp only [cert, s1Hints, hdata, Option.getD_some]

/-- **Root envelope through the generic API** (same statement as
`S1C549.s1C549RootEncl`). -/
theorem nliC549RootEncl (r : PilotC549.LeafJet) (rs : List PilotC549.LeafJet)
    (root : Jet 6) (rest : List (Jet 6))
    (hfold : Fold sStepC c549Cert.nodes [] = some (r :: rs))
    (hdata : PilotC549.dataFold = some (root :: rest)) :
    S1Encl ctxC.D ctxC.c ctxC.wQ r.f root :=
  nliRootEncl cert ctxC sStepC nliStepC_holds nliCheckC549 (hints_eq root rest hdata) hfold

/-- **The C549 `h_mem` from the generic checker** (no `r.J.e_mem`). -/
theorem nliC549Hmem (r : PilotC549.LeafJet) (rs : List PilotC549.LeafJet)
    (root : Jet 6) (rest : List (Jet 6))
    (hfold : Fold sStepC c549Cert.nodes [] = some (r :: rs))
    (hdata : PilotC549.dataFold = some (root :: rest)) :
    ∀ x ∈ ctxC.D, ∀ i j (hij : j ≤ i),
      (root.e i j).toQI.mem (partial2 j i r.f x) :=
  fun x hx i j hij => (nliC549RootEncl r rs root rest hfold hdata).e_mem x hx i j hij

/-- **`ValidA` through the generic API** on the certificate's own box. -/
theorem nliC549Valid (r : PilotC549.LeafJet) (rs : List PilotC549.LeafJet)
    (root : Jet 6) (rest : List (Jet 6))
    (hfold : Fold sStepC c549Cert.nodes [] = some (r :: rs))
    (hdata : PilotC549.dataFold = some (root :: rest)) :
    ValidA r.f (nliBox c549Cert) (nliData c549Cert root) :=
  nliValidA cert ctxC sStepC nliStepC_holds nliCheckC549 (hints_eq root rest hdata) hfold
    (by rfl)

/-- **The same `ValidA` statement as the landed `s1C549Valid_pilot`** (leaf
`pilotData`, i.e. `r.J`'s grid data), with `h_mem` from the generic checker. -/
theorem nliC549Valid_pilot (r : PilotC549.LeafJet) (rs : List PilotC549.LeafJet)
    (root : Jet 6) (rest : List (Jet 6))
    (hfold : Fold sStepC c549Cert.nodes [] = some (r :: rs))
    (hdata : PilotC549.dataFold = some (root :: rest)) (hX : r.X = root) :
    ValidA r.f PilotC549.pilotBox (PilotC549.pilotData r) := by
  have hbox : nliBox c549Cert = PilotC549.pilotBox := rfl
  have hdat : nliData c549Cert root = PilotC549.pilotData r := by
    unfold nliData PilotC549.pilotData
    rw [hX]
    rfl
  rw [← hbox, ← hdat]
  exact nliC549Valid r rs root rest hfold hdata

#print axioms nliCheckC549
#print axioms nliStepC_holds
#print axioms nliC549RootEncl
#print axioms nliC549Hmem
#print axioms nliC549Valid
#print axioms nliC549Valid_pilot

end NliC549
end Kepler.Text.TaylorCert
