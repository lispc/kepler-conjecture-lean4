/-
Batch terminal support — the per-tree (not per-leaf) landed-side glue needed by
every batch terminal theorem.

* `wOf` — the landed packed width table (`packQRup ∘ cert.wq`);
* `L` — the per-cert tag-7 literal table (π / sol0) with its semantic
  witnesses, and its two `lit7P` refinement facts (`lit7P_guardL`,
  `lit7P_wfQ`).

Wall content is a verbatim relocation of the `OxShareData` glue of lane
`ox-leaf-share-pilot-w1` (itself from `OxLeafTight`), renamed into
`Kepler.OxIslandBatch` so no FQN clashes.  No statement is weakened and no
definition is changed; trust: standard three, zero `sorry`.
-/
import Kepler.OxIsland.Terminal
import Kepler.Text.TaylorCert.NliBridge
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common

namespace Kepler.OxIslandBatch

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero QR.toQ)
open Kepler.Text.TaylorCert
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace (s1TagOK coversJet)
open Kepler.Text.TaylorCert.QitnpeaTerm
  (lit7P lit7E lit7_guard lit7_wf packQRup packQRup_le)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The landed packed width table. -/
def wOf (cert : NLICert 6) : Fin 6 → PInt := fun i => packQRup (cert.wq i)

/-- `wq` is dominated by its upward packing (the `island_validA` `hW` input). -/
theorem wOf_le (cert : NLICert 6) : ∀ i, (cert.wq i).toQ ≤ (wOf cert i).toQ :=
  fun i => packQRup_le _

/-- The per-cert tag-7 literal table (π / sol0). -/
def litQIOf (nd : NNode 6) : QI := if nd.a = 0 then (piV : QI) else (sol0V : QI)

noncomputable def litValOf (nd : NNode 6) : ℝ := if nd.a = 0 then Real.pi else sol0

def litTab (nd : NNode 6) : Option (Jet 6) := some (dCst (n := 6) (litQIOf nd))

noncomputable def L : Lit7 6 where
  tab := litTab
  q := litQIOf
  val := litValOf
  eq := by intro nd _; rfl
  mem := by
    intro nd _
    by_cases ha : nd.a = 0
    · simp only [litQIOf, litValOf, if_pos ha]; exact piMem
    · simp only [litQIOf, litValOf, if_neg ha]; exact sol0Mem

/-- **`lit7P` dominates `L.tab`** (the π / sol0 packed brackets). -/
theorem lit7P_guardL (nd : NNode 6) (Rp : PJet 6) (h : lit7P nd = some Rp) :
    ∃ Re : Jet 6, L.tab nd = some Re ∧ coversJet Rp.toJet Re = true := by
  unfold lit7P at h
  by_cases ha : nd.a = 0
  · rw [if_pos ha] at h
    injection h with hh
    subst hh
    refine ⟨dCst (n := 6) (piV : QI), ?_, coversJet_packJet _⟩
    simp only [L, litTab, litQIOf, if_pos ha]
  · rw [if_neg ha] at h
    by_cases ha2 : nd.a = 2
    · rw [if_pos ha2] at h
      injection h with hh
      subst hh
      refine ⟨dCst (n := 6) (sol0V : QI), ?_, coversJet_packJet _⟩
      simp only [L, litTab, litQIOf, if_neg ha, if_pos ha2]
    · rw [if_neg ha2] at h
      cases h

/-- `lit7P` outputs are well-formed. -/
theorem lit7P_wfQ (nd : NNode 6) (Rp : PJet 6) (h : lit7P nd = some Rp) : wfP Rp :=
  lit7_wf nd Rp h

#print axioms wOf_le
#print axioms lit7P_guardL
#print axioms lit7P_wfQ

end Kepler.OxIslandBatch
