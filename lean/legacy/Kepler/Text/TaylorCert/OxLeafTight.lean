/-
Lane `tag11-halfatn-packed-w1` — the real 413-node Ox gamma4 leaf under the
tight packed tag-11 rule (`pCheckXT`).  One kernel decision; no delegation at
the 14 tag-11 nodes (the `tightOnly` probe below shows the guard fires on all
of them).
-/
import Kepler.Text.TaylorCert.OxGamma4Cell0Data
import Kepler.Text.TaylorCert.PackedRuleXTight
import Kepler.Text.TaylorCert.QitnpeaTermKit

namespace Kepler.Text.OxLeafTight

open Kepler.Text.OxGamma4Cell
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace (s1TagOK coversJet)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (piV sol0V piMem sol0Mem)
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI)
/-! ## The per-cert tag-7 literal table (π / sol0) -/

/-- The tag-7 literal: `a = 0` is `π`, everything else `sol0`. -/
def litQIOf (nd : NNode 6) : QI := if nd.a = 0 then (piV : QI) else (sol0V : QI)

noncomputable def litValOf (nd : NNode 6) : ℝ := if nd.a = 0 then Real.pi else sol0

def litTab (nd : NNode 6) : Option (Jet 6) := some (dCst (n := 6) (litQIOf nd))

/-- **The `Lit7` witnesses for the leaf certificate.** -/
noncomputable def L : Lit7 6 where
  tab := litTab
  q := litQIOf
  val := litValOf
  eq := by
    intro nd h7
    rfl
  mem := by
    intro nd _
    by_cases ha : nd.a = 0
    · simp only [litQIOf, litValOf, if_pos ha]
      exact piMem
    · simp only [litQIOf, litValOf, if_neg ha]
      exact sol0Mem

open Kepler.Text.TaylorCert.QitnpeaTerm (lit7P lit7E lit7_guard lit7_wf packQRup packQRup_le)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The packed width table (every width rounded up to the packed grid). -/
def w : Fin 6 → PInt := fun i => packQRup (cert.wq i)

theorem w_le : ∀ i, (cert.wq i).toQ ≤ (w i).toQ := fun i => packQRup_le _

theorem w_nonneg : ∀ i, 0 ≤ (cert.wq i).toQ := by
  intro i
  fin_cases i <;> norm_num [cert, cellWq, QR.toQ]

/-- Every node is in the wide vocabulary (`0`–`6`/`10`, tag `7`, tag `11`). -/
theorem vocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := by
  decide

/-- The packed tight check on the 413-node Ox leaf. -/
theorem check : pCheckXT lit7P w cert = true := by
  decide +kernel

/-- All 14 tag-11 nodes take the tight (fully packed) branch. -/
theorem tightOnly : pCheckXTNo lit7P w cert = true := by
  decide +kernel

/-! ## Soundness: the packed check implies the exact unified checker -/

theorem nliCheck : ∃ outP : List (PJet 6),
    Fold (pRuleXT lit7P w cert) cert.nodes [] = some outP ∧
      nliCheckWithX lit7E ⟨cert, outP.map PJet.toJet⟩ = true :=
  pCheckXT_nliCheck lit7P lit7E lit7_guard lit7_wf cert w w_le w_nonneg vocab check

/-! ## The semantic terminal (`ValidA`), conditional on the exact `sStepX` fold -/


/-- `lit7P` dominates the landed per-cert `L.tab` (π / sol0). -/
theorem lit7P_guard (nd : NNode 6) (Rp : PJet 6) (h : lit7P nd = some Rp) :
    ∃ Re : Jet 6, L.tab nd = some Re ∧
      coversJet Rp.toJet Re = true := by
  unfold lit7P at h
  by_cases ha : nd.a = 0
  · rw [if_pos ha] at h
    injection h with hh
    subst hh
    refine ⟨dCst (n := 6) (piV : QI), ?_, coversJet_packJet _⟩
    show L.tab nd = some (dCst (n := 6) (piV : QI))
    rw [show L.tab = litTab from rfl]
    simp only [litTab, litQIOf, if_pos ha]
  · rw [if_neg ha] at h
    by_cases ha2 : nd.a = 2
    · rw [if_pos ha2] at h
      injection h with hh
      subst hh
      refine ⟨dCst (n := 6) (sol0V : QI), ?_, coversJet_packJet _⟩
      show L.tab nd = some (dCst (n := 6) (sol0V : QI))
      rw [show L.tab = litTab from rfl]
      simp only [litTab, litQIOf, if_neg ha]
    · rw [if_neg ha2] at h
      cases h

/-- `lit7P` outputs are well-formed (π / sol0 packed brackets). -/
theorem lit7P_wf (nd : NNode 6) (Rp : PJet 6) (h : lit7P nd = some Rp) : wfP Rp := by
  unfold lit7P at h
  by_cases ha : nd.a = 0
  · rw [if_pos ha] at h
    injection h with hh
    subst hh
    exact wfP_packJet (validQI_roundQI (by norm_num [piV, QI.toQI, QR.toQ]))
      (fun _ => validQI_roundQI (le_refl _)) (fun _ _ => validQI_roundQI (le_refl _))
  · rw [if_neg ha] at h
    by_cases ha2 : nd.a = 2
    · rw [if_pos ha2] at h
      injection h with hh
      subst hh
      exact wfP_packJet (validQI_roundQI (by norm_num [sol0V, QI.toQI, QR.toQ]))
        (fun _ => validQI_roundQI (le_refl _)) (fun _ _ => validQI_roundQI (le_refl _))
    · rw [if_neg ha2] at h
      cases h

/-- **The packed tight check implies `ValidA`** for the packed root (modulo the
exact `sStepX` fold, the 133.7 s/leaf exact terminal that is out of scope). -/
theorem valid (ctx : NLCtx cert)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX L cert ctx) cert.nodes []
      = some (r :: rs))
    (hD : ctx.D = (nliBox cert).toSet) :
    ∃ root : Jet 6, ValidA r.f (nliBox cert) (nliData cert root) :=
  pCheckXT_validA L lit7P cert ctx w w_le w_nonneg
    lit7P_guard lit7P_wf vocab check hfold hD

#print axioms valid

#print axioms check
#print axioms tightOnly
#print axioms nliCheck

end Kepler.Text.OxLeafTight
