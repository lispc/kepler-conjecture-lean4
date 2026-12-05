/-
Bridge part 4 — production terminal: an island `pCheckFuseTPS` proof yields the
landed `ValidA` statement for the translated certificate.

`island_validA` applies the general bridge `island_true_imp_landed_true` and then
the landed standard-three terminal `pCheckFuseTPS_validA`.  This is the lemma a
per-leaf terminal module uses; it costs the landed chain import only (the island
kernel decision stays in the island leaf module).
-/
import Kepler.OxIsland.Fuse

namespace Kepler.OxIslandBridge

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.QitnpeaTerm
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- **Island `true` ⇒ landed `ValidA`** on the translated certificate. -/
theorem island_validA {n : Nat} (L : Lit7 n)
    (litI : INNode n → Option (IPJet n)) (litL : NNode n → Option (PJet n))
    (hlit : ∀ nd, (litI nd).map tPJet = litL (tNNode nd))
    (cert : INLICert n) (ctx : NLCtx (tNLICert cert))
    (wpI : Fin n → IPInt) (wp : Fin n → PInt) (hwp : tWP wpI = wp)
    (hW : ∀ i, ((tNLICert cert).wq i).toQ ≤ (wp i).toQ)
    (hw : ∀ i, 0 ≤ ((tNLICert cert).wq i).toQ)
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), litL nd = some Rp →
      ∃ Re : Jet n, L.tab nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), litL nd = some Rp → wfP Rp)
    (hvocab : ∀ nd ∈ (tNLICert cert).nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hcheck : OxI.pCheckFuseTPS litI wpI cert = true)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX L (tNLICert cert) ctx) (tNLICert cert).nodes [] = some (r :: rs))
    (hD : ctx.D = (nliBox (tNLICert cert)).toSet) :
    ∃ root : Jet n, ValidA r.f (nliBox (tNLICert cert)) (nliData (tNLICert cert) root) ∧
      dSlackOk (tNLICert cert).wq root = true := by
  have hchk := island_true_imp_landed_true litI litL hlit wpI cert hcheck
  rw [hwp] at hchk
  exact pCheckFuseTPS_validA L litL (tNLICert cert) ctx wp hW hw hLit hwfLit hvocab hchk hfold hD

#print axioms island_true_imp_landed_true
#print axioms island_validA

end Kepler.OxIslandBridge
