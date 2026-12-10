/-
Kepler.Text.TaylorCert.C549SharedPacked — lane `c549-taylorcert-pilot-w1` (2026-12-02).

**Packed layer on top of the shared C549 DAG** (kept separate so the exact-S1
leaf modules import only the S1 kit, not the packed arithmetic stack).

* `packQRup` / `packQRup_le` — upward packing of a width to the packed grid;
* `c549Lit7P` — the per-cert tag-7 table (`π`), with its refinement and
  validity guards;
* `c549PackedValidA` — `pCheck` ⇒ `ValidA` (`PackedCheck.pCheck_nliCheck`);
* `c549PackedLeafPos` — `pCheck` + exact data fold + `tmCheckA` ⇒ the same
  positivity statement as `C549Shared.c549LeafPos`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.C549Shared
import Kepler.Text.TaylorCert.PackedCheck

namespace Kepler.Text.TaylorCert
namespace C549Shared

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dCst dOne QR.toQ)
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## Packed path: widths, literal table, guards -/

/-- Upward packing of a width `QR` to the packed grid. -/
def packQRup (q : QR) : PInt := (PQI.pack (QI.const q)).hi

theorem packQRup_le (q : QR) : q.toQ ≤ (packQRup q).toQ := by
  unfold packQRup
  simp only [PInt.toQ]
  rw [show (((PQI.pack (Kepler.Text.TaylorSecond.Wt0Jet.QI.const q)).hi).n : ℚ)
      = ⌈q.toQ * (pS : ℚ)⌉ from pack_hi_cast _]
  rw [le_div_iff₀ pS_pos]
  have h := Int.le_ceil (q.toQ * (pS : ℚ))
  linarith

/-- The per-cert tag-7 table: `a = 0` is the packed `π` bracket. -/
noncomputable def c549Lit7P : NNode 6 → Option (PJet 6) :=
  fun nd => if nd.a = 0 then
    some (packJet (dCst (n := 6) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI)))
  else none

/-- The tag-7 guard: the packed table refines the kit's default `π` table. -/
theorem c549Lit7_guard (nd : NNode 6) (Rp : PJet 6)
    (h : c549Lit7P nd = some Rp) :
    ∃ Re : Jet 6, stdLit7 nd = some Re ∧ coversJet Rp.toJet Re = true := by
  unfold c549Lit7P at h
  by_cases ha : nd.a = 0
  · rw [if_pos ha] at h
    injection h with h
    subst h
    exact ⟨dCst (n := 6) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI),
      by simp only [stdLit7, if_pos ha], coversJet_packJet _⟩
  · rw [if_neg ha] at h
    cases h

/-- The tag-7 guard at the validity layer. -/
theorem c549Lit7_wf (nd : NNode 6) (Rp : PJet 6) (h : c549Lit7P nd = some Rp) :
    wfP Rp := by
  unfold c549Lit7P at h
  by_cases ha : nd.a = 0
  · rw [if_pos ha] at h
    injection h with h
    subst h
    refine wfP_packJet ?_ (fun _ => validQI_roundQI (le_refl _))
      (fun _ _ => validQI_roundQI (le_refl _))
    have hjpi : (Kepler.Text.TaylorCert.JetTrace.jpiV : QI).lo.toQ
        ≤ (Kepler.Text.TaylorCert.JetTrace.jpiV : QI).hi.toQ := by
      norm_num [Kepler.Text.TaylorCert.JetTrace.jpiV, QR.toQ]
    exact validQI_roundQI hjpi
  · rw [if_neg ha] at h
    cases h

/-! ## Packed path: `pCheck` ⇒ `ValidA` -/

/-- **`ValidA` for the leaf function from the packed checker**: the packed
recomputation (explicit fold witness `rp :: restP`) passes `pCheck_nliCheck`,
which yields a passing exact `nliCheckWith` on the packed hints; `nliValidAWith`
then gives `ValidA` for the semantic root on the certificate box, with the
packed root data. -/
theorem c549PackedValidA (cert : NLICert 6) (ctx : NLCtx cert)
    (hD : ctx.D = (nliBox cert).toSet)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7)
    (hW : ∀ i, (cert.wq i).toQ ≤ (packQRup (cert.wq i)).toQ)
    (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hcheck : pCheck c549Lit7P (fun i => packQRup (cert.wq i)) cert = true)
    {rp : PJet 6} {restP : List (PJet 6)}
    (hP : pFoldWith c549Lit7P (fun i => packQRup (cert.wq i)) cert [] cert.nodes
      = some (rp :: restP))
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (nliStep cert ctx) cert.nodes [] = some (r :: rs)) :
    ValidA (sRoot cert ctx (nliStep cert ctx)).f (nliBox cert) (nliData cert rp.toJet) := by
  obtain ⟨outP, hP', hcheck'⟩ :=
    pCheck_nliCheck c549Lit7P (stdLit7 (n := 6)) c549Lit7_guard c549Lit7_wf
      cert (fun i => packQRup (cert.wq i)) hW hw hvocab hcheck
  have hout : outP = rp :: restP :=
    Option.some.injEq _ _ |>.mp (hP'.symm.trans hP)
  subst hout
  have hV := nliValidAWith (stdLit7 (n := 6))
    ⟨cert, (rp :: restP).map PJet.toJet⟩ ctx (nliStep cert ctx)
    (nliStep_sound cert ctx) hcheck' rfl hfold hD
  rw [c549SRoot_eq hfold]
  exact hV

/-- **The packed leaf assembly**: a passing packed check plus the exact data
fold (needed for the semantic root) and the `tmCheckA` data check proves the
same positivity statement as `c549LeafPos`. -/
theorem c549PackedLeafPos (cert : NLICert 6) (ctx : NLCtx cert)
    (hD : ctx.D = (nliBox cert).toSet)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7)
    (hW : ∀ i, (cert.wq i).toQ ≤ (packQRup (cert.wq i)).toQ)
    (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hpre : ∀ nd ∈ cert.nodes, c549Pre nd = true)
    (hcheck : pCheck c549Lit7P (fun i => packQRup (cert.wq i)) cert = true)
    {rp : PJet 6} {restP : List (PJet 6)}
    (hP : pFoldWith c549Lit7P (fun i => packQRup (cert.wq i)) cert [] cert.nodes
      = some (rp :: restP))
    {root : Jet 6} {rest : List (Jet 6)}
    (hfold : Fold (evalStep cert) cert.nodes [] = some (root :: rest))
    (htma : tmCheckA ⟨nliBox cert, nliData cert rp.toJet⟩ = true) :
    ∀ x ∈ ctx.D, 0 < (sRoot cert ctx (nliStep cert ctx)).f x := by
  obtain ⟨r, rs, hsem, _hX⟩ := c549SemFold ctx hpre hfold
  have hV := c549PackedValidA cert ctx hD hvocab hW hw hcheck hP hsem
  have hpos := tmCheckA_sound (cert := ⟨nliBox cert, nliData cert rp.toJet⟩) hV htma
  intro x hx
  have hx' : x ∈ (nliBox cert).toSet := by rwa [hD] at hx
  exact hpos x hx'

#print axioms c549Hstep
#print axioms c549LeafPos
#print axioms c549SRoot_eq
#print axioms c549SemFold
#print axioms c549FoldHead
#print axioms packQRup_le
#print axioms c549Lit7_guard
#print axioms c549Lit7_wf
#print axioms c549PackedValidA
#print axioms c549PackedLeafPos

#print axioms packQRup_le
#print axioms c549Lit7_guard
#print axioms c549Lit7_wf
#print axioms c549PackedValidA
#print axioms c549PackedLeafPos

end C549Shared
end Kepler.Text.TaylorCert
