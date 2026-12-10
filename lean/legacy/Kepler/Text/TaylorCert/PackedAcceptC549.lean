/-
Kepler.Text.TaylorCert.PackedAcceptC549 — lane `taylor-cert-packed-sound-w1` (2026-12-02).

**C549 acceptance of the packed checker: `pCheck ⇒ ValidA`.**

The 93-node C549 leaf (`sqrt` + `2 inv` + `atan`, one tag-7 `π`) passes the
packed recompute checker at scale `2^-96`; the rule-layer reduction
(`PackedCheck.pCheck_nliCheck`) turns this into a passing `nliCheckWith`, and
`NliKit.nliRootEnclWith` / `nliValidAWith` give the S1 envelope and `ValidA`
for the same leaf function `r.f` on the same leaf box.

Note: the certificate is **unchanged** (`c549Cert`): at `2^-96` the packed
prefix is fine enough that the kit's tight `dSqrtOK` bracket test at node 82
still passes (the `2^-48` lane failed by a few ulps).  No statement or
definition is modified; the declared hints are the packed recomputation, not
the exact data fold.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.PackedCheck
import Kepler.Text.TaylorCert.PilotC549
import Kepler.Text.TaylorCert.NliC549

namespace Kepler.Text.TaylorCert
namespace PackedAcceptC549

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI)
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.C549NLI0
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## Packed certificate data -/

/-- Upward packing of a width `QR` to the packed grid. -/
def packQRup (q : QR) : PInt := (PQI.pack (Kepler.Text.TaylorSecond.Wt0Jet.QI.const q)).hi

/-- The packed width vector of the C549 leaf. -/
def c549WP : Fin 6 → PInt := fun i => packQRup (c549Wq i)

/-- The per-cert tag-7 table: `a = 0` is the packed `π` bracket. -/
noncomputable def c549Lit7P : NNode 6 → Option (PJet 6) :=
  fun nd => if nd.a = 0 then
    some (packJet (NLI6.dCst (n := 6) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI)))
  else none

/-! ## Weight bridge and validity -/

theorem packQRup_le (q : QR) : q.toQ ≤ (packQRup q).toQ := by
  unfold packQRup
  simp only [PInt.toQ]
  rw [show (((PQI.pack (Kepler.Text.TaylorSecond.Wt0Jet.QI.const q)).hi).n : ℚ)
      = ⌈q.toQ * (pS : ℚ)⌉ from pack_hi_cast _]
  rw [le_div_iff₀ pS_pos]
  have h := Int.le_ceil (q.toQ * (pS : ℚ))
  linarith

theorem c549W_le : ∀ i, (c549Wq i).toQ ≤ (c549WP i).toQ := fun i => packQRup_le _

theorem c549W_nonneg : ∀ i, 0 ≤ (c549Wq i).toQ := by
  intro i
  fin_cases i <;> norm_num [c549Wq, QR.toQ]

/-! ## Vocabulary and the packed check -/

/-- Every node of the C549 DAG is in the S1 vocabulary (`0`–`6`, `10`) or the
`π` literal (tag `7`). -/
theorem c549NodesVocab :
    c549Cert.nodes.all (fun nd => s1TagOK nd || decide (nd.op = 7)) = true := by
  decide +kernel

theorem c549_hvocab : ∀ nd ∈ c549Cert.nodes, s1TagOK nd = true ∨ nd.op = 7 := by
  intro nd h
  have h' := List.all_eq_true.mp c549NodesVocab nd h
  rw [Bool.or_eq_true] at h'
  rcases h' with h | h
  · exact Or.inl h
  · exact Or.inr (of_decide_eq_true h)

/-- **The packed checker accepts the C549 leaf** (93 nodes, scale `2^-96`). -/
theorem c549PackedCheck : pCheck c549Lit7P c549WP c549Cert = true := by
  decide +kernel

/-- The tag-7 guard: whenever the packed literal table returns a bracket, the
kit's default `π` table returns one and is contained. -/
theorem c549Lit7_guard (nd : NNode 6) (Rp : PJet 6)
    (h : c549Lit7P nd = some Rp) :
    ∃ Re : Jet 6, stdLit7 nd = some Re ∧ coversJet Rp.toJet Re = true := by
  unfold c549Lit7P at h
  by_cases ha : nd.a = 0
  · rw [if_pos ha] at h
    injection h with h
    subst h
    refine ⟨NLI6.dCst (n := 6) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI), ?_,
      coversJet_packJet _⟩
    simp only [stdLit7, if_pos ha]
  · rw [if_neg ha] at h
    cases h

/-- The tag-7 guard at the validity layer: the packed `π` bracket is valid. -/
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

/-! ## From the packed check to the S1 envelope -/

/-- The packed checker's fold head in `Jet` form. -/
theorem c549PackedRootEncl (r : PilotC549.LeafJet) (rs : List PilotC549.LeafJet)
    (hfold : Fold sStepC c549Cert.nodes [] = some (r :: rs)) :
    ∃ root : Jet 6, S1Encl ctxC.D ctxC.c ctxC.wQ r.f root := by
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck c549Lit7P (stdLit7 (n := 6)) c549Lit7_guard c549Lit7_wf c549Cert c549WP
      c549W_le c549W_nonneg c549_hvocab c549PackedCheck
  have hn93 : c549Cert.nodes.length = 93 := by decide
  have hlen : outP.length = 93 := by
    have h := S1Trace.Fold_length (pRuleWith c549Lit7P c549WP c549Cert) c549Cert.nodes
      [] outP hP
    simpa [hn93] using h
  cases outP with
  | nil => simp at hlen
  | cons root rest =>
    exact ⟨root.toJet, nliRootEnclWith (stdLit7 (n := 6))
      ⟨c549Cert, (root :: rest).map PJet.toJet⟩ ctxC sStepC NliC549.nliStepC_holds
      hcheck rfl hfold⟩

/-- **`ValidA` for the C549 leaf from the packed checker** (same box and same
leaf function; the data is the checker's packed root hint). -/
theorem c549PackedValid (r : PilotC549.LeafJet) (rs : List PilotC549.LeafJet)
    (hfold : Fold sStepC c549Cert.nodes [] = some (r :: rs)) :
    ∃ root : Jet 6,
      ValidA r.f PilotC549.pilotBox (nliData c549Cert root) := by
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck c549Lit7P (stdLit7 (n := 6)) c549Lit7_guard c549Lit7_wf c549Cert c549WP
      c549W_le c549W_nonneg c549_hvocab c549PackedCheck
  have hn93 : c549Cert.nodes.length = 93 := by decide
  have hlen : outP.length = 93 := by
    have h := S1Trace.Fold_length (pRuleWith c549Lit7P c549WP c549Cert) c549Cert.nodes
      [] outP hP
    simpa [hn93] using h
  cases outP with
  | nil => simp at hlen
  | cons root rest =>
    refine ⟨root.toJet, ?_⟩
    have hV := nliValidAWith (stdLit7 (n := 6))
      ⟨c549Cert, (root :: rest).map PJet.toJet⟩ ctxC sStepC NliC549.nliStepC_holds
      hcheck rfl hfold (by rfl)
    exact hV

/-- **End-to-end C549**: there is a semantic root of the leaf's own fold and a
packed checker root hint such that the packed root data is `ValidA`. -/
theorem c549PackedValid_exists :
    ∃ (r : PilotC549.LeafJet) (root : Jet 6),
      ValidA r.f PilotC549.pilotBox (nliData c549Cert root) := by
  obtain ⟨root0, rest0, r, rs, hdata, hfold, hX, hslack⟩ := PilotC549.exists_dataRoot
  obtain ⟨root, hV⟩ := c549PackedValid r rs hfold
  exact ⟨r, root, hV⟩

#print axioms c549W_le
#print axioms c549PackedCheck
#print axioms c549Lit7_guard
#print axioms c549PackedRootEncl
#print axioms c549PackedValid
#print axioms c549PackedValid_exists

end PackedAcceptC549
end Kepler.Text.TaylorCert
