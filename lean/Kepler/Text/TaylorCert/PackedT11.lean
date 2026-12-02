/-
Kepler.Text.TaylorCert.PackedT11 — lane `packed-t11-probe-w1` (2026-12-03).

**Packed checker acceptance of the T11 `1_1_1` 149-node leaf.**

The landed T11 leaf (`NliT11.cert` = `T11Pilot.Leaf0.cert`, tags
`{0,1,2,3,4,5,6,7,10}`, no `8`/`9`/`11`) is run through the packed recompute
checker (`Packed.pCheck`) at the sound scale `2^-96`:

* `t11Lit7P` — the per-cert tag-`7` packed table: `a = 0` is `packJet (dCst
  jpiV)` (the packed `π` bracket), `a = 1` is `packJet (dCst const1V)` (the
  packed `const1` bracket); every other selector is rejected.  The two nodes
  are exactly the leaf's `piLit` (node 2) and `const1Lit` (node 126);
* `t11PackedCheck` — one kernel decision, **the whole 149-node DAG passes**
  (no prefix fails; tags `8`/`9`/`11` do not occur, so `pWfNeed`/`pjWfB` is
  never triggered);
* `t11Lit7_guard`/`t11Lit7_wf` — the tag-`7` domination and validity inputs
  of `Packed.pCheck_nliCheck`;
* `t11PackedValid_exists` — end-to-end `ValidA` for the leaf's own
  `targetFun`, the **same statement shape** as the landed
  `NliT11.t11ValidTarget`/`NliT11.t11Exists` (same `targetFun`, same box
  `nliBox cert`, same `nliData` shape), but with the root hint produced by
  the **packed** checker instead of the exact data fold.

No statement or definition is modified: the certificate is `NliT11.cert`
verbatim, the scale is the landed `2^-96`, the kit's `evalStep` handles the
delegated tags (`5`/`6`/`10`) exactly as for C549/Ox.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.PackedCheck
import Kepler.Text.TaylorCert.NliT11

namespace Kepler.Text.TaylorCert
namespace PackedT11

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dCst)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## Packed certificate data -/

/-- Upward packing of a width `QR` to the packed grid. -/
def packQRup (q : QR) : PInt := (PQI.pack (Kepler.Text.TaylorSecond.Wt0Jet.QI.const q)).hi

/-- The packed width vector of the T11 leaf. -/
def t11WP : Fin 6 → PInt := fun i => packQRup (NliT11.cert.wq i)

/-- The per-cert tag-`7` table: `a = 0` is the packed `π` bracket
(`jpiV`), `a = 1` the packed `const1` bracket (`const1V`); every other
selector is rejected (the packed mirror of `NliT11.t11Lit7`). -/
def t11Lit7P : NNode 6 → Option (PJet 6) :=
  fun nd =>
    if nd.a = 0 then
      some (packJet (NLI6.dCst (n := 6) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI)))
    else if nd.a = 1 then
      some (packJet (NLI6.dCst (n := 6) (const1V : QI)))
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

theorem t11W_le : ∀ i, (NliT11.cert.wq i).toQ ≤ (t11WP i).toQ := fun _ => packQRup_le _

theorem t11W_nonneg : ∀ i, 0 ≤ (NliT11.cert.wq i).toQ := by
  intro i
  fin_cases i <;>
    norm_num [NliT11.cert, Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0.cert,
      Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0.leafWq, QR.toQ]

/-! ## Vocabulary and the packed check -/

/-- Every node of the T11 DAG is in the S1 vocabulary (`0`–`6`, `10`) or the
tag-`7` literal table.  The leaf uses **no** tags `8`/`9`/`11`. -/
theorem t11NodesVocab :
    NliT11.cert.nodes.all (fun nd => s1TagOK nd || decide (nd.op = 7)) = true := by
  decide +kernel

theorem t11_hvocab : ∀ nd ∈ NliT11.cert.nodes, s1TagOK nd = true ∨ nd.op = 7 := by
  intro nd h
  have h' := List.all_eq_true.mp t11NodesVocab nd h
  rw [Bool.or_eq_true] at h'
  rcases h' with h | h
  · exact Or.inl h
  · exact Or.inr (of_decide_eq_true h)

/-- **The packed checker accepts the 149-node T11 leaf** (scale `2^-96`). -/
theorem t11PackedCheck : pCheck t11Lit7P t11WP NliT11.cert = true := by
  decide +kernel

/-! ## The tag-7 guard (packed table dominates the exact table) -/

theorem t11Lit7_guard (nd : NNode 6) (Rp : PJet 6) (h : t11Lit7P nd = some Rp) :
    ∃ Re : Jet 6, NliT11.t11Lit7 nd = some Re ∧ coversJet Rp.toJet Re = true := by
  simp only [t11Lit7P] at h
  by_cases ha0 : nd.a = 0
  · rw [if_pos ha0] at h
    injection h with h
    subst h
    exact ⟨NLI6.dCst (n := 6) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI),
      by simp only [NliT11.t11Lit7, if_pos ha0], coversJet_packJet _⟩
  · rw [if_neg ha0] at h
    by_cases ha1 : nd.a = 1
    · rw [if_pos ha1] at h
      injection h with h
      subst h
      exact ⟨NLI6.dCst (n := 6) (const1V : QI),
        by simp only [NliT11.t11Lit7, if_neg ha0, if_pos ha1], coversJet_packJet _⟩
    · rw [if_neg ha1] at h
      cases h

theorem t11Lit7_wf (nd : NNode 6) (Rp : PJet 6) (h : t11Lit7P nd = some Rp) :
    wfP Rp := by
  simp only [t11Lit7P] at h
  by_cases ha0 : nd.a = 0
  · rw [if_pos ha0] at h
    injection h with h
    subst h
    refine wfP_packJet ?_ (fun _ => validQI_roundQI (le_refl _))
      (fun _ _ => validQI_roundQI (le_refl _))
    exact validQI_roundQI (by
      norm_num [Kepler.Text.TaylorCert.JetTrace.jpiV, QR.toQ])
  · rw [if_neg ha0] at h
    by_cases ha1 : nd.a = 1
    · rw [if_pos ha1] at h
      injection h with h
      subst h
      refine wfP_packJet ?_ (fun _ => validQI_roundQI (le_refl _))
        (fun _ _ => validQI_roundQI (le_refl _))
      exact validQI_roundQI (by norm_num [const1V, QR.toQ])
    · rw [if_neg ha1] at h
      cases h

/-! ## From the packed check to `ValidA` -/

/-- **The packed checker's root is `ValidA`** for any semantic root of the
leaf's own fold (the declared hints are the packed recomputation). -/
theorem t11PackedValid (r : NliT11.SJ) (rs : List NliT11.SJ)
    (hfold : Fold (sStepOf NliT11.CTX) NliT11.cert.nodes [] = some (r :: rs)) :
    ∃ root : Jet 6, ValidA r.f (nliBox NliT11.cert) (nliData NliT11.cert root) := by
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck t11Lit7P NliT11.t11Lit7 t11Lit7_guard t11Lit7_wf
      NliT11.cert t11WP t11W_le t11W_nonneg t11_hvocab t11PackedCheck
  have hn : NliT11.cert.nodes.length = 149 := by decide
  have hlen : outP.length = 149 := by
    have h := S1Trace.Fold_length (pRuleWith t11Lit7P t11WP NliT11.cert)
      NliT11.cert.nodes [] outP hP
    simpa [hn] using h
  cases outP with
  | nil => simp at hlen
  | cons root rest =>
    refine ⟨root.toJet, ?_⟩
    exact nliValidAWith NliT11.t11Lit7 ⟨NliT11.cert, (root :: rest).map PJet.toJet⟩
      NliT11.CTX (sStepOf NliT11.CTX) NliT11.t11Step_holds hcheck rfl hfold (by rfl)

/-- **Closed end-to-end (packed path)**: there is a packed-checker root hint
and the leaf's own `targetFun` is `ValidA` on the certificate box with
`h_mem` from the packed checker — the same statement shape as
`NliT11.t11Exists`, with the root hint from `pCheck` instead of the exact
fold. -/
theorem t11PackedValid_exists :
    ∃ (root : Jet 6), ValidA targetFun (nliBox NliT11.cert) (nliData NliT11.cert root) := by
  obtain ⟨root, rest, r, rs, _hh, hfold⟩ := NliT11.t11FoldExists
  obtain ⟨rootP, hV⟩ := t11PackedValid r rs hfold
  refine ⟨rootP, ?_⟩
  rwa [NliT11.t11RootFun_eq_target r rs hfold] at hV

#print axioms packQRup_le
#print axioms t11W_le
#print axioms t11W_nonneg
#print axioms t11NodesVocab
#print axioms t11_hvocab
#print axioms t11PackedCheck
#print axioms t11Lit7_guard
#print axioms t11Lit7_wf
#print axioms t11PackedValid
#print axioms t11PackedValid_exists

end

end PackedT11
end Kepler.Text.TaylorCert
