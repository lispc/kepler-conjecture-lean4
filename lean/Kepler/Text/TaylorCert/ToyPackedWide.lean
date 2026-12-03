/-
Lane `tag11-packed-soundness-w1` — Phase 1 synthetic wide-`atan` control.

The landed `NliUnifiedToy` 6-node 6D trace (box `x0 ∈ [2,3]`, so `|x0| > 1`)
driven through the **packed** checker with the wide vocabulary:

```
n0  coord x0
n1  tag 11  wide atan(x0)          (the branch the landed packed checker
n2  tag 7   π        (a = 0)        had no soundness for)
n3  tag 7   1/2      (a = 1)
n4  tag 2   n1 + n2
n5  tag 2   n4 + n3
```

* `toyPackedCheck` — `pCheckX` accepts the certificate (one kernel decision);
* `toyNliCheckW` — `Packed.pCheckX_nliCheckW`: the passing packed check yields
  the unified exact checker on the packed recomputation;
* `toyPackedValid` — the semantic terminal: a `ValidA` for the packed root
  (through `sStepX`'s fold and `nliValidAWithX`);
* negatives: `negToyTag10` (the same DAG with tag `10` — the narrow `atan`
  guard rejects `|x0| > 1`), `negToyIndex` (tag-11 operand index out of
  range), `negToyBadWf` (a tag-11 output whose `pjWfB` fails — the runtime
  gate `pWfNeed 11 = true` rejects it while the local rule still succeeds).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.PackedRuleXWide
import Kepler.Text.TaylorCert.PackedT11
import Kepler.Text.TaylorCert.NliUnifiedToy

namespace Kepler.Text.TaylorCert
namespace ToyPackedWide

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI dCst)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.JetTrace (jpiV)
open Kepler.Text.TaylorCert.NliUnifiedToy

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 0

/-! ## The packed tag-`7` table and the packed widths -/

/-- The packed width table: every width rounded up to the packed grid. -/
def toyWP : Fin 6 → PInt := fun i => PackedT11.packQRup (cert.wq i)

theorem toyW_le : ∀ i, (cert.wq i).toQ ≤ (toyWP i).toQ :=
  fun i => PackedT11.packQRup_le _

theorem toyW_nonneg : ∀ i, 0 ≤ (cert.wq i).toQ := by
  intro i
  fin_cases i <;> norm_num [cert, qh, QR.toQ]

/-- The packed per-cert tag-`7` table: `a = 0` is the packed `π` bracket,
every other selector the packed `1/2` bracket (guarded on `op = 7`, which the
rule queries anyway). -/
def toyLit7P (nd : NNode 6) : Option (PJet 6) :=
  if nd.op = 7 then
    if nd.a = 0 then some (packJet (dCst (n := 6) (jpiV : QI)))
    else some (packJet (dCst (n := 6) litQ))
  else none

/-! ## The tag-`7` domination inputs -/

theorem toyLit7_guard (nd : NNode 6) (Rp : PJet 6) (h : toyLit7P nd = some Rp) :
    ∃ Re : Jet 6, L.tab nd = some Re ∧ coversJet Rp.toJet Re = true := by
  unfold toyLit7P at h
  by_cases h7 : nd.op = 7
  · rw [if_pos h7] at h
    by_cases ha : nd.a = 0
    · rw [if_pos ha] at h
      injection h with hh
      subst hh
      exact ⟨dCst (n := 6) (jpiV : QI), by
        simp only [NliUnifiedToy.L, NliUnifiedToy.litTab, h7, if_true,
          NliUnifiedToy.litQIOf, if_pos ha], coversJet_packJet _⟩
    · rw [if_neg ha] at h
      injection h with hh
      subst hh
      exact ⟨dCst (n := 6) litQ, by
        simp only [NliUnifiedToy.L, NliUnifiedToy.litTab, h7, if_true,
          NliUnifiedToy.litQIOf, if_neg ha], coversJet_packJet _⟩
  · rw [if_neg h7] at h
    cases h

theorem toyLit7_wf (nd : NNode 6) (Rp : PJet 6) (h : toyLit7P nd = some Rp) :
    wfP Rp := by
  unfold toyLit7P at h
  by_cases h7 : nd.op = 7
  · rw [if_pos h7] at h
    by_cases ha : nd.a = 0
    · rw [if_pos ha] at h
      injection h with hh
      subst hh
      exact wfP_packJet (validQI_roundQI (by norm_num [jpiV, QI.const, QI.toQI, QR.toQ]))
        (fun _ => validQI_roundQI (le_refl _)) (fun _ _ => validQI_roundQI (le_refl _))
    · rw [if_neg ha] at h
      injection h with hh
      subst hh
      exact wfP_packJet (validQI_roundQI (by norm_num [litQ, qh, QI.const, QI.toQI, QR.toQ]))
        (fun _ => validQI_roundQI (le_refl _)) (fun _ _ => validQI_roundQI (le_refl _))
  · rw [if_neg h7] at h
    cases h

/-! ## Vocabulary and the packed check -/

theorem toyVocab :
    cert.nodes.all (fun nd => s1TagOK nd || decide (nd.op = 7) || decide (nd.op = 11))
      = true := by
  decide +kernel

theorem toyHvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := by
  intro nd h
  have h' := List.all_eq_true.mp toyVocab nd h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h'
  rcases h' with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (of_decide_eq_true h))
  · exact Or.inr (Or.inr (of_decide_eq_true h))

/-- **The packed checker accepts the wide-`atan` toy** (`|x0| > 1`). -/
theorem toyPackedCheck : pCheckX toyLit7P toyWP cert = true := by
  decide +kernel

/-- **Soundness: the passing packed check yields the unified exact checker** on
the packed recomputation. -/
theorem toyNliCheckW :
    ∃ outP : List (PJet 6),
      pFoldXWith toyLit7P toyWP cert [] cert.nodes = some outP ∧
        nliCheckWithX L.tab ⟨cert, outP.map PJet.toJet⟩ = true :=
  pCheckX_nliCheckW toyLit7P L.tab toyLit7_guard toyLit7_wf cert toyWP toyW_le toyW_nonneg
    toyHvocab toyPackedCheck

/-- **Semantic terminal**: a `ValidA` for the packed root on the toy box. -/
theorem toyPackedValid :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (root : Jet 6), ValidA f (nliBox cert) (nliData cert root) := by
  obtain ⟨r, rs, hfold, _⟩ := toyFoldData
  obtain ⟨root, hV⟩ :=
    pCheckXW_validA L toyLit7P cert ctx toyWP toyW_le toyW_nonneg
      toyLit7_guard toyLit7_wf toyHvocab toyPackedCheck hfold (by rfl)
  exact ⟨r.f, root, hV⟩

/-! ## Negative controls -/

/-- The same DAG with the tag-`11` node turned into a tag-`10` (`dAtanOK`-style
narrow `atan`): the guard `atanR(pVB) ≤ 1` is false for `x0 ∈ [2,3]`. -/
def cert10 : NLICert 6 :=
  { cert with nodes := cert.nodes.map (fun nd => if nd.op = 11 then { nd with op := 10 } else nd) }

/-- **Negative (narrow `atan` is not enough)**: the tag-`10` version of the same
wide-`atan` DAG is rejected. -/
theorem negToyTag10 : pCheckX toyLit7P toyWP cert10 = false := by
  decide +kernel

/-- A tag-`11` node whose operand index is out of range at its position. -/
def certIdx : NLICert 6 :=
  { cert with nodes := [nX0, ⟨11, 1, 0, q0, q0, q0, q0, 0, 0, dZeroJet 6⟩] }

/-- **Negative (shape guard)**: a forward/out-of-range tag-`11` operand is
rejected by `pKidsOK`. -/
theorem negToyIndex : pCheckX toyLit7P toyWP certIdx = false := by
  decide +kernel

/-- A packed jet with its value bracket reversed. -/
def revPVal (X : PJet 6) : PJet 6 := { X with v := ⟨X.v.hi, X.v.lo⟩ }

/-- A genuinely inverted bracket `[1000, 0]` (the reversed `π` bracket is still
inside the wide `atan` padding, so it does **not** invert — a measured fact of
`atanPtLoQR`/`atanPtHiQR`). -/
def badQI : QI := ⟨⟨1000, 0⟩, ⟨0, 0⟩⟩

/-- The bad packed tag-`7` table: one inverted value bracket. -/
def toyLit7Bad (nd : NNode 6) : Option (PJet 6) :=
  if nd.op = 7 then some (packJet (dCst (n := 6) badQI)) else none

/-- A two-node certificate: a (bad) tag-`7` literal and a tag-`11` node. -/
def certBad : NLICert 6 :=
  { cert with nodes :=
      [⟨7, 0, 0, q0, q0, q0, q0, 0, 0, dCst (n := 6) (jpiV : QI)⟩,
       ⟨11, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 6⟩] }

/-- A zero packed width table. -/
def wp0 : Fin 6 → PInt := fun _ => ⟨0⟩

/-- The packed prefix produced by the (bad) tag-`7` literal. -/
def badPre : List (PJet 6) := [packJet (dCst (n := 6) badQI)]

/-- The local rule at the tag-`11` node of `certBad` still **succeeds** (the
delegated `dAtanWide` has no guard) … -/
theorem certBad_rule_ok :
    (pRuleXWith toyLit7Bad wp0 certBad badPre
      ⟨11, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 6⟩).isSome = true := by
  decide +kernel

/-- **Negative (the `pWfNeed 11` runtime gate)**: the tag-`11` output built on a
reversed value bracket fails `pjWfB`, and `pCheckX` rejects the certificate.
This is exactly the conjunct `pWfNeed 11 = true` adds; the local rule alone
would accept. -/
theorem negToyBadWf : pCheckX toyLit7Bad wp0 certBad = false := by
  decide +kernel


end

end ToyPackedWide
end Kepler.Text.TaylorCert
