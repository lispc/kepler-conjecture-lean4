/-
Kepler.Text.TaylorCert.PackedFusePack — lane `ox-bprime-residual-w1`
(2026-12-05).

**The packed root slack, and the fused checker with a packed terminal.**

The landed fused checker `PackedRuleXFuse.pCheckFuse` walks the DAG once with
the packed native `atan` rule, but its terminal is the kit's *exact*
`dSlackOk` on the packed root: `dInfl` composes the root's `g`/`e` channels in
`QR` arithmetic whose denominators multiply, which the fusion lane measured at
~3.4 s/leaf (the exact terminal re-introduces the cost the packed walk just
removed).

This module replaces the terminal by the **packed** inflation:

* `pSlackOk wp X` is `(pInfl wp X).lt X.v.lo`, i.e. `Σ w_i |g_i| + err/2`
  computed in `PInt` fixed-point (`2^-96` grid, outward rounded) and compared
  against the packed value's lower end.  Cost: one `pSum2` fold (n products)
  plus one `pErr` fold (n² products), i.e. ~800 `Int` multiplications for
  `n = 6` — no rational composition.
* `pSlackOk_sound` bridges it to the kit terminal under the *same* hypothesis
  the checker already has (`cert.wq ≤ wp` and nonnegative widths):
  `pInfl_dom` gives `dInfl w X.toJet ≤ pInfl wp X`, and `X.v.lo` is the same
  rational in both images, so a packed slack implies `dSlackOk`.
* `pCheckFuseP` is the fused walk with the packed terminal; the soundness
  chain (`pCheckFuseP_nliCheck`, `pCheckFuseP_validA`) is the landed
  `pFuseNodes_sound` plus `pSlackOk_sound`.

Nothing of `PackedRuleXFuse` / `PackedAtanNative` is changed or re-proved: the
new terminal is an additional definition and the soundness lemmas are the
landed ones with the terminal swapped.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedRuleXFuse

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl s1TagOK s1KidsOK s1TagOKX s1KidsOKX)
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false

/-! ## The packed root slack -/

/-- **Packed root slack**: the packed inflation is strictly below the packed
value's lower end.  Same `Bool` shape as `dSlackOk`, `PInt` arithmetic. -/
def pSlackOk {n : Nat} (wp : Fin n → PInt) (X : PJet n) : Bool :=
  (pInfl wp X).lt X.v.lo

/-- **The packed terminal implies the kit terminal.**  The checker's weight
hypothesis (`w ≤ wp`, `0 ≤ w`) and packed validity of the root are exactly the
hypotheses of `pInfl_dom`. -/
theorem pSlackOk_sound {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hX : wfP X) (h : pSlackOk wp X = true) :
    dSlackOk w X.toJet = true := by
  unfold pSlackOk at h
  have hlt : (pInfl wp X).toQ < X.v.lo.toQ := (PInt.toQ_lt _ _).mp h
  have hdom : (NLI6.dInfl w X.toJet).toQ ≤ (pInfl wp X).toQ :=
    pInfl_dom w wp X hW hw hX.2.1 hX.2.2
  unfold NLI6.dSlackOk
  exact (toQ_lt _ _).mpr (by
    rw [PJet.toJet_v_lo]
    exact lt_of_le_of_lt hdom hlt)

/-! ## The fused checker with the packed terminal -/

/-- The fused walk, terminal `pSlackOk` on the root. -/
noncomputable def pCheckFuseP {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  match pFuseNodes lit7 wp cert cert.nodes [] with
  | some (root :: _) => pSlackOk wp root
  | _ => false

/-- **`pCheckFuseP` implies the unified declarative checker and the kit root
slack.** -/
theorem pCheckFuseP_nliCheck {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hcheck : pCheckFuseP lit7P wp cert = true) :
    ∃ (root : PJet n) (rest : List (PJet n)),
      pFuseNodes lit7P wp cert cert.nodes [] = some (root :: rest) ∧
        nliCheckWithX lit7E ⟨cert, (root :: rest).map PJet.toJet⟩ = true ∧
        dSlackOk cert.wq root.toJet = true := by
  unfold pCheckFuseP at hcheck
  generalize hfold : pFuseNodes lit7P wp cert cert.nodes [] = acc at hcheck
  cases acc with
  | none => simp at hcheck
  | some l =>
    cases l with
    | nil => simp at hcheck
    | cons root rest =>
      simp only [] at hcheck
      obtain ⟨zs, hout, hwf, htrace⟩ :=
        pFuseNodes_sound lit7P lit7E hLit hwfLit cert wp hW hw cert.nodes [] (root :: rest) hvocab
          (fun A hA => by simp at hA) hfold
      have hlen : (root :: rest).length = cert.nodes.length := by
        have h := pFuseNodes_length lit7P wp cert cert.nodes [] (root :: rest) hfold
        simpa using h
      refine ⟨root, rest, rfl, ?_, ?_⟩
      · unfold nliCheckWithX
        rw [Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · simp only [decide_eq_true_eq]
          simpa only [List.length_map] using hlen
        · have htr : (NliCert.mk cert ((root :: rest).map PJet.toJet)).trace
              = cert.nodes.zip (zs.map PJet.toJet) := by
            unfold NliCert.trace
            rw [hout]
            simp only [List.reverse_cons, List.map_append, List.map_reverse, List.reverse_reverse,
              List.map_cons, List.append_nil]
          rw [htr]
          exact htrace
      · exact pSlackOk_sound cert.wq wp root hW hw (hwf root (by simp)) hcheck

/-- **The semantic terminal**: a passing `pCheckFuseP` plus the semantic fold
yields `ValidA` for the packed root *and* the kit root slack decision. -/
theorem pCheckFuseP_validA {n : Nat} (L : Lit7 n)
    (lit7P : NNode n → Option (PJet n))
    (cert : NLICert n) (ctx : NLCtx cert) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, L.tab nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hcheck : pCheckFuseP lit7P wp cert = true)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX L cert ctx) cert.nodes [] = some (r :: rs))
    (hD : ctx.D = (nliBox cert).toSet) :
    ∃ root : Jet n, ValidA r.f (nliBox cert) (nliData cert root) ∧
      dSlackOk cert.wq root = true := by
  obtain ⟨root, rest, hP, hck, hslack⟩ :=
    pCheckFuseP_nliCheck lit7P L.tab hLit hwfLit cert wp hW hw hvocab hcheck
  have hck' : nliCheckWithX L.tab ⟨cert, (root :: rest).map PJet.toJet⟩ = true := hck
  refine ⟨root.toJet, ?_, ?_⟩
  · exact nliValidAWithX L ⟨cert, (root :: rest).map PJet.toJet⟩ ctx hck' rfl hfold hD
  · simpa only [PJet.toJet] using hslack

/-! ## The two-pass ablation with the packed terminal -/

/-- The landed two-pass walk, terminal `pSlackOk` (ablation: no fused walk). -/
noncomputable def pSlackXNP {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Option Bool :=
  match pFoldXN lit7 wp cert with
  | some (r :: _) => some (pSlackOk wp r)
  | _ => none

#print axioms pSlackOk_sound
#print axioms pCheckFuseP_nliCheck
#print axioms pCheckFuseP_validA
#print axioms pSlackXNP

end Packed
end Kepler.Text.TaylorCert
