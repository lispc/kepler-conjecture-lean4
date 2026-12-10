/-
Kepler.Text.TaylorCert.S1C549 — lane `taylor-cert-s1-checker-w1` (2026-12-02).

**C549 instantiation: `ValidA.h_mem` from the S1 checker, without `r.J.e_mem`.**

The hints are the leaf's own data fold (`PilotC549.dataFold`, the fold of the
kit's `evalStep` over `c549Cert.nodes`); the checker recomputes every local S1
rule from them and checks containment.  The semantic side is the kit's
`sStepC` fold, whose *existence* is the landed `exists_dataRoot` (generic
`fold_sound` + the leaf's `hstepC`); no per-node `J.e_mem` is consumed.

Main results:

* `s1CheckC549`  : `s1check c549Cert [] s1Trace = true` (one kernel decision);
* `s1C549Hmem`   : the root hint's lower-triangular `e` encloses the whole-box
  Hessian of the leaf's own `r.f`;
* `s1C549Valid`  : `ValidA r.f pilotBox (s1Data root)` with `h_mem` from the
  checker (the `r.J.e_mem`-free path).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` is
elaboration-only.
-/
import Kepler.Text.TaylorCert.S1Sound
import Kepler.Text.TaylorCert.PilotC549
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI0

namespace Kepler.Text.TaylorCert
namespace S1C549

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.C549NLI0
open Kepler.Text.TaylorCert.S1Trace

set_option autoImplicit false
set_option maxRecDepth 8000

/-- The leaf's root jet type. -/
abbrev LeafJet := PilotC549.LeafJet

/-! ## Zip projections -/

theorem map_fst_zip_of_length_eq {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      (l₁.zip l₂).map Prod.fst = l₁
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      simp only [List.zip_cons_cons, List.map_cons]
      rw [map_fst_zip_of_length_eq as bs (by
        simp only [List.length_cons] at h; omega)]

theorem map_snd_zip_of_length_eq {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      (l₁.zip l₂).map Prod.snd = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      simp only [List.zip_cons_cons, List.map_cons]
      rw [map_snd_zip_of_length_eq as bs (by
        simp only [List.length_cons] at h; omega)]

/-! ## The hints and the checker trace -/

/-- The declared hints: the leaf's own data fold (untrusted data; the checker
recomputes every rule from them). -/
noncomputable def s1Hints : List (Jet 6) := PilotC549.dataFold.getD []

/-- The hints in evaluation order (the fold accumulator is reversed). -/
noncomputable def s1HintsEval : List (Jet 6) := s1Hints.reverse

/-- The checker trace: nodes paired with their declared hints. -/
noncomputable def s1Trace : List (NNode 6 × Jet 6) := c549Cert.nodes.zip s1HintsEval

/-- **The checker accepts the 93-node C549 trace** (one kernel decision:
the data fold, the local S1 recalculations, and the containments). -/
theorem s1CheckC549 : s1check c549Cert [] s1Trace = true := by decide +kernel

/-! ## The local step at the leaf's semantic step -/

theorem s1stepC_holds : ∀ (preS : List (SJet ctxC.D ctxC.c ctxC.wQ)) (preD : List (Jet 6))
    (nd : NNode 6) (R Z : Jet 6) (S : SJet ctxC.D ctxC.c ctxC.wQ),
    (∀ (a : Nat) (A' : SJet ctxC.D ctxC.c ctxC.wQ) (A : Jet 6),
      idxGetG preS a = some A' → idxGetG preD a = some A →
      S1Encl ctxC.D ctxC.c ctxC.wQ A'.f A) →
    s1rule c549Cert preD nd = some R → sStepC preS nd = some S →
    coversJet Z R = true → S1Encl ctxC.D ctxC.c ctxC.wQ S.f Z := by
  intro preS preD nd R Z S hen hrule hS hcov
  by_cases h7 : nd.op = 7
  · have hSp : S = piSJet := by
      simp only [sStepC, if_pos h7, Option.some.injEq] at hS
      exact hS.symm
    subst hSp
    exact s1step_pi c549Cert ctxC hrule h7 hcov
  · simp only [sStepC, if_neg h7] at hS
    exact s1step_std c549Cert ctxC hen hrule hS hcov

/-! ## Root envelope and `ValidA` -/

/-- The Variant A data carried by the checker's root hint. -/
def s1Data (root : Jet 6) : AffineData 6 where
  c := c549Cq
  w := c549Wq
  fint := root.v
  gint := root.g
  Hint := root.e

/-- **The C549 root envelope**: the checker's root hint encloses the leaf's
own `r.f` in the kit's S1 semantics. -/
theorem s1C549RootEncl (r : LeafJet) (rs : List LeafJet) (root : Jet 6) (rest : List (Jet 6))
    (hfold : Fold sStepC c549Cert.nodes [] = some (r :: rs))
    (hdata : PilotC549.dataFold = some (root :: rest)) :
    S1Encl ctxC.D ctxC.c ctxC.wQ r.f root := by
  have hflD : Fold (evalStep c549Cert) c549Cert.nodes [] = some (root :: rest) := by
    rw [← PilotC549.dataFold_eq]; exact hdata
  have hnodes : c549Cert.nodes.length = 93 := by decide
  have hrest : rest.length = 92 := by
    have h := Fold_length (evalStep c549Cert) c549Cert.nodes [] (root :: rest) hflD
    simp only [List.length_cons, List.length_nil] at h
    omega
  have hrs : rs.length = 92 := by
    have h := Fold_length sStepC c549Cert.nodes [] (r :: rs) hfold
    simp only [List.length_cons, List.length_nil] at h
    omega
  have hnlen : c549Cert.nodes.length = s1HintsEval.length := by
    have hlenD : (root :: rest).length = s1HintsEval.length := by
      simp only [s1HintsEval, s1Hints, hdata, Option.getD_some, List.length_reverse]
    rw [List.length_cons] at hlenD
    omega
  have hmap1 : s1Trace.map (·.1) = c549Cert.nodes :=
    map_fst_zip_of_length_eq _ _ hnlen
  have hmap2 : s1Trace.map (·.2) = s1HintsEval :=
    map_snd_zip_of_length_eq _ _ hnlen
  have hen0 : ∀ (a : Nat) (A' : SJet ctxC.D ctxC.c ctxC.wQ) (A : Jet 6),
      idxGetG ([] : List (SJet ctxC.D ctxC.c ctxC.wQ)) a = some A' →
      idxGetG ([] : List (Jet 6)) a = some A →
      S1Encl ctxC.D ctxC.c ctxC.wQ A'.f A := by
    intro a A' A h1 _
    simp only [idxGetG, nthOptG] at h1
    cases h1
  have hfold' : Fold sStepC (s1Trace.map (·.1)) [] = some (r :: rs) := by
    rw [hmap1]; exact hfold
  obtain ⟨preD', hpreD', hlen', hen'⟩ :=
    s1check_sound c549Cert ctxC sStepC s1stepC_holds s1Trace [] []
      (by rfl) hen0 s1CheckC549 (r :: rs) hfold'
  have hpreD'' : preD' = root :: rest := by
    rw [hpreD', hmap2, s1HintsEval, List.reverse_reverse]
    simp only [s1Hints, hdata, Option.getD_some, List.append_nil]
  rw [hpreD''] at hen'
  have hidxS : idxGetG (r :: rs) 92 = some r := by
    simp only [idxGetG]
    have hl : (r :: rs).length = 93 := by simp only [List.length_cons]; omega
    rw [hl]; rfl
  have hidxD : idxGetG (root :: rest) 92 = some root := by
    simp only [idxGetG]
    have hl : (root :: rest).length = 93 := by simp only [List.length_cons]; omega
    rw [hl]; rfl
  exact hen' 92 r root hidxS hidxD

/-- **The C549 `h_mem`**: the root hint's lower-triangular `e` encloses the
whole-box Hessian of the leaf's own `r.f`. -/
theorem s1C549Hmem (r : LeafJet) (rs : List LeafJet) (root : Jet 6) (rest : List (Jet 6))
    (hfold : Fold sStepC c549Cert.nodes [] = some (r :: rs))
    (hdata : PilotC549.dataFold = some (root :: rest)) :
    ∀ x ∈ ctxC.D, ∀ i j (hij : j ≤ i),
      (root.e i j).toQI.mem (partial2 j i r.f x) := by
  have hroot := s1C549RootEncl r rs root rest hfold hdata
  exact fun x hx i j hij => hroot.e_mem x hx i j hij

/-- **`ValidA` for the C549 leaf from the S1 checker** (no `r.J.e_mem`). -/
theorem s1C549Valid (r : LeafJet) (rs : List LeafJet) (root : Jet 6) (rest : List (Jet 6))
    (hfold : Fold sStepC c549Cert.nodes [] = some (r :: rs))
    (hdata : PilotC549.dataFold = some (root :: rest)) :
    ValidA r.f PilotC549.pilotBox (s1Data root) where
  f_mem := by
    have hroot := s1C549RootEncl r rs root rest hfold hdata
    have hc : (s1Data root).cR = ctxC.c := rfl
    rw [hc]
    exact hroot.v_mem
  g_mem := by
    have hroot := s1C549RootEncl r rs root rest hfold hdata
    have hc : (s1Data root).cR = ctxC.c := rfl
    intro i
    rw [hc]
    exact hroot.g_mem i
  h_mem := by
    intro x hx i j hij
    exact s1C549Hmem r rs root rest hfold hdata x hx i j hij
  diff2c := by
    intro x hx
    exact (s1C549RootEncl r rs root rest hfold hdata).diff2 x hx

/-! ## A/B against the old `r.J.e_mem` path -/

/-- The checker's root data is exactly the leaf's own `pilotData` (given
`r.X = root`, which is the landed `exists_dataRoot` relation). -/
theorem s1Data_eq_pilotData (r : LeafJet) (root : Jet 6) (hX : r.X = root) :
    s1Data root = PilotC549.pilotData r := by
  unfold s1Data PilotC549.pilotData
  rw [hX]

/-- The old path's statement, re-derived from the S1 checker: the leaf's own
`r.J.e` lower-triangular entry contains the whole-box Hessian.  (The interval
is the same one `r.J.e_mem` states; the proof does not use `e_mem`.) -/
theorem s1C549Hmem_old (r : LeafJet) (rs : List LeafJet) (root : Jet 6) (rest : List (Jet 6))
    (hfold : Fold sStepC c549Cert.nodes [] = some (r :: rs))
    (hdata : PilotC549.dataFold = some (root :: rest)) (hX : r.X = root) :
    ∀ x ∈ ctxC.D, ∀ i j (hij : j ≤ i), (r.J.e i j hij).mem (partial2 j i r.f x) := by
  intro x hx i j hij
  have hroot := s1C549RootEncl r rs root rest hfold hdata
  have hmem : (root.e i j).toQI.mem (partial2 j i r.f x) := hroot.e_mem x hx i j hij
  have heq : (root.e i j).toQI = r.J.e i j hij := by
    rw [← hX]
    exact PilotC549.hint_toQI r i j hij
  rwa [heq] at hmem

/-- **`ValidA` for the leaf's own pilot data** (the same statement as
`PilotC549.pilotValid`, with `h_mem` from the S1 checker instead of
`r.J.e_mem`). -/
theorem s1C549Valid_pilot (r : LeafJet) (rs : List LeafJet) (root : Jet 6) (rest : List (Jet 6))
    (hfold : Fold sStepC c549Cert.nodes [] = some (r :: rs))
    (hdata : PilotC549.dataFold = some (root :: rest)) (hX : r.X = root) :
    ValidA r.f PilotC549.pilotBox (PilotC549.pilotData r) := by
  rw [← s1Data_eq_pilotData r root hX]
  exact s1C549Valid r rs root rest hfold hdata

/-- **End-to-end C549 result**: there is a root jet of the leaf's own semantic
fold and a checker root hint such that `pilotData` (the same data the landed
pilot uses) is `ValidA`, with `h_mem` from the S1 checker. -/
theorem s1C549_exists :
    ∃ (r : LeafJet) (root : Jet 6), ValidA r.f PilotC549.pilotBox (PilotC549.pilotData r) := by
  obtain ⟨root, rest, r, rs, hdata, hfold, hX, _hslack⟩ := PilotC549.exists_dataRoot
  exact ⟨r, root, s1C549Valid_pilot r rs root rest hfold hdata hX⟩

#print axioms s1CheckC549
#print axioms s1C549Hmem
#print axioms s1C549Valid
#print axioms s1C549RootEncl
#print axioms s1C549Hmem_old
#print axioms s1C549Valid_pilot
#print axioms s1C549_exists

end S1C549
end Kepler.Text.TaylorCert
