/-
Kepler.Text.TaylorCert.NliT11 — lane `taylor-cert-t11-generic-w1` (2026-12-02).

**T11 `1_1_1` (`7881254908 / Leaf0`, 149 nodes) through the generic API.**

The DAG uses tags `{0,1,2,3,4,5,6,7,10}` only (7 rational constants, 6
coordinates, 54 additions, 29 subtractions, 38 multiplications, 4 reciprocals,
6 square roots, 3 `atan`s, 2 `π` literals) — entirely inside the S1 vocabulary,
so no tags `8`/`9`/`11` gap.

* `hints` = the leaf's own `evalStep` data fold (149 nodes, untrusted data);
* `t11Check` = one kernel decision (`nliCheck`);
* `t11RootEncl`/`t11Hmem` = the root hint encloses the whole-box Hessian of the
  semantic root, from the S1 chain (no `r.J.e_mem`, no `checkNLI_sound`);
* `t11RootFun_eq_target` = the semantic root is the leaf's `targetFun`
  (via the landed `sRoot_f_eq_shape` + `Fcert_eq_target`);
* `t11ValidTarget` = `ValidA targetFun (nliBox cert) (nliData cert root)`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` is
elaboration-only.
-/
import Kepler.Text.TaylorCert.NliKit
import Kepler.Text.TaylorCert.NliBridge
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignP

namespace Kepler.Text.TaylorCert
namespace NliT11

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst)

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 0

/-- The T11 `1_1_1` kit certificate (`Leaf0`, 149 nodes). -/
def cert : NLICert 6 := Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0.cert

/-- The T11 leaf's semantic context. -/
def CTX : NLCtx cert := Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0.ctxC

/-- The T11 semantic jet type. -/
abbrev SJ : Type := SJet CTX.D CTX.c CTX.wQ

/-- The declared hints: the leaf's own data fold, in fold order (root first). -/
noncomputable def hints : List (Jet 6) :=
  (Fold (evalStep cert) cert.nodes []).getD []

/-- The generic certificate. -/
def nliCert : NliCert 6 := ⟨cert, hints⟩

/-- The T11 tag-`7` literal table: `a = 0` is `π` (`jpiV`), `a = 1` is
`const1` (`const1V`); every other selector is rejected. -/
noncomputable def t11Lit7 (nd : NNode 6) : Option (Jet 6) :=
  if nd.a = 0 then some (dCst (n := 6) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI))
  else if nd.a = 1 then some (dCst (n := 6) (const1V : QI))
  else none

/-- **The generic S1 checker accepts the 149-node T11 leaf** (one kernel
decision: the hint fold, the local recalculations, the containments). -/
theorem t11Check : nliCheckWith t11Lit7 nliCert = true := by decide +kernel

/-! ## The semantic fold exists -/

/-- The data fold succeeds and the root-first hints decompose; the semantic
`Fold (sStepOf ctxC)` succeeds on the same DAG. -/
theorem t11FoldExists :
    ∃ (root : Jet 6) (rest : List (Jet 6)) (r : SJ) (rs : List SJ),
      hints = root :: rest ∧
        Fold (sStepOf CTX) cert.nodes [] = some (r :: rs) := by
  have hck := Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0.leafCheck
  unfold checkNLI6 checkNLI at hck
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hck
  obtain ⟨⟨hshape, _hbox⟩, hterm⟩ := hck
  have hshape' : ∀ nd ∈ cert.nodes, preC nd = true := List.all_eq_true.mp hshape
  generalize hroot : Fold
    (evalStep Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0.cert)
    Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0.cert.nodes [] = acc at hterm
  have hh : hints = acc.getD [] := by
    unfold hints
    rw [show Fold (evalStep cert) cert.nodes []
        = Fold (evalStep Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0.cert)
            Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0.cert.nodes [] from rfl]
    rw [hroot]
  cases acc with
  | none => simp at hterm
  | some l =>
    cases l with
    | nil => simp at hterm
    | cons root rest =>
      have hh' : hints = root :: rest := hh
      obtain ⟨prev', hprev', hmap⟩ :=
        fold_sound (evalStep cert) (sStepOf CTX) preC (hstepOf CTX)
          cert.nodes [] [] hshape' rfl (root :: rest) hroot
      cases prev' with
      | nil => simp at hmap
      | cons r rs =>
        exact ⟨root, rest, r, rs, hh', hprev'⟩

/-! ## Root envelope and `ValidA` -/

/-- The T11 semantic step (`sStepOf`) satisfies the generic per-node
hypothesis: tag `7` is the `π` literal (`a = 0` forced by `nliRule`), every
other tag is the kit's `stdStep`. -/
theorem t11Step_holds :
    ∀ (preS : List SJ) (preD : List (Jet 6)) (nd : NNode 6) (R Z : Jet 6)
      (S : SJ),
      (∀ (a : Nat) (A' : SJ) (A : Jet 6), idxGetG preS a = some A' →
        idxGetG preD a = some A → S1Encl CTX.D CTX.c CTX.wQ A'.f A) →
      nliRuleWith t11Lit7 cert preD nd = some R → sStepOf CTX preS nd = some S →
      coversJet Z R = true → S1Encl CTX.D CTX.c CTX.wQ S.f Z := by
  intro preS preD nd R Z S hen hrule hS hcov
  by_cases h7 : nd.op = 7
  · simp only [nliRuleWith, if_pos h7, t11Lit7] at hrule
    by_cases ha0 : nd.a = 0
    · rw [if_pos ha0] at hrule
      injection hrule with hR
      subst hR
      have hSpi : S = piSJet CTX := by
        simp only [sStepOf, if_pos h7, if_pos ha0, Option.some.injEq] at hS
        exact hS.symm
      subst hSpi
      exact S1Encl.mono (s1encl_constReal (n := 6) Real.pi
        Kepler.Text.TaylorCert.JetTrace.jpiV
        Kepler.Text.TaylorCert.JetTrace.jpiV_mem) hcov
    · by_cases ha1 : nd.a = 1
      · rw [if_neg ha0, if_pos ha1] at hrule
        injection hrule with hR
        subst hR
        have ha2 : ¬ nd.a = 2 := by omega
        have hSc1 : S = const1SJet CTX := by
          simp only [sStepOf, if_pos h7, if_neg ha0, if_neg ha2, Option.some.injEq] at hS
          exact hS.symm
        subst hSc1
        exact S1Encl.mono (s1encl_constReal (n := 6) const1 const1V const1Mem) hcov
      · rw [if_neg ha0, if_neg ha1] at hrule
        cases hrule
  · have hSstd : stdStep cert CTX preS nd = some S := by
      simpa only [sStepOf, if_neg h7] using hS
    have hrule' : nliRule cert preD nd = some R := by
      simpa only [nliRule, nliRuleWith, if_neg h7] using hrule
    exact s1step_std cert CTX hen (nliRule_s1rule cert preD nd hrule') hSstd hcov

/-- **Root envelope**: the declared root hint encloses the semantic root jet. -/
theorem t11RootEncl (root : Jet 6) (rest : List (Jet 6)) (r : SJ) (rs : List SJ)
    (hhints : hints = root :: rest)
    (hfold : Fold (sStepOf CTX) cert.nodes [] = some (r :: rs)) :
    S1Encl CTX.D CTX.c CTX.wQ r.f root :=
  nliRootEnclWith t11Lit7 nliCert CTX (sStepOf CTX) t11Step_holds t11Check hhints hfold

/-- **The T11 `h_mem`**: the root hint's lower-triangular `e` encloses the
whole-box Hessian of the semantic root (no `e_mem`). -/
theorem t11Hmem (root : Jet 6) (rest : List (Jet 6)) (r : SJ) (rs : List SJ)
    (hhints : hints = root :: rest)
    (hfold : Fold (sStepOf CTX) cert.nodes [] = some (r :: rs)) :
    ∀ x ∈ CTX.D, ∀ i j (hij : j ≤ i),
      (root.e i j).toQI.mem (partial2 j i r.f x) :=
  fun x hx i j hij => (t11RootEncl root rest r rs hhints hfold).e_mem x hx i j hij

/-- **The semantic root is the leaf's `targetFun`** (via the landed shape
alignment; the fold of `sStepOf` is the same function). -/
theorem t11RootFun_eq_target (r : SJ) (rs : List SJ)
    (hfold : Fold (sStepOf CTX) cert.nodes [] = some (r :: rs)) :
    r.f = targetFun := by
  have heq := sRoot_f_eq_shape cert CTX
    Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0.leafCheck sp0
    Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0.leafShape hpos f148 fTail hfoldPS
  have hs : sRoot cert CTX (sStepOf CTX) = r := by
    unfold sRoot
    rw [hfold]
  rw [hs] at heq
  exact heq.trans Fcert_eq_target

/-- **The T11 `h_mem` for `targetFun`** (the leaf's own function). -/
theorem t11Hmem_target (root : Jet 6) (rest : List (Jet 6)) (r : SJ) (rs : List SJ)
    (hhints : hints = root :: rest)
    (hfold : Fold (sStepOf CTX) cert.nodes [] = some (r :: rs)) :
    ∀ x ∈ CTX.D, ∀ i j (hij : j ≤ i),
      (root.e i j).toQI.mem (partial2 j i targetFun x) := by
  intro x hx i j hij
  have h := t11Hmem root rest r rs hhints hfold x hx i j hij
  simpa only [t11RootFun_eq_target r rs hfold] using h

/-- **`ValidA` for the T11 semantic root** through the generic API. -/
theorem t11Valid (root : Jet 6) (rest : List (Jet 6)) (r : SJ) (rs : List SJ)
    (hhints : hints = root :: rest)
    (hfold : Fold (sStepOf CTX) cert.nodes [] = some (r :: rs)) :
    ValidA r.f (nliBox cert) (nliData cert root) :=
  nliValidAWith t11Lit7 nliCert CTX (sStepOf CTX) t11Step_holds t11Check hhints hfold (by rfl)

/-- **`ValidA` for the leaf's own `targetFun`** (the Variant A bridge on the
T11 `1_1_1` object). -/
theorem t11ValidTarget (root : Jet 6) (rest : List (Jet 6)) (r : SJ) (rs : List SJ)
    (hhints : hints = root :: rest)
    (hfold : Fold (sStepOf CTX) cert.nodes [] = some (r :: rs)) :
    ValidA targetFun (nliBox cert) (nliData cert root) := by
  have h := t11Valid root rest r rs hhints hfold
  rwa [t11RootFun_eq_target r rs hfold] at h

/-- **Closed end-to-end**: there is a root hint and the leaf's own `targetFun`
is `ValidA` on the certificate box with `h_mem` from the S1 checker. -/
theorem t11Exists :
    ∃ (root : Jet 6), ValidA targetFun (nliBox cert) (nliData cert root) := by
  obtain ⟨root, rest, r, rs, hh, hf⟩ := t11FoldExists
  exact ⟨root, t11ValidTarget root rest r rs hh hf⟩

#print axioms t11Check
#print axioms t11FoldExists
#print axioms t11Step_holds
#print axioms t11RootEncl
#print axioms t11Hmem
#print axioms t11RootFun_eq_target
#print axioms t11Hmem_target
#print axioms t11Valid
#print axioms t11ValidTarget
#print axioms t11Exists

end

end NliT11
end Kepler.Text.TaylorCert
