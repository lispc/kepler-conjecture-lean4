/-
Kepler.Text.TaylorCert.NliBridge — lane `taylor-cert-t11-generic-w1` (2026-12-02).

**Root extraction and the Variant A bridge of the generic NLI API.**

Continues the `NliKit` namespace (separate module so each file stays under the
450-line lane budget): `nliRootEncl` (the root hint encloses the root semantic
jet), `nliData`/`nliBox`/`mkCtx` and `nliValidA` (the Variant A `AffineData`
and `ValidA` for any dimension `n`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.NliKit

namespace Kepler.Text.TaylorCert
namespace NliKit

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI)
open Kepler.Text.TaylorCert.S1Trace

set_option autoImplicit false

/-! ## Root extraction and the Variant A bridge -/

/-- A list element at its own tail length. -/
theorem idxGetG_self {α : Type} (x : α) (l : List α) :
    idxGetG (x :: l) l.length = some x := by
  simp only [idxGetG]
  have h : (x :: l).length - 1 - l.length = 0 := by
    simp only [List.length_cons]; omega
  rw [h]; rfl

/-- **Root envelope** (literal-table variant): when the hints are
`root :: rest` (fold order), the root semantic jet is S1-enclosed by `root`. -/
theorem nliRootEnclWith {n : Nat} (lit7 : NNode n → Option (Jet n))
    (c : NliCert n) (ctx : NLCtx c.kit)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRuleWith lit7 c.kit preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z)
    (hcheck : nliCheckWith lit7 c = true)
    {root : Jet n} {rest : List (Jet n)} (hhints : c.hints = root :: rest)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold sStep c.kit.nodes [] = some (r :: rs)) :
    S1Encl ctx.D ctx.c ctx.wQ r.f root := by
  obtain ⟨preD', hpreD', hlen, hen⟩ :=
    nliCheck_soundWith lit7 c ctx sStep hstep hcheck (preS := r :: rs) hfold
  have hpreD'' : preD' = root :: rest := by rw [hpreD', hhints]
  rw [hpreD''] at hlen hen
  have hlen' : rest.length = rs.length := by
    simp only [List.length_cons] at hlen
    omega
  have hi : idxGetG (r :: rs) rs.length = some r := idxGetG_self r rs
  have hd : idxGetG (root :: rest) rest.length = some root := idxGetG_self root rest
  rw [← hlen'] at hi
  exact hen rest.length r root hi hd

/-- Root envelope for the default (π-only) checker. -/
theorem nliRootEncl {n : Nat} (c : NliCert n) (ctx : NLCtx c.kit)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRule c.kit preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z)
    (hcheck : nliCheck c = true)
    {root : Jet n} {rest : List (Jet n)} (hhints : c.hints = root :: rest)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold sStep c.kit.nodes [] = some (r :: rs)) :
    S1Encl ctx.D ctx.c ctx.wQ r.f root :=
  nliRootEnclWith (stdLit7 (n := n)) c ctx sStep hstep hcheck hhints hfold

/-- The Variant A certificate data built from a root hint (dimension-generic). -/
def nliData {n : Nat} (cert : NLICert n) (root : Jet n) : AffineData n where
  c := cert.cq
  w := cert.wq
  fint := root.v
  gint := root.g
  Hint := root.e

/-- The certificate box as a `TaylorCert.Box`. -/
def nliBox {n : Nat} (cert : NLICert n) : Box n := ⟨cert.lo, cert.hi⟩

/-- The `NLCtx` box set is the certificate box set. -/
theorem nliBox_toSet {n : Nat} (cert : NLICert n) :
    (nliBox cert).toSet = {x : Fin n → ℝ | ∀ i,
      ((cert.lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((cert.hi i).toQ : ℝ)} := rfl

/-- **Generic context builder**: the box is the certificate box, the centre is
`cq`, the widths are `wq`; the four per-coordinate endpoint inequalities are
the only adapter input.  (The 6D `T11Pilot.mkCtx` is the same construction.) -/
noncomputable def mkCtx {n : Nat} (cert : NLICert n)
    (hlo : ∀ i : Fin n, ((cert.lo i).toQ : ℝ) ≤ ((cert.cq i).toQ : ℝ))
    (hhi : ∀ i : Fin n, ((cert.cq i).toQ : ℝ) ≤ ((cert.hi i).toQ : ℝ))
    (hwlo : ∀ i : Fin n,
      ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ))
    (hwhi : ∀ i : Fin n,
      ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ)) :
    NLCtx cert where
  D := (nliBox cert).toSet
  c := fun i => ((cert.cq i).toQ : ℝ)
  wQ := fun i => (cert.wq i).toQ
  hc := fun i => ⟨hlo i, hhi i⟩
  hcdef := rfl
  hW := fun _ => rfl
  hconv := by
    intro x hx t ht i
    simp only [nliBox, Box.toSet, Set.mem_setOf_eq] at hx ⊢
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨ht0, ht1⟩ := ht
    have hc0 := hlo i
    have hc1 := hhi i
    have key : ((cert.cq i).toQ : ℝ) + t * (x i - ((cert.cq i).toQ : ℝ)) =
        (1 - t) * ((cert.cq i).toQ : ℝ) + t * x i := by ring
    rw [key]
    constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)
          (by linarith : (0 : ℝ) ≤ ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ)),
        mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ x i - ((cert.lo i).toQ : ℝ))]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)
          (by linarith : (0 : ℝ) ≤ ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ)),
        mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ ((cert.hi i).toQ : ℝ) - x i)]
  hw := by
    intro x hx i
    have h1 : ((cert.lo i).toQ : ℝ) ≤ x i := (hx i).1
    have h2 : x i ≤ ((cert.hi i).toQ : ℝ) := (hx i).2
    rw [abs_le]
    constructor
    · linarith [hwlo i, hlo i]
    · linarith [hwhi i, hhi i]

/-- **Variant A bridge**: the root envelope yields `ValidA` for the root
function on the certificate box, with the data `nliData`.  The box-set
hypothesis is definitional for the standard `mkCtx` boxes. -/
theorem nliValidAWith {n : Nat} (lit7 : NNode n → Option (Jet n))
    (c : NliCert n) (ctx : NLCtx c.kit)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRuleWith lit7 c.kit preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z)
    (hcheck : nliCheckWith lit7 c = true)
    {root : Jet n} {rest : List (Jet n)} (hhints : c.hints = root :: rest)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold sStep c.kit.nodes [] = some (r :: rs))
    (hD : ctx.D = (nliBox c.kit).toSet) :
    ValidA r.f (nliBox c.kit) (nliData c.kit root) where
  f_mem := by
    have h := nliRootEnclWith lit7 c ctx sStep hstep hcheck hhints hfold
    have hC : ctx.c = (nliData c.kit root).cR := by
      rw [NLCtx.hcdef]; rfl
    simpa only [nliData, hC] using h.v_mem
  g_mem := by
    intro i
    have h := nliRootEnclWith lit7 c ctx sStep hstep hcheck hhints hfold
    have hC : ctx.c = (nliData c.kit root).cR := by
      rw [NLCtx.hcdef]; rfl
    simpa only [nliData, hC] using h.g_mem i
  h_mem := by
    intro x hx i j hij
    exact (nliRootEnclWith lit7 c ctx sStep hstep hcheck hhints hfold).e_mem x (by rwa [hD]) i j hij
  diff2c := by
    intro x hx
    exact (nliRootEnclWith lit7 c ctx sStep hstep hcheck hhints hfold).diff2 x (by rwa [hD])

/-- Variant A bridge for the default (π-only) checker. -/
theorem nliValidA {n : Nat} (c : NliCert n) (ctx : NLCtx c.kit)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRule c.kit preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z)
    (hcheck : nliCheck c = true)
    {root : Jet n} {rest : List (Jet n)} (hhints : c.hints = root :: rest)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold sStep c.kit.nodes [] = some (r :: rs))
    (hD : ctx.D = (nliBox c.kit).toSet) :
    ValidA r.f (nliBox c.kit) (nliData c.kit root) :=
  nliValidAWith (stdLit7 (n := n)) c ctx sStep hstep hcheck hhints hfold hD

/-- Root envelope for the canonical step (no adapter obligation). -/
theorem nliRootEncl_std {n : Nat} (c : NliCert n) (ctx : NLCtx c.kit)
    (hcheck : nliCheck c = true)
    {root : Jet n} {rest : List (Jet n)} (hhints : c.hints = root :: rest)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (nliStep c.kit ctx) c.kit.nodes [] = some (r :: rs)) :
    S1Encl ctx.D ctx.c ctx.wQ r.f root :=
  nliRootEncl c ctx (nliStep c.kit ctx) (nliStep_sound c.kit ctx) hcheck hhints hfold

#print axioms mkCtx
#print axioms nliRootEnclWith
#print axioms nliRootEncl
#print axioms nliValidAWith
#print axioms nliValidA


end NliKit
end Kepler.Text.TaylorCert
