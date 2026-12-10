/-
Kepler.Text.TaylorCert.C549Shared — lane `c549-taylorcert-pilot-w1` (2026-12-02).

**Shared 93-node DAG + generic leaf assembly for the C549 fleet.**

A byte-level scan of all 1,983 landed leaf sources
(`Kepler/Text/TaylorSecond/NLI6/C549/C549NLI*.lean`) shows that the 93-node
list is *identical* in all 1,983 files up to exactly one node: index 82, the
single `sqrt` node, whose four `QR` endpoints (`p0..p3`) depend on the leaf
box.  Everything else (op, operands, rational constants, the `π` literal) is
shared, and the box/centre/width vectors are the only other per-leaf data.

This module factors that structure out:

* `c549Nodes s0 s1 s2 s3` — the 93 nodes (92-node HOL2Jet6 shape `dihatn_x −
  1.893`, root negated), node 82 parameterized by its four endpoints;
* `c549MkCert` — build a leaf certificate from box/centre/width + the four
  `sqrt` endpoints;
* `c549Pre` — the leaf shape precondition (tags `0`–`6`, `10`, and tag `7`
  only for the `π` literal);
* `c549Hstep` — the canonical `nliStep` agrees with `evalStep` on `c549Pre`
  nodes (the `checkNLI6_sound` per-node obligation);
* `c549LeafPos` — the exact-S1 leaf assembly (`checkNLI6_sound`);
* `c549SRoot_eq` / `c549SemFold` / `c549DataFold` / `c549FoldHead` — the
  semantic root and the data-fold extraction used by the packed layer.

The packed layer is kept in `Kepler.Text.TaylorCert.C549SharedPacked` so the
exact-S1 leaf modules import only the S1 kit, not the packed arithmetic stack.

`c549Pre` is textually the landed `preC` with the landed `piV`/`piLit`
(given here as `c549PiV`/`c549PiLit`, the same literal values as
`C549NLI*` and `JetTrace.jpiV`), so it is definitionally the landed
precondition.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.NliBridge
import Kepler.Text.TaylorSecond.NLI6.SegKit

namespace Kepler.Text.TaylorCert
namespace C549Shared

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dCst dOne QR.toQ)
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## The `π` literal (same values as the landed leaves / `JetTrace.jpiV`) -/

/-- The `π` bracket used by every C549 leaf. -/
def c549PiV : QI :=
  ⟨⟨(157079632679489661923 : Int), 49999999999999999999⟩,
   ⟨(314159265358979323847 : Int), 99999999999999999999⟩⟩

/-- The `π` literal jet. -/
def c549PiLit : Jet 6 := dCst c549PiV

/-! ## The shared 93-node DAG -/

/-- The C549 certificate DAG (evaluation order, absolute operand indices).
Only node 82 — the single `sqrt` — is parameterized (`s0 s1 s2 s3` =
`p0 p1 p2 p3`, the value and gradient brackets). -/
def c549Nodes (s0 s1 s2 s3 : QR) : List (NNode 6) := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dCst (⟨⟨(157079632679489661923 : Int), 49999999999999999999⟩, ⟨(314159265358979323847 : Int), 99999999999999999999⟩⟩ : QI)⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 8, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 13, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 19, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 24, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 25, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 27, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 22, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 33, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 37, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 38, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 39, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 41, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 42, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 36, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 47, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 48, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 49, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 51, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 45, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 44, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 56, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 58, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 59, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 60, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 55, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 54, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 65, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 64, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 69, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 70, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 71, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 73, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 72, 75, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 77, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 76, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 35, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 81, 0, s0, s1, s2, s3, 0, 0, dZeroJet 6⟩,
    ⟨5, 82, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 32, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 84, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 4, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1893 : Int), 999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 87, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 86, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 91, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ]

/-- A C549 leaf certificate: box/centre/width plus the four `sqrt` endpoints. -/
def c549MkCert (lo hi cq wq : Fin 6 → QR) (s0 s1 s2 s3 : QR) : NLICert 6 where
  lo := lo
  hi := hi
  cq := cq
  wq := wq
  nodes := c549Nodes s0 s1 s2 s3

/-! ## Shape precondition -/

/-- Shape precondition: tags `0`–`6`, tag `10`, and tag `7` only for the `π`
literal (textually the landed `preC`). -/
def c549Pre (nd : NNode 6) : Bool :=
  nodeOK nd &&
    (decide (nd.op ≤ 6) || decide (nd.op = 10) || (decide (nd.op = 7) && jetEqB nd.lit c549PiLit))

theorem c549Pre_nodeOK {nd : NNode 6} (h : c549Pre nd = true) : nodeOK nd = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem c549Pre_disj {nd : NNode 6} (h : c549Pre nd = true) (h7 : nd.op ≠ 7) :
    nd.op ≤ 6 ∨ nd.op = 10 := by
  obtain ⟨_, hop⟩ := Bool.and_eq_true_iff.mp h
  rcases Bool.or_eq_true_iff.mp hop with h6ab | h7c
  · rcases Bool.or_eq_true_iff.mp h6ab with h6 | h10
    · exact Or.inl (of_decide_eq_true h6)
    · exact Or.inr (of_decide_eq_true h10)
  · exact absurd (of_decide_eq_true (Bool.and_eq_true_iff.mp h7c).1) h7

theorem c549Pre_lit {nd : NNode 6} (h : c549Pre nd = true) (h7 : nd.op = 7) :
    jetEqB nd.lit c549PiLit = true := by
  obtain ⟨_, hop⟩ := Bool.and_eq_true_iff.mp h
  rcases Bool.or_eq_true_iff.mp hop with h6ab | h7c
  · rcases Bool.or_eq_true_iff.mp h6ab with h6 | h10
    · have h6' : nd.op ≤ 6 := of_decide_eq_true h6
      omega
    · have h10' : nd.op = 10 := of_decide_eq_true h10
      omega
  · exact (Bool.and_eq_true_iff.mp h7c).2

/-! ## Semantic agreement and the exact-S1 leaf assembly -/

/-- The canonical semantic step (`nliStep`) agrees with the data step
(`evalStep`) on every `c549Pre` node. -/
theorem c549Hstep (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) (X : Jet 6),
      c549Pre nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, nliStep cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre h
  by_cases h7 : nd.op = 7
  · have hlit := c549Pre_lit hpre h7
    have hX : X = nd.lit := by
      simp only [evalStep, h7, Option.some.injEq] at h
      exact h.symm
    refine ⟨nliPiSJet ctx, by simp only [nliStep, if_pos h7], ?_⟩
    have hx : (nliPiSJet ctx).X = c549PiLit := rfl
    rw [hX, hx, jetEqB_eq hlit]
  · have hs : nliStep cert ctx prev nd = stdStep cert ctx prev nd := by
      simp only [nliStep, if_neg h7]
    obtain ⟨S, hS, hSX⟩ := stdStep_sound_atan cert ctx prev nd X
      (c549Pre_nodeOK hpre) (c549Pre_disj hpre h7) h
    exact ⟨S, by rw [hs]; exact hS, hSX⟩

/-- **The exact-S1 leaf assembly**: one passing `checkNLI6` decision proves the
semantic root positive on the whole box (`generalize` keeps the 93-node `Fold`
stuck during elaboration; the kernel checks the unchanged statement). -/
theorem c549LeafPos (cert : NLICert 6) (ctx : NLCtx cert)
    (hcheck : checkNLI6 c549Pre cert = true) :
    ∀ x ∈ ctx.D, 0 < (sRoot cert ctx (nliStep cert ctx)).f x := by
  generalize h : nliStep cert ctx = s
  have hh : ∀ x ∈ ctx.D, 0 < (sRoot cert ctx s).f x :=
    checkNLI6_sound c549Pre cert ctx s (h ▸ c549Hstep cert ctx) hcheck
  exact hh

/-! ## The semantic root of a data fold -/

/-- The semantic root is the head of the semantic fold. -/
theorem c549SRoot_eq {cert : NLICert 6} {ctx : NLCtx cert} {r : SJet ctx.D ctx.c ctx.wQ}
    {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (h : Fold (nliStep cert ctx) cert.nodes [] = some (r :: rs)) :
    sRoot cert ctx (nliStep cert ctx) = r := by
  unfold sRoot
  rw [h]

/-- A successful data fold plus the shape precondition yields a successful
semantic fold (`fold_sound` along `c549Hstep`). -/
theorem c549SemFold {cert : NLICert 6} (ctx : NLCtx cert)
    (hpre : ∀ nd ∈ cert.nodes, c549Pre nd = true)
    {root : Jet 6} {rest : List (Jet 6)}
    (hfold : Fold (evalStep cert) cert.nodes [] = some (root :: rest)) :
    ∃ (r : SJet ctx.D ctx.c ctx.wQ) (rs : List (SJet ctx.D ctx.c ctx.wQ)),
      Fold (nliStep cert ctx) cert.nodes [] = some (r :: rs) ∧ r.X = root := by
  obtain ⟨prev', hprev', hmap⟩ :=
    fold_sound (evalStep cert) (nliStep cert ctx) c549Pre (c549Hstep cert ctx)
      cert.nodes [] [] hpre rfl (root :: rest) hfold
  cases prev' with
  | nil => simp at hmap
  | cons r rs =>
    have h1 : r.X = root := by
      have hh := hmap
      simp only [List.map_cons, List.cons.injEq] at hh
      exact hh.1
    exact ⟨r, rs, hprev', h1⟩

/-- Opaque carrier of the exact data fold (keeps the 93-node `Fold` stuck
during elaboration; `c549DataFold_eq` is `rfl`). -/
noncomputable def c549DataFold (cert : NLICert 6) : Option (List (Jet 6)) :=
  Fold (evalStep cert) cert.nodes []

theorem c549DataFold_eq (cert : NLICert 6) :
    c549DataFold cert = Fold (evalStep cert) cert.nodes [] := rfl

/-- A successful data fold with a nonempty node list has a head. -/
theorem c549FoldHead {cert : NLICert 6} (hn : 0 < cert.nodes.length)
    (hsome : (c549DataFold cert).isSome = true) :
    ∃ root : Jet 6, ∃ rest : List (Jet 6),
      c549DataFold cert = some (root :: rest) := by
  generalize hf : c549DataFold cert = acc at hsome
  cases acc with
  | none => simp at hsome
  | some l =>
    cases l with
    | nil =>
      have hfold0 : Fold (evalStep cert) cert.nodes [] = some ([] : List (Jet 6)) :=
        (c549DataFold_eq cert) ▸ hf
      have hlen := S1Trace.Fold_length (evalStep cert) cert.nodes [] [] hfold0
      simp only [List.length_nil] at hlen
      omega
    | cons root rest => exact ⟨root, rest, rfl⟩

#print axioms c549Hstep
#print axioms c549LeafPos
#print axioms c549SRoot_eq
#print axioms c549SemFold
#print axioms c549FoldHead

end C549Shared
end Kepler.Text.TaylorCert
