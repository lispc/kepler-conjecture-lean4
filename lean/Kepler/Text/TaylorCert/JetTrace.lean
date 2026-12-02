/-
Kepler.Text.TaylorCert.JetTrace — lane `taylor-cert-jet-trace-w1` (2026-12-02).

**Jet-channel (v/g/e) trace data, local rules, checker, and certificate fold.**

The scalar `Trace` (`Kepler.Text.TaylorCert.Trace`, landed `9f1e6709f`) carries
one value interval per node and therefore certifies only the value channel of
the C549 DAG.  This module extends the same idea to the **three jet channels**
of the kit:

* `v` : a *whole-box* enclosure of the node's value `F x` (`x ∈ box`);
* `g i` : a whole-box enclosure of `∂_i F x`;
* `e i j` (read for `j ≤ i` only) : a whole-box enclosure of `∂²_{j,i} F x`.

The nodes are the kit's own `NLI6.NNode` records, so `c549Cert.nodes` is the
trace DAG *verbatim* (tags `0`–`6`, `7` = the `π` literal, `10` = `atan`);
children are read by absolute index into the evaluated prefix (the kit's
convention).

Local rules (all exact rational interval arithmetic, all outward):

| tag | op | rule |
|---|---|---|
| 0 | const `p0` | `v = [p0,p0]`, `g = e = 0` |
| 7 | `π` | `v = jpiV`, `g = e = 0` |
| 1 | coord `a` | `v = [B.lo a, B.hi a]`, `g = δ_a`, `e = 0` |
| 2/3 | add/sub | channelwise |
| 4 | mul | `v = A.v·B.v`, `g i = A.v·B.g i + B.v·A.g i`, `e i j = (A.v·B.e i j + B.g i·A.g j) + (B.v·A.e i j + A.g i·B.g j)` |
| 5 | inv | guard `dInvOK A.v`; `v = A.v⁻¹`, `g i = invFirst(A.v)·A.g i`, `e i j = (invSecond(A.v)·A.g j)·A.g i + invFirst(A.v)·A.e i j` |
| 6 | sqrt | guard `0 < A.v.lo`, `0 < V.lo`, `V.lo² ≤ A.v.lo`, `A.v.hi ≤ V.hi²` with `V = ⟨p2,p3⟩`; `v = V`, `g i = sqFirst(V)·A.g i`, `e i j = (sqSecond(V,A.v)·A.g j)·A.g i + sqFirst(V)·A.e i j` |
| 10 | atan | guard `dPos A.v.lo ∨ dNeg A.v.hi`, `atanR A.v ≤ 1`; `v = atanValue A.v`, `g i = atanFirst(A.v)·A.g i`, `e i j = (atanSecond(A.v)·A.g j)·A.g i + atanFirst(A.v)·A.e i j` |

**Difference from the kit's `dMul` (documented, deliberate).**  The kit's
`dMul` inflates the *centre* value/partial boxes (`dVB`/`dPB`) by the Taylor
remainder `Σ w_i|g_i| + err/2` because its `v`/`g` channels are point values at
the centre.  Here all three channels are *whole-box* enclosures, so the same
four-term grouping is applied to the boxes themselves: no `dVB`/`dPB`
inflation is needed (and any inflation would only be looser).  The
`inv`/`sqrt`/`atan` rules keep the kit's `invFirst`/`invSecond`/`sqFirst`/
`sqSecond`/`atanFirst`/`atanSecond` pieces verbatim, as does the
`partial2_mul` term order (`A.v·B.e + B.g_i·A.g_j` then
`B.v·A.e + A.g_i·B.g_j`).

Checker (`jcheckNodes`): walks the node list in evaluation order, verifies the
local rule on the *declared* intervals of the children (absolute indices, all
`< k`), and requires the declared interval to contain the recomputed one.
`jEvalOpt` produces a self-consistent certificate (the "generator" stand-in);
`jcheck_jEval` proves such a certificate passes without any further decision.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.Trace
import Kepler.Text.TaylorSecond.NLI6.Sound
import Kepler.Text.TaylorSecond.NLI6.AtanN

namespace Kepler.Text.TaylorCert
namespace JetTrace

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI dZero dOne dTwo dZeroI roundQI toQI_roundQI outer_roundOutK roundOutK
   dPos dNeg dInvOK invFirst invSecond sqFirst sqSecond
   toQI_add toQI_mul toQI_sub toQI_neg toQI_inv toQI_const toQ_le toQ_lt toQ_dZero)

set_option autoImplicit false

/-! ## The three-channel interval jet -/

/-- Interval triple `(v, g, e)`.  Only the lower triangle of `e` is ever read
(`j ≤ i`); the upper triangle is dead storage, as in the kit's `Jet n`. -/
structure JetQI (n : Nat) where
  v : QI
  g : Fin n → QI
  e : Fin n → Fin n → QI

namespace JetQI

variable {n : Nat}

/-- The all-zero triple (only used as the `none` branch of the fold). -/
def zero (n : Nat) : JetQI n := ⟨dZeroI, fun _ => dZeroI, fun _ _ => dZeroI⟩

/-- Outward rounding of every channel to the kit's `1/2^256` grid. -/
def round (X : JetQI n) : JetQI n :=
  ⟨roundQI X.v, fun i => roundQI (X.g i), fun i j => roundQI (X.e i j)⟩

end JetQI

/-- `out` contains `X` on all three channels (lower triangle of `e` only). -/
def coversJI {n : Nat} (out X : JetQI n) : Bool :=
  covers out.v X.v
    && (List.finRange n).all (fun i => covers (out.g i) (X.g i))
    && (List.finRange n).all (fun i =>
         (List.finRange n).all (fun j => if j ≤ i then covers (out.e i j) (X.e i j) else true))

/-! ## The `π` literal -/

/-- A rational bracket of `π` (the `C549NLI0.piV` value, re-stated here so the
generic checker does not depend on the leaf module). -/
def jpiV : QI :=
  ⟨⟨(157079632679489661923 : Int), 49999999999999999999⟩,
   ⟨(314159265358979323847 : Int), 99999999999999999999⟩⟩

/-- Rational membership of `π` (the base-10 brackets `Real.pi_gt_d20` /
`Real.pi_lt_d20`). -/
theorem jpiV_mem : jpiV.toQI.mem Real.pi := by
  have h1 : (((314159265358979323846 : ℚ) / (10 : ℚ) ^ 20 : ℚ) : ℝ) ≤ Real.pi := by
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    linarith
  have h2 : Real.pi ≤ (((314159265358979323847 : ℚ) / (10 : ℚ) ^ 20 : ℚ) : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  constructor
  · show ((jpiV.lo.toQ : ℚ) : ℝ) ≤ Real.pi
    rw [show jpiV.lo.toQ = (314159265358979323846 : ℚ) / 10 ^ 20 from by
      norm_num [jpiV, QR.toQ]]
    exact h1
  · show Real.pi ≤ ((jpiV.hi.toQ : ℚ) : ℝ)
    rw [show jpiV.hi.toQ = (314159265358979323847 : ℚ) / 10 ^ 20 from by
      norm_num [jpiV, QR.toQ]]
    exact h2

/-! ## Arity and child lookup -/

/-- The children a node consumes, by absolute index. -/
def kidsOf {n : Nat} (nd : NNode n) : List Nat :=
  match nd.op with
  | 0 => []
  | 7 => []
  | 1 => []
  | 2 => [nd.a, nd.b]
  | 3 => [nd.a, nd.b]
  | 4 => [nd.a, nd.b]
  | 5 => [nd.a]
  | 6 => [nd.a]
  | 10 => [nd.a]
  | _ => [nd.a, nd.b]

/-- Bounded lookup into the evaluated prefix; `none` when the index is not
(strictly) behind the current node.  This is the checker's acyclicity guard. -/
def kid {n : Nat} (pre : List (JetQI n)) (a : Nat) : Option (JetQI n) := pre[a]?

/-! ## The local rules -/

/-- The local interval rule, dispatched on the node's tag (so that proofs can
rewrite with an explicit tag equation).  Exact rational arithmetic
(unrounded); `none` exactly on the guard/arity/index failures. -/
def jruleTag {n : Nat} (B : Box n) (pre : List (JetQI n)) (tag : Nat)
    (nd : NNode n) : Option (JetQI n) :=
  match tag with
  | 0 => some ⟨QI.const nd.p0, fun _ => dZeroI, fun _ _ => dZeroI⟩
  | 7 => some ⟨jpiV, fun _ => dZeroI, fun _ _ => dZeroI⟩
  | 1 =>
    if h : nd.a < n then
      let i : Fin n := ⟨nd.a, h⟩
      some ⟨⟨B.lo i, B.hi i⟩,
        (fun m => if m = i then QI.const dOne else dZeroI),
        (fun _ _ => dZeroI)⟩
    else none
  | 2 =>
    match kid pre nd.a with
    | none => none
    | some A =>
      match kid pre nd.b with
      | none => none
      | some C => some ⟨A.v.add C.v, (fun i => (A.g i).add (C.g i)),
          (fun i j => (A.e i j).add (C.e i j))⟩
  | 3 =>
    match kid pre nd.a with
    | none => none
    | some A =>
      match kid pre nd.b with
      | none => none
      | some C => some ⟨A.v.sub C.v, (fun i => (A.g i).sub (C.g i)),
          (fun i j => (A.e i j).sub (C.e i j))⟩
  | 4 =>
    match kid pre nd.a with
    | none => none
    | some A =>
      match kid pre nd.b with
      | none => none
      | some C => some {
          v := A.v.mul C.v
          g := fun i => (A.v.mul (C.g i)).add (C.v.mul (A.g i))
          e := fun i j =>
            ((A.v.mul (C.e i j)).add ((C.g i).mul (A.g j))).add
              ((C.v.mul (A.e i j)).add ((A.g i).mul (C.g j))) }
  | 5 =>
    match kid pre nd.a with
    | none => none
    | some A =>
      if dInvOK A.v then
        some {
          v := A.v.inv
          g := fun i => (invFirst A.v).mul (A.g i)
          e := fun i j => (((invSecond A.v).mul (A.g j)).mul (A.g i)).add
            ((invFirst A.v).mul (A.e i j)) }
      else none
  | 6 =>
    match kid pre nd.a with
    | none => none
    | some A =>
      if dPos A.v.lo && dPos (⟨nd.p2, nd.p3⟩ : QI).lo
          && QR.le (⟨nd.p2, nd.p3⟩ : QI).lo (⟨nd.p2, nd.p3⟩ : QI).hi
          && QR.le A.v.lo A.v.hi
          && QR.le ((⟨nd.p2, nd.p3⟩ : QI).lo.mul (⟨nd.p2, nd.p3⟩ : QI).lo) A.v.lo
          && QR.le A.v.hi ((⟨nd.p2, nd.p3⟩ : QI).hi.mul (⟨nd.p2, nd.p3⟩ : QI).hi) then
        some {
          v := (⟨nd.p2, nd.p3⟩ : QI)
          g := fun i => (sqFirst (⟨nd.p2, nd.p3⟩ : QI)).mul (A.g i)
          e := fun i j => (((sqSecond (⟨nd.p2, nd.p3⟩ : QI) A.v).mul (A.g j)).mul
            (A.g i)).add ((sqFirst (⟨nd.p2, nd.p3⟩ : QI)).mul (A.e i j)) }
      else none
  | 10 =>
    match kid pre nd.a with
    | none => none
    | some A =>
      if (dPos A.v.lo || dNeg A.v.hi) && QR.le (atanR A.v) dOne then
        some {
          v := atanValue A.v
          g := fun i => (atanFirst A.v).mul (A.g i)
          e := fun i j => (((atanSecond A.v).mul (A.g j)).mul (A.g i)).add
            ((atanFirst A.v).mul (A.e i j)) }
      else none
  | _ => none

/-- The local rule of a node. -/
def jrule {n : Nat} (B : Box n) (pre : List (JetQI n)) (nd : NNode n) :
    Option (JetQI n) :=
  jruleTag B pre nd.op nd

/-- The rounded step used by the certificate generator stand-in. -/
def jstep {n : Nat} (B : Box n) (pre : List (JetQI n)) (nd : NNode n) : JetQI n :=
  match jrule B pre nd with
  | some R => R.round
  | none => JetQI.zero n

/-! ## The checker -/

/-- One node: the declared interval must contain the local recomputation from
the declared child intervals. -/
def jcheckNode {n : Nat} (B : Box n) (pre : List (JetQI n)) (X : JetQI n)
    (nd : NNode n) : Bool :=
  match jrule B pre nd with
  | some R => coversJI X R
  | none => false

/-- The trace checker: forward walk with the declared prefix `pre`. -/
def jcheckNodes {n : Nat} (B : Box n) (pre : List (JetQI n)) :
    List (NNode n) → List (JetQI n) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | nd :: rest, X :: xs => jcheckNode B pre X nd && jcheckNodes B (pre ++ [X]) rest xs

/-- Certificate fold (forward prefix, `Option` propagates the first failed
guard/index).  This is the untrusted generator stand-in; the `hints` it
returns are checked by `jcheckNodes`. -/
def jEvalOpt {n : Nat} (B : Box n) (pre : List (JetQI n)) :
    List (NNode n) → Option (List (JetQI n))
  | [] => some []
  | nd :: rest =>
      match jrule B pre nd with
      | some R =>
          (jEvalOpt B (pre ++ [R.round]) rest).map (fun xs => R.round :: xs)
      | none => none

/-! ## Rounding and reflexivity lemmas -/

/-- Outward rounding contains the input on every channel. -/
theorem coversJI_round {n : Nat} (X : JetQI n) : coversJI X.round X = true := by
  have hch : ∀ I : QI, covers (roundQI I) I = true := by
    intro I
    have h := outer_roundOutK I.toQI
    rw [covers, Bool.and_eq_true]
    refine ⟨(toQ_le _ _).mpr ?_, (toQ_le _ _).mpr ?_⟩
    · show (roundQI I).toQI.lo ≤ I.toQI.lo
      rw [toQI_roundQI]
      exact h.1
    · show I.toQI.hi ≤ (roundQI I).toQI.hi
      rw [toQI_roundQI]
      exact h.2
  unfold coversJI
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact hch X.v
  · refine List.all_eq_true.mpr ?_
    intro i _
    exact hch (X.g i)
  · refine List.all_eq_true.mpr ?_
    intro i _
    refine List.all_eq_true.mpr ?_
    intro j _
    by_cases h : j ≤ i
    · rw [if_pos h]
      exact hch (X.e i j)
    · rw [if_neg h]

/-- **A self-consistent certificate passes the checker, symbolically.** -/
theorem jcheck_jEval {n : Nat} (B : Box n) :
    ∀ (nodes : List (NNode n)) (pre hints : List (JetQI n)),
      jEvalOpt B pre nodes = some hints →
      jcheckNodes B pre nodes hints = true
  | [], pre, hints, h => by
      simp only [jEvalOpt, Option.some.injEq] at h
      subst h
      simp only [jcheckNodes]
  | nd :: rest, pre, hints, h => by
      simp only [jEvalOpt] at h
      split at h
      · rename_i R hR
        cases h2 : jEvalOpt B (pre ++ [R.round]) rest with
        | none => rw [h2] at h; simp at h
        | some hints' =>
          simp only [h2, Option.map_some, Option.some.injEq] at h
          subst h
          have hcheck : jcheckNode B pre R.round nd = true := by
            simp only [jcheckNode, hR, coversJI_round]
          rw [jcheckNodes]
          simp only [hcheck, Bool.true_and]
          exact jcheck_jEval B rest (pre ++ [R.round]) hints' h2
      · exact absurd h (by simp)

end JetTrace
end Kepler.Text.TaylorCert
