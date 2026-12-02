/-
Kepler.Text.TaylorCert.Trace — lane `taylor-cert-hmem-trace-w1` (2026-12-02).

**Certificate-carrying expression traces for whole-box Hessian enclosures.**

`ValidA.h_mem` (`lean/Kepler/Text/TaylorCert/Affine.lean:133`) is the *semantic*
obligation `∀ x ∈ [lo,hi], ∂²_{j,i} f(x) ∈ H_int[i,j]`.  This module replaces
the generator's numeric data by a finite arithmetic certificate: a `Trace n` is
a straight-line DAG over the coordinates `x : Fin n → ℝ`.

* Node `k` carries an op (`const/coord/add/sub/mul/neg/inv/sqrt/atan`), the
  indices of its children (all `< k`, so acyclicity is structural and checked),
  and a declared output interval `out : QI`.
* `traceCheck B t` verifies, for every node, a *local* rational rule: `out`
  contains the exact interval hull of the op applied to the children's declared
  intervals (`add/sub/mul/neg`), a sign-definite reciprocal (`inv`), endpoint
  squares (`sqrt`), or a proven two-sided rational bound (`atan`,
  `TraceAtan.atanLo/atanHi`).  No local fact is trusted: every rule is a
  kernel-decided rational comparison.
* Soundness (`TraceSound`): `∀ x ∈ B.toSet`, every node's declared interval
  contains its value, and the root is one instance.  One trace can expose many
  roots by index (`TraceHmem.h_mem_of_traces`).

The generator is untrusted; the only non-arithmetic bridge is the per-entry
identification `SemAt t root x = ∂²_{j,i} f x`, which is *not* claimed by this
checker (see `TraceHmem`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.Box
import Kepler.Text.TaylorCert.TraceAtan

namespace Kepler.Text.TaylorCert

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_le toQ_lt toQ_dZero toQ_mul
  toQI_add toQI_sub toQI_mul toQI_neg toQI_inv toQI_const)

set_option autoImplicit false

/-! ## Data model -/

/-- Node vocabulary of a trace. -/
inductive Op (n : Nat) where
  | const (q : QR)
  | coord (i : Fin n)
  | add | sub | mul | neg | inv | sqrt | atan

/-- Number of children consumed by each op (also enforced by `coreCheck`). -/
def Op.arity {n : Nat} : Op n → Nat
  | .const _ => 0
  | .coord _ => 0
  | .add => 2
  | .sub => 2
  | .mul => 2
  | .neg => 1
  | .inv => 1
  | .sqrt => 1
  | .atan => 1

/-- One trace node: op, child indices (all strictly below the node's own
position), and the declared output interval. -/
structure Node (n : Nat) where
  op : Op n
  kids : List Nat
  out : QI

/-- A straight-line trace: `nodes` in evaluation order plus a root index. -/
structure Trace (n : Nat) where
  nodes : List (Node n)
  root : Nat

/-- The point interval `[0,0]`. -/
def izero : QI := QI.const dZero

theorem izero_toQI : izero.toQI = QInterval.const 0 := by
  simp only [izero, toQI_const, toQ_dZero]

/-- Default node used by `getD` lookups (never reached on a checked trace). -/
def nodeDefault {n : Nat} : Node n := ⟨.const dZero, [], izero⟩

/-- The declared interval list of a trace, in node order. -/
def Trace.ivs {n : Nat} (t : Trace n) : List QI := t.nodes.map Node.out

/-- The declared root interval of a trace. -/
def Trace.rootOut {n : Nat} (t : Trace n) : QI := t.ivs.getD t.root izero

/-! ## Semantics -/

/-- Real value of a node, given the real values of all preceding nodes. -/
noncomputable def Node.sem {n : Nat} (σ : Fin n → ℝ) (pre : List ℝ) : Node n → ℝ
  | ⟨.const q, _, _⟩ => (q.toQ : ℝ)
  | ⟨.coord i, _, _⟩ => σ i
  | ⟨.add, [a, b], _⟩ => pre.getD a 0 + pre.getD b 0
  | ⟨.sub, [a, b], _⟩ => pre.getD a 0 - pre.getD b 0
  | ⟨.mul, [a, b], _⟩ => pre.getD a 0 * pre.getD b 0
  | ⟨.neg, [a], _⟩ => -(pre.getD a 0)
  | ⟨.inv, [a], _⟩ => (pre.getD a 0)⁻¹
  | ⟨.sqrt, [a], _⟩ => Real.sqrt (pre.getD a 0)
  | ⟨.atan, [a], _⟩ => Real.arctan (pre.getD a 0)
  | _ => 0

/-- Evaluate a node list left to right, carrying the values of the prefix. -/
noncomputable def evalFrom {n : Nat} (σ : Fin n → ℝ) (pre : List ℝ) :
    List (Node n) → List ℝ
  | [] => []
  | nd :: rest => nd.sem σ pre :: evalFrom σ (pre ++ [nd.sem σ pre]) rest

theorem evalFrom_length {n : Nat} (σ : Fin n → ℝ) (pre : List ℝ) :
    ∀ ns : List (Node n), (evalFrom σ pre ns).length = ns.length
  | [] => rfl
  | nd :: rest => by
      simp only [evalFrom, List.length_cons,
        evalFrom_length σ (pre ++ [nd.sem σ pre]) rest]

/-- The semantic value of node `k` of a trace at the point `x`. -/
noncomputable def SemAt {n : Nat} (t : Trace n) (k : Nat) (x : Fin n → ℝ) : ℝ :=
  (evalFrom x [] t.nodes).getD k 0

/-! ## Checker -/

/-- `out` contains the interval `A`. -/
def covers (out A : QI) : Bool := out.lo.le A.lo && A.hi.le out.hi

theorem covers_sound {A out : QI} {a : ℝ} (hc : covers out A = true)
    (ha : A.toQI.mem a) : out.toQI.mem a := by
  simp only [covers, Bool.and_eq_true] at hc
  exact QInterval.mem_of_outer ⟨(toQ_le _ _).mp hc.1, (toQ_le _ _).mp hc.2⟩ ha

/-- Every child index is strictly below the node's own position. -/
def kidOk (bound : Nat) : List Nat → Bool
  | [] => true
  | k :: ks => decide (k < bound) && kidOk bound ks

theorem kidOk_spec {bound : Nat} {ks : List Nat} (h : kidOk bound ks = true) :
    ∀ k ∈ ks, k < bound := by
  induction ks with
  | nil => intro k hk; cases hk
  | cons a as ih =>
      intro k hk
      simp only [kidOk, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact h.1
      · exact ih h.2 k hk'

/-- The local rule of one node, as an exact rational comparison.  Any op/kids
shape outside the listed arities is rejected. -/
def coreCheck {n : Nat} (B : Box n) (pre : List QI) (out : QI) :
    Op n → List Nat → Bool
  | .const q, [] => out.lo.le q && q.le out.hi
  | .coord i, [] => out.lo.le (B.lo i) && (B.hi i).le out.hi
  | .add, [a, b] => covers out ((pre.getD a izero).add (pre.getD b izero))
  | .sub, [a, b] => covers out ((pre.getD a izero).sub (pre.getD b izero))
  | .mul, [a, b] => covers out ((pre.getD a izero).mul (pre.getD b izero))
  | .neg, [a] => covers out (pre.getD a izero).neg
  | .inv, [a] => (dZero.lt (pre.getD a izero).lo || (pre.getD a izero).hi.lt dZero) &&
      covers out (pre.getD a izero).inv
  | .sqrt, [a] =>
      let J := pre.getD a izero
      dZero.le J.lo && (out.lo.le dZero || (out.lo.mul out.lo).le J.lo) &&
        dZero.le out.hi && J.hi.le (out.hi.mul out.hi)
  | .atan, [a] =>
      out.lo.le (TraceAtan.atanLo (pre.getD a izero).lo) &&
        (TraceAtan.atanHi (pre.getD a izero).hi).le out.hi
  | _, _ => false

/-- The per-node checker: arity, child indices, and the local rational rule. -/
def nodeCheck {n : Nat} (B : Box n) (bound : Nat) (pre : List QI)
    (nd : Node n) : Bool :=
  decide (nd.kids.length = nd.op.arity) && kidOk bound nd.kids &&
    coreCheck B pre nd.out nd.op nd.kids

/-- Fold the per-node check over the node list (the prefix `qpre` holds the
declared intervals of the preceding nodes, so `qpre.length` is the node index). -/
def traceCheckNodes {n : Nat} (B : Box n) : List QI → List (Node n) → Bool
  | _, [] => true
  | qpre, nd :: rest =>
      nodeCheck B qpre.length qpre nd && traceCheckNodes B (qpre ++ [nd.out]) rest

/-- **The trace checker**: root index in range plus every local rule. -/
def traceCheck {n : Nat} (B : Box n) (t : Trace n) : Bool :=
  decide (t.root < t.nodes.length) && traceCheckNodes B [] t.nodes

/-! ## List plumbing -/

theorem forall₂_getD {qpre : List QI} {preV : List ℝ}
    (h : List.Forall₂ (fun I v => I.toQI.mem v) qpre preV) :
    ∀ k, k < qpre.length → (qpre.getD k izero).toQI.mem (preV.getD k 0) := by
  intro k hk
  have hk' : k < preV.length := by rw [← List.Forall₂.length_eq h]; exact hk
  rw [List.getD_eq_getElem qpre izero hk, List.getD_eq_getElem preV 0 hk']
  exact (List.forall₂_iff_get.mp h).2 k hk hk'

theorem forall₂_append_singleton {qpre : List QI} {preV : List ℝ}
    (h : List.Forall₂ (fun I v => I.toQI.mem v) qpre preV)
    {I : QI} {v : ℝ} (hv : I.toQI.mem v) :
    List.Forall₂ (fun I v => I.toQI.mem v) (qpre ++ [I]) (preV ++ [v]) := by
  induction h with
  | nil => exact List.Forall₂.cons hv List.Forall₂.nil
  | cons hhead _ ih => exact List.Forall₂.cons hhead ih

/-! ## Local soundness of the op rules -/

/-- `sqrt` rule: non-negative argument, endpoints verified by squaring. -/
theorem sqrt_local {J out : QI} {v : ℝ} (hv : J.toQI.mem v)
    (hJ : 0 ≤ J.lo.toQ)
    (hlo : out.lo.toQ ≤ 0 ∨ (out.lo.mul out.lo).toQ ≤ J.lo.toQ)
    (hhi0 : 0 ≤ out.hi.toQ)
    (hhi : J.hi.toQ ≤ (out.hi.mul out.hi).toQ) :
    out.toQI.mem (Real.sqrt v) := by
  have hJ' : (0 : ℝ) ≤ (J.lo.toQ : ℝ) := by exact_mod_cast hJ
  have hvlo : (J.lo.toQ : ℝ) ≤ v := hv.1
  have hvhi : v ≤ (J.hi.toQ : ℝ) := hv.2
  have hsq : Real.sqrt v ≤ Real.sqrt (J.hi.toQ : ℝ) := Real.sqrt_monotone hvhi
  have hsq' : Real.sqrt (J.lo.toQ : ℝ) ≤ Real.sqrt v := Real.sqrt_monotone hvlo
  have hhi' : (J.hi.toQ : ℝ) ≤ ((out.hi.mul out.hi).toQ : ℝ) := by exact_mod_cast hhi
  rw [toQ_mul] at hhi'
  have hcast : (((out.hi.toQ * out.hi.toQ : ℚ)) : ℝ)
      = (out.hi.toQ : ℝ) * (out.hi.toQ : ℝ) := by push_cast; ring
  rw [hcast] at hhi'
  constructor
  · rcases hlo with h0 | h0
    · have h0' : ((out.lo.toQ : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h0
      exact le_trans h0' (Real.sqrt_nonneg v)
    · have h0' : (((out.lo.mul out.lo).toQ : ℚ) : ℝ) ≤ (J.lo.toQ : ℝ) := by
        exact_mod_cast h0
      rw [toQ_mul] at h0'
      have hcast' : (((out.lo.toQ * out.lo.toQ : ℚ)) : ℝ)
          = (out.lo.toQ : ℝ) * (out.lo.toQ : ℝ) := by push_cast; ring
      rw [hcast'] at h0'
      by_cases hneg : (out.lo.toQ : ℝ) ≤ 0
      · exact le_trans hneg (Real.sqrt_nonneg v)
      · have hpos : (0 : ℝ) < (out.lo.toQ : ℝ) := lt_of_not_ge hneg
        have hsqle : (out.lo.toQ : ℝ) ^ 2 ≤ (J.lo.toQ : ℝ) := by
          simpa [sq] using h0'
        exact le_trans (Real.le_sqrt' hpos |>.mpr hsqle) hsq'
  · have hhi0' : (0 : ℝ) ≤ (out.hi.toQ : ℝ) := by exact_mod_cast hhi0
    show Real.sqrt v ≤ (out.hi.toQ : ℝ)
    rw [Real.sqrt_le_left hhi0']
    exact le_trans hvhi (le_trans hhi' (le_of_eq (by ring)))

/-- `inv` rule: sign-definite denominator and the exact reciprocal hull. -/
theorem inv_local {J out : QI} {v : ℝ} (hv : J.toQI.mem v)
    (hsign : 0 < J.lo.toQ ∨ J.hi.toQ < 0)
    (hc : covers out J.inv = true) : out.toQI.mem v⁻¹ := by
  have h := QInterval.mem_inv hv hsign
  rw [← toQI_inv] at h
  exact covers_sound hc h

/-- `atan` rule: monotonicity plus the rational two-sided bound. -/
theorem atan_local {J out : QI} {v : ℝ} (hv : J.toQI.mem v)
    (hlo : out.lo.toQ ≤ (TraceAtan.atanLo J.lo).toQ)
    (hhi : (TraceAtan.atanHi J.hi).toQ ≤ out.hi.toQ) :
    out.toQI.mem (Real.arctan v) := by
  have hmono := Real.arctan_strictMono.monotone
  have h1 : Real.arctan (J.lo.toQ : ℝ) ≤ Real.arctan v := hmono hv.1
  have h2 : Real.arctan v ≤ Real.arctan (J.hi.toQ : ℝ) := hmono hv.2
  have h3 : (out.lo.toQ : ℝ) ≤ Real.arctan (J.lo.toQ : ℝ) :=
    le_trans (by exact_mod_cast hlo) (TraceAtan.atanLo_sound J.lo)
  have h4 : Real.arctan (J.hi.toQ : ℝ) ≤ (out.hi.toQ : ℝ) :=
    le_trans (TraceAtan.atanHi_sound J.hi) (by exact_mod_cast hhi)
  exact ⟨le_trans h3 h1, le_trans h2 h4⟩

end Kepler.Text.TaylorCert
