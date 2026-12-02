/-
Kepler.Text.TaylorCert.S1Trace — lane `taylor-cert-s1-checker-w1` (2026-12-02).

**The kit's S1 semantics as a local, hint-based certificate format.**

The failed S2 experiment (`JetTraceC549.c549BoxFails`, `taylor-cert-jet-trace-w1`)
showed that whole-box `v`/`g` propagation cannot survive the C549 `sqrt` node:
the value channel loses the dependency at the `0 ± 20.18` node and the widths
blow up along the product chain.  The kit's S1 semantics is the viable one:

* `v` : a *point* enclosure of the node's value at the centre `c`;
* `g i` : a *point* enclosure of `∂_i F c`;
* `e i j` (read for `j ≤ i` only) : a *whole-box* enclosure of `∂²_{j,i} F x`,
  `x ∈ box`.

Because `v`/`g` are point values, the product/chain rules need the box-wide
inflation `dVB w A = [v.lo − infl, v.hi + infl]` and
`dPB w A i = [g_i.lo − Σ_k w_k |e_ik|, g_i.hi + Σ_k w_k |e_ik|]` with
`infl = Σ_i w_i |g_i| + err/2`, `err = Σ_i Σ_j w_i w_j |e_ij|` — exactly the
kit's `dVB`/`dPB`/`dMul`/`dInv`/`dSqrt`/`dAtan`.

This module:

* `S1Encl` — the semantic envelope (point `v`/`g`, whole-box `e`, `C²`);
* `coversJet` — lower-triangular interval containment of two `Jet n` tables;
* `S1Encl` transport across `coversJet`;
* `s1rule` — the local S1 rule, *literally* the kit's `evalStep` restricted to
  the tags this lane is sound for (`0`–`6`, `10`), plus tag `7` (the `π`
  literal, emitted as the fixed bracket `jpiV` so the rule is self-contained);
* `s1check` — the forward-walk checker: every node's declared hint must contain
  the local recalculation from the declared child hints (absolute indices into
  the evaluated prefix; out-of-range / forward indices are rejected by the
  bounded lookup).

The checker is data-only (`Bool`); the semantic content lives in `S1Sem.lean`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.JetTrace

namespace Kepler.Text.TaylorCert
namespace S1Trace

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI dZero dOne dZeroI roundQI toQI_roundQI outer_roundOutK
   toQ_le toQ_lt toQ_dZero dPos dNeg dInvOK dSqrtOK)

set_option autoImplicit false

/-! ## The S1 semantic envelope -/

/-- **S1 envelope**: `v`/`g` are point enclosures at the centre `cR`, `e` is a
whole-box Hessian enclosure (lower triangle), and `f` is `C²` on `D`. -/
structure S1Encl {n : Nat} (D : Set (Fin n → ℝ)) (cR : Fin n → ℝ) (wQ : Fin n → ℚ)
    (f : (Fin n → ℝ) → ℝ) (X : Jet n) : Prop where
  diff2 : ∀ x ∈ D, ContDiffAt ℝ 2 f x
  v_mem : X.v.toQI.mem (f cR)
  g_mem : ∀ i, (X.g i).toQI.mem (partial1 i f cR)
  e_mem : ∀ x ∈ D, ∀ i j (hij : j ≤ i), (X.e i j).toQI.mem (partial2 j i f x)

namespace S1Encl

variable {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ} {wQ : Fin n → ℚ}
  {f : (Fin n → ℝ) → ℝ} {X : Jet n}

/-- The kit carrier built from the envelope's own channels. -/
noncomputable def toJetN (h : S1Encl D cR wQ f X) (hc : cR ∈ D) : HOL2JetN D cR wQ f where
  v := X.v.toQI
  g := fun i => (X.g i).toQI
  e := fun i j _ => (X.e i j).toQI
  hc := hc
  diff2c := h.diff2
  v_mem := h.v_mem
  g_mem := h.g_mem
  e_mem := h.e_mem

/-- The carrier's channels are exactly the envelope's channels (`JetEqN`). -/
theorem jetEqN (h : S1Encl D cR wQ f X) (hc : cR ∈ D) : JetEqN (h.toJetN hc) X := by
  refine JetEqN.of_eq rfl (fun i => rfl) (fun i j => ?_)
  unfold eLN Jet.eL
  by_cases hij : j ≤ i
  · simp only [hij, dif_pos, S1Encl.toJetN]
  · simp only [hij, dif_neg, not_false_eq_true, S1Encl.toJetN]

/-- **Box value bound**: `f x` lies in the kit's inflation box `dVB w X`. -/
theorem vb_mem (h : S1Encl D cR wQ f X) (hc : cR ∈ D)
    {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => cR i + t * (x i - cR i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - cR i| ≤ (wQ i : ℝ))
    {x : Fin n → ℝ} (hx : x ∈ D) : (dVB w X).toQI.mem (f x) := by
  have ha := h.jetEqN hc
  have h1 := mem_VBqN (h.toJetN hc) hconv hw hx
  rwa [VBq_eqN ha hW] at h1

/-- **Box partial bound**: `∂_i f x` lies in the kit's partial box `dPB w X i`. -/
theorem pb_mem (h : S1Encl D cR wQ f X) (hc : cR ∈ D)
    {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => cR i + t * (x i - cR i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - cR i| ≤ (wQ i : ℝ))
    {x : Fin n → ℝ} (hx : x ∈ D) (i : Fin n) : (dPB w X i).toQI.mem (partial1 i f x) := by
  have ha := h.jetEqN hc
  have h1 := mem_PBQN (h.toJetN hc) hconv hw hx i
  rwa [PBq_eqN ha hW i] at h1

end S1Encl

/-! ## Interval containment of two jet tables -/

/-- `out` contains `X` on `v`, every `g`, and the lower triangle of `e`. -/
def coversJet {n : Nat} (out X : Jet n) : Bool :=
  covers out.v X.v
    && (List.finRange n).all (fun i => covers (out.g i) (X.g i))
    && (List.finRange n).all (fun i =>
         (List.finRange n).all (fun j => if j ≤ i then covers (out.e i j) (X.e i j) else true))

/-- Containment is reflexive. -/
theorem covers_refl (I : QI) : covers I I = true := by
  rw [covers, Bool.and_eq_true]
  exact ⟨(toQ_le _ _).mpr le_rfl, (toQ_le _ _).mpr le_rfl⟩

/-- `coversJet` is reflexive. -/
theorem coversJet_refl {n : Nat} (X : Jet n) : coversJet X X = true := by
  unfold coversJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨covers_refl X.v, ?_⟩, ?_⟩
  · exact List.all_eq_true.mpr fun i _ => covers_refl (X.g i)
  · exact List.all_eq_true.mpr fun i _ =>
      List.all_eq_true.mpr fun j _ => by
        by_cases h : j ≤ i
        · rw [if_pos h]; exact covers_refl (X.e i j)
        · rw [if_neg h]

theorem coversJet_fst {n : Nat} {a b : Jet n} (h : coversJet a b = true) :
    covers a.v b.v = true := by
  unfold coversJet at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1.1

theorem coversJet_g {n : Nat} {a b : Jet n} (h : coversJet a b = true) (i : Fin n) :
    covers (a.g i) (b.g i) = true := by
  unfold coversJet at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact (List.all_eq_true.mp h.1.2 i (List.mem_finRange i))

theorem coversJet_e {n : Nat} {a b : Jet n} (h : coversJet a b = true) (i j : Fin n)
    (hij : j ≤ i) : covers (a.e i j) (b.e i j) = true := by
  unfold coversJet at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.2 i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  rwa [if_pos hij] at h2

/-- **Transport**: a tighter table's envelope transfers to any containing table. -/
theorem S1Encl.mono {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {X Z : Jet n} (h : S1Encl D cR wQ f X)
    (hcov : coversJet Z X = true) : S1Encl D cR wQ f Z where
  diff2 := h.diff2
  v_mem := covers_sound (coversJet_fst hcov) h.v_mem
  g_mem := fun i => covers_sound (coversJet_g hcov i) (h.g_mem i)
  e_mem := fun x hx i j hij =>
    covers_sound (coversJet_e hcov i j hij) (h.e_mem x hx i j hij)

/-! ## The local S1 rule -/

/-- The tags this lane is sound for: `0`–`6` (kit `evalStep`) and `10` (`atan`).
Tag `7` (the `π` literal) is handled separately; `8`/`9` (`matan`) and `11`
(wide `atan`) are not used by the C549 leaf and are rejected by the checker. -/
def s1TagOK {n : Nat} (nd : NNode n) : Bool :=
  decide (nd.op ≤ 6) || decide (nd.op = 10)

/-- The local S1 rule, dispatched on the node's tag.

* tag `7`: the fixed `π` bracket `dCst jpiV` (the kit's `piSJet` data, rounded);
* tags `0`–`6`, `10`: the kit's `evalStep` verbatim (guards included).

The rule is data-only (no semantic records); the soundness proof for each tag
is in `S1Sem.lean`. -/
noncomputable def s1rule {n : Nat} (cert : NLICert n) (pre : List (Jet n))
    (nd : NNode n) : Option (Jet n) :=
  if nd.op = 7 then some (dCst (Kepler.Text.TaylorCert.JetTrace.jpiV : QI))
  else if s1TagOK nd then evalStep cert pre nd
  else none

/-- Under `s1TagOK`, the rule is the kit's `evalStep`. -/
theorem s1rule_eq_eval {n : Nat} (cert : NLICert n) (pre : List (Jet n)) (nd : NNode n)
    (h7 : nd.op ≠ 7) (hok : s1TagOK nd = true) : s1rule cert pre nd = evalStep cert pre nd := by
  simp only [s1rule, if_neg h7, if_pos hok]

/-! ## The checker -/

/-- Acyclicity/arity guard: every consumed operand index is strictly below
`bound` (the number of nodes already evaluated).  Without this, the kit's
reversed-index lookup would silently alias the newest node for an
out-of-range/forward index. -/
def s1KidsOK {n : Nat} (bound : Nat) (nd : NNode n) : Bool :=
  match nd.op with
  | 0 => true
  | 1 => true
  | 7 => true
  | 5 => decide (nd.a < bound)
  | 6 => decide (nd.a < bound)
  | 10 => decide (nd.a < bound)
  | 2 => decide (nd.a < bound) && decide (nd.b < bound)
  | 3 => decide (nd.a < bound) && decide (nd.b < bound)
  | 4 => decide (nd.a < bound) && decide (nd.b < bound)
  | _ => decide (nd.a < bound) && decide (nd.b < bound)

/-- One node: the declared hint `Z` must contain the local recalculation from
the declared prefix. -/
noncomputable def s1checkNode {n : Nat} (cert : NLICert n) (pre : List (Jet n))
    (Z : Jet n) (nd : NNode n) : Bool :=
  s1KidsOK pre.length nd &&
    (match s1rule cert pre nd with
     | some R => coversJet Z R
     | none => false)

/-- The forward-walk checker.  `pre` is the **reversed** evaluated prefix (the
kit's `Fold`/`evalStep` convention: newest first, absolute indices counted from
the oldest); the trace pairs each node with its declared hint. -/
noncomputable def s1check {n : Nat} (cert : NLICert n) (pre : List (Jet n)) :
    List (NNode n × Jet n) → Bool
  | [] => true
  | (nd, Z) :: rest => s1checkNode cert pre Z nd && s1check cert (Z :: pre) rest

/-- Certificate fold stand-in (untrusted generator): emits a self-consistent
hint for every node.  Used for the toy end-to-end and for negative controls. -/
noncomputable def s1EvalTrace {n : Nat} (cert : NLICert n) (pre : List (Jet n)) :
    List (NNode n) → Option (List (NNode n × Jet n))
  | [] => some []
  | nd :: rest =>
      if hk : s1KidsOK pre.length nd then
        match s1rule cert pre nd with
        | some R => (s1EvalTrace cert (R :: pre) rest).map (fun t => (nd, R) :: t)
        | none => none
      else none

/-- **A self-consistent certificate passes the checker, symbolically.** -/
theorem s1check_s1Eval {n : Nat} (cert : NLICert n) :
    ∀ (nodes : List (NNode n)) (pre : List (Jet n)) (t : List (NNode n × Jet n)),
      s1EvalTrace cert pre nodes = some t → s1check cert pre t = true
  | [], pre, t, h => by
      simp only [s1EvalTrace, Option.some.injEq] at h
      subst h
      simp only [s1check]
  | nd :: rest, pre, t, h => by
      simp only [s1EvalTrace] at h
      split at h
      · rename_i hk
        split at h
        · rename_i R hR
          cases h2 : s1EvalTrace cert (R :: pre) rest with
          | none => rw [h2] at h; simp at h
          | some t' =>
            simp only [h2, Option.map_some, Option.some.injEq] at h
            subst h
            have hhd : s1checkNode cert pre R nd = true := by
              simp only [s1checkNode, hk, hR, coversJet_refl, Bool.true_and]
            rw [s1check]
            simp only [hhd, Bool.true_and]
            exact s1check_s1Eval cert rest (R :: pre) t' h2
        · exact absurd h (by simp)
      · exact absurd h (by simp)

#print axioms S1Encl.mono
#print axioms coversJet_refl
#print axioms coversJet_fst
#print axioms coversJet_g
#print axioms coversJet_e
#print axioms S1Encl.jetEqN
#print axioms S1Encl.vb_mem
#print axioms S1Encl.pb_mem
#print axioms s1check_s1Eval

end S1Trace
end Kepler.Text.TaylorCert
