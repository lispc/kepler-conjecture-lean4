/-
Kepler.Text.TaylorCert.DcT2 — lane `wt1-dcjet-adapter-w1` (2026-12-03).

**A T2-shaped (value + first partial, no Hessian) DAG certificate format for the
wt1 `DCJet` leaves, with a recompute checker and its soundness proof.**

The wt1 leaves (`W1DC*`, landed by `wt1-emission-pilot-w1`) certify positivity
with the T2 terminal `dcT2_pos` (`DCTaylor2.lean:213`): a centre value bracket
plus **box-wide** first-partial brackets.  The TaylorCert S1 format
(`S1Trace.S1Encl`) carries a *point* value/gradient and a *whole-box* Hessian,
and the packed format (`Packed.PackedRule`) tests `pjWfB` on the delegated
`matan` re-packs.  Neither matches the wt1 shape: the T2 terminal never reads a
Hessian, and no `pjWfB`-style runtime validity test is needed if the `matan`
value bracket is carried as a **literal with a proof**.

This module defines, purely additively (no existing definition or statement is
touched):

* `T2Lit D` — a full jet literal with a `JetMem … D` witness (the wt1 leaf's
  own `JSI_mem D` / `JMtA_mem` theorems fit this type verbatim);
* `T2Node` / `T2Pass` — the DAG (tags `0` literal, `1` coordinate, `2`/`3`/`4`
  add/sub/mul, `5` reciprocal) and one pass's coordinate brackets + node list,
  relative to the pass domain `D`;
* `t2Rule` / `t2Run` — the untrusted recompute rule and the fold;
* `dcEq` / `jetEq` / `t2RunIs` — decidable jet equality and the per-pass kernel
  check (there is no `DecidableEq DC` instance, and this module does not touch
  `DCKit`);
* `t2SlackZ` / `t2Slack_sound` — the integer terminal slack and its real
  soundness;
* `t2Sem` — the `JetMem`-carrying semantic step (its jet *is* the rule's
  output, so checker and semantics never diverge) and `rootFun` (the fold's
  root function, whose definitional value the pilot pins by `rfl`);
* `t2Step_sound`, `Fold2_sound`, `t2Run_sound` — checker pass ⇒ semantic fold;
* `t2Terminal_sound` — brackets + integer slack ⇒ `0 < f x` on the box, via
  `dcT2_pos`.

Nothing here assumes `pjWfB`, `ValidA.h_mem`, or any packed arithmetic: the
`matan` arms (`dMatan9`/`dMatanMir`) are literal nodes whose value bracket is
justified by the leaf's own `_mem` theorems, and the derivative slot is
recomputed from the landed `dMatanD` in exact `DC` arithmetic.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.DCJet

set_option autoImplicit false

namespace Kepler.Text.TaylorCert
namespace DcT2

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.DCKit
open Kepler.Text.TaylorSecond.DCJetKit

/-! ## §1 Data -/

/-- A full jet literal with a domain-generic memory proof.  The wt1 leaves'
`JSI_mem : JetMem JSI fSI E` (for every `E`) has exactly this shape. -/
structure T2Lit (D : Set (Fin 3 → ℝ)) where
  J : DCJet
  f : (Fin 3 → ℝ) → ℝ
  hJ : JetMem J f D

/-- One DAG node.  Tags: `0` literal (`lit`), `1` coordinate (`a`), `2`/`3`/`4`
binary add/sub/mul (`a`,`b`), `5` reciprocal (`a`).  Every other tag is
rejected by the rule. -/
structure T2Node (D : Set (Fin 3 → ℝ)) where
  op : Nat
  a : Nat
  b : Nat
  lit : Option (T2Lit D)

/-- One DAG pass: the coordinate brackets and the node list of one pass (box or
point), relative to the pass domain `D`. -/
structure T2Pass (D : Set (Fin 3 → ℝ)) where
  B : Fin 3 → DC
  nodes : List (T2Node D)

/-! ## §2 The data rule and the fold -/

/-- Bounded absolute lookup into the reversed accumulator (newest first,
absolute indices counted from the oldest) — the kit's `idxGetG` convention,
restated so this module does not depend on `NLI6.Sound`. -/
def nthOpt2 {β : Type} : List β → Nat → Option β
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthOpt2 xs n

/-- Absolute-index lookup into the reversed accumulator. -/
def idxGet2 {β : Type} (prev : List β) (i : Nat) : Option β :=
  nthOpt2 prev (prev.length - 1 - i)

/-- The lookup commutes with a map. -/
theorem nthOpt2_map {α β : Type} (f : α → β) :
    ∀ (l : List α) (k : Nat), nthOpt2 (l.map f) k = (nthOpt2 l k).map f
  | [], k => by cases k <;> rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => nthOpt2_map f xs k

theorem idxGet2_map {α β : Type} (f : α → β) (l : List α) (i : Nat) :
    idxGet2 (l.map f) i = (idxGet2 l i).map f := by
  simp only [idxGet2, List.length_map, nthOpt2_map]

/-- A successful lookup in a mapped list comes from a lookup in the source. -/
theorem idxGet2_map_some {α β : Type} (f : α → β) {l : List α} {i : Nat} {b : β}
    (h : idxGet2 (l.map f) i = some b) : ∃ a, idxGet2 l i = some a ∧ f a = b := by
  rw [idxGet2_map] at h
  cases h' : idxGet2 l i with
  | none => rw [h'] at h; cases h
  | some a =>
    rw [h'] at h
    exact ⟨a, rfl, Option.some.inj h⟩

/-- **The local recompute rule** (untrusted, data only).  The output is the
`DCJetKit` op applied to the children's declared jets, i.e. *the same term* the
landed leaf's per-node `def` computes — so the semantic step below can reuse
the landed `_mem` lemmas verbatim. -/
def t2Rule {D : Set (Fin 3 → ℝ)} (B : Fin 3 → DC) (pre : List DCJet)
    (nd : T2Node D) : Option DCJet :=
  match nd.op with
  | 0 => nd.lit.map (·.J)
  | 1 =>
    if h : nd.a < 3 then some (coord ⟨nd.a, h⟩ (B ⟨nd.a, h⟩)) else none
  | 2 =>
    match idxGet2 pre nd.a, idxGet2 pre nd.b with
    | some A, some B => some (add A B)
    | _, _ => none
  | 3 =>
    match idxGet2 pre nd.a, idxGet2 pre nd.b with
    | some A, some B => some (sub A B)
    | _, _ => none
  | 4 =>
    match idxGet2 pre nd.a, idxGet2 pre nd.b with
    | some A, some B => some (mul A B)
    | _, _ => none
  | 5 =>
    match idxGet2 pre nd.a with
    | some A => if decide (0 < A.value.lo) then some (inv A) else none
    | none => none
  | _ => none

/-- The fold over a node list with a reversed accumulator. -/
def Fold2 {α : Type} {D : Set (Fin 3 → ℝ)} (step : List α → T2Node D → Option α) :
    List (T2Node D) → List α → Option (List α)
  | [], acc => some acc
  | nd :: ns, acc =>
    match step acc nd with
    | some x => Fold2 step ns (x :: acc)
    | none => none

/-- The data fold as an `Option (List DCJet)` (reversed accumulator). -/
def t2RunF {D : Set (Fin 3 → ℝ)} (B : Fin 3 → DC) (nodes : List (T2Node D)) :
    Option (List DCJet) :=
  Fold2 (t2Rule B) nodes []

/-- The root of a data fold trace (the newest entry). -/
def t2Root (o : Option (List DCJet)) : Option DCJet :=
  match o with
  | some (r :: _) => some r
  | _ => none

/-- The data fold, root extracted, over one pass. -/
def t2Run {D : Set (Fin 3 → ℝ)} (p : T2Pass D) : Option DCJet :=
  t2Root (t2RunF p.B p.nodes)

/-- Decidable equality of dyadic intervals (there is no `DecidableEq DC`
instance, and this module does not touch `DCKit`). -/
def dcEq (A B : DC) : Bool := decide (A.k = B.k ∧ A.lo = B.lo ∧ A.hi = B.hi)

theorem dcEq_sound {A B : DC} (h : dcEq A B = true) : A = B := by
  have h' := of_decide_eq_true h
  obtain ⟨h1, h2, h3⟩ := h'
  cases A; cases B
  simp_all

/-- Decidable equality of jets. -/
def jetEq (A B : DCJet) : Bool :=
  dcEq A.value B.value && dcEq (A.part 0) (B.part 0) &&
    dcEq (A.part 1) (B.part 1) && dcEq (A.part 2) (B.part 2)

theorem jetEq_sound {A B : DCJet} (h : jetEq A B = true) : A = B := by
  simp only [jetEq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 := dcEq_sound h1
  have e2 := dcEq_sound h2
  have e3 := dcEq_sound h3
  have e4 := dcEq_sound h4
  obtain ⟨va, pa⟩ := A
  obtain ⟨vb, pb⟩ := B
  simp only at e1 e2 e3 e4
  subst e1
  have hp : pa = pb := by
    funext i
    fin_cases i
    · exact e2
    · exact e3
    · exact e4
  rw [hp]

/-- The run test against a named root: the fold succeeds *and* produces that
root (the pilot's per-pass kernel check). -/
def t2RunIs {D : Set (Fin 3 → ℝ)} (p : T2Pass D) (r : DCJet) : Bool :=
  match t2Run p with
  | some r' => jetEq r' r
  | none => false

theorem t2RunIs_sound {D : Set (Fin 3 → ℝ)} {p : T2Pass D} {r : DCJet}
    (h : t2RunIs p r = true) : t2Run p = some r := by
  unfold t2RunIs at h
  split at h
  · rename_i r' he
    rw [he, jetEq_sound h]
  · cases h

/-- A successful root extraction exposes the fold trace. -/
theorem t2Root_spec {o : Option (List DCJet)} {r : DCJet} (h : t2Root o = some r) :
    ∃ rs, o = some (r :: rs) := by
  cases o with
  | none => simp only [t2Root] at h; cases h
  | some l =>
    cases l with
    | nil => simp only [t2Root] at h; cases h
    | cons r0 rs =>
      simp only [t2Root, Option.some.injEq] at h
      subst h
      exact ⟨rs, rfl⟩

/-! ## §3 The terminal slack on the integer scale `2^KZ` -/

open Kepler.Text.TaylorSecond.DCMatan (dAbs)

/-- `2^KZ · (V − Σ wᵢ·|Gᵢ|)` with `wᵢ = wzᵢ · 2^-KW`, as an integer. -/
def t2SlackZ (V G0 G1 G2 : DC) (wz0 wz1 wz2 KW KZ : ℤ) : ℤ :=
  V.lo * (2 : ℤ) ^ (KZ - V.k).toNat -
    (wz0 * ((dAbs G0).hi * (2 : ℤ) ^ (KZ - KW - G0.k).toNat) +
     wz1 * ((dAbs G1).hi * (2 : ℤ) ^ (KZ - KW - G1.k).toNat) +
     wz2 * ((dAbs G2).hi * (2 : ℤ) ^ (KZ - KW - G2.k).toNat))

/-- **Terminal soundness**: the scale guards plus a positive integer slack give
the real T2 slack consumed by `dcT2_pos`. -/
theorem t2Slack_sound {V G0 G1 G2 : DC} {w0 w1 w2 : ℝ} {wz0 wz1 wz2 KW KZ : ℤ}
    (h0 : w0 = (wz0 : ℝ) * (2 : ℝ) ^ (-(KW : ℤ)))
    (h1 : w1 = (wz1 : ℝ) * (2 : ℝ) ^ (-(KW : ℤ)))
    (h2 : w2 = (wz2 : ℝ) * (2 : ℝ) ^ (-(KW : ℤ)))
    (hV : V.k ≤ KZ) (hg0 : G0.k ≤ KZ - KW) (hg1 : G1.k ≤ KZ - KW)
    (hg2 : G2.k ≤ KZ - KW)
    (hpos : 0 < t2SlackZ V G0 G1 G2 wz0 wz1 wz2 KW KZ) :
    0 < (V.lo : ℝ) * (2 : ℝ) ^ (-(V.k : ℤ)) -
      (w0 * (((dAbs G0).hi : ℝ) * (2 : ℝ) ^ (-((G0).k : ℤ))) +
       w1 * (((dAbs G1).hi : ℝ) * (2 : ℝ) ^ (-((G1).k : ℤ))) +
       w2 * (((dAbs G2).hi : ℝ) * (2 : ℝ) ^ (-((G2).k : ℤ)))) := by
  have hZ : (0 : ℤ) < t2SlackZ V G0 G1 G2 wz0 wz1 wz2 KW KZ := hpos
  have hL : (0 : ℝ) < (t2SlackZ V G0 G1 G2 wz0 wz1 wz2 KW KZ : ℝ) := by
    exact_mod_cast hZ
  have hk0 : 0 ≤ KZ - V.k := by linarith
  have hk1 : 0 ≤ KZ - KW - G0.k := by linarith
  have hk2 : 0 ≤ KZ - KW - G1.k := by linarith
  have hk3 : 0 ≤ KZ - KW - G2.k := by linarith
  have e0 : (2 : ℝ) ^ (KZ - V.k) = (2 : ℝ) ^ KZ * (2 : ℝ) ^ (-(V.k)) := by
    rw [show KZ - V.k = KZ + (-(V.k)) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have f0 : (2 : ℝ) ^ (KZ - KW - G0.k) =
      (2 : ℝ) ^ KZ * ((2 : ℝ) ^ (-(KW : ℤ)) * (2 : ℝ) ^ (-((G0).k))) := by
    rw [show KZ - KW - G0.k = KZ + (-(KW : ℤ) + -((G0).k)) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have f1 : (2 : ℝ) ^ (KZ - KW - G1.k) =
      (2 : ℝ) ^ KZ * ((2 : ℝ) ^ (-(KW : ℤ)) * (2 : ℝ) ^ (-((G1).k))) := by
    rw [show KZ - KW - G1.k = KZ + (-(KW : ℤ) + -((G1).k)) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have f2 : (2 : ℝ) ^ (KZ - KW - G2.k) =
      (2 : ℝ) ^ KZ * ((2 : ℝ) ^ (-(KW : ℤ)) * (2 : ℝ) ^ (-((G2).k))) := by
    rw [show KZ - KW - G2.k = KZ + (-(KW : ℤ) + -((G2).k)) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have he : (t2SlackZ V G0 G1 G2 wz0 wz1 wz2 KW KZ : ℝ) = (2 : ℝ) ^ KZ *
      ((V.lo : ℝ) * (2 : ℝ) ^ (-(V.k : ℤ)) -
        (w0 * (((dAbs G0).hi : ℝ) * (2 : ℝ) ^ (-((G0).k : ℤ))) +
         w1 * (((dAbs G1).hi : ℝ) * (2 : ℝ) ^ (-((G1).k : ℤ))) +
         w2 * (((dAbs G2).hi : ℝ) * (2 : ℝ) ^ (-((G2).k : ℤ))))) := by
    simp only [t2SlackZ]
    push_cast
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      Int.toNat_of_nonneg hk0, Int.toNat_of_nonneg hk1, Int.toNat_of_nonneg hk2,
      Int.toNat_of_nonneg hk3, e0, f0, f1, f2]
    rw [h0, h1, h2]
    ring
  rw [he] at hL
  exact pos_of_mul_pos_right hL (zpow_pos (by norm_num) _).le

/-! ## §4 Semantics -/

/-- A semantic jet: the function, its declared data, and the `JetMem` proof. -/
structure T2SJ (D : Set (Fin 3 → ℝ)) where
  f : (Fin 3 → ℝ) → ℝ
  J : DCJet
  hJ : JetMem J f D

/-- The root function of a semantic fold trace (the newest entry's function).
The pilot pins this by `rfl` to the leaf's own root function. -/
def rootFun {D : Set (Fin 3 → ℝ)} (o : Option (List (T2SJ D))) :
    Option ((Fin 3 → ℝ) → ℝ) :=
  match o with
  | some (S :: _) => some S.f
  | _ => none

/-- The semantic step: same shape as `t2Rule`, but carrying the `JetMem`
proofs. -/
noncomputable def t2Sem {D : Set (Fin 3 → ℝ)} (B : Fin 3 → DC)
    (hbox : ∀ x ∈ D, ∀ i, (B i).mem (x i)) (pre : List (T2SJ D)) (nd : T2Node D) :
    Option (T2SJ D) :=
  match nd.op with
  | 0 =>
    match nd.lit with
    | some l => some ⟨l.f, l.J, l.hJ⟩
    | none => none
  | 1 =>
    if h : nd.a < 3 then
      some ⟨fun x => x ⟨nd.a, h⟩, coord ⟨nd.a, h⟩ (B ⟨nd.a, h⟩),
        coord_mem ⟨nd.a, h⟩ (B ⟨nd.a, h⟩) D (fun x hx => hbox x hx ⟨nd.a, h⟩)⟩
    else none
  | 2 =>
    match idxGet2 pre nd.a, idxGet2 pre nd.b with
    | some A, some B => some ⟨fun x => A.f x + B.f x, add A.J B.J, add_mem A.hJ B.hJ⟩
    | _, _ => none
  | 3 =>
    match idxGet2 pre nd.a, idxGet2 pre nd.b with
    | some A, some B => some ⟨fun x => A.f x - B.f x, sub A.J B.J, sub_mem A.hJ B.hJ⟩
    | _, _ => none
  | 4 =>
    match idxGet2 pre nd.a, idxGet2 pre nd.b with
    | some A, some B => some ⟨fun x => A.f x * B.f x, mul A.J B.J, mul_mem A.hJ B.hJ⟩
    | _, _ => none
  | 5 =>
    match idxGet2 pre nd.a with
    | some A =>
      if h : 0 < A.J.value.lo then
        some ⟨fun x => (A.f x)⁻¹, inv A.J, inv_mem A.hJ h⟩
      else none
    | none => none
  | _ => none

/-! ## §5 Local step soundness -/

/-- **Per-node mirror**: a successful data rule yields a successful semantic
step on the same prefix whose jet is exactly the rule's output and which is a
`JetMem` of the semantic function. -/
theorem t2Step_sound {D : Set (Fin 3 → ℝ)} (B : Fin 3 → DC)
    (hbox : ∀ x ∈ D, ∀ i, (B i).mem (x i)) :
    ∀ (preS : List (T2SJ D)) (nd : T2Node D) (R : DCJet),
      t2Rule B (preS.map (·.J)) nd = some R →
      ∃ S, t2Sem B hbox preS nd = some S ∧ S.J = R ∧ JetMem R S.f D := by
  intro preS nd R hrule
  obtain ⟨op, a, b, lit⟩ := nd
  match op with
  | 0 =>
    simp only [t2Rule] at hrule
    cases hlt : lit with
    | none => rw [hlt] at hrule; cases hrule
    | some l =>
      rw [hlt, Option.map_some] at hrule
      injection hrule with hR; subst hR
      refine ⟨⟨l.f, l.J, l.hJ⟩, ?_, rfl, l.hJ⟩
      simp only [t2Sem, hlt]
  | 1 =>
    by_cases ha : a < 3
    · simp only [t2Rule, dif_pos ha] at hrule
      injection hrule with hR; subst hR
      refine ⟨⟨(fun x => x ⟨a, ha⟩), coord ⟨a, ha⟩ (B ⟨a, ha⟩),
        coord_mem ⟨a, ha⟩ (B ⟨a, ha⟩) D (fun x hx => hbox x hx ⟨a, ha⟩)⟩, ?_, rfl,
        coord_mem ⟨a, ha⟩ (B ⟨a, ha⟩) D (fun x hx => hbox x hx ⟨a, ha⟩)⟩
      simp only [t2Sem, dif_pos ha]
    · simp only [t2Rule, dif_neg ha] at hrule
      cases hrule
  | 2 =>
    cases hA : idxGet2 preS a with
    | none => simp only [t2Rule, idxGet2_map, hA] at hrule; cases hrule
    | some A =>
      cases hB : idxGet2 preS b with
      | none => simp only [t2Rule, idxGet2_map, hA, hB] at hrule; cases hrule
      | some B' =>
        simp only [t2Rule, idxGet2_map, hA, hB, Option.map_some] at hrule
        injection hrule with hR; subst hR
        refine ⟨⟨(fun x => A.f x + B'.f x), DCJetKit.add A.J B'.J,
          DCJetKit.add_mem A.hJ B'.hJ⟩, ?_, rfl, DCJetKit.add_mem A.hJ B'.hJ⟩
        simp only [t2Sem, hA, hB]
  | 3 =>
    cases hA : idxGet2 preS a with
    | none => simp only [t2Rule, idxGet2_map, hA] at hrule; cases hrule
    | some A =>
      cases hB : idxGet2 preS b with
      | none => simp only [t2Rule, idxGet2_map, hA, hB] at hrule; cases hrule
      | some B' =>
        simp only [t2Rule, idxGet2_map, hA, hB, Option.map_some] at hrule
        injection hrule with hR; subst hR
        refine ⟨⟨(fun x => A.f x - B'.f x), DCJetKit.sub A.J B'.J,
          DCJetKit.sub_mem A.hJ B'.hJ⟩, ?_, rfl, DCJetKit.sub_mem A.hJ B'.hJ⟩
        simp only [t2Sem, hA, hB]
  | 4 =>
    cases hA : idxGet2 preS a with
    | none => simp only [t2Rule, idxGet2_map, hA] at hrule; cases hrule
    | some A =>
      cases hB : idxGet2 preS b with
      | none => simp only [t2Rule, idxGet2_map, hA, hB] at hrule; cases hrule
      | some B' =>
        simp only [t2Rule, idxGet2_map, hA, hB, Option.map_some] at hrule
        injection hrule with hR; subst hR
        refine ⟨⟨(fun x => A.f x * B'.f x), DCJetKit.mul A.J B'.J,
          DCJetKit.mul_mem A.hJ B'.hJ⟩, ?_, rfl, DCJetKit.mul_mem A.hJ B'.hJ⟩
        simp only [t2Sem, hA, hB]
  | 5 =>
    cases hA : idxGet2 preS a with
    | none => simp only [t2Rule, idxGet2_map, hA] at hrule; cases hrule
    | some A =>
      by_cases hg : decide (0 < A.J.value.lo) = true
      · simp only [t2Rule, idxGet2_map, hA, Option.map_some, if_pos hg] at hrule
        injection hrule with hR; subst hR
        have hpos : 0 < A.J.value.lo := of_decide_eq_true hg
        refine ⟨⟨(fun x => (A.f x)⁻¹), DCJetKit.inv A.J, DCJetKit.inv_mem A.hJ hpos⟩, ?_, rfl,
          DCJetKit.inv_mem A.hJ hpos⟩
        simp only [t2Sem, hA, dif_pos hpos]
      · simp only [t2Rule, idxGet2_map, hA, Option.map_some, if_neg hg] at hrule
        cases hrule
  | n + 6 =>
    simp only [t2Rule] at hrule
    cases hrule

/-! ## §6 Fold soundness -/

/-- **Fold soundness** (the `fold_sound` shape): if every node's data step has a
matching semantic step, a successful data fold yields a successful semantic
fold whose jets are the data fold's jets. -/
theorem Fold2_sound {D : Set (Fin 3 → ℝ)} (B : Fin 3 → DC)
    (hbox : ∀ x ∈ D, ∀ i, (B i).mem (x i))
    (eStep : List DCJet → T2Node D → Option DCJet)
    (hstep : ∀ (prev : List (T2SJ D)) (nd : T2Node D) (X : DCJet),
      eStep (prev.map (·.J)) nd = some X →
      ∃ S, t2Sem B hbox prev nd = some S ∧ S.J = X) :
    ∀ (nodes : List (T2Node D)) (prev : List (T2SJ D)) (acc : List DCJet),
      acc = prev.map (·.J) →
      ∀ acc', Fold2 eStep nodes acc = some acc' →
        ∃ prev', Fold2 (t2Sem B hbox) nodes prev = some prev' ∧
          prev'.map (·.J) = acc'
  | [], prev, acc, hacc, acc', h => by
      simp only [Fold2, Option.some.injEq] at h
      subst h
      exact ⟨prev, rfl, by rw [← hacc]⟩
  | nd :: ns, prev, acc, hacc, acc', h => by
      simp only [Fold2] at h
      split at h
      · rename_i x hx
        have hx' : eStep (prev.map (·.J)) nd = some x := by rw [← hacc]; exact hx
        obtain ⟨S, hS, hSX⟩ := hstep prev nd x hx'
        obtain ⟨prev', hprev', hmap⟩ :=
          Fold2_sound B hbox eStep hstep ns (S :: prev) (x :: acc)
            (by simp only [List.map_cons]; rw [hSX, hacc]) acc' h
        refine ⟨prev', ?_, hmap⟩
        simp only [Fold2, hS]
        exact hprev'
      · cases h

/-- **Run soundness** (one pass): a successful data run of a pass yields a
semantic fold whose root jet is the data root and whose `JetMem` holds. -/
theorem t2Run_sound {D : Set (Fin 3 → ℝ)} (p : T2Pass D)
    (hbox : ∀ x ∈ D, ∀ i, (p.B i).mem (x i))
    (r : DCJet) (h : t2Run p = some r) :
    ∃ (S : T2SJ D) (rest : List (T2SJ D)),
      Fold2 (t2Sem p.B hbox) p.nodes [] = some (S :: rest) ∧ S.J = r ∧ JetMem r S.f D := by
  unfold t2Run at h
  obtain ⟨rs, hrs⟩ := t2Root_spec h
  have hacc0 : Fold2 (t2Rule p.B) p.nodes [] = some (r :: rs) := hrs
  have hstep0 : ∀ (prev : List (T2SJ D)) (nd : T2Node D) (X : DCJet),
      t2Rule p.B (prev.map (·.J)) nd = some X →
      ∃ S, t2Sem p.B hbox prev nd = some S ∧ S.J = X := by
    intro prev nd X hX
    obtain ⟨S, hS, hSJ, _⟩ := t2Step_sound p.B hbox prev nd X hX
    exact ⟨S, hS, hSJ⟩
  obtain ⟨prev', hprev', hmap⟩ :=
    Fold2_sound p.B hbox (t2Rule p.B) hstep0 p.nodes [] [] rfl (r :: rs) hacc0
  cases prev' with
  | nil => simp at hmap
  | cons S rest =>
    have hmap' : S.J = r ∧ List.map (fun x => x.J) rest = rs := by
      simpa only [List.map_cons, List.cons.injEq] using hmap
    exact ⟨S, rest, hprev', hmap'.1, hmap'.1 ▸ S.hJ⟩

/-! ## §7 The terminal -/

/-- **Terminal soundness**: centre value bracket + box-wide partial brackets +
the integer slack ⇒ `0 < f x` on the box (the `dcT2_pos` shape). -/
theorem t2Terminal_sound {f : (Fin 3 → ℝ) → ℝ} {D : Set (Fin 3 → ℝ)}
    {c w : Fin 3 → ℝ} {rP rB : DCJet} {wz : Fin 3 → ℤ} {KW KZ : ℤ}
    (hc : c ∈ D)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hC1 : ∀ x ∈ D, ContDiffAt ℝ 1 f x)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ w i)
    (hV : rP.value.mem (f c))
    (hG : ∀ x ∈ D, ∀ i, (rB.part i).mem (partial1 i f x))
    (h0 : w 0 = ((wz 0 : ℤ) : ℝ) * (2 : ℝ) ^ (-(KW : ℤ)))
    (h1 : w 1 = ((wz 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(KW : ℤ)))
    (h2 : w 2 = ((wz 2 : ℤ) : ℝ) * (2 : ℝ) ^ (-(KW : ℤ)))
    (hkP : rP.value.k ≤ KZ)
    (hk0 : (rB.part 0).k ≤ KZ - KW) (hk1 : (rB.part 1).k ≤ KZ - KW)
    (hk2 : (rB.part 2).k ≤ KZ - KW)
    (hslack : 0 < t2SlackZ rP.value (rB.part 0) (rB.part 1) (rB.part 2)
      (wz 0) (wz 1) (wz 2) KW KZ) :
    ∀ x ∈ D, 0 < f x :=
  Kepler.Text.TaylorSecond.DCMatan.dcT2_pos (f := f) (D := D) (c := c) (w := w)
    hc hconv hC1 hw rP.value rB.part hV hG (t2Slack_sound h0 h1 h2 hkP hk0 hk1 hk2 hslack)

#print axioms nthOpt2_map
#print axioms idxGet2_map
#print axioms idxGet2_map_some
#print axioms t2Slack_sound
#print axioms t2Root_spec
#print axioms t2Step_sound
#print axioms Fold2_sound
#print axioms t2Run_sound
#print axioms t2Terminal_sound

end DcT2
end Kepler.Text.TaylorCert
