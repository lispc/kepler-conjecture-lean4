/-
Kepler.Text.TaylorSecond.NLI6.Sound — lane `nli-6d-lift-w1` (2026-11-29).

**Step 3b: the certificate DAG, the checker, and its soundness** at `Fin n`
(the `Fin n` counterpart of `GenericSound`: `NNode`/`NLICert`/`NLCtx`,
`evalStep`, `stdStep`, `Fold`, `checkNLI`, `sRoot`, `fold_sound`,
`checkNLI_sound`, `stdStep_sound`).

Node tags: `0` rational const, `1` coordinate, `2` add, `3` sub, `4` mul,
`5` inv, `6` sqrt, `7` literal (a whole `Jet n`, for measurement nodes whose
formula is not modelled), `8` matan (arm 1 of `dMatan`), `9` matan_arm with
`a` = arm id — only arm `1` (`= dMatan`) is wired here; arms 2–12 are G2 work
(INTERFACE.md §3) and land without touching the checker.

`stdStep` mirrors `evalStep` on the computable tags `0`–`6`; tags `7`/`8`/`9`
live in the instance (they need the box kit / literal data), exactly as in 3D
(`Wt0MatanSound.sStepM`). `checkNLI_sound` therefore takes `sStep` and its
agreement hypothesis `hstep` as parameters, as `checkNLI2_sound` does.

Public names at the frozen dimension: `NLICert6 := NLICert 6`,
`checkNLI6 := checkNLI (n := 6)`, `checkNLI6_sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.Steps

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI QI.const QI.add QI.sub QI.mul QI.inv
  dZeroI dOne dZero dTwo dInvOK dSqrtOK toQ_add toQ_sub toQ_mul toQ_dOne toQ_dZero
  toQI_roundQI toQI_add toQI_mul toQI_const toQ_const_zero)

set_option autoImplicit false

/-! ## The semantic jet bundle -/

/-- A DAG value: the real function, its second-order jet, the certificate data,
and the proof that the data is the jet's exact grid value. -/
structure SJet {n : Nat} (D : Set (Fin n → ℝ)) (c : Fin n → ℝ) (wQ : Fin n → ℚ) where
  f : (Fin n → ℝ) → ℝ
  J : HOL2JetN D c wQ f
  X : Jet n
  ok : JetEqN J X

/-- One DAG node.  `lit` carries a whole `Jet n` for tag `7`; `n0`/`n1` are the
sqrt Nat witnesses of schema G3 (0 when unused); for `op = 9`, `a` is the arm
id (1..12). -/
structure NNode (n : Nat) where
  op : Nat
  a : Nat
  b : Nat
  p0 : QR
  p1 : QR
  p2 : QR
  p3 : QR
  n0 : Nat
  n1 : Nat
  lit : Jet n

/-- A certificate: the box (`lo`/`hi`), the centre `cq`, the widths `wq`, and
the DAG in evaluation order (operand indices are absolute). -/
structure NLICert (n : Nat) where
  lo : Fin n → QR
  hi : Fin n → QR
  cq : Fin n → QR
  wq : Fin n → QR
  nodes : List (NNode n)

/-- The semantic context of a certificate: the box, the centre, the widths, and
the two Taylor-hypothesis facts that only the instance can prove. -/
structure NLCtx {n : Nat} (cert : NLICert n) where
  D : Set (Fin n → ℝ)
  c : Fin n → ℝ
  wQ : Fin n → ℚ
  hc : c ∈ D
  hcdef : c = fun k => ((cert.cq k).toQ : ℝ)
  hW : ∀ k, (cert.wq k).toQ = wQ k
  hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D
  hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)

/-- `QR.toQ` in the direct-denominator form used by the semantic leaf functions. -/
theorem qrCast (q : QR) : q.toQ = ((q.n : ℚ) / (((q.d + 1 : Nat)) : ℚ)) := by
  simp only [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  rw [Nat.cast_add, Nat.cast_one]

/-! ## Operand lookup in the reversed accumulator (generic over the entry type) -/

def nthOptG {β : Type} : List β → Nat → Option β
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthOptG xs n

def idxGetG {β : Type} (prev : List β) (i : Nat) : Option β :=
  nthOptG prev (prev.length - 1 - i)

theorem nthOptG_map {α β : Type} (f : α → β) :
    ∀ (l : List α) (k : Nat), nthOptG (l.map f) k = (nthOptG l k).map f
  | [], k => by cases k <;> rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => nthOptG_map f xs k

theorem idxGetG_map {α β : Type} (f : α → β) (l : List α) (i : Nat) :
    idxGetG (l.map f) i = (idxGetG l i).map f := by
  simp only [idxGetG, List.length_map, nthOptG_map]

/-! ## Node shape precondition (data) -/

/-- Decidable node shape: `coord` nodes need an in-range coordinate; arm nodes
need a defined arm (only arm 1 exists today). -/
def nodeOK {n : Nat} (nd : NNode n) : Bool :=
  if nd.op = 1 then decide (nd.a < n) else if nd.op = 9 then decide (nd.a = 1) else true

theorem nodeOK_coord {n : Nat} {nd : NNode n} (h : nodeOK nd = true) (hop : nd.op = 1) :
    nd.a < n := by
  simp only [nodeOK, hop, if_true] at h
  exact of_decide_eq_true h

theorem nodeOK_arm {n : Nat} {nd : NNode n} (h : nodeOK nd = true) (hop : nd.op = 9) :
    nd.a = 1 := by
  simp only [nodeOK, hop, if_true] at h
  exact of_decide_eq_true h

/-- The coordinate gradient channels agree with the `Fin n` unit vector. -/
theorem coordGrad {n : Nat} (nd : NNode n) (i : Fin n) (hi : i.val = nd.a) (m : Fin n) :
    (if m.val = nd.a then QI.const dOne else dZeroI).toQI
      = (if m = i then QInterval.const 1 else QInterval.const 0) := by
  by_cases hm : m = i
  · subst hm
    rw [if_pos hi, if_pos rfl, toQI_const, toQ_dOne]
  · have hne : ¬ (m.val = nd.a) := fun hnm => hm (Fin.ext (hnm.trans hi.symm))
    rw [if_neg hne, if_neg hm, toQ_const_zero]

/-! ## Data step and its semantic mirror -/

/-- One data step.  Tags `0`–`9` as documented in the module header. -/
noncomputable def evalStep {n : Nat} (cert : NLICert n) (prev : List (Jet n))
    (nd : NNode n) : Option (Jet n) :=
  match nd.op with
  | 0 => some (dRat nd.p0)
  | 1 =>
    if h : nd.a < n then
      some (dCoordK (cert.cq ⟨nd.a, h⟩)
        (fun m => if m.val = nd.a then QI.const dOne else dZeroI))
    else none
  | 2 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (dAdd A B)
         | _, _ => none
  | 3 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (dSub A B)
         | _, _ => none
  | 4 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (dMul cert.wq A B)
         | _, _ => none
  | 5 => match idxGetG prev nd.a with
         | some A =>
           if han : dInvOK A.v && dInvOK (dVB cert.wq A)
           then some (dInv cert.wq A) else none
         | none => none
  | 6 => match idxGetG prev nd.a with
         | some A =>
           if han : dSqrtOK A.v ⟨nd.p0, nd.p1⟩
              && dSqrtOK (dVB cert.wq A) ⟨nd.p2, nd.p3⟩
           then some (dSqrt cert.wq ⟨nd.p0, nd.p1⟩ ⟨nd.p2, nd.p3⟩ A) else none
         | none => none
  | 7 => some nd.lit
  | 8 => match idxGetG prev nd.a with
         | some A =>
           if hOK : dMatanOK cert.wq A = true then some (dMatan cert.wq A) else none
         | none => none
  | 9 => match idxGetG prev nd.a with
         | some A => if nd.b = 1 then
             (if hOK : dMatanOK cert.wq A = true then some (dMatan cert.wq A) else none)
           else none
         | none => none
  | 10 => match idxGetG prev nd.a with
          | some A =>
            if hOK : dAtanOK cert.wq A = true then some (dAtan cert.wq A) else none
          | none => none
  -- 11: wide atan (range-reduced reciprocal branch; unconditional, see
  -- `AtanN.dAtanWide` / `AtanN.atanValueWide_mem`)
  | 11 => match idxGetG prev nd.a with
          | some A => some (dAtanWide cert.wq A)
          | none => none
  -- 12: tight atan (pi/4-shift value channel on |t| in [4/5,1]; see
  -- `AtanN.dAtanT` / `AtanN.atanValueT_mem`)
  | 12 => match idxGetG prev nd.a with
          | some A => some (dAtanT cert.wq A)
          | none => none
  | _ => none

/-- The semantic mirror of `evalStep` for the computable tags `0`–`6`
(tags `7`/`8`/`9` are the instance's literal/matan cases). -/
noncomputable def stdStep {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  match nd.op with
  | 0 =>
    let q : ℚ := ((nd.p0.n : ℚ) / (((nd.p0.d + 1 : Nat)) : ℚ))
    some ⟨fun _ => (q : ℝ), gridJetN (hRatN q ctx.D ctx.c ctx.wQ ctx.hc), dRat nd.p0,
      stepRatN nd.p0 q (qrCast nd.p0) ctx.hc⟩
  | 1 =>
    if h : nd.a < n then
      let i : Fin n := ⟨nd.a, h⟩
      some ⟨fun x => x i,
        gridJetN (hCoordN i (fun k => (cert.cq k).toQ) ctx.D ctx.c ctx.hcdef ctx.hc ctx.wQ),
        dCoordK (cert.cq i) (fun m => if m.val = nd.a then QI.const dOne else dZeroI),
        stepCoordN i (fun k => (cert.cq k).toQ) (cert.cq i) rfl
          (fun m => if m.val = nd.a then QI.const dOne else dZeroI)
          (coordGrad nd i rfl) ctx.hcdef ctx.hc⟩
    else none
  | 2 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B =>
           some ⟨fun x => A.f x + B.f x,
             gridJetN (hAddN A.J B.J), dAdd A.X B.X, stepAddN A.ok B.ok⟩
         | _, _ => none
  | 3 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B =>
           some ⟨fun x => A.f x - B.f x,
             gridJetN (hSubN A.J B.J), dSub A.X B.X, stepSubN A.ok B.ok⟩
         | _, _ => none
  | 4 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B =>
           some ⟨fun x => A.f x * B.f x,
             gridJetN (hMulN A.J B.J ctx.hconv ctx.hw),
             dMul cert.wq A.X B.X,
             stepMulN A.ok B.ok ctx.hW ctx.hconv ctx.hw⟩
         | _, _ => none
  | 5 => match idxGetG prev nd.a with
         | some A =>
           if han : dInvOK A.X.v && dInvOK (dVB cert.wq A.X)
           then
             some ⟨fun x => (A.f x)⁻¹,
               gridJetN (hCompN (fun t : ℝ => t⁻¹) A.J
                 (invBoxOfN A.ok (Bool.and_eq_true_iff.mp han).1)
                 (invBoxOfBN A.ok ctx.hW (Bool.and_eq_true_iff.mp han).2)
                 ctx.hconv ctx.hw),
               dInv cert.wq A.X,
               stepInvBoxN A.ok ctx.hW ctx.hconv ctx.hw _ _
                 rfl rfl rfl rfl⟩
           else none
         | none => none
  | 6 => match idxGetG prev nd.a with
         | some A =>
           if han : dSqrtOK A.X.v ⟨nd.p0, nd.p1⟩
              && dSqrtOK (dVB cert.wq A.X) ⟨nd.p2, nd.p3⟩
           then
             some ⟨fun x => Real.sqrt (A.f x),
               gridJetN (hCompN Real.sqrt A.J
                 (sqrtBoxOfN A.ok (Bool.and_eq_true_iff.mp han).1)
                 (sqrtBoxOfBN A.ok ctx.hW (Bool.and_eq_true_iff.mp han).2)
                 ctx.hconv ctx.hw),
               dSqrt cert.wq ⟨nd.p0, nd.p1⟩ ⟨nd.p2, nd.p3⟩ A.X,
               stepSqrtBoxN A.ok ctx.hW ctx.hconv ctx.hw _ _ _ _
                 rfl rfl rfl rfl⟩
           else none
         | none => none
  | 10 => match idxGetG prev nd.a with
          | some A =>
            if hOK : dAtanOK cert.wq A.X = true
            then
              some ⟨fun x => Real.arctan (A.f x),
                gridJetN (hCompN Real.arctan A.J (atanBoxOfC A.ok (dAtanOK_v hOK))
                  (atanBoxOfB (V := dVB cert.wq A.X) (VBq_eqN A.ok ctx.hW) (dAtanOK_f hOK))
                  ctx.hconv ctx.hw),
                dAtan cert.wq A.X,
                stepAtanN A.ok ctx.hW ctx.hconv ctx.hw hOK⟩
            else none
          | none => none
  -- 11: wide atan (the wide boxes; agreement by `stepAtanNWide`)
  | 11 => match idxGetG prev nd.a with
          | some A =>
            some ⟨fun x => Real.arctan (A.f x),
              gridJetN (hCompN Real.arctan A.J (atanBoxWideOfC A.ok)
                (atanBoxWideOfB (V := dVB cert.wq A.X) (VBq_eqN A.ok ctx.hW))
                ctx.hconv ctx.hw),
              dAtanWide cert.wq A.X,
              stepAtanNWide A.ok ctx.hW ctx.hconv ctx.hw⟩
          | none => none
  -- 12: tight atan (the tag-12 boxes; agreement by `stepAtanNT`)
  | 12 => match idxGetG prev nd.a with
          | some A =>
            some ⟨fun x => Real.arctan (A.f x),
              gridJetN (hCompN Real.arctan A.J (atanBoxTOfC A.ok)
                (atanBoxTOfB (V := dVB cert.wq A.X) (VBq_eqN A.ok ctx.hW))
                ctx.hconv ctx.hw),
              dAtanT cert.wq A.X,
              stepAtanNT A.ok ctx.hW ctx.hconv ctx.hw⟩
          | none => none
  | _ => none

/-! ## The generic fold and its soundness -/

/-- Fold a step over the node list with a reversed accumulator. -/
def Fold {α : Type} {n : Nat} (step : List α → NNode n → Option α) :
    List (NNode n) → List α → Option (List α)
  | [], acc => some acc
  | nd :: ns, acc =>
    match step acc nd with
    | some x => Fold step ns (x :: acc)
    | none => none

/-- **Linear fold soundness**: whenever the data step succeeds, the semantic
step succeeds with matching data. -/
theorem fold_sound {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    (eStep : List (Jet n) → NNode n → Option (Jet n))
    (sStep : List (SJet D c wQ) → NNode n → Option (SJet D c wQ))
    (pre : NNode n → Bool)
    (hstep : ∀ (prev : List (SJet D c wQ)) (nd : NNode n) (X : Jet n), pre nd = true →
      eStep (prev.map (·.X)) nd = some X → ∃ S, sStep prev nd = some S ∧ S.X = X) :
    ∀ (nodes : List (NNode n)) (prev : List (SJet D c wQ)) (acc : List (Jet n)),
      (∀ nd ∈ nodes, pre nd = true) → acc = prev.map (·.X) →
      ∀ acc', Fold eStep nodes acc = some acc' →
      ∃ prev', Fold sStep nodes prev = some prev' ∧ prev'.map (·.X) = acc'
  | [], prev, acc, _, hacc, acc', h => by
    simp only [Fold, Option.some.injEq] at h
    exact ⟨prev, rfl, by rw [← hacc, h]⟩
  | nd :: ns, prev, acc, hshape, hacc, acc', h => by
    have hn : pre nd = true := hshape nd (by simp)
    have hns : ∀ m ∈ ns, pre m = true :=
      fun m hm => hshape m (by simp [hm])
    simp only [Fold] at h
    split at h
    · rename_i x hx
      obtain ⟨S, hS, hSX⟩ := hstep prev nd x hn (by rw [← hacc]; exact hx)
      obtain ⟨prev', hprev', hmap⟩ := fold_sound eStep sStep pre hstep ns (S :: prev) (x :: acc)
        hns (by simp only [List.map_cons]; rw [hSX, hacc]) acc' h
      refine ⟨prev', ?_, hmap⟩
      simp only [Fold, hS]
      exact hprev'
    · exact absurd h (by simp)

/-! ## The checker and its soundness -/

/-- The box endpoints are ordered on every coordinate. -/
def dBoxOK {n : Nat} (cert : NLICert n) : Bool :=
  (List.finRange n).all (fun i => (cert.lo i).le (cert.hi i))

/-- **The generic checker**: shape precondition, box well-formed, DAG
evaluates, and the root's slack (centre bound minus box-wide inflation) is
positive. -/
noncomputable def checkNLI {n : Nat} (pre : NNode n → Bool) (cert : NLICert n) : Bool :=
  cert.nodes.all pre && dBoxOK cert &&
    (match Fold (evalStep cert) cert.nodes [] with
     | some (root :: _) => dSlackOk cert.wq root
     | _ => false)

/-- The semantic root of a certified DAG (a dummy jet when the fold fails). -/
noncomputable def sRoot {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ)) :
    SJet ctx.D ctx.c ctx.wQ :=
  match Fold sStep cert.nodes [] with
  | some (r :: _) => r
  | _ => ⟨fun _ => (((0 : ℚ)) : ℝ), gridJetN (hRatN 0 ctx.D ctx.c ctx.wQ ctx.hc),
          dRat dZero, stepRatN dZero 0 (by norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, dZero]) ctx.hc⟩

/-- **`checkNLI_sound`**: a passing certificate proves the root function
positive on the whole box. -/
theorem checkNLI_sound {n : Nat} (pre : NNode n → Bool) (cert : NLICert n)
    (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      pre nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep prev nd = some S ∧ S.X = X)
    (hcheck : checkNLI pre cert = true) :
    ∀ x ∈ ctx.D, 0 < (sRoot cert ctx sStep).f x := by
  unfold checkNLI at hcheck
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hcheck
  obtain ⟨⟨hshape, _hbox⟩, hterm⟩ := hcheck
  have hshape' : ∀ nd ∈ cert.nodes, pre nd = true := List.all_eq_true.mp hshape
  generalize hroot : Fold (evalStep cert) cert.nodes [] = r at hterm
  cases r with
  | none => simp at hterm
  | some acc =>
    cases acc with
    | nil => simp at hterm
    | cons root rest =>
      simp only [] at hterm
      obtain ⟨prev', hprev', hmap⟩ :=
        fold_sound (evalStep cert) sStep pre hstep cert.nodes [] [] hshape' rfl (root :: rest) hroot
      cases prev' with
      | nil => simp at hmap
      | cons r rs =>
        have hmap' : r.X = root ∧ List.map (fun x => x.X) rs = rest := by
          simpa only [List.map_cons, List.cons.injEq] using hmap
        have hr : r.X = root := hmap'.1
        have hsl : 0 < slackN r.J :=
          slack_of_checkN r.ok ctx.hW (by rw [hr]; exact hterm)
        have hpos : ∀ x ∈ ctx.D, 0 < r.f x := pos_of_slackN r.J ctx.hconv ctx.hw hsl
        intro x hx
        simpa only [sRoot, hprev'] using hpos x hx

/-! ## Per-op soundness of `stdStep` -/

/-- `stdStep` mirrors `evalStep` on every computable tag (`0`–`6`). -/
theorem stdStep_sound {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      nodeOK nd = true → nd.op ≤ 6 → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, stdStep cert ctx prev nd = some S ∧ S.X = X
  | _, ⟨0, a, b, p0, p1, p2, p3, n0, n1, lit⟩, X, _, _, h => by
    simp only [evalStep, Option.some.injEq] at h
    exact ⟨⟨_, _, _, _⟩, by simp only [stdStep]; rfl, h⟩
  | prev, ⟨1, a, b, p0, p1, p2, p3, n0, n1, lit⟩, X, hok, _, h => by
    have ha : a < n := nodeOK_coord hok rfl
    simp only [evalStep, dif_pos ha, Option.some.injEq] at h
    exact ⟨⟨_, _, _, _⟩, by simp only [stdStep, dif_pos ha]; rfl, h⟩
  | prev, ⟨2, a, b, p0, p1, p2, p3, n0, n1, lit⟩, X, _, _, h => by
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev b
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
      simp only [evalStep, hA''] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        have hB'' : idxGetG (prev.map (fun S => S.X)) b = none := by rw [hB', hB]; rfl
        simp only [evalStep, hA'', hB''] at h; exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.X)) b = some B.X := by rw [hB', hB]; rfl
        simp only [evalStep, hA'', hB'', Option.some.injEq] at h
        exact ⟨⟨_, _, _, _⟩, by simp only [stdStep, hA, hB]; rfl, h⟩
  | prev, ⟨3, a, b, p0, p1, p2, p3, n0, n1, lit⟩, X, _, _, h => by
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev b
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
      simp only [evalStep, hA''] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        have hB'' : idxGetG (prev.map (fun S => S.X)) b = none := by rw [hB', hB]; rfl
        simp only [evalStep, hA'', hB''] at h; exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.X)) b = some B.X := by rw [hB', hB]; rfl
        simp only [evalStep, hA'', hB'', Option.some.injEq] at h
        exact ⟨⟨_, _, _, _⟩, by simp only [stdStep, hA, hB]; rfl, h⟩
  | prev, ⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩, X, _, _, h => by
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev b
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
      simp only [evalStep, hA''] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        have hB'' : idxGetG (prev.map (fun S => S.X)) b = none := by rw [hB', hB]; rfl
        simp only [evalStep, hA'', hB''] at h; exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.X)) b = some B.X := by rw [hB', hB]; rfl
        simp only [evalStep, hA'', hB'', Option.some.injEq] at h
        exact ⟨⟨_, _, _, _⟩, by simp only [stdStep, hA, hB]; rfl, h⟩
  | prev, ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩, X, _, _, h => by
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
      simp only [evalStep, hA''] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
      by_cases han : dInvOK A.X.v && dInvOK (dVB cert.wq A.X)
      · simp only [evalStep, hA'', dif_pos han, Option.some.injEq] at h
        exact ⟨⟨_, _, _, _⟩, by simp only [stdStep, hA, dif_pos han]; rfl, h⟩
      · simp only [evalStep, hA'', dif_neg han] at h
        exact absurd h (by simp)
  | prev, ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩, X, _, _, h => by
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
      simp only [evalStep, hA''] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
      by_cases han : dSqrtOK A.X.v ⟨p0, p1⟩
          && dSqrtOK (dVB cert.wq A.X) ⟨p2, p3⟩
      · simp only [evalStep, hA'', dif_pos han, Option.some.injEq] at h
        exact ⟨⟨_, _, _, _⟩, by simp only [stdStep, hA, dif_pos han]; rfl, h⟩
      · simp only [evalStep, hA'', dif_neg han] at h
        exact absurd h (by simp)
  | _, ⟨k + 7, a, b, p0, p1, p2, p3, n0, n1, lit⟩, X, _, hop, h => by
    have hk : k + 7 ≤ 6 := hop
    exact absurd hk (by omega)

/-- `stdStep` mirrors `evalStep` on the computable tags `0`–`6` **and** tag
`10` (`atan`), the disjunctive form of `stdStep_sound` used by certificates that
carry `atan` nodes. -/
theorem stdStep_sound_atan {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      nodeOK nd = true → (nd.op ≤ 6 ∨ nd.op = 10) →
      evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, stdStep cert ctx prev nd = some S ∧ S.X = X
  | prev, nd, X, hok, hop, h => by
    by_cases h10 : nd.op = 10
    · cases nd with
      | mk op a b p0 p1 p2 p3 n0 n1 lit =>
        simp only at h10
        subst h10
        have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
        cases hA : idxGetG prev a with
        | none =>
          have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
          simp only [evalStep, hA''] at h
          exact absurd h (by simp)
        | some A =>
          have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
          by_cases hOK : dAtanOK cert.wq A.X = true
          · simp only [evalStep, hA'', dif_pos hOK, Option.some.injEq] at h
            have hstd : stdStep cert ctx prev ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩
                = some ⟨fun x => Real.arctan (A.f x),
                    gridJetN (hCompN Real.arctan A.J (atanBoxOfC A.ok (dAtanOK_v hOK))
                      (atanBoxOfB (V := dVB cert.wq A.X) (VBq_eqN A.ok ctx.hW) (dAtanOK_f hOK))
                      ctx.hconv ctx.hw),
                    dAtan cert.wq A.X,
                    stepAtanN A.ok ctx.hW ctx.hconv ctx.hw hOK⟩ := by
              simp only [stdStep, hA, dif_pos hOK]
            exact ⟨_, hstd, h⟩
          · simp only [evalStep, hA'', dif_neg hOK] at h
            exact absurd h (by simp)
    · have hop6 : nd.op ≤ 6 := by
        rcases hop with h6 | h10'
        · exact h6
        · exact absurd h10' h10
      exact stdStep_sound cert ctx prev nd X hok hop6 h

/-- `stdStep` mirrors `evalStep` on the computable tags `0`–`6`, tag `10`
(`atan`) **and** tag `11` (`atan` wide, range-reduced reciprocal branch) —
the disjunctive form used by certificates that carry wide `atan` nodes
(lane `atann-wide-w1`; `stdStep_sound_atan` is kept verbatim). -/
theorem stdStep_sound_atanW {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      nodeOK nd = true → (nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11) →
      evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, stdStep cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hok hop h
  by_cases h11 : nd.op = 11
  · cases nd with
    | mk op a b p0 p1 p2 p3 n0 n1 lit =>
      simp only at h11
      subst h11
      have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
      cases hA : idxGetG prev a with
      | none =>
        have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
        simp only [evalStep, hA''] at h
        exact absurd h (by simp)
      | some A =>
        have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
        simp only [evalStep, hA'', Option.some.injEq] at h
        have hstd : stdStep cert ctx prev ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            = some ⟨fun x => Real.arctan (A.f x),
                gridJetN (hCompN Real.arctan A.J (atanBoxWideOfC A.ok)
                  (atanBoxWideOfB (V := dVB cert.wq A.X) (VBq_eqN A.ok ctx.hW))
                  ctx.hconv ctx.hw),
                dAtanWide cert.wq A.X,
                stepAtanNWide A.ok ctx.hW ctx.hconv ctx.hw⟩ := by
          simp only [stdStep, hA]
        exact ⟨_, hstd, h⟩
  · rcases hop with h6 | h10' | h11'
    · exact stdStep_sound cert ctx prev nd X hok h6 h
    · exact stdStep_sound_atan cert ctx prev nd X hok (Or.inr h10') h
    · exact absurd h11' h11

/-- `stdStep` mirrors `evalStep` on the computable tags `0`–`6`, tag `10`,
tag `11` and tag `12` (tight `atan`); extends `stdStep_sound_atanW` by the
tag-12 branch (lane `t11-5546-atan-bracket-w1`). -/
theorem stdStep_sound_atanW12 {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      nodeOK nd = true → (nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 ∨ nd.op = 12) →
      evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, stdStep cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hok hop h
  by_cases h12 : nd.op = 12
  · cases nd with
    | mk op a b p0 p1 p2 p3 n0 n1 lit =>
      simp only at h12
      subst h12
      have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
      cases hA : idxGetG prev a with
      | none =>
        have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
        simp only [evalStep, hA''] at h
        exact absurd h (by simp)
      | some A =>
        have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
        simp only [evalStep, hA'', Option.some.injEq] at h
        have hstd : stdStep cert ctx prev ⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            = some ⟨fun x => Real.arctan (A.f x),
                gridJetN (hCompN Real.arctan A.J (atanBoxTOfC A.ok)
                  (atanBoxTOfB (V := dVB cert.wq A.X) (VBq_eqN A.ok ctx.hW))
                  ctx.hconv ctx.hw),
                dAtanT cert.wq A.X,
                stepAtanNT A.ok ctx.hW ctx.hconv ctx.hw⟩ := by
          simp only [stdStep, hA]
        exact ⟨_, hstd, h⟩
  · have hop3 : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 := by
      rcases hop with h6 | h10 | h11 | h12'
      · exact Or.inl h6
      · exact Or.inr (Or.inl h10)
      · exact Or.inr (Or.inr h11)
      · exact absurd h12' h12
    exact stdStep_sound_atanW cert ctx prev nd X hok hop3 h

/-! ## Public names at the frozen dimension -/

/-- The 6D certificate type (28 channels). -/
abbrev NLICert6 := NLICert 6

/-- **The 6D checker.** -/
noncomputable def checkNLI6 (pre : NNode 6 → Bool) (cert : NLICert6) : Bool :=
  checkNLI pre cert

/-- **`checkNLI6_sound`**: a passing 6D certificate proves the root function
positive on the whole 6D box. -/
theorem checkNLI6_sound (pre : NNode 6 → Bool) (cert : NLICert6) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode 6 → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) (X : Jet 6),
      pre nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep prev nd = some S ∧ S.X = X)
    (hcheck : checkNLI6 pre cert = true) :
    ∀ x ∈ ctx.D, 0 < (sRoot cert ctx sStep).f x :=
  checkNLI_sound pre cert ctx sStep hstep hcheck

#print axioms fold_sound
#print axioms checkNLI_sound
#print axioms checkNLI6_sound
#print axioms stdStep_sound

end NLI6
end Kepler.Text.TaylorSecond
