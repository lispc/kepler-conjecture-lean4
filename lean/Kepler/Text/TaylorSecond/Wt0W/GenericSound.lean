/-
Generic NLI checker soundness (`checkNLI_sound`), lane `wt0-generic-sound-w1`.

One inductive invariant over the data fold `evalAll`, instead of one `JetEq`
per DAG node:

* `SJet` bundles a real function `f`, its `HOL2Jet`, the certificate data `X`
  and the proof `JetEq J X` that the data is the jet's exact grid value;
* `evalStep2` is the data step (tags `0 cst, 1 coord, 2 add, 3 sub, 4 mul,
  5 inv, 6 sqrt, 7 literal`), with the unary side-condition tests inside;
* `stdStep` is its semantic mirror (per-op proof: `stepRat`, `stepCoordK`,
  `stepAdd`, `stepSub`, `stepMul`, `stepInvBox`, `stepSqrtBox`);
* `Fold` is the generic fold; `fold_sound` is linear list induction;
* `checkNLI2_sound` extracts the root's `JetEq` + slack and closes with
  `pos_of_slack`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Wt0W.Wt0JetKit
import Kepler.Text.TaylorSecond.Wt0W.Wt0MatanData

namespace Kepler.Text.TaylorSecond
namespace NLI2

open Kepler.Text
open HOL2
open Wt0Jet

set_option autoImplicit false

/-! ## The semantic jet bundle -/

/-- A DAG value: the real function, its second-order jet, the certificate data,
and the proof that the data is the jet's exact grid value. -/
structure SJet (D : Set (Fin 3 → ℝ)) (c : Fin 3 → ℝ) (wQ : Fin 3 → ℚ) where
  f : (Fin 3 → ℝ) → ℝ
  J : HOL2Jet D c wQ f
  X : JetD
  ok : JetEq J X

/-- A v2 DAG node: like `Wt0Jet.NNode2` plus a full literal jet for tag `7`. -/
structure NNode2 where
  op : Nat
  a : Nat
  b : Nat
  p0 : QR
  p1 : QR
  p2 : QR
  p3 : QR
  lit : JetD

/-- A v2 certificate. -/
structure NLICert2 where
  lo : Fin 3 → QR
  hi : Fin 3 → QR
  cq : Fin 3 → QR
  wq : Fin 3 → QR
  nodes : List NNode2

/-- Box well-formedness (as `Wt0Jet.dBoxOK`). -/
def dBoxOK2 (cert : NLICert2) : Bool :=
  (cert.lo 0).le (cert.hi 0) && (cert.lo 1).le (cert.hi 1) && (cert.lo 2).le (cert.hi 2)

/-- The semantic context of a certificate: the box, the centre, the widths, and
the two Taylor-hypothesis facts (`hconv`/`hw`) that only the instance can prove. -/
structure NLCtx (cert : NLICert2) where
  D : Set (Fin 3 → ℝ)
  c : Fin 3 → ℝ
  wQ : Fin 3 → ℚ
  hc : c ∈ D
  hcdef : c = fun k => ((cert.cq k).toQ : ℝ)
  hW0 : (cert.wq 0).toQ = wQ 0
  hW1 : (cert.wq 1).toQ = wQ 1
  hW2 : (cert.wq 2).toQ = wQ 2
  hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D
  hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)

/-- `QR.toQ` in the direct-denominator form used by the semantic leaf functions. -/
theorem qrCast (q : QR) : q.toQ = ((q.n : ℚ) / (((q.d + 1 : Nat)) : ℚ)) := by
  simp only [QR.toQ]
  rw [Nat.cast_add, Nat.cast_one]

/-- Operand lookup in the reversed accumulator (generic over the entry type). -/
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

/-- Decidable node shape: `coord` nodes need an in-range coordinate. -/
def nodeOK (n : NNode2) : Bool :=
  if n.op = 1 then decide (n.a < 3) else true

theorem nodeOK_coord {n : NNode2} (h : nodeOK n = true) (hop : n.op = 1) : n.a < 3 := by
  simp only [nodeOK, hop, if_true] at h
  exact of_decide_eq_true h

/-- The coordinate gradient channels, checked against the `Fin 3` index. -/
theorem coordGrad (n : NNode2) (i : Fin 3) (hi : i.val = n.a) (m : Fin 3) :
    (if n.a = m.val then QI.const dOne else dZeroI).toQI
      = (if m = i then QInterval.const 1 else QInterval.const 0) := by
  by_cases hm : m = i
  · subst hm
    rw [if_pos hi.symm, if_pos rfl, toQI_const, toQ_dOne]
  · have hne : ¬ (n.a = m.val) := fun hnm => hm (Fin.ext (by rw [hi]; exact hnm.symm))
    rw [if_neg hne, if_neg hm, toQ_const_zero]

/-! ## Data step and its semantic mirror -/

/-- One data step.  Tags: `0 cst, 1 coord, 2 add, 3 sub, 4 mul, 5 inv, 6 sqrt,
7 literal` (a `dCst` with the interval stored in `p0`/`p1`), `8 matan` (the
four endpoint brackets recomputed from the child's data by `dMatan`). -/
noncomputable def evalStep2 (cert : NLICert2) (prev : List JetD) (n : NNode2) : Option JetD :=
  match n.op with
  | 0 => some (dRat n.p0)
  | 1 =>
    if h : n.a < 3 then
      some (dCoordK (cert.cq ⟨n.a, h⟩)
        (if n.a = 0 then QI.const dOne else dZeroI)
        (if n.a = 1 then QI.const dOne else dZeroI)
        (if n.a = 2 then QI.const dOne else dZeroI))
    else none
  | 2 => match idxGetG prev n.a, idxGetG prev n.b with
         | some A, some B => some (dAdd A B)
         | _, _ => none
  | 3 => match idxGetG prev n.a, idxGetG prev n.b with
         | some A, some B => some (dSub A B)
         | _, _ => none
  | 4 => match idxGetG prev n.a, idxGetG prev n.b with
         | some A, some B => some (dMul (cert.wq 0) (cert.wq 1) (cert.wq 2) A B)
         | _, _ => none
  | 5 => match idxGetG prev n.a with
         | some A =>
           if han : dInvOK A.v && dInvOK (dVB (cert.wq 0) (cert.wq 1) (cert.wq 2) A)
           then some (dInv (cert.wq 0) (cert.wq 1) (cert.wq 2) A) else none
         | none => none
  | 6 => match idxGetG prev n.a with
         | some A =>
           if han : dSqrtOK A.v ⟨n.p0, n.p1⟩
              && dSqrtOK (dVB (cert.wq 0) (cert.wq 1) (cert.wq 2) A) ⟨n.p2, n.p3⟩
           then some (dSqrt (cert.wq 0) (cert.wq 1) (cert.wq 2)
             ⟨n.p0, n.p1⟩ ⟨n.p2, n.p3⟩ A) else none
         | none => none
  | 7 => some n.lit
  | 8 => match idxGetG prev n.a with
         | some A =>
           if hOK : dMatanOK (cert.wq 0) (cert.wq 1) (cert.wq 2) A
           then some (dMatan (cert.wq 0) (cert.wq 1) (cert.wq 2) A n.p1 n.p2) else none
         | none => none
  | _ => none

/-- The semantic mirror of `evalStep2` for the computable tags `0`–`6`
(tag `7` is the instance's literal case and tag `8` the instance's `matan`
case — both live in the instance because they need the box kit; see
`Wt0MatanSound.sStepM`/`stepMatan_sound` for tag `8`). -/
noncomputable def stdStep (cert : NLICert2) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (n : NNode2) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  match n.op with
  | 0 =>
    let q : ℚ := ((n.p0.n : ℚ) / (((n.p0.d + 1 : Nat)) : ℚ))
    some ⟨fun _ => (q : ℝ), gridJetK (hRat q ctx.D ctx.c ctx.wQ ctx.hc), dRat n.p0,
      stepRat n.p0 q (qrCast n.p0) ctx.hc⟩
  | 1 =>
    if h : n.a < 3 then
      let i : Fin 3 := ⟨n.a, h⟩
      some ⟨fun x => x i,
        gridJetK (hCoord i (fun k => (cert.cq k).toQ) ctx.D ctx.hcdef ctx.hc),
        dCoordK (cert.cq i)
          (if n.a = 0 then QI.const dOne else dZeroI)
          (if n.a = 1 then QI.const dOne else dZeroI)
          (if n.a = 2 then QI.const dOne else dZeroI),
        stepCoordK i (fun k => (cert.cq k).toQ) (cert.cq i) rfl
          (if n.a = 0 then QI.const dOne else dZeroI)
          (if n.a = 1 then QI.const dOne else dZeroI)
          (if n.a = 2 then QI.const dOne else dZeroI)
          (coordGrad n i rfl 0) (coordGrad n i rfl 1) (coordGrad n i rfl 2)
          ctx.hcdef ctx.hc⟩
    else none
  | 2 => match idxGetG prev n.a, idxGetG prev n.b with
         | some A, some B =>
           some ⟨fun x => A.f x + B.f x,
             gridJetK (hAdd A.J B.J), dAdd A.X B.X, stepAdd A.ok B.ok⟩
         | _, _ => none
  | 3 => match idxGetG prev n.a, idxGetG prev n.b with
         | some A, some B =>
           some ⟨fun x => A.f x - B.f x,
             gridJetK (hSub A.J B.J), dSub A.X B.X, stepSub A.ok B.ok⟩
         | _, _ => none
  | 4 => match idxGetG prev n.a, idxGetG prev n.b with
         | some A, some B =>
           some ⟨fun x => A.f x * B.f x,
             gridJetK (hMul A.J B.J ctx.hconv ctx.hw),
             dMul (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X B.X,
             stepMul A.ok B.ok ctx.hW0 ctx.hW1 ctx.hW2 ctx.hconv ctx.hw⟩
         | _, _ => none
  | 5 => match idxGetG prev n.a with
         | some A =>
           if han : dInvOK A.X.v && dInvOK (dVB (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X)
           then
             some ⟨fun x => (A.f x)⁻¹,
               gridJetK (hComp (fun t : ℝ => t⁻¹) A.J
                 (invBoxOf A.ok (Bool.and_eq_true_iff.mp han).1)
                 (invBoxOfB A.ok ctx.hW0 ctx.hW1 ctx.hW2 (Bool.and_eq_true_iff.mp han).2)
                 ctx.hconv ctx.hw),
               dInv (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X,
               stepInvBox A.ok ctx.hW0 ctx.hW1 ctx.hW2 ctx.hconv ctx.hw
                 _ _ rfl rfl rfl rfl⟩
           else none
         | none => none
  | 6 => match idxGetG prev n.a with
         | some A =>
           if han : dSqrtOK A.X.v ⟨n.p0, n.p1⟩
              && dSqrtOK (dVB (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X) ⟨n.p2, n.p3⟩
           then
             some ⟨fun x => Real.sqrt (A.f x),
               gridJetK (hComp Real.sqrt A.J
                 (sqrtBoxOf A.ok (Bool.and_eq_true_iff.mp han).1)
                 (sqrtBoxOfB A.ok ctx.hW0 ctx.hW1 ctx.hW2 (Bool.and_eq_true_iff.mp han).2)
                 ctx.hconv ctx.hw),
               dSqrt (cert.wq 0) (cert.wq 1) (cert.wq 2)
                 ⟨n.p0, n.p1⟩ ⟨n.p2, n.p3⟩ A.X,
               stepSqrtBox A.ok ctx.hW0 ctx.hW1 ctx.hW2 ctx.hconv ctx.hw
                 ⟨n.p0, n.p1⟩ ⟨n.p2, n.p3⟩ _ _ rfl rfl rfl rfl⟩
           else none
         | none => none
  | _ => none

/-! ## The generic fold and its soundness -/

/-- Fold a step over the node list with a reversed accumulator. -/
def Fold {α : Type} (step : List α → NNode2 → Option α) : List NNode2 → List α → Option (List α)
  | [], acc => some acc
  | n :: ns, acc =>
    match step acc n with
    | some x => Fold step ns (x :: acc)
    | none => none

/-- **Linear fold soundness**: whenever the data step succeeds, the semantic
step succeeds with matching data. -/
theorem fold_sound {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    (eStep : List JetD → NNode2 → Option JetD)
    (sStep : List (SJet D c wQ) → NNode2 → Option (SJet D c wQ))
    (pre : NNode2 → Bool)
    (hstep : ∀ (prev : List (SJet D c wQ)) (n : NNode2) (X : JetD), pre n = true →
      eStep (prev.map (·.X)) n = some X → ∃ S, sStep prev n = some S ∧ S.X = X) :
    ∀ (nodes : List NNode2) (prev : List (SJet D c wQ)) (acc : List JetD),
      (∀ n ∈ nodes, pre n = true) → acc = prev.map (·.X) →
      ∀ acc', Fold eStep nodes acc = some acc' →
      ∃ prev', Fold sStep nodes prev = some prev' ∧ prev'.map (·.X) = acc'
  | [], prev, acc, _, hacc, acc', h => by
    simp only [Fold, Option.some.injEq] at h
    exact ⟨prev, rfl, by rw [← hacc, h]⟩
  | n :: ns, prev, acc, hshape, hacc, acc', h => by
    have hn : pre n = true := hshape n (by simp)
    have hns : ∀ m ∈ ns, pre m = true :=
      fun m hm => hshape m (by simp [hm])
    simp only [Fold] at h
    split at h
    · rename_i x hx
      obtain ⟨S, hS, hSX⟩ := hstep prev n x hn (by rw [← hacc]; exact hx)
      obtain ⟨prev', hprev', hmap⟩ := fold_sound eStep sStep pre hstep ns (S :: prev) (x :: acc)
        hns (by simp only [List.map_cons]; rw [hSX, hacc]) acc' h
      refine ⟨prev', ?_, hmap⟩
      simp only [Fold, hS]
      exact hprev'
    · exact absurd h (by simp)

/-! ## The checker v2 and its soundness -/

/-- **The generic checker (v2)**: shape precondition, box well-formed, DAG
evaluates, root slack positive. -/
noncomputable def checkNLI2 (pre : NNode2 → Bool) (cert : NLICert2) : Bool :=
  cert.nodes.all pre && dBoxOK2 cert &&
    (match Fold (evalStep2 cert) cert.nodes [] with
     | some (root :: _) => dSlackOk (cert.wq 0) (cert.wq 1) (cert.wq 2) root
     | _ => false)

/-- The semantic root of a certified DAG (a dummy jet when the fold fails). -/
noncomputable def sRoot (cert : NLICert2) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode2 → Option (SJet ctx.D ctx.c ctx.wQ)) :
    SJet ctx.D ctx.c ctx.wQ :=
  match Fold sStep cert.nodes [] with
  | some (r :: _) => r
  | _ => ⟨fun _ => (((0 : ℚ)) : ℝ), gridJetK (hRat 0 ctx.D ctx.c ctx.wQ ctx.hc),
          dRat dZero, stepRat dZero 0 (by norm_num [QR.toQ, dZero]) ctx.hc⟩

/-- **`checkNLI_sound`**: a passing v2 certificate proves the root function
positive on the whole box. -/
theorem checkNLI2_sound (pre : NNode2 → Bool) (cert : NLICert2) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode2 → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (n : NNode2) (X : JetD),
      pre n = true → evalStep2 cert (prev.map (·.X)) n = some X →
      ∃ S, sStep prev n = some S ∧ S.X = X)
    (hcheck : checkNLI2 pre cert = true) :
    ∀ x ∈ ctx.D, 0 < (sRoot cert ctx sStep).f x := by
  unfold checkNLI2 at hcheck
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hcheck
  obtain ⟨⟨hshape, _hbox⟩, hterm⟩ := hcheck
  have hshape' : ∀ n ∈ cert.nodes, pre n = true := List.all_eq_true.mp hshape
  generalize hroot : Fold (evalStep2 cert) cert.nodes [] = r at hterm
  cases r with
  | none => simp at hterm
  | some acc =>
    cases acc with
    | nil => simp at hterm
    | cons root rest =>
      simp only [] at hterm
      obtain ⟨prev', hprev', hmap⟩ :=
        fold_sound (evalStep2 cert) sStep pre hstep cert.nodes [] [] hshape' rfl (root :: rest) hroot
      cases prev' with
      | nil => simp at hmap
      | cons r rs =>
        have hmap' : r.X = root ∧ List.map (fun x => x.X) rs = rest := by
          simpa only [List.map_cons, List.cons.injEq] using hmap
        have hr : r.X = root := hmap'.1
        have hsl : 0 < HOL2.slack r.J :=
          slack_of_check r.ok ctx.hW0 ctx.hW1 ctx.hW2 (by rw [hr]; exact hterm)
        have hpos : ∀ x ∈ ctx.D, 0 < r.f x := pos_of_slack r.J ctx.hconv ctx.hw hsl
        intro x hx
        simpa only [sRoot, hprev'] using hpos x hx

/-! ## Per-op soundness of `stdStep` -/

/-- `stdStep` mirrors `evalStep2` on every computable tag (`0`–`6`). -/
theorem stdStep_sound (cert : NLICert2) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (n : NNode2) (X : JetD),
      nodeOK n = true → n.op ≤ 6 → evalStep2 cert (prev.map (·.X)) n = some X →
      ∃ S, stdStep cert ctx prev n = some S ∧ S.X = X
  | _, ⟨0, a, b, p0, p1, p2, p3, lit⟩, X, _, _, h => by
    simp only [evalStep2, Option.some.injEq] at h
    exact ⟨⟨_, _, _, _⟩, by simp only [stdStep]; rfl, h⟩
  | prev, ⟨1, a, b, p0, p1, p2, p3, lit⟩, X, hok, _, h => by
    have ha : a < 3 := nodeOK_coord hok rfl
    simp only [evalStep2, dif_pos ha, Option.some.injEq] at h
    exact ⟨⟨_, _, _, _⟩, by simp only [stdStep, dif_pos ha]; rfl, h⟩
  | prev, ⟨2, a, b, p0, p1, p2, p3, lit⟩, X, _, _, h => by
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev b
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
      simp only [evalStep2, hA''] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        have hB'' : idxGetG (prev.map (fun S => S.X)) b = none := by rw [hB', hB]; rfl
        simp only [evalStep2, hA'', hB''] at h; exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.X)) b = some B.X := by rw [hB', hB]; rfl
        simp only [evalStep2, hA'', hB'', Option.some.injEq] at h
        exact ⟨⟨_, _, _, _⟩, by simp only [stdStep, hA, hB]; rfl, h⟩
  | prev, ⟨3, a, b, p0, p1, p2, p3, lit⟩, X, _, _, h => by
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev b
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
      simp only [evalStep2, hA''] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        have hB'' : idxGetG (prev.map (fun S => S.X)) b = none := by rw [hB', hB]; rfl
        simp only [evalStep2, hA'', hB''] at h; exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.X)) b = some B.X := by rw [hB', hB]; rfl
        simp only [evalStep2, hA'', hB'', Option.some.injEq] at h
        exact ⟨⟨_, _, _, _⟩, by simp only [stdStep, hA, hB]; rfl, h⟩
  | prev, ⟨4, a, b, p0, p1, p2, p3, lit⟩, X, _, _, h => by
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev b
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
      simp only [evalStep2, hA''] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        have hB'' : idxGetG (prev.map (fun S => S.X)) b = none := by rw [hB', hB]; rfl
        simp only [evalStep2, hA'', hB''] at h; exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.X)) b = some B.X := by rw [hB', hB]; rfl
        simp only [evalStep2, hA'', hB'', Option.some.injEq] at h
        exact ⟨⟨_, _, _, _⟩, by simp only [stdStep, hA, hB]; rfl, h⟩
  | prev, ⟨5, a, b, p0, p1, p2, p3, lit⟩, X, _, _, h => by
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
      simp only [evalStep2, hA''] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
      by_cases han : dInvOK A.X.v && dInvOK (dVB (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X)
      · simp only [evalStep2, hA'', dif_pos han, Option.some.injEq] at h
        exact ⟨⟨_, _, _, _⟩, by simp only [stdStep, hA, dif_pos han]; rfl, h⟩
      · simp only [evalStep2, hA'', dif_neg han] at h
        exact absurd h (by simp)
  | prev, ⟨6, a, b, p0, p1, p2, p3, lit⟩, X, _, _, h => by
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev a
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = none := by rw [hA', hA]; rfl
      simp only [evalStep2, hA''] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.X)) a = some A.X := by rw [hA', hA]; rfl
      by_cases han : dSqrtOK A.X.v ⟨p0, p1⟩
          && dSqrtOK (dVB (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X) ⟨p2, p3⟩
      · simp only [evalStep2, hA'', dif_pos han, Option.some.injEq] at h
        exact ⟨⟨_, _, _, _⟩, by simp only [stdStep, hA, dif_pos han]; rfl, h⟩
      · simp only [evalStep2, hA'', dif_neg han] at h
        exact absurd h (by simp)
  | _, ⟨k + 7, a, b, p0, p1, p2, p3, lit⟩, X, _, hop, h => by
    have hk : k + 7 ≤ 6 := hop
    exact absurd hk (by omega)

end NLI2
end Kepler.Text.TaylorSecond
