/-
Positional (literal-index) function-level fold kit for the 6D NLI checker,
lane `c549-a4-align-w1` (2026-11-30).

This is the `Fin 6` counterpart of `Wt0W/AlignKit2.lean` + `Wt0W/AlignKit.lean`
(2D templates).  `checkNLI6_sound` concludes `0 < (sRoot ...).f x` about the
*semantic* fold's function; the C549 A4-align needs
`(sRoot c549Cert ctxC sStepC).f = F549`.

`idxGetG` (`prev.length - 1 - i`) is non-tail at literal accumulators, so a
93-node `Fold` over `SJet`s whnf's to 83 nodes and hits the default
`maxRecDepth = 1000`.  The positional fold below replaces the index by a
literal `pos` looked up with the tail-recursive `nthOptG` (exactly as the 2D
`AlignKit2`):

* `idxAt prev pos = nthOptG prev pos`;
* `PNode6` pairs a node with its two operand positions `pa`/`pb`;
* `opIdx` is the first-operand index of a node (tag `7` literals use their
  child `a - 1`);
* `FoldP` is the positional fold with `FoldP_cons`/`FoldP_step`;
* `fStepStd` mirrors `stdStep`'s `.f` output on tags `0`-`6` and `10` (the
  data-only `inv`/`sqrt`/`atan` side conditions are dropped: they only decide
  `none`-ness); `stdStep_f` proves the mirror agrees with `stdStep` on every
  success;
* `fStepPStd` is the positional mirror of `fStepStd`; `fStepPStd_eq_fStepStd`
  shows the two agree under the literal positions;
* `fStepPStd_f` combines them;
* `fold_map_fP` lifts `.f`-agreement through the fold;
* `sRoot_f_eqP` reads the fold's head function off the positional fold.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.C549.C549NLI1125

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549Align

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet

set_option autoImplicit false

/-! ## Operand lookup by a literal position in the reversed accumulator -/

/-- Operand lookup by a literal position in the reversed accumulator. -/
def idxAt {β : Type} (prev : List β) (pos : Nat) : Option β := nthOptG prev pos

theorem idxAt_map {α β : Type} (f : α → β) (l : List α) (pos : Nat) :
    idxAt (l.map f) pos = (idxAt l pos).map f :=
  nthOptG_map f l pos

theorem idxAt_eq_idxGetG {β : Type} (prev : List β) (i pos : Nat)
    (h : prev.length - 1 - i = pos) : idxAt prev pos = idxGetG prev i := by
  simp only [idxAt, idxGetG, h]

/-- A DAG node together with its two operand positions, pre-computed as
literals. -/
structure PNode6 where
  src : NNode 6
  pa : Nat
  pb : Nat

/-- The first-operand index of a node: `coord`/binary/unary ops use `a`, the
tag-`7` literal nodes use their child `a - 1`. -/
def opIdx (n : NNode 6) : Nat := if n.op = 7 then n.a - 1 else n.a

/-- The positions of `k` are consistent with the node indices, starting at
value index `k`. -/
def posOk (k : Nat) : List PNode6 → Prop
  | [] => True
  | pn :: rest =>
    pn.pa = k - 1 - opIdx pn.src ∧ pn.pb = k - 1 - pn.src.b ∧ posOk (k + 1) rest

/-- Boolean form of `posOk`, decidable by kernel evaluation. -/
def posOkB (k : Nat) : List PNode6 → Bool
  | [] => true
  | pn :: rest =>
    (pn.pa == k - 1 - opIdx pn.src) && (pn.pb == k - 1 - pn.src.b) && posOkB (k + 1) rest

theorem posOk_of_posOkB (k : Nat) :
    ∀ (l : List PNode6), posOkB k l = true → posOk k l
  | [], _ => trivial
  | pn :: rest, h => by
    simp only [posOkB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hpa, hpb⟩, hrest⟩ := h
    exact ⟨hpa, hpb, posOk_of_posOkB (k + 1) rest hrest⟩

/-- The positional fold. -/
def FoldP {α : Type} (step : List α → PNode6 → Option α) :
    List PNode6 → List α → Option (List α)
  | [], acc => some acc
  | n :: ns, acc =>
    match step acc n with
    | some x => FoldP step ns (x :: acc)
    | none => none

theorem FoldP_match {α : Type} (step : List α → PNode6 → Option α) (pn : PNode6)
    (rest : List PNode6) (a : List α) :
    FoldP step (pn :: rest) a
      = (match step a pn with
         | some x => FoldP step rest (x :: a)
         | none => none) := rfl

theorem FoldP_cons {α : Type} (step : List α → PNode6 → Option α) (pn : PNode6)
    (rest : List PNode6) (a : List α) :
    FoldP step (pn :: rest) a = (step a pn).bind (fun x => FoldP step rest (x :: a)) := by
  rw [FoldP_match]
  cases h : step a pn <;> rfl

theorem FoldP_step {α : Type} (step : List α → PNode6 → Option α) (pn : PNode6)
    (rest : List PNode6) (acc : List α) (x : α) (h : step acc pn = some x) :
    FoldP step (pn :: rest) acc = FoldP step rest (x :: acc) := by
  rw [FoldP_cons, h]
  rfl

/-- The function-level mirror of `stdStep` (tags `0`-`6` and tag `10`
(`atan`)).  The data-only side conditions of `inv`/`sqrt`/`atan` are dropped:
they only decide `none`-ness. -/
noncomputable def fStepStd (cert : NLICert 6) (prev : List ((Fin 6 → ℝ) → ℝ))
    (n : NNode 6) : Option ((Fin 6 → ℝ) → ℝ) :=
  match n.op with
  | 0 =>
    let q : ℚ := ((n.p0.n : ℚ) / (((n.p0.d + 1 : Nat)) : ℚ))
    some (fun _ => (q : ℝ))
  | 1 => if h : n.a < 6 then some (fun x => x ⟨n.a, h⟩) else none
  | 2 => match idxGetG prev n.a, idxGetG prev n.b with
         | some A, some B => some (fun x => A x + B x)
         | _, _ => none
  | 3 => match idxGetG prev n.a, idxGetG prev n.b with
         | some A, some B => some (fun x => A x - B x)
         | _, _ => none
  | 4 => match idxGetG prev n.a, idxGetG prev n.b with
         | some A, some B => some (fun x => A x * B x)
         | _, _ => none
  | 5 => match idxGetG prev n.a with
         | some A => some (fun x => (A x)⁻¹)
         | none => none
  | 6 => match idxGetG prev n.a with
         | some A => some (fun x => Real.sqrt (A x))
         | none => none
  | 10 => match idxGetG prev n.a with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | _ => none

/-- `fStepStd` produces exactly the `.f` of every `stdStep` success. -/
theorem stdStep_f (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 6 → ℝ) → ℝ))
      (n : NNode 6),
      prev.map (·.f) = prevF → ∀ S, stdStep cert ctx prev n = some S →
      ∃ sf, fStepStd cert prevF n = some sf ∧ S.f = sf
  | _, _, ⟨0, a, b, p0, p1, p2, p3, n0, n1, lit⟩, _, S, h => by
    simp only [stdStep] at h
    cases h
    refine ⟨_, ?_, rfl⟩
    simp only [fStepStd, Option.some.injEq]
  | prev, prevF, ⟨1, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    by_cases ha : a < 6
    · simp only [stdStep, dif_pos ha] at h
      cases h
      refine ⟨_, ?_, rfl⟩
      simp only [fStepStd, dif_pos ha, Option.some.injEq]
    · simp only [stdStep, dif_neg ha] at h
      exact absurd h (by simp)
  | prev, prevF, ⟨2, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev b
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = none := by rw [hA', hA]; rfl
      simp only [stdStep, hA] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = none := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB] at h; exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = some B.f := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepStd, hA'', hB'', Option.some.injEq]
  | prev, prevF, ⟨3, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev b
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = none := by rw [hA', hA]; rfl
      simp only [stdStep, hA] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = none := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB] at h; exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = some B.f := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepStd, hA'', hB'', Option.some.injEq]
  | prev, prevF, ⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev b
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = none := by rw [hA', hA]; rfl
      simp only [stdStep, hA] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = none := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB] at h; exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = some B.f := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepStd, hA'', hB'', Option.some.injEq]
  | prev, prevF, ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = none := by rw [hA', hA]; rfl
      simp only [stdStep, hA] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      by_cases han : dInvOK A.X.v && dInvOK (dVB cert.wq A.X)
      · simp only [stdStep, hA, dif_pos han] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepStd, hA'', Option.some.injEq]
      · simp only [stdStep, hA] at h
        rw [dif_neg han] at h
        exact absurd h (by simp)
  | prev, prevF, ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = none := by rw [hA', hA]; rfl
      simp only [stdStep, hA] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      by_cases han : dSqrtOK A.X.v ⟨p0, p1⟩
          && dSqrtOK (dVB cert.wq A.X) ⟨p2, p3⟩
      · simp only [stdStep, hA, dif_pos han] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepStd, hA'', Option.some.injEq]
      · simp only [stdStep, hA] at h
        rw [dif_neg han] at h
        exact absurd h (by simp)
  | _, _, ⟨7, a, b, p0, p1, p2, p3, n0, n1, lit⟩, _, S, h => by
    simp only [stdStep] at h
    exact absurd h (by simp)
  | _, _, ⟨8, a, b, p0, p1, p2, p3, n0, n1, lit⟩, _, S, h => by
    simp only [stdStep] at h
    exact absurd h (by simp)
  | _, _, ⟨9, a, b, p0, p1, p2, p3, n0, n1, lit⟩, _, S, h => by
    simp only [stdStep] at h
    exact absurd h (by simp)
  | prev, prevF, ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = none := by rw [hA', hA]; rfl
      simp only [stdStep, hA] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      by_cases hOK : dAtanOK cert.wq A.X = true
      · simp only [stdStep, hA, dif_pos hOK] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepStd, hA'', Option.some.injEq]
      · simp only [stdStep, hA] at h
        rw [dif_neg hOK] at h
        exact absurd h (by simp)
  | _, _, ⟨k + 11, a, b, p0, p1, p2, p3, n0, n1, lit⟩, _, S, h => by
    simp only [stdStep] at h
    exact absurd h (by simp)

/-- The positional mirror of `fStepStd` (tags `0`-`6` and `10`). -/
noncomputable def fStepPStd (cert : NLICert 6) (prev : List ((Fin 6 → ℝ) → ℝ))
    (pn : PNode6) : Option ((Fin 6 → ℝ) → ℝ) :=
  match pn.src.op with
  | 0 =>
    let q : ℚ := ((pn.src.p0.n : ℚ) / (((pn.src.p0.d + 1 : Nat)) : ℚ))
    some (fun _ => (q : ℝ))
  | 1 => if h : pn.src.a < 6 then some (fun x => x ⟨pn.src.a, h⟩) else none
  | 2 => match idxAt prev pn.pa, idxAt prev pn.pb with
         | some A, some B => some (fun x => A x + B x)
         | _, _ => none
  | 3 => match idxAt prev pn.pa, idxAt prev pn.pb with
         | some A, some B => some (fun x => A x - B x)
         | _, _ => none
  | 4 => match idxAt prev pn.pa, idxAt prev pn.pb with
         | some A, some B => some (fun x => A x * B x)
         | _, _ => none
  | 5 => match idxAt prev pn.pa with
         | some A => some (fun x => (A x)⁻¹)
         | none => none
  | 6 => match idxAt prev pn.pa with
         | some A => some (fun x => Real.sqrt (A x))
         | none => none
  | 10 => match idxAt prev pn.pa with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | _ => none

/-- **Step agreement (tags `0`-`6`, `10`)**: with the literal positions
matching the node indices, the positional mirror agrees with `fStepStd`. -/
theorem fStepPStd_eq_fStepStd (cert : NLICert 6) (prevF : List ((Fin 6 → ℝ) → ℝ))
    (pn : PNode6) (hpa : pn.pa = prevF.length - 1 - opIdx pn.src)
    (hpb : pn.pb = prevF.length - 1 - pn.src.b)
    (hop : pn.src.op ≤ 6 ∨ pn.src.op = 10) :
    fStepPStd cert prevF pn = fStepStd cert prevF pn.src := by
  obtain ⟨⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩, pa, pb⟩ := pn
  have hop' : op ≤ 6 ∨ op = 10 := hop
  have hpa' : pa = prevF.length - 1 - (if op = 7 then a - 1 else a) := hpa
  have hpb' : pb = prevF.length - 1 - b := hpb
  rcases op with _ | _ | _ | _ | _ | _ | _ | op
  · rfl
  · rfl
  · have h1 : pa = prevF.length - 1 - a := by simpa using hpa'
    simp only [fStepPStd, fStepStd, idxAt, idxGetG, h1, hpb']
  · have h1 : pa = prevF.length - 1 - a := by simpa using hpa'
    simp only [fStepPStd, fStepStd, idxAt, idxGetG, h1, hpb']
  · have h1 : pa = prevF.length - 1 - a := by simpa using hpa'
    simp only [fStepPStd, fStepStd, idxAt, idxGetG, h1, hpb']
  · have h1 : pa = prevF.length - 1 - a := by simpa using hpa'
    simp only [fStepPStd, fStepStd, idxAt, idxGetG, h1]
  · have h1 : pa = prevF.length - 1 - a := by simpa using hpa'
    simp only [fStepPStd, fStepStd, idxAt, idxGetG, h1]
  · -- tag must be `10`
    have hop10 : op + 7 = 10 := by
      rcases hop' with h6 | h10
      · omega
      · exact h10
    have hk : op = 3 := by omega
    subst hk
    have h1 : pa = prevF.length - 1 - a := by simpa using hpa'
    simp only [fStepPStd, fStepStd, idxAt, idxGetG, h1]

/-- **Positional step agreement**: `fStepPStd` produces exactly the `.f` of
every `stdStep` success with matching positions (tags `0`-`6`, `10`). -/
theorem fStepPStd_f (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 6 → ℝ) → ℝ))
      (pn : PNode6),
      prev.map (·.f) = prevF →
      pn.pa = prevF.length - 1 - opIdx pn.src → pn.pb = prevF.length - 1 - pn.src.b →
      (pn.src.op ≤ 6 ∨ pn.src.op = 10) →
      ∀ S, stdStep cert ctx prev pn.src = some S →
      ∃ sf, fStepPStd cert prevF pn = some sf ∧ S.f = sf := by
  intro prev prevF pn hmap hpa hpb hop S hS
  obtain ⟨sf, hsf, hSf⟩ := stdStep_f cert ctx prev prevF pn.src hmap S hS
  refine ⟨sf, ?_, hSf⟩
  rw [fStepPStd_eq_fStepStd cert prevF pn hpa hpb hop]
  exact hsf

/-- **Fold alignment (positional)**: if the positional function-level step
agrees with the semantic step on `.f` whenever both succeed, the positional
fold's `.f`-map is the function fold. -/
theorem fold_map_fP {D : Set (Fin 6 → ℝ)} {c : Fin 6 → ℝ} {wQ : Fin 6 → ℚ}
    (step : List (SJet D c wQ) → NNode 6 → Option (SJet D c wQ))
    (fstep : List ((Fin 6 → ℝ) → ℝ) → PNode6 → Option ((Fin 6 → ℝ) → ℝ))
    (pre : NNode 6 → Bool)
    (hf : ∀ (prev : List (SJet D c wQ)) (prevF : List ((Fin 6 → ℝ) → ℝ))
      (pn : PNode6) (k : Nat),
      pre pn.src = true → prev.map (·.f) = prevF → prev.length = k →
      pn.pa = k - 1 - opIdx pn.src → pn.pb = k - 1 - pn.src.b →
      ∀ S, step prev pn.src = some S →
      ∃ sf, fstep prevF pn = some sf ∧ S.f = sf) :
    ∀ (pnodes : List PNode6) (prev : List (SJet D c wQ))
      (prevF : List ((Fin 6 → ℝ) → ℝ)) (k : Nat),
      (∀ pn ∈ pnodes, pre pn.src = true) →
      prev.map (·.f) = prevF → prev.length = k → posOk k pnodes →
      ∀ out, Fold step (pnodes.map PNode6.src) prev = some out →
      ∃ outF, FoldP fstep pnodes prevF = some outF ∧ out.map (·.f) = outF
  | [], prev, prevF, _, _, hprev, _, _, out, h => by
    simp only [List.map_nil, Fold, Option.some.injEq] at h
    exact ⟨prevF, rfl, by rw [← h]; exact hprev⟩
  | pn :: pns, prev, prevF, k, hpre, hprev, hlen, hpos, out, h => by
    obtain ⟨hpa, hpb, hpos'⟩ := hpos
    have hpn : pre pn.src = true := hpre pn (by simp)
    have hpns : ∀ q ∈ pns, pre q.src = true := fun q hq => hpre q (by simp [hq])
    simp only [List.map_cons, Fold] at h
    split at h
    · rename_i S hS
      obtain ⟨sf, hsf, hSf⟩ := hf prev prevF pn k hpn hprev hlen hpa hpb S hS
      have hlen' : (S :: prev).length = k + 1 := by simp only [List.length_cons, hlen]
      obtain ⟨outF, houtF, hmap⟩ :=
        fold_map_fP step fstep pre hf pns (S :: prev) (sf :: prevF) (k + 1)
          hpns (by simp only [List.map_cons, hSf, hprev]) hlen' hpos' out h
      refine ⟨outF, ?_, hmap⟩
      simp only [FoldP, hsf]
      exact houtF
    · exact absurd h (by simp)

/-- **Head alignment (positional)**: a passing certificate plus a positional
function-level fold whose head is `ff` pin the semantic root's function to
`ff`. -/
theorem sRoot_f_eqP (pre : NNode 6 → Bool) (cert : NLICert 6) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode 6 → Option (SJet ctx.D ctx.c ctx.wQ))
    (fstep : List ((Fin 6 → ℝ) → ℝ) → PNode6 → Option ((Fin 6 → ℝ) → ℝ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (n : NNode 6) (X : Jet 6),
      pre n = true → evalStep cert (prev.map (·.X)) n = some X →
      ∃ S, sStep prev n = some S ∧ S.X = X)
    (hf : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 6 → ℝ) → ℝ))
      (pn : PNode6) (k : Nat),
      pre pn.src = true → prev.map (·.f) = prevF → prev.length = k →
      pn.pa = k - 1 - opIdx pn.src → pn.pb = k - 1 - pn.src.b →
      ∀ S, sStep prev pn.src = some S →
      ∃ sf, fstep prevF pn = some sf ∧ S.f = sf)
    (hcheck : checkNLI6 pre cert = true)
    (pnodes : List PNode6) (hsrc : pnodes.map PNode6.src = cert.nodes)
    (hpos : posOk 0 pnodes) (hpre : ∀ pn ∈ pnodes, pre pn.src = true)
    (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ))
    (hfoldF : FoldP fstep pnodes [] = some (ff :: fs)) :
    (sRoot cert ctx sStep).f = ff := by
  unfold checkNLI6 checkNLI at hcheck
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hcheck
  obtain ⟨⟨hshape, _hbox⟩, hterm⟩ := hcheck
  have hshape' : ∀ n ∈ cert.nodes, pre n = true := List.all_eq_true.mp hshape
  generalize hroot : Fold (evalStep cert) cert.nodes [] = r at hterm
  cases r with
  | none => simp at hterm
  | some acc =>
    cases acc with
    | nil => simp at hterm
    | cons root rest =>
      simp only [] at hterm
      obtain ⟨prev', hprev', hmap⟩ :=
        fold_sound (evalStep cert) sStep pre hstep cert.nodes [] [] hshape' rfl
          (root :: rest) hroot
      cases prev' with
      | nil => simp at hmap
      | cons r rs =>
        have hmapP : Fold sStep (pnodes.map PNode6.src) [] = some (r :: rs) := by
          rw [hsrc]
          exact hprev'
        obtain ⟨outF, houtF, hmapF⟩ :=
          fold_map_fP sStep fstep pre hf pnodes [] [] 0 hpre rfl rfl hpos (r :: rs) hmapP
        have hout : outF = ff :: fs := by
          rw [hfoldF] at houtF
          exact (Option.some.inj houtF).symm
        have hconj : r.f = ff ∧ List.map (fun x => x.f) rs = fs := by
          rw [hout] at hmapF
          simpa only [List.map_cons, List.cons.injEq] using hmapF
        have hr : r.f = ff := hconj.1
        simpa only [sRoot, hprev'] using hr

end C549Align
end NLI6
end Kepler.Text.TaylorSecond
