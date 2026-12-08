/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignKit — lane `t11-bfarm-pilot-w1` (2026-11-30).

Shape-generic positional function-level fold kit for 6D NLI6 `taum` certificates.
(fleet extension `t11-fastwin-fleet-w1` 2026-12-01: tag-7 `a = 2` now denotes the
`sol0` constant; existing `a ∈ {0,1}` behavior byte-identical.)
Derived from `c549-a4-align-w1/src/AlignKit6.lean`, generalized so a single
positional fold over `Shape6 := (op, a, b, p0_if_rat)` serves ALL leaves of an
inequality simultaneously: leaves only differ in their box (`lo`/`hi`/`cq`/`wq`)
and `sqrt` value brackets (`p0..p3` at tag 6), none of which affect the real
function `(sRoot cert ctx (sStepOf ctx)).f`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero dInvOK dSqrtOK)

set_option autoImplicit false

/-! ## 1. Shape projection (invariant across all leaves of one inequality) -/

/-- The function-relevant projection of an `NNode 6`: op tag, operand indices,
and the rational literal `p0` only when `op = 0`. -/
structure Shape6 where
  op : Nat
  a : Nat
  b : Nat
  p0 : QR
  deriving DecidableEq

/-- Project an `NNode 6` to its leaf-invariant shape. -/
def nodeShape (n : NNode 6) : Shape6 :=
  ⟨n.op, n.a, n.b, if n.op = 0 then n.p0 else dZero⟩

/-- A `Shape6` paired with precomputed literal positions `pa`, `pb` in the
reversed accumulator. -/
structure PShape6 where
  src : Shape6
  pa : Nat
  pb : Nat

/-- Tail-recursive positional lookup in the reversed accumulator. -/
def idxAt {β : Type} (prev : List β) (pos : Nat) : Option β := nthOptG prev pos

def posOkS (k : Nat) : List PShape6 → Prop
  | [] => True
  | ps :: rest =>
    ps.pa = k - 1 - ps.src.a ∧ ps.pb = k - 1 - ps.src.b ∧ posOkS (k + 1) rest

def posOkSB (k : Nat) : List PShape6 → Bool
  | [] => true
  | ps :: rest =>
    (ps.pa == k - 1 - ps.src.a) && (ps.pb == k - 1 - ps.src.b) && posOkSB (k + 1) rest

theorem posOkS_of_posOkSB (k : Nat) :
    ∀ (l : List PShape6), posOkSB k l = true → posOkS k l
  | [], _ => trivial
  | ps :: rest, h => by
    simp only [posOkSB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hpa, hpb⟩, hrest⟩ := h
    exact ⟨hpa, hpb, posOkS_of_posOkSB (k + 1) rest hrest⟩

/-- Positional fold over `PShape6`. -/
def FoldPS {α : Type} (step : List α → PShape6 → Option α) :
    List PShape6 → List α → Option (List α)
  | [], acc => some acc
  | ps :: rest, acc =>
    match step acc ps with
    | some x => FoldPS step rest (x :: acc)
    | none => none

theorem FoldPS_step {α : Type} (step : List α → PShape6 → Option α) (ps : PShape6)
    (rest : List PShape6) (acc : List α) (x : α) (h : step acc ps = some x) :
    FoldPS step (ps :: rest) acc = FoldPS step rest (x :: acc) := by
  show (match step acc ps with | some y => FoldPS step rest (y :: acc) | none => none) = _
  rw [h]

/-! ## 2. Function-level mirror of `sStepOf` depending only on `Shape6` -/

/-- Non-positional function mirror of `sStepOf` (tags `0`–`6`, `7`, `10`),
depending only on `Shape6`. -/
noncomputable def fStepS (prev : List ((Fin 6 → ℝ) → ℝ)) (s : Shape6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  match s.op with
  | 0 =>
    let q : ℚ := ((s.p0.n : ℚ) / (((s.p0.d + 1 : Nat)) : ℚ))
    some (fun _ => (q : ℝ))
  | 1 => if h : s.a < 6 then some (fun x => x ⟨s.a, h⟩) else none
  | 2 => match idxGetG prev s.a, idxGetG prev s.b with
         | some A, some B => some (fun x => A x + B x)
         | _, _ => none
  | 3 => match idxGetG prev s.a, idxGetG prev s.b with
         | some A, some B => some (fun x => A x - B x)
         | _, _ => none
  | 4 => match idxGetG prev s.a, idxGetG prev s.b with
         | some A, some B => some (fun x => A x * B x)
         | _, _ => none
  | 5 => match idxGetG prev s.a with
         | some A => some (fun x => (A x)⁻¹)
         | none => none
  | 6 => match idxGetG prev s.a with
         | some A => some (fun x => Real.sqrt (A x))
         | none => none
  | 7 => if s.a = 0 then some (fun _ => Real.pi)
         else if s.a = 2 then some (fun _ => sol0) else some (fun _ => const1)
  | 10 => match idxGetG prev s.a with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | 11 => match idxGetG prev s.a with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | 12 => match idxGetG prev s.a with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | _ => none

/-- Positional function mirror of `sStepOf`. -/
noncomputable def fStepPS (prev : List ((Fin 6 → ℝ) → ℝ)) (ps : PShape6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  match ps.src.op with
  | 0 =>
    let q : ℚ := ((ps.src.p0.n : ℚ) / (((ps.src.p0.d + 1 : Nat)) : ℚ))
    some (fun _ => (q : ℝ))
  | 1 => if h : ps.src.a < 6 then some (fun x => x ⟨ps.src.a, h⟩) else none
  | 2 => match idxAt prev ps.pa, idxAt prev ps.pb with
         | some A, some B => some (fun x => A x + B x)
         | _, _ => none
  | 3 => match idxAt prev ps.pa, idxAt prev ps.pb with
         | some A, some B => some (fun x => A x - B x)
         | _, _ => none
  | 4 => match idxAt prev ps.pa, idxAt prev ps.pb with
         | some A, some B => some (fun x => A x * B x)
         | _, _ => none
  | 5 => match idxAt prev ps.pa with
         | some A => some (fun x => (A x)⁻¹)
         | none => none
  | 6 => match idxAt prev ps.pa with
         | some A => some (fun x => Real.sqrt (A x))
         | none => none
  | 7 => if ps.src.a = 0 then some (fun _ => Real.pi)
         else if ps.src.a = 2 then some (fun _ => sol0) else some (fun _ => const1)
  | 10 => match idxAt prev ps.pa with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | 11 => match idxAt prev ps.pa with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | 12 => match idxAt prev ps.pa with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | _ => none

theorem fStepPS_eq_fStepS (prevF : List ((Fin 6 → ℝ) → ℝ)) (ps : PShape6)
    (hpa : ps.pa = prevF.length - 1 - ps.src.a)
    (hpb : ps.pb = prevF.length - 1 - ps.src.b) :
    fStepPS prevF ps = fStepS prevF ps.src := by
  obtain ⟨⟨op, a, b, p0⟩, pa, pb⟩ := ps
  have hpa' : pa = prevF.length - 1 - a := hpa
  have hpb' : pb = prevF.length - 1 - b := hpb
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | op
  · rfl
  · rfl
  · simp only [fStepPS, fStepS, idxAt, idxGetG, hpa', hpb']
  · simp only [fStepPS, fStepS, idxAt, idxGetG, hpa', hpb']
  · simp only [fStepPS, fStepS, idxAt, idxGetG, hpa', hpb']
  · simp only [fStepPS, fStepS, idxAt, idxGetG, hpa']
  · simp only [fStepPS, fStepS, idxAt, idxGetG, hpa']
  · rfl
  · rfl
  · rfl
  · simp only [fStepPS, fStepS, idxAt, idxGetG, hpa']
  · simp only [fStepPS, fStepS, idxAt, idxGetG, hpa']
  · simp only [fStepPS, fStepS, idxAt, idxGetG, hpa']
  · rfl

/-- `fStepS` produces exactly the `.f` of every `sStepOf` success. -/
theorem sStepOf_f (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 6 → ℝ) → ℝ))
      (n : NNode 6),
      prev.map (·.f) = prevF → ∀ S, sStepOf ctx prev n = some S →
      ∃ sf, fStepS prevF (nodeShape n) = some sf ∧ S.f = sf
  | _, _, ⟨0, a, b, p0, p1, p2, p3, n0, n1, lit⟩, _, S, h => by
    simp only [sStepOf, stdStep, show (0 : Nat) ≠ 7 by omega, if_false] at h
    cases h
    refine ⟨_, ?_, rfl⟩
    simp only [fStepS, nodeShape, if_true]
  | prev, prevF, ⟨1, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    by_cases ha : a < 6
    · simp only [sStepOf, stdStep, show (1 : Nat) ≠ 7 by omega, if_false, dif_pos ha] at h
      cases h
      refine ⟨_, ?_, rfl⟩
      simp only [fStepS, nodeShape, dif_pos ha]
    · simp only [sStepOf, stdStep, show (1 : Nat) ≠ 7 by omega, if_false, dif_neg ha] at h
      exact absurd h (by simp)
  | prev, prevF, ⟨2, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev b
    cases hA : idxGetG prev a with
    | none =>
      simp only [sStepOf, stdStep, show (2 : Nat) ≠ 7 by omega, if_false, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        simp only [sStepOf, stdStep, show (2 : Nat) ≠ 7 by omega, if_false, hA, hB] at h
        exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = some B.f := by rw [hB', hB]; rfl
        simp only [sStepOf, stdStep, show (2 : Nat) ≠ 7 by omega, if_false, hA, hB] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepS, nodeShape, hA'', hB'']
  | prev, prevF, ⟨3, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev b
    cases hA : idxGetG prev a with
    | none =>
      simp only [sStepOf, stdStep, show (3 : Nat) ≠ 7 by omega, if_false, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        simp only [sStepOf, stdStep, show (3 : Nat) ≠ 7 by omega, if_false, hA, hB] at h
        exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = some B.f := by rw [hB', hB]; rfl
        simp only [sStepOf, stdStep, show (3 : Nat) ≠ 7 by omega, if_false, hA, hB] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepS, nodeShape, hA'', hB'']
  | prev, prevF, ⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev b
    cases hA : idxGetG prev a with
    | none =>
      simp only [sStepOf, stdStep, show (4 : Nat) ≠ 7 by omega, if_false, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        simp only [sStepOf, stdStep, show (4 : Nat) ≠ 7 by omega, if_false, hA, hB] at h
        exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = some B.f := by rw [hB', hB]; rfl
        simp only [sStepOf, stdStep, show (4 : Nat) ≠ 7 by omega, if_false, hA, hB] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepS, nodeShape, hA'', hB'']
  | prev, prevF, ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    cases hA : idxGetG prev a with
    | none =>
      simp only [sStepOf, stdStep, show (5 : Nat) ≠ 7 by omega, if_false, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      by_cases han : dInvOK A.X.v && dInvOK (dVB cert.wq A.X)
      · simp only [sStepOf, stdStep, show (5 : Nat) ≠ 7 by omega, if_false, hA, dif_pos han] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepS, nodeShape, hA'']
      · simp only [sStepOf, stdStep, show (5 : Nat) ≠ 7 by omega, if_false, hA] at h
        rw [dif_neg han] at h
        exact absurd h (by simp)
  | prev, prevF, ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    cases hA : idxGetG prev a with
    | none =>
      simp only [sStepOf, stdStep, show (6 : Nat) ≠ 7 by omega, if_false, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      by_cases han : dSqrtOK A.X.v ⟨p0, p1⟩ && dSqrtOK (dVB cert.wq A.X) ⟨p2, p3⟩
      · simp only [sStepOf, stdStep, show (6 : Nat) ≠ 7 by omega, if_false, hA, dif_pos han] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepS, nodeShape, hA'']
      · simp only [sStepOf, stdStep, show (6 : Nat) ≠ 7 by omega, if_false, hA] at h
        rw [dif_neg han] at h
        exact absurd h (by simp)
  | _, _, ⟨7, a, b, p0, p1, p2, p3, n0, n1, lit⟩, _, S, h => by
    by_cases ha0 : a = 0
    · simp only [sStepOf, if_true, if_pos ha0] at h
      cases h
      refine ⟨_, ?_, rfl⟩
      simp only [fStepS, nodeShape, if_pos ha0]
      rfl
    · by_cases ha2 : a = 2
      · simp only [sStepOf, if_true, if_neg ha0, if_pos ha2] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepS, nodeShape, if_neg ha0, if_pos ha2]
        rfl
      · simp only [sStepOf, if_true, if_neg ha0, if_neg ha2] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepS, nodeShape, if_neg ha0, if_neg ha2]
        rfl
  | _, _, ⟨8, a, b, p0, p1, p2, p3, n0, n1, lit⟩, _, S, h => by
    simp only [sStepOf, stdStep, show (8 : Nat) ≠ 7 by omega, if_false] at h
    exact absurd h (by simp)
  | _, _, ⟨9, a, b, p0, p1, p2, p3, n0, n1, lit⟩, _, S, h => by
    simp only [sStepOf, stdStep, show (9 : Nat) ≠ 7 by omega, if_false] at h
    exact absurd h (by simp)
  | prev, prevF, ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    cases hA : idxGetG prev a with
    | none =>
      simp only [sStepOf, stdStep, show (10 : Nat) ≠ 7 by omega, if_false, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      by_cases hOK : dAtanOK cert.wq A.X = true
      · simp only [sStepOf, stdStep, show (10 : Nat) ≠ 7 by omega, if_false, hA, dif_pos hOK] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepS, nodeShape, hA'']
      · simp only [sStepOf, stdStep, show (10 : Nat) ≠ 7 by omega, if_false, hA] at h
        rw [dif_neg hOK] at h
        exact absurd h (by simp)
  | prev, prevF, ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    cases hA : idxGetG prev a with
    | none =>
      simp only [sStepOf, stdStep, show (11 : Nat) ≠ 7 by omega, if_false, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      simp only [sStepOf, stdStep, show (11 : Nat) ≠ 7 by omega, if_false, hA] at h
      cases h
      refine ⟨_, ?_, rfl⟩
      simp only [fStepS, nodeShape, hA'']
  | prev, prevF, ⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    cases hA : idxGetG prev a with
    | none =>
      simp only [sStepOf, stdStep, show (12 : Nat) ≠ 7 by omega, if_false, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      simp only [sStepOf, stdStep, show (12 : Nat) ≠ 7 by omega, if_false, hA] at h
      cases h
      refine ⟨_, ?_, rfl⟩
      simp only [fStepS, nodeShape, hA'']
  | _, _, ⟨k + 13, a, b, p0, p1, p2, p3, n0, n1, lit⟩, _, S, h => by
    simp only [sStepOf, stdStep, show (k + 13 : Nat) ≠ 7 by omega, if_false] at h
    exact absurd h (by simp)

/-! ## 3. Shape-generic fold and root alignment -/

theorem fold_map_fPS (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (nodes : List (NNode 6)) (pshapes : List PShape6)
      (prev : List (SJet ctx.D ctx.c ctx.wQ))
      (prevF : List ((Fin 6 → ℝ) → ℝ)) (k : Nat),
      nodes.map nodeShape = pshapes.map PShape6.src →
      prev.map (·.f) = prevF → prev.length = k → posOkS k pshapes →
      ∀ out, Fold (sStepOf ctx) nodes prev = some out →
      ∃ outF, FoldPS fStepPS pshapes prevF = some outF ∧ out.map (·.f) = outF
  | [], [], prev, prevF, _, _, hprev, _, _, out, h => by
    simp only [Fold, Option.some.injEq] at h
    exact ⟨prevF, rfl, by rw [← h]; exact hprev⟩
  | [], _ :: _, _, _, _, hsh, _, _, _, _, _ => by simp at hsh
  | _ :: _, [], _, _, _, hsh, _, _, _, _, _ => by simp at hsh
  | n :: ns, ps :: pss, prev, prevF, k, hsh, hprev, hlen, hpos, out, h => by
    simp only [List.map_cons, List.cons.injEq] at hsh
    obtain ⟨hns, hrest⟩ := hsh
    obtain ⟨hpa, hpb, hpos'⟩ := hpos
    simp only [Fold] at h
    split at h
    · rename_i S hS
      obtain ⟨sf, hsf, hSf⟩ := sStepOf_f cert ctx prev prevF n hprev S hS
      have hlenF : prevF.length = k := by rw [← hprev, List.length_map, hlen]
      have hps_eq : fStepPS prevF ps = some sf := by
        rw [fStepPS_eq_fStepS prevF ps (by rw [hlenF]; exact hpa) (by rw [hlenF]; exact hpb)]
        rw [← hns]
        exact hsf
      have hlen' : (S :: prev).length = k + 1 := by simp only [List.length_cons, hlen]
      obtain ⟨outF, houtF, hmap⟩ :=
        fold_map_fPS cert ctx ns pss (S :: prev) (sf :: prevF) (k + 1)
          hrest (by simp only [List.map_cons, hSf, hprev]) hlen' hpos' out h
      refine ⟨outF, ?_, hmap⟩
      simp only [FoldPS, hps_eq]
      exact houtF
    · exact absurd h (by simp)

/-- **Shape-generic root alignment**: any passing certificate whose node shapes
match a pre-folded `pshapes` list has `(sRoot cert ctx (sStepOf ctx)).f = ff`. -/
theorem sRoot_f_eq_shape (cert : NLICert 6) (ctx : NLCtx cert)
    (hcheck : checkNLI6 preC cert = true)
    (pshapes : List PShape6)
    (hshape : cert.nodes.map nodeShape = pshapes.map PShape6.src)
    (hpos : posOkS 0 pshapes)
    (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ))
    (hfoldF : FoldPS fStepPS pshapes [] = some (ff :: fs)) :
    (sRoot cert ctx (sStepOf ctx)).f = ff := by
  have hcheck0 := hcheck
  unfold checkNLI6 checkNLI at hcheck
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hcheck
  obtain ⟨⟨hpre, _hbox⟩, hterm⟩ := hcheck
  have hpre' : ∀ n ∈ cert.nodes, preC n = true := List.all_eq_true.mp hpre
  generalize hroot : Fold (evalStep cert) cert.nodes [] = r at hterm
  cases r with
  | none => simp at hterm
  | some acc =>
    cases acc with
    | nil => simp at hterm
    | cons root rest =>
      simp only [] at hterm
      obtain ⟨prev', hprev', hmap⟩ :=
        fold_sound (evalStep cert) (sStepOf ctx) preC (hstepOf ctx) cert.nodes [] [] hpre' rfl
          (root :: rest) hroot
      cases prev' with
      | nil => simp at hmap
      | cons r rs =>
        obtain ⟨outF, houtF, hmapF⟩ :=
          fold_map_fPS cert ctx cert.nodes pshapes [] [] 0 hshape rfl rfl hpos (r :: rs) hprev'
        have hout : outF = ff :: fs := by
          rw [hfoldF] at houtF
          exact (Option.some.inj houtF).symm
        have hconj : r.f = ff ∧ List.map (fun x => x.f) rs = fs := by
          rw [hout] at hmapF
          simpa only [List.map_cons, List.cons.injEq] using hmapF
        have hr : r.f = ff := hconj.1
        simpa only [sRoot, hprev'] using hr

/-- **Direct leaf positivity for `ff`**: combines `leaf_pos_of` and
`sRoot_f_eq_shape` cleanly without unfolding `Fold` during elaboration. -/
theorem leaf_ff_pos (cert : NLICert 6) (ctx : NLCtx cert)
    (hcheck : checkNLI6 preC cert = true)
    (pshapes : List PShape6)
    (hshape : cert.nodes.map nodeShape = pshapes.map PShape6.src)
    (hpos : posOkS 0 pshapes)
    (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ))
    (hfoldF : FoldPS fStepPS pshapes [] = some (ff :: fs)) :
    ∀ x ∈ ctx.D, 0 < ff x := by
  have hpos_root := leaf_pos_of cert ctx hcheck
  have heq := sRoot_f_eq_shape cert ctx hcheck pshapes hshape hpos ff fs hfoldF
  intro x hx
  have h := hpos_root x hx
  rw [heq] at h
  exact h

#print axioms sRoot_f_eq_shape
#print axioms leaf_ff_pos

end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
