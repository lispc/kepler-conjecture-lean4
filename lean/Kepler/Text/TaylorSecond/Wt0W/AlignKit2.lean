/-
Positional (literal-index) function-level fold kit for the generic NLI checker,
lane `wt0-align-w1`.

`AlignKit` aligns a function-level mirror of the semantic fold, but its
concrete evaluation indexes the reversed accumulator by `prev.length - 1 - a`.
`Nat.sub` and `List.length` are non-tail on literals, so 264-node accumulators
exceed `maxRecDepth = 1000` in the kernel.

This file replaces the index by a *literal position* `pos`, looked up with the
tail-recursive `nthOptG`:

* `idxAt prev pos = nthOptG prev pos` (no `List.length`, no `Nat.sub`);
* `PNode2` pairs a node with its two operand positions `pa`/`pb`;
* `opIdx` is the first-operand index of a node (tag `7` literals use their
  child `a - 1`);
* `posOk`/`posOkB` state that the positions are consistent with the node
  index, and `posOk_of_posOkB` extracts the `Prop` form from the `Bool` form
  (which is what a concrete instance decides by kernel evaluation);
* `FoldP` is the positional fold, with `FoldP_cons`/`FoldP_step` step lemmas;
* `fStepPStd` is the positional mirror of `fStepStd` (tags `0`-`6`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Wt0W.GenericSound
import Kepler.Text.TaylorSecond.Wt0W.AlignKit
import Kepler.Text.TaylorSecond.Wt0W.Wt0MatanSound

namespace Kepler.Text.TaylorSecond
namespace NLI2

open Kepler.Text
open HOL2
open Wt0Jet

set_option autoImplicit false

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
structure PNode2 where
  src : NNode2
  pa : Nat
  pb : Nat

/-- The first-operand index of a node: `coord`/binary/unary ops use `a`, the
tag-`7` literal oracles use their child `a - 1`. -/
def opIdx (n : NNode2) : Nat := if n.op = 7 then n.a - 1 else n.a

/-- The positions of `k` are consistent with the node indices, starting at
value index `k`. -/
def posOk (k : Nat) : List PNode2 → Prop
  | [] => True
  | pn :: rest =>
    pn.pa = k - 1 - opIdx pn.src ∧ pn.pb = k - 1 - pn.src.b ∧ posOk (k + 1) rest

/-- Boolean form of `posOk`, decidable by kernel evaluation. -/
def posOkB (k : Nat) : List PNode2 → Bool
  | [] => true
  | pn :: rest =>
    (pn.pa == k - 1 - opIdx pn.src) && (pn.pb == k - 1 - pn.src.b) && posOkB (k + 1) rest

theorem posOk_of_posOkB (k : Nat) :
    ∀ (l : List PNode2), posOkB k l = true → posOk k l
  | [], _ => trivial
  | pn :: rest, h => by
    simp only [posOkB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hpa, hpb⟩, hrest⟩ := h
    exact ⟨hpa, hpb, posOk_of_posOkB (k + 1) rest hrest⟩

/-- The positional fold. -/
def FoldP {α : Type} (step : List α → PNode2 → Option α) :
    List PNode2 → List α → Option (List α)
  | [], acc => some acc
  | n :: ns, acc =>
    match step acc n with
    | some x => FoldP step ns (x :: acc)
    | none => none

theorem FoldP_match {α : Type} (step : List α → PNode2 → Option α) (pn : PNode2)
    (rest : List PNode2) (a : List α) :
    FoldP step (pn :: rest) a
      = (match step a pn with
         | some x => FoldP step rest (x :: a)
         | none => none) := rfl

theorem FoldP_cons {α : Type} (step : List α → PNode2 → Option α) (pn : PNode2)
    (rest : List PNode2) (a : List α) :
    FoldP step (pn :: rest) a = (step a pn).bind (fun x => FoldP step rest (x :: a)) := by
  rw [FoldP_match]
  cases h : step a pn <;> rfl

theorem FoldP_step {α : Type} (step : List α → PNode2 → Option α) (pn : PNode2)
    (rest : List PNode2) (acc : List α) (x : α) (h : step acc pn = some x) :
    FoldP step (pn :: rest) acc = FoldP step rest (x :: acc) := by
  rw [FoldP_cons, h]
  rfl

/-- The positional mirror of `fStepStd` (tags `0`-`6`; the data-only side
conditions are dropped because they only decide `none`-ness). -/
noncomputable def fStepPStd (cert : NLICert2) (prev : List ((Fin 3 → ℝ) → ℝ))
    (pn : PNode2) : Option ((Fin 3 → ℝ) → ℝ) :=
  match pn.src.op with
  | 0 =>
    let q : ℚ := ((pn.src.p0.n : ℚ) / (((pn.src.p0.d + 1 : Nat)) : ℚ))
    some (fun _ => (q : ℝ))
  | 1 => if h : pn.src.a < 3 then some (fun x => x ⟨pn.src.a, h⟩) else none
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
  | 8 => match idxAt prev pn.pa with
         | some A => some (fun x => matan (A x))
         | none => none
  | _ => none

/-- **Step agreement (tags 0-6)**: with the literal positions matching the
node indices, the positional mirror agrees with `fStepStd`. -/
theorem fStepPStd_eq_fStepStd (cert : NLICert2) (prevF : List ((Fin 3 → ℝ) → ℝ))
    (pn : PNode2) (hpa : pn.pa = prevF.length - 1 - opIdx pn.src)
    (hpb : pn.pb = prevF.length - 1 - pn.src.b) (hop : pn.src.op ≤ 6) :
    fStepPStd cert prevF pn = fStepStd cert prevF pn.src := by
  obtain ⟨⟨op, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩ := pn
  have hop' : op ≤ 6 := hop
  have hpa' : pa = prevF.length - 1 - (if op = 7 then a - 1 else a) := hpa
  have hpb' : pb = prevF.length - 1 - b := hpb
  rcases op with _ | _ | _ | _ | _ | _ | _ | op
  · rfl
  · rfl
  · have h1 : pa = prevF.length - 1 - a := by simpa using hpa'
    simp only [fStepPStd, fStepStd, idxAt, idxGetG, h1, hpb']
    rfl
  · have h1 : pa = prevF.length - 1 - a := by simpa using hpa'
    simp only [fStepPStd, fStepStd, idxAt, idxGetG, h1, hpb']
    rfl
  · have h1 : pa = prevF.length - 1 - a := by simpa using hpa'
    simp only [fStepPStd, fStepStd, idxAt, idxGetG, h1, hpb']
    rfl
  · have h1 : pa = prevF.length - 1 - a := by simpa using hpa'
    simp only [fStepPStd, fStepStd, idxAt, idxGetG, h1]
    rfl
  · have h1 : pa = prevF.length - 1 - a := by simpa using hpa'
    simp only [fStepPStd, fStepStd, idxAt, idxGetG, h1]
    rfl
  · omega


/-- **Fold alignment (positional)**: if the positional function-level step
agrees with the semantic step on `.f` whenever both succeed, the positional
fold's `.f`-map is the function fold. -/
theorem fold_map_fP {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    (step : List (SJet D c wQ) → NNode2 → Option (SJet D c wQ))
    (fstep : List ((Fin 3 → ℝ) → ℝ) → PNode2 → Option ((Fin 3 → ℝ) → ℝ))
    (pre : NNode2 → Bool)
    (hf : ∀ (prev : List (SJet D c wQ)) (prevF : List ((Fin 3 → ℝ) → ℝ))
      (pn : PNode2) (k : Nat),
      pre pn.src = true → prev.map (·.f) = prevF → prev.length = k →
      pn.pa = k - 1 - opIdx pn.src → pn.pb = k - 1 - pn.src.b →
      ∀ S, step prev pn.src = some S →
      ∃ sf, fstep prevF pn = some sf ∧ S.f = sf) :
    ∀ (pnodes : List PNode2) (prev : List (SJet D c wQ))
      (prevF : List ((Fin 3 → ℝ) → ℝ)) (k : Nat),
      (∀ pn ∈ pnodes, pre pn.src = true) →
      prev.map (·.f) = prevF → prev.length = k → posOk k pnodes →
      ∀ out, Fold step (pnodes.map PNode2.src) prev = some out →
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
theorem sRoot_f_eqP (pre : NNode2 → Bool) (cert : NLICert2) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode2 → Option (SJet ctx.D ctx.c ctx.wQ))
    (fstep : List ((Fin 3 → ℝ) → ℝ) → PNode2 → Option ((Fin 3 → ℝ) → ℝ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (n : NNode2) (X : JetD),
      pre n = true → evalStep2 cert (prev.map (·.X)) n = some X →
      ∃ S, sStep prev n = some S ∧ S.X = X)
    (hf : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 3 → ℝ) → ℝ))
      (pn : PNode2) (k : Nat),
      pre pn.src = true → prev.map (·.f) = prevF → prev.length = k →
      pn.pa = k - 1 - opIdx pn.src → pn.pb = k - 1 - pn.src.b →
      ∀ S, sStep prev pn.src = some S →
      ∃ sf, fstep prevF pn = some sf ∧ S.f = sf)
    (hcheck : checkNLI2 pre cert = true)
    (pnodes : List PNode2) (hsrc : pnodes.map PNode2.src = cert.nodes)
    (hpos : posOk 0 pnodes) (hpre : ∀ pn ∈ pnodes, pre pn.src = true)
    (ff : (Fin 3 → ℝ) → ℝ) (fs : List ((Fin 3 → ℝ) → ℝ))
    (hfoldF : FoldP fstep pnodes [] = some (ff :: fs)) :
    (sRoot cert ctx sStep).f = ff := by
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
        fold_sound (evalStep2 cert) sStep pre hstep cert.nodes [] [] hshape' rfl
          (root :: rest) hroot
      cases prev' with
      | nil => simp at hmap
      | cons r rs =>
        have hmapP : Fold sStep (pnodes.map PNode2.src) [] = some (r :: rs) := by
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

/-- **Tag `8` agreement**: the positional mirror `fStepPStd` produces exactly
the `.f` of every `sStepM` (`matan`) success. -/
theorem fStepPStd8_f (cert : NLICert2) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 3 → ℝ) → ℝ)) :
    ∀ (pn : PNode2), pn.src.op = 8 → prev.map (·.f) = prevF →
      pn.pa = prevF.length - 1 - opIdx pn.src →
      ∀ S, sStepM cert ctx prev pn.src = some S →
      ∃ sf, fStepPStd cert prevF pn = some sf ∧ S.f = sf
  | ⟨⟨op, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩, hop, hmap, hpa, S, hS => by
    have hop' : op = 8 := hop
    have hpa' : pa = prevF.length - 1 - a := by
      have h := hpa
      simp only [opIdx, hop'] at h
      exact h
    have hlen : prev.length = prevF.length := by
      have h := congrArg List.length hmap
      rwa [List.length_map] at h
    cases hA : idxGetG prev a with
    | none =>
      simp only [sStepM_def, hA] at hS
      exact absurd hS (by simp)
    | some A =>
      by_cases hOK : dMatanOK (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X = true
      · have hSeq : S = matanSJet cert ctx A hOK p1 p2 := by
          have h := hS
          simp only [sStepM_def, hA, dif_pos hOK] at h
          exact (Option.some.inj h).symm
        subst hSeq
        have hhi : idxAt prevF pa = some A.f := by
          rw [← hmap, idxAt_map, idxAt_eq_idxGetG prev a pa (by rw [hpa', hlen]), hA]
          rfl
        refine ⟨fun x => matan (A.f x), ?_, ?_⟩
        · simp only [fStepPStd, hop', hhi]
        · rfl
      · simp only [sStepM_def, hA, dif_neg hOK] at hS
        exact absurd hS (by simp)


end NLI2
end Kepler.Text.TaylorSecond
