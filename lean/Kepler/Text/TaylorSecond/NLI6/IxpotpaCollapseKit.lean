/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaCollapseKit — lane `ixpotpa-collapse-pilot-w1` (2026-12-01).

**Parent-box `Jet n` literal carrier + re-centred child-face function invariance**
for the `MVTCollapse` rule (kit `mvt-collapse-kit-w1`, `a0fda9446`).  Pure
addition; no landed declaration is touched, no checker is edited.  Only the
4.32 `NLI6.Sound`/`Steps`/`Sem` stack is imported (`T11Pilot/AlignKit` is a
4.36-only asset: `AccKit → CellSound`).

Contents:

* `dataRoot` — the parent-box `Jet 6` **literal carrier**: the data root of a
  certificate DAG read off the *data* fold (`Fold (evalStep cert)`), so
  `checkCollapse` is kernel-decidable without evaluating semantic jets;
* `sRoot_spec` / `sRoot_spec_of_length` — the parent `JetEqN` from a successful
  data fold (the middle of `checkNLI_sound`, exposed; the pass terminal
  `dSlackOk` is not needed by the collapse rule);
* `certBox` / `mkCtx` — the `NLCtx` builder (re-centred child faces are boxes,
  so the three Taylor hypotheses are the same per-coordinate inequalities);
* `Shape6` / `nodeShape` / `fStep` / `stdStep_f` / `fold_map_f` — the
  function-level mirror of `stdStep` for tags `0`–`6`;
* `sRoot_f_eq_of_shapes` — **re-centring invariance**: two certificates with
  the same node shapes have the same `(sRoot ...).f` (the parent box vs. the
  same DAG re-centred on a child face), so the child's positivity transfers
  to the parent's face;
* `preT` / `hstepT` / `leaf_pos_T` — the tag-`0`–`6` checker slice.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond
`autoImplicit false`.
-/
import Kepler.Text.TaylorSecond.NLI6.MVTCollapse
import Kepler.Text.TaylorSecond.NLI6.Sound

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace IxpotpaPilot

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI dInvOK dSqrtOK)

set_option autoImplicit false

/-! ## 1. The parent-box `Jet n` literal carrier -/

/-- **Parent-box `Jet 6` literal**: the data root of the certificate DAG, read
off the *data* fold only.  This is the value `checkCollapse` consumes. -/
noncomputable def dataRoot {n : Nat} (cert : NLICert n) : Jet n :=
  match Fold (evalStep cert) cert.nodes [] with
  | some (r :: _) => r
  | _ => dZeroJet n

/-- The fold root is the `dataRoot` literal. -/
theorem dataRoot_eq_of_fold {n : Nat} (cert : NLICert n) {root : Jet n} {rest : List (Jet n)}
    (h : Fold (evalStep cert) cert.nodes [] = some (root :: rest)) :
    dataRoot cert = root := by
  simp only [dataRoot, h]

/-- A nonempty data fold from its length (a `Nat` equality; no `Jet` decidable
equality needed). -/
theorem fold_exists_of_length {n : Nat} (cert : NLICert n) {m : Nat}
    (h : (Fold (evalStep cert) cert.nodes []).map List.length = some (m + 1)) :
    ∃ root rest, Fold (evalStep cert) cert.nodes [] = some (root :: rest) := by
  cases hf : Fold (evalStep cert) cert.nodes [] with
  | none => simp only [hf, Option.map_none] at h; exact absurd h (by simp)
  | some acc =>
    have hlen : acc.length = m + 1 := by
      have h' : some acc.length = some (m + 1) := by simpa only [hf, Option.map_some] using h
      exact Option.some.inj h'
    cases acc with
    | nil => simp at hlen
    | cons r rs => exact ⟨r, rs, rfl⟩

/-- Fold-root specification: the semantic root's data is the data-fold root and
its jet is `JetEqN` to it (the middle part of `checkNLI_sound`, exposed). -/
theorem sRoot_spec {n : Nat} (pre : NNode n → Bool) (cert : NLICert n) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      pre nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep prev nd = some S ∧ S.X = X)
    (hpre : ∀ nd ∈ cert.nodes, pre nd = true)
    {root : Jet n} {rest : List (Jet n)}
    (hfold : Fold (evalStep cert) cert.nodes [] = some (root :: rest)) :
    (sRoot cert ctx sStep).X = root ∧ JetEqN (sRoot cert ctx sStep).J root := by
  obtain ⟨prev', hprev', hmap⟩ :=
    fold_sound (evalStep cert) sStep pre hstep cert.nodes [] [] hpre rfl (root :: rest) hfold
  cases prev' with
  | nil => simp at hmap
  | cons r rs =>
    have hcons : r.X = root ∧ List.map (fun x => x.X) rs = rest := by
      simpa only [List.map_cons, List.cons.injEq] using hmap
    have hr : r.X = root := hcons.1
    have hs : sRoot cert ctx sStep = r := by
      simp only [sRoot]
      rw [hprev']
    constructor
    · rw [hs]; exact hr
    · rw [hs]
      have hok := r.ok
      rw [hr] at hok
      exact hok

/-- **Parent `JetEqN` from the fold length**: a successful data fold of length
`m+1` gives the semantic root's data equality against the `dataRoot` literal. -/
theorem sRoot_spec_of_length {n : Nat} (pre : NNode n → Bool) (cert : NLICert n)
    (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      pre nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep prev nd = some S ∧ S.X = X)
    (hpre : ∀ nd ∈ cert.nodes, pre nd = true) {m : Nat}
    (hlen : (Fold (evalStep cert) cert.nodes []).map List.length = some (m + 1)) :
    (sRoot cert ctx sStep).X = dataRoot cert ∧
      JetEqN (sRoot cert ctx sStep).J (dataRoot cert) := by
  obtain ⟨root, rest, hfold⟩ := fold_exists_of_length cert hlen
  obtain ⟨hX, hok⟩ := sRoot_spec pre cert ctx sStep hstep hpre hfold
  have hroot : dataRoot cert = root := dataRoot_eq_of_fold cert hfold
  refine ⟨?_, ?_⟩
  · rw [hX, hroot]
  · rw [hroot]; exact hok

/-! ## 2. The `NLCtx` builder (same shape as the landed leaf certificates) -/

/-- The standard box of a certificate. -/
def certBox (cert : NLICert 6) : Set (Fin 6 → ℝ) :=
  {x | ∀ i, ((cert.lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((cert.hi i).toQ : ℝ)}

/-- Build `NLCtx cert` from the four per-coordinate endpoint inequalities. -/
noncomputable def mkCtx (cert : NLICert 6)
    (hlo : ∀ i : Fin 6, ((cert.lo i).toQ : ℝ) ≤ ((cert.cq i).toQ : ℝ))
    (hhi : ∀ i : Fin 6, ((cert.cq i).toQ : ℝ) ≤ ((cert.hi i).toQ : ℝ))
    (hwlo : ∀ i : Fin 6,
      ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ))
    (hwhi : ∀ i : Fin 6,
      ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ)) :
    NLCtx cert where
  D := certBox cert
  c := fun i => ((cert.cq i).toQ : ℝ)
  wQ := fun i => (cert.wq i).toQ
  hc := fun i => ⟨hlo i, hhi i⟩
  hcdef := rfl
  hW := fun _ => rfl
  hconv := by
    intro x hx t ht i
    simp only [certBox, Set.mem_setOf_eq] at hx ⊢
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨ht0, ht1⟩ := ht
    have hc0 := hlo i
    have hc1 := hhi i
    have key : ((cert.cq i).toQ : ℝ) + t * (x i - ((cert.cq i).toQ : ℝ)) =
        (1 - t) * ((cert.cq i).toQ : ℝ) + t * x i := by ring
    rw [key]
    constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)
          (by linarith : (0 : ℝ) ≤ ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ)),
        mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ x i - ((cert.lo i).toQ : ℝ))]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)
          (by linarith : (0 : ℝ) ≤ ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ)),
        mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ ((cert.hi i).toQ : ℝ) - x i)]
  hw := by
    intro x hx i
    have h1 : ((cert.lo i).toQ : ℝ) ≤ x i := (hx i).1
    have h2 : x i ≤ ((cert.hi i).toQ : ℝ) := (hx i).2
    rw [abs_le]
    constructor
    · linarith [hwlo i, hlo i]
    · linarith [hwhi i, hhi i]

/-! ## 3. The tag-`0`–`6` checker slice -/

/-- The tag-`0`–`6` node precondition. -/
def preT (nd : NNode 6) : Bool := nodeOK nd && decide (nd.op ≤ 6)

/-- `stdStep` agrees with `evalStep` on the tag-`0`–`6` slice. -/
theorem hstepT (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) (X : Jet 6),
      preT nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, stdStep cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre h
  obtain ⟨hok, hop⟩ := Bool.and_eq_true_iff.mp hpre
  exact stdStep_sound cert ctx prev nd X hok (of_decide_eq_true hop) h

/-- **Leaf positivity** on the tag-`0`–`6` slice (the child-face terminal). -/
theorem leaf_pos_T (cert : NLICert 6) (ctx : NLCtx cert)
    (hchk : checkNLI6 preT cert = true) :
    ∀ x ∈ ctx.D, 0 < (sRoot cert ctx (stdStep cert ctx)).f x :=
  checkNLI6_sound preT cert ctx (stdStep cert ctx) (hstepT cert ctx) hchk

/-! ## 4. Function-level mirror of `stdStep` (tags `0`–`6`) -/

/-- The function-relevant projection of a node. -/
structure Shape6 where
  op : Nat
  a : Nat
  b : Nat
  p0 : QR
  deriving DecidableEq

/-- Project a node to its function-relevant shape. -/
def nodeShape (nd : NNode 6) : Shape6 :=
  ⟨nd.op, nd.a, nd.b, if nd.op = 0 then nd.p0 else dZero⟩

/-- Function-level mirror of `stdStep` on tags `0`–`6`. -/
noncomputable def fStep (prev : List ((Fin 6 → ℝ) → ℝ)) (s : Shape6) :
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
  | _ => none

/-- `fStep` produces exactly the `.f` of every `stdStep` success on tags `0`–`6`. -/
theorem stdStep_f (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 6 → ℝ) → ℝ))
      (nd : NNode 6),
      prev.map (·.f) = prevF → nd.op ≤ 6 → ∀ S, stdStep cert ctx prev nd = some S →
      ∃ sf, fStep prevF (nodeShape nd) = some sf ∧ S.f = sf
  | _, _, ⟨0, a, b, p0, p1, p2, p3, n0, n1, lit⟩, _, _, S, h => by
    simp only [stdStep, Option.some.injEq] at h
    cases h
    refine ⟨_, ?_, rfl⟩
    simp only [fStep, nodeShape, if_true]
  | prev, prevF, ⟨1, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, _, S, h => by
    subst hprev
    by_cases ha : a < 6
    · simp only [stdStep, dif_pos ha, Option.some.injEq] at h
      cases h
      refine ⟨_, ?_, rfl⟩
      simp only [fStep, nodeShape, dif_pos ha]
    · simp only [stdStep, dif_neg ha] at h
      exact absurd h (by simp)
  | prev, prevF, ⟨2, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, _, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev b
    cases hA : idxGetG prev a with
    | none =>
      simp only [stdStep, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        simp only [stdStep, hA, hB] at h
        exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = some B.f := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB, Option.some.injEq] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStep, nodeShape, hA'', hB'']
  | prev, prevF, ⟨3, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, _, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev b
    cases hA : idxGetG prev a with
    | none =>
      simp only [stdStep, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        simp only [stdStep, hA, hB] at h
        exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = some B.f := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB, Option.some.injEq] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStep, nodeShape, hA'', hB'']
  | prev, prevF, ⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, _, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev b
    cases hA : idxGetG prev a with
    | none =>
      simp only [stdStep, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        simp only [stdStep, hA, hB] at h
        exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = some B.f := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB, Option.some.injEq] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStep, nodeShape, hA'', hB'']
  | prev, prevF, ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, _, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    cases hA : idxGetG prev a with
    | none =>
      simp only [stdStep, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      by_cases han : dInvOK A.X.v && dInvOK (dVB cert.wq A.X)
      · simp only [stdStep, hA, dif_pos han, Option.some.injEq] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStep, nodeShape, hA'']
      · simp only [stdStep, hA] at h
        rw [dif_neg han] at h
        exact absurd h (by simp)
  | prev, prevF, ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩, hprev, _, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    cases hA : idxGetG prev a with
    | none =>
      simp only [stdStep, hA] at h
      exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      by_cases han : dSqrtOK A.X.v ⟨p0, p1⟩ && dSqrtOK (dVB cert.wq A.X) ⟨p2, p3⟩
      · simp only [stdStep, hA, dif_pos han, Option.some.injEq] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStep, nodeShape, hA'']
      · simp only [stdStep, hA] at h
        rw [dif_neg han] at h
        exact absurd h (by simp)
  | _, _, ⟨k + 7, a, b, p0, p1, p2, p3, n0, n1, lit⟩, _, hop, S, h => by
    have hop' : k + 7 ≤ 6 := hop
    omega

/-- Fold of the function-level mirror over a shape list. -/
def FoldS {α : Type} (step : List α → Shape6 → Option α) :
    List Shape6 → List α → Option (List α)
  | [], acc => some acc
  | s :: ss, acc =>
    match step acc s with
    | some x => FoldS step ss (x :: acc)
    | none => none

/-- Function fold alignment: the semantic fold's `.f` list is the `fStep` fold
on the shapes (same length/order). -/
theorem fold_map_f (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (nodes : List (NNode 6)) (prev : List (SJet ctx.D ctx.c ctx.wQ))
      (prevF : List ((Fin 6 → ℝ) → ℝ)),
      prev.map (·.f) = prevF → (∀ nd ∈ nodes, preT nd = true) →
      ∀ out, Fold (stdStep cert ctx) nodes prev = some out →
      ∃ outF, FoldS fStep (nodes.map nodeShape) prevF = some outF ∧ out.map (·.f) = outF
  | [], prev, prevF, hprev, _, out, h => by
    simp only [Fold, Option.some.injEq] at h
    exact ⟨prevF, rfl, by rw [← h]; exact hprev⟩
  | n :: ns, prev, prevF, hprev, hpre, out, h => by
    have hn : preT n = true := hpre n (by simp)
    have hns : ∀ nd ∈ ns, preT nd = true := fun nd hnd => hpre nd (by simp [hnd])
    obtain ⟨_, hop⟩ := Bool.and_eq_true_iff.mp hn
    have hop' : n.op ≤ 6 := of_decide_eq_true hop
    simp only [Fold] at h
    split at h
    · rename_i S hS
      obtain ⟨sf, hsf, hSf⟩ := stdStep_f cert ctx prev prevF n hprev hop' S hS
      obtain ⟨outF, houtF, hmap⟩ :=
        fold_map_f cert ctx ns (S :: prev) (sf :: prevF)
          (by simp only [List.map_cons, hSf, hprev]) hns out h
      refine ⟨outF, ?_, hmap⟩
      show FoldS fStep (nodeShape n :: ns.map nodeShape) prevF = some outF
      simp only [FoldS, hsf]
      exact houtF
    · exact absurd h (by simp)

/-- **Re-centring invariance of the DAG function**: two certificates with the
same node shapes (e.g. the parent box and the same DAG re-centred on a face
with `w_i = 0`) have the same `(sRoot ...).f`. -/
theorem sRoot_f_eq_of_shapes (cert : NLICert 6) (ctx : NLCtx cert)
    (cert' : NLICert 6) (ctx' : NLCtx cert')
    (hnodes : cert'.nodes = cert.nodes)
    (hpre : ∀ nd ∈ cert.nodes, preT nd = true)
    (hpre' : ∀ nd ∈ cert'.nodes, preT nd = true)
    {root : Jet 6} {rest : List (Jet 6)}
    (hfold : Fold (evalStep cert) cert.nodes [] = some (root :: rest))
    {root' : Jet 6} {rest' : List (Jet 6)}
    (hfold' : Fold (evalStep cert') cert'.nodes [] = some (root' :: rest')) :
    (sRoot cert' ctx' (stdStep cert' ctx')).f
      = (sRoot cert ctx (stdStep cert ctx)).f := by
  obtain ⟨outP, houtP, hmapP⟩ :=
    fold_sound (evalStep cert) (stdStep cert ctx) preT (hstepT cert ctx)
      cert.nodes [] [] hpre rfl (root :: rest) hfold
  obtain ⟨outC, houtC, hmapC⟩ :=
    fold_sound (evalStep cert') (stdStep cert' ctx') preT (hstepT cert' ctx')
      cert'.nodes [] [] hpre' rfl (root' :: rest') hfold'
  obtain ⟨outFP, hFP, hmapFP⟩ :=
    fold_map_f cert ctx cert.nodes [] [] rfl hpre outP houtP
  obtain ⟨outFC, hFC, hmapFC⟩ :=
    fold_map_f cert' ctx' cert'.nodes [] [] rfl hpre' outC houtC
  have hsame : outFP = outFC := by
    rw [hnodes] at hFC
    rw [hFP] at hFC
    exact Option.some.inj hFC
  have hmapEq : outP.map (·.f) = outC.map (·.f) := by
    rw [hmapFP, hsame, ← hmapFC]
  cases outP with
  | nil => simp at hmapP
  | cons r rs =>
    cases outC with
    | nil => simp at hmapC
    | cons r' rs' =>
      simp only [List.map_cons, List.cons.injEq] at hmapEq
      have hPf : (sRoot cert ctx (stdStep cert ctx)).f = r.f := by
        simp only [sRoot, houtP]
      have hCf : (sRoot cert' ctx' (stdStep cert' ctx')).f = r'.f := by
        simp only [sRoot, houtC]
      rw [hPf, hCf]
      exact hmapEq.1.symm

#print axioms dataRoot_eq_of_fold
#print axioms fold_exists_of_length
#print axioms sRoot_spec
#print axioms sRoot_spec_of_length
#print axioms mkCtx
#print axioms hstepT
#print axioms leaf_pos_T
#print axioms stdStep_f
#print axioms fold_map_f
#print axioms sRoot_f_eq_of_shapes

end IxpotpaPilot
end NLI6
end Kepler.Text.TaylorSecond
