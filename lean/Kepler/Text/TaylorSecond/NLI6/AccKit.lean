/-
Kepler.Text.TaylorSecond.NLI6.AccKit — lane `nli6d-repr-w1` (2026-11-30).

**Step 6: the accumulator-chain checker** — the third segmented layout, built
on the measured Step-5 wall.  The Step-5 record says the wall is per-op jet
*forcing*, and the compressed `h :: base` head chain cannot serve the tail
(`Nat.sub` truncation sends every read of a cell ≥ `base.length + 1` to the
head, so links whose nodes read fixed older cells fold over the wrong
operand).  This kit keeps the **full accumulator**, hands it over as a literal
list, and compares **only the new (top) cells** of every segment:

  Fold step seg₁ []          = some acc₁,  acc₁.take k₁ = outs₁  (compared)
  Fold step seg₂ acc₁        = some acc₂,  acc₂.take k₂ = outs₂  (compared)
  ...
  Fold step seg_m acc_{m-1}  = some acc_m, head = the root, slack > 0

Every cell is compared against its recomputation exactly once (no O(k²)
re-comparison — that is what made the Step-5 full compares bound at ≈ 60-89
cells per decision), and the accumulator between segments is only a literal
list whose cells are cheap to force.  `Nat.sub` addressing stays exact because
the accumulator length is the true fold length at every cut.

New declarations only (nothing landed is touched; `SegKit`/`SegChain` and the
Step-4 set are byte-identical):

* `fold_drop_eq` — the prepend invariant of the landed `Fold`;
* `foldTopIsB` / `foldTopIsB_sound` — one segment, top-cell compare;
* `accChainFold` / `accChainFold_sound` — the chain (accumulator as data);
* `checkNLI6Acc` / `checkNLI6Acc_sound` — the checker and its soundness
  (the conclusion is exactly `checkNLI_sound`'s).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.SegKit
import CellSound

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI)

set_option autoImplicit false

/-! ## The prepend invariant of `Fold` -/

/-- Folding `nodes` onto `acc` prepends exactly `nodes.length` cells:
the result's tail beyond `nodes.length` is `acc`. -/
theorem fold_drop_eq {α : Type} {n : Nat} (step : List α → NNode n → Option α) :
    ∀ (nodes : List (NNode n)) (acc acc' : List α),
      Fold step nodes acc = some acc' → acc'.drop nodes.length = acc
  | [], acc, acc', h => by
    simp only [Fold, Option.some.injEq] at h
    simp [h]
  | nd :: ns, acc, acc', h => by
    simp only [Fold] at h
    split at h
    · rename_i x hx
      have ih := fold_drop_eq step ns (x :: acc) acc' h
      have hlen : (nd :: ns).length = ns.length + 1 := by simp
      rw [hlen, List.drop_add_one_eq_tail_drop, ih]
      simp
    · exact absurd h (by simp)

/-! ## One segment: compare only the new (top) cells -/

/-- Fold one segment from the literal accumulator `acc`; require the emitted
`outs` to have the segment's length and to equal the accumulator's new top
cells.  (The length guard keeps the compare meaningful when `outs` is shorter
than the segment; both sides are kernel-visible `Nat`s.) -/
def foldTopIsB {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n))
    (seg : List (NNode n)) (acc outs : List (Jet n)) : Bool :=
  if outs.length = seg.length then
    match Fold step seg acc with
    | some acc' => jetListEqB (acc'.take outs.length) outs
    | none => false
  else false

/-- **`foldTopIsB_sound`**: a passing top-cell segment check evaluates the
segment to exactly `outs ++ acc`. -/
theorem foldTopIsB_sound {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n))
    {seg : List (NNode n)} {acc outs : List (Jet n)}
    (h : foldTopIsB step seg acc outs = true) :
    Fold step seg acc = some (outs ++ acc) := by
  unfold foldTopIsB at h
  split at h
  · rename_i hcond
    split at h
    · rename_i acc' hacc
      have htake : acc'.take outs.length = outs := jetListEqB_eq h
      have hdrop : acc'.drop seg.length = acc :=
        fold_drop_eq step seg acc acc' hacc
      have hlen : outs.length = seg.length := hcond
      rw [← hlen] at hdrop
      have hsplit : acc'.take outs.length ++ acc'.drop outs.length = acc' :=
        List.take_append_drop outs.length acc'
      rw [hacc, ← hsplit, htake, hdrop]
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ## The accumulator chain -/

/-- The chain: segment `i` folds from the accumulator built so far and must
produce the literal top cells `outs_i`; the new accumulator is `outs_i ++ acc`
(exactly what the fold produced, by `foldTopIsB_sound`). -/
def accChainFold {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n)) :
    List (List (NNode n)) → List (List (Jet n)) → List (Jet n) → Option (List (Jet n))
  | [], [], acc => some acc
  | seg :: segs, outs :: outss, acc =>
    if foldTopIsB step seg acc outs
    then accChainFold step segs outss (outs ++ acc) else none
  | _, _, _ => none

/-- **`accChainFold_sound`**: a passing chain evaluates the flattened DAG to
the chained accumulator. -/
theorem accChainFold_sound {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n)) :
    ∀ (segs : List (List (NNode n))) (outs : List (List (Jet n))) (acc res : List (Jet n)),
      segs.length = outs.length →
      accChainFold step segs outs acc = some res →
      Fold step segs.flatten acc = some res
  | [], [], acc, res, _, h => by
    simp only [accChainFold, Option.some.injEq] at h
    subst h
    simp only [List.flatten_nil, Fold]
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | seg :: segs, outs :: outss, acc, res, hlen, h => by
    simp only [accChainFold] at h
    split at h
    · rename_i hb
      have hfold : Fold step seg acc = some (outs ++ acc) := foldTopIsB_sound step hb
      have hlen' : segs.length = outss.length := by simpa using hlen
      have hrec := accChainFold_sound step segs outss (outs ++ acc) res hlen' h
      rw [List.flatten_cons, Fold_append, hfold]
      exact hrec
    · exact absurd h (by simp)

/-! ## The checker and its soundness -/

/-- **The accumulator-chain 6D checker**: the segments must concatenate to the
certificate's node list (Bool-checked), every node must satisfy the shape
precondition, the box must be ordered, the chain must evaluate (top-cell
compares, chained literal accumulators), and the root's slack (the head of the
final accumulator) must be positive. -/
noncomputable def checkNLI6Acc {n : Nat} (pre : NNode n → Bool) (cert : NLICert n)
    (segs : List (List (NNode n))) (outs : List (List (Jet n))) : Bool :=
  nodesEqB segs.flatten cert.nodes && segs.all (fun seg => seg.all pre) &&
    dBoxOK cert &&
    (match accChainFold (evalStep cert) segs outs [] with
     | some (root :: _) => dSlackOk cert.wq root
     | _ => false)

/-- **`checkNLI6Acc_sound`**: a passing accumulator-chain certificate proves
the semantic root positive on the whole box.  (The statement is exactly
`checkNLI_sound`'s conclusion.) -/
theorem checkNLI6Acc_sound {n : Nat} (pre : NNode n → Bool) (cert : NLICert n)
    (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      pre nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep prev nd = some S ∧ S.X = X)
    (segs : List (List (NNode n))) (outs : List (List (Jet n)))
    (hlen : segs.length = outs.length)
    (hcheck : checkNLI6Acc pre cert segs outs = true) :
    ∀ x ∈ ctx.D, 0 < (sRoot cert ctx sStep).f x := by
  unfold checkNLI6Acc at hcheck
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hcheck
  obtain ⟨⟨⟨hnodes, hshape⟩, _hbox⟩, hterm⟩ := hcheck
  have hnodes' : segs.flatten = cert.nodes := nodesEqB_eq hnodes
  have hshape' : ∀ nd ∈ cert.nodes, pre nd = true := by
    rw [← hnodes']
    exact all_all_flatten pre segs hshape
  generalize hchain : accChainFold (evalStep cert) segs outs [] = r at hterm
  cases r with
  | none => simp at hterm
  | some acc =>
    cases acc with
    | nil => simp at hterm
    | cons root rest =>
      simp only [] at hterm
      have hfold : Fold (evalStep cert) segs.flatten [] = some (root :: rest) :=
        accChainFold_sound (evalStep cert) segs outs [] (root :: rest) hlen hchain
      rw [hnodes'] at hfold
      obtain ⟨prev', hprev', hmap⟩ :=
        fold_sound (evalStep cert) sStep pre hstep cert.nodes [] [] hshape' rfl
          (root :: rest) hfold
      cases prev' with
      | nil => simp at hmap
      | cons r0 rs =>
        have hr : r0.X = root := by
          have hh := hmap
          simp only [List.map_cons, List.cons.injEq] at hh
          exact hh.1
        have hsl : 0 < slackN r0.J :=
          slack_of_checkN r0.ok ctx.hW (by rw [hr]; exact hterm)
        have hpos : ∀ x ∈ ctx.D, 0 < r0.f x := pos_of_slackN r0.J ctx.hconv ctx.hw hsl
        intro x hx
        simpa only [sRoot, hprev'] using hpos x hx

/-- The root-anchored checker: the chain check plus a literal comparison of
the final accumulator's head against `root` (the leaf-facing form; the
existential soundness statement below never mentions `sRoot`, so the concrete
instantiation does not trip the Step-4 elaboration wall). -/
noncomputable def checkNLI6AccRoot {n : Nat} (pre : NNode n → Bool) (cert : NLICert n)
    (segs : List (List (NNode n))) (outs : List (List (Jet n))) (root : Jet n) : Bool :=
  checkNLI6Acc pre cert segs outs &&
    (match accChainFold (evalStep cert) segs outs [] with
     | some (r :: _) => jetEqB r root
     | _ => false)

/-- **`checkNLI6AccRoot_sound`**: a passing root-anchored chain certificate
yields a semantic jet whose data is exactly the literal `root` and whose
function is positive on the whole box. -/
theorem checkNLI6AccRoot_sound {n : Nat} (pre : NNode n → Bool) (cert : NLICert n)
    (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      pre nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep prev nd = some S ∧ S.X = X)
    (segs : List (List (NNode n))) (outs : List (List (Jet n))) (root : Jet n)
    (hlen : segs.length = outs.length)
    (hcheck : checkNLI6AccRoot pre cert segs outs root = true) :
    ∃ r : SJet ctx.D ctx.c ctx.wQ,
      r.X = root ∧ ∀ x ∈ ctx.D, 0 < r.f x := by
  unfold checkNLI6AccRoot at hcheck
  rw [Bool.and_eq_true_iff] at hcheck
  obtain ⟨hacc, hroot⟩ := hcheck
  have hpos := checkNLI6Acc_sound pre cert ctx sStep hstep segs outs hlen hacc
  unfold checkNLI6Acc at hacc
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hacc
  obtain ⟨⟨⟨hnodes, hshapeAll⟩, _⟩, _⟩ := hacc
  have hnodesEq : segs.flatten = cert.nodes := nodesEqB_eq hnodes
  generalize hchain : accChainFold (evalStep cert) segs outs [] = r at hroot
  cases r with
  | none => simp at hroot
  | some acc =>
    cases acc with
    | nil => simp at hroot
    | cons r0 rest =>
      simp only [] at hroot
      have hroot' : r0 = root := jetEqB_eq hroot
      have hfold : Fold (evalStep cert) segs.flatten [] = some (r0 :: rest) :=
        accChainFold_sound (evalStep cert) segs outs [] (r0 :: rest) hlen hchain
      rw [hnodesEq] at hfold
      have hshape' : ∀ nd ∈ cert.nodes, pre nd = true := by
        rw [← hnodesEq]
        exact all_all_flatten pre segs hshapeAll
      obtain ⟨prev', hprev', hmap⟩ :=
        fold_sound (evalStep cert) sStep pre hstep cert.nodes [] []
          hshape' rfl (r0 :: rest) hfold
      cases prev' with
      | nil => simp at hmap
      | cons rS rs =>
        have hrS : rS.X = r0 := by
          have hh := hmap
          simp only [List.map_cons, List.cons.injEq] at hh
          exact hh.1
        refine ⟨rS, by rw [hrS, hroot'], ?_⟩
        intro x hx
        have hx' := hpos x hx
        simpa only [sRoot, hprev'] using hx'

/-! ## The cell bridge (wall-free existential form) -/

/-- The box-level accumulator-chain checker over a cell of boxes (each box
carries its own certificate, segmentation, outs and root literal). -/
noncomputable def checkBoxAcc {n : Nat} {β : Type} (pre : NNode n → Bool)
    (certOf : β → NLICert n) (segsOf : β → List (List (NNode n)))
    (outsOf : β → List (List (Jet n))) (rootOf : β → Jet n) (b : β) : Bool :=
  checkNLI6AccRoot pre (certOf b) (segsOf b) (outsOf b) (rootOf b)

/-- Per-box soundness of the acc checker (the existential, `sRoot`-free
conclusion of `checkNLI6AccRoot_sound`). -/
theorem checkBoxAcc_sound {n : Nat} {β : Type} (pre : NNode n → Bool)
    (certOf : β → NLICert n)
    (ctxOf : (b : β) → NLCtx (certOf b))
    (sStepOf : (b : β) →
      List (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ) → NNode n →
      Option (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ))
    (hstep : ∀ (b : β)
      (prev : List (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ))
      (nd : NNode n) (X : Jet n), pre nd = true →
      evalStep (certOf b) (prev.map (·.X)) nd = some X →
      ∃ S, sStepOf b prev nd = some S ∧ S.X = X)
    (segsOf : β → List (List (NNode n))) (outsOf : β → List (List (Jet n)))
    (rootOf : β → Jet n)
    (hlenOf : ∀ b, (segsOf b).length = (outsOf b).length)
    (b : β) (hcheck : checkBoxAcc pre certOf segsOf outsOf rootOf b = true) :
    ∃ r : SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ,
      r.X = rootOf b ∧ ∀ x ∈ (ctxOf b).D, 0 < r.f x :=
  checkNLI6AccRoot_sound pre (certOf b) (ctxOf b) (sStepOf b) (hstep b)
    (segsOf b) (outsOf b) (rootOf b) (hlenOf b) hcheck

/-- **Cell-level 6D soundness (acc checker, existential form)**: the exact
`CellSound.checkCell_sound_exists` bridge, fed by `checkBoxAcc_sound`; no
statement mentions `sRoot`, so the concrete instantiations do not trip the
Step-4 elaboration wall. -/
theorem checkCellAcc_sound_exists {n : Nat} {β : Type} (pre : NNode n → Bool)
    (certOf : β → NLICert n)
    (ctxOf : (b : β) → NLCtx (certOf b))
    (sStepOf : (b : β) →
      List (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ) → NNode n →
      Option (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ))
    (hstep : ∀ (b : β)
      (prev : List (SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ))
      (nd : NNode n) (X : Jet n), pre nd = true →
      evalStep (certOf b) (prev.map (·.X)) nd = some X →
      ∃ S, sStepOf b prev nd = some S ∧ S.X = X)
    (segsOf : β → List (List (NNode n))) (outsOf : β → List (List (Jet n)))
    (rootOf : β → Jet n)
    (hlenOf : ∀ b, (segsOf b).length = (outsOf b).length)
    {D : Set (Fin n → ℝ)} {bs : List β}
    (hcover : ∀ x ∈ D, ∃ b ∈ bs, x ∈ (ctxOf b).D)
    (hcheck : CellSound.checkCell (checkBoxAcc pre certOf segsOf outsOf rootOf) bs = true) :
    ∀ x ∈ D, ∃ b ∈ bs, x ∈ (ctxOf b).D ∧
      ∃ r : SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ,
        r.X = rootOf b ∧ ∀ y ∈ (ctxOf b).D, 0 < r.f y :=
  CellSound.checkCell_sound_exists
    (checkBoxAcc pre certOf segsOf outsOf rootOf)
    (fun b => (ctxOf b).D)
    (fun b _ => ∃ r : SJet (ctxOf b).D (ctxOf b).c (ctxOf b).wQ,
      r.X = rootOf b ∧ ∀ y ∈ (ctxOf b).D, 0 < r.f y)
    (fun b _ hbc => by
      obtain ⟨r, hrX, hrpos⟩ :=
        checkBoxAcc_sound pre certOf ctxOf sStepOf hstep segsOf outsOf rootOf
          hlenOf b hbc
      exact fun x _ => ⟨r, hrX, hrpos⟩)
    hcover hcheck

#print axioms fold_drop_eq
#print axioms foldTopIsB_sound
#print axioms accChainFold_sound
#print axioms checkNLI6Acc_sound
#print axioms checkNLI6AccRoot_sound
#print axioms checkBoxAcc_sound
#print axioms checkCellAcc_sound_exists

end NLI6
end Kepler.Text.TaylorSecond
