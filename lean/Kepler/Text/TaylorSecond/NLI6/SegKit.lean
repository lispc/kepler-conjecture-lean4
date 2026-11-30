/-
Kepler.Text.TaylorSecond.NLI6.SegKit — lane `6d-segmented-fold-w1` (2026-11-30).

**Step 5: the segmented fold** — a new, additive checker that decides the
certificate DAG in *segments* with literal accumulator hand-offs, so that no
single kernel decision ever traverses the whole accumulator.

Everything here is new (no landed declaration is touched):

* `Fold_append` — the composition law of the landed `Fold` (Sound.lean);
* `qrEqB` / `qiEqB` / `jetEqB` / `jetListEqB` / `nodeEqB` / `nodesEqB` —
  Bool-valued structural equality (`QR`/`QI` derive `DecidableEq`; `Jet n`
  stores `Fin n → QI` fields, so it has no instance and is compared channel by
  channel); each comes with a soundness lemma `…_eq : … = true → … = …`;
* `foldIsB` / `foldHeadIsB` — one segment: fold from the literal accumulator
  and compare the result (fully, resp. head-only) with a literal;
* `foldSegsB` — the segment chain: every segment starts from the *literal*
  hand-off of the previous one, and only the last one compares heads;
* `checkNLI6Seg` — the segmented checker (same terminal `dSlackOk`);
* `checkNLI6Seg_sound` — a passing segmented certificate proves the semantic
  root positive on the box (the conclusion is exactly `checkNLI_sound`'s).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.Sound

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI)

set_option autoImplicit false

/-! ## Composition of the landed fold -/

/-- **`Fold_append`**: folding a concatenation is the chained fold. -/
theorem Fold_append {α : Type} {n : Nat} (step : List α → NNode n → Option α) :
    ∀ (l₁ l₂ : List (NNode n)) (acc : List α),
      Fold step (l₁ ++ l₂) acc = (Fold step l₁ acc).bind (fun a => Fold step l₂ a)
  | [], l₂, acc => by simp only [List.nil_append, Fold, Option.bind]
  | nd :: ns, l₂, acc => by
    rw [List.cons_append]
    simp only [Fold]
    split
    · rename_i x _hx
      rw [Fold_append step ns l₂ (x :: acc)]
    · rfl

/-! ## Bool-valued structural equality on the data types -/

/-- Rational endpoint equality. -/
def qrEqB (a b : QR) : Bool := decide (a = b)

theorem qrEqB_eq {a b : QR} (h : qrEqB a b = true) : a = b := of_decide_eq_true h

/-- Interval equality. -/
def qiEqB (a b : QI) : Bool := decide (a = b)

theorem qiEqB_eq {a b : QI} (h : qiEqB a b = true) : a = b := of_decide_eq_true h

/-- `Jet n` equality: value, all `n` gradient channels, all `n × n` Hessian
entries (the stored matrix is compared entrywise; `eL` is a read of it). -/
def jetEqB {n : Nat} (a b : Jet n) : Bool :=
  qiEqB a.v b.v &&
  (List.finRange n).all (fun i => qiEqB (a.g i) (b.g i)) &&
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => qiEqB (a.e i j) (b.e i j)))

theorem jetEqB_eq {n : Nat} {a b : Jet n} (h : jetEqB a b = true) : a = b := by
  simp only [jetEqB, Bool.and_eq_true] at h
  obtain ⟨⟨hv, hg⟩, he⟩ := h
  have hv' : a.v = b.v := qiEqB_eq hv
  have hg' : a.g = b.g := by
    funext i
    exact qiEqB_eq (List.all_eq_true.mp hg i (List.mem_finRange i))
  have he' : a.e = b.e := by
    funext i j
    exact qiEqB_eq (List.all_eq_true.mp (List.all_eq_true.mp he i (List.mem_finRange i))
      j (List.mem_finRange j))
  cases a; cases b
  simp only [Jet.mk.injEq]
  exact ⟨hv', hg', he'⟩

/-- List-of-jets equality. -/
def jetListEqB {n : Nat} : List (Jet n) → List (Jet n) → Bool
  | [], [] => true
  | a :: as, b :: bs => jetEqB a b && jetListEqB as bs
  | _, _ => false

theorem jetListEqB_eq {n : Nat} : ∀ {a b : List (Jet n)}, jetListEqB a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [jetListEqB, Bool.and_eq_true] at h
    rw [jetEqB_eq h.1, jetListEqB_eq h.2]
  | [], _ :: _, h => by simp [jetListEqB] at h
  | _ :: _, [], h => by simp [jetListEqB] at h

/-- `NNode` equality (op, the two operand indices, the four endpoint brackets,
the two `sqrt` witnesses, and the literal `Jet`). -/
def nodeEqB {n : Nat} (a b : NNode n) : Bool :=
  decide (a.op = b.op) && decide (a.a = b.a) && decide (a.b = b.b) &&
  qrEqB a.p0 b.p0 && qrEqB a.p1 b.p1 && qrEqB a.p2 b.p2 && qrEqB a.p3 b.p3 &&
  decide (a.n0 = b.n0) && decide (a.n1 = b.n1) && jetEqB a.lit b.lit

theorem nodeEqB_eq {n : Nat} {a b : NNode n} (h : nodeEqB a b = true) : a = b := by
  simp only [nodeEqB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have h4' := qrEqB_eq h4
  have h5' := qrEqB_eq h5
  have h6' := qrEqB_eq h6
  have h7' := qrEqB_eq h7
  have h10' := jetEqB_eq h10
  cases a; cases b
  simp only [NNode.mk.injEq]
  exact ⟨h1, h2, h3, h4', h5', h6', h7', h8, h9, h10'⟩

/-- List-of-nodes equality. -/
def nodesEqB {n : Nat} : List (NNode n) → List (NNode n) → Bool
  | [], [] => true
  | a :: as, b :: bs => nodeEqB a b && nodesEqB as bs
  | _, _ => false

theorem nodesEqB_eq {n : Nat} : ∀ {a b : List (NNode n)}, nodesEqB a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [nodesEqB, Bool.and_eq_true] at h
    rw [nodeEqB_eq h.1, nodesEqB_eq h.2]
  | [], _ :: _, h => by simp [nodesEqB] at h
  | _ :: _, [], h => by simp [nodesEqB] at h

/-! ## One segment -/

/-- Fold one segment from the literal accumulator `acc` and compare the whole
result with the literal `out`. -/
def foldIsB {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n))
    (nodes : List (NNode n)) (acc out : List (Jet n)) : Bool :=
  match Fold step nodes acc with
  | some acc' => jetListEqB acc' out
  | none => false

theorem foldIsB_sound {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n))
    {nodes : List (NNode n)} {acc out : List (Jet n)}
    (h : foldIsB step nodes acc out = true) : Fold step nodes acc = some out := by
  unfold foldIsB at h
  split at h
  · rename_i acc' hacc
    rw [hacc, jetListEqB_eq h]
  · exact absurd h (by simp)

/-- Fold one segment from the literal accumulator `acc` and compare only the
head of the result (the root) with the literal `root`. -/
def foldHeadIsB {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n))
    (nodes : List (NNode n)) (acc : List (Jet n)) (root : Jet n) : Bool :=
  match Fold step nodes acc with
  | some (r :: _) => jetEqB r root
  | _ => false

theorem foldHeadIsB_sound {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n))
    {nodes : List (NNode n)} {acc : List (Jet n)} {root : Jet n}
    (h : foldHeadIsB step nodes acc root = true) :
    ∃ rest, Fold step nodes acc = some (root :: rest) := by
  unfold foldHeadIsB at h
  split at h
  · rename_i r rest hacc
    rw [hacc, jetEqB_eq h]
    exact ⟨rest, rfl⟩
  · exact absurd h (by simp)

/-! ## The segment chain -/

/-- Chain the segments: each non-final segment is folded from the previous
literal hand-off and compared in full; the final segment only compares its
head (the root), so the last accumulator is never emitted as a literal. -/
def foldSegsB {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n)) :
    List (List (NNode n)) → List (List (Jet n)) → List (Jet n) → Jet n → Bool
  | [], _, _, _ => false
  | [seg], [], acc, root => foldHeadIsB step seg acc root
  | [_], _ :: _, _, _ => false
  | _ :: _ :: _, [], _, _ => false
  | seg :: seg₂ :: segs, out :: outs, acc, root =>
    foldIsB step seg acc out && foldSegsB step (seg₂ :: segs) outs out root

/-- **`foldSegsB_sound`**: a passing segment chain evaluates the flattened DAG
to a list whose head is the literal root. -/
theorem foldSegsB_sound {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n)) :
    ∀ (segs : List (List (NNode n))) (outs : List (List (Jet n))) (acc : List (Jet n))
      (root : Jet n),
      segs.length = outs.length + 1 →
      foldSegsB step segs outs acc root = true →
      ∃ rest, Fold step segs.flatten acc = some (root :: rest)
  | [], _, _, _, _, h => by simp [foldSegsB] at h
  | [seg], [], acc, root, _, h => by
    have h' : foldHeadIsB step seg acc root = true := by
      simpa only [foldSegsB] using h
    have := foldHeadIsB_sound step h'
    simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using this
  | [_], _ :: _, _, _, _, h => by simp [foldSegsB] at h
  | _ :: _ :: _, [], _, _, _, h => by simp [foldSegsB] at h
  | seg :: seg₂ :: segs, out :: outs, acc, root, hlen, h => by
    have h' : (foldIsB step seg acc out
        && foldSegsB step (seg₂ :: segs) outs out root) = true := h
    have h1 : Fold step seg acc = some out :=
      foldIsB_sound step (Bool.and_eq_true_iff.mp h' |>.1)
    have hlen' : (seg₂ :: segs).length = outs.length + 1 := by
      simp only [List.length_cons] at hlen ⊢
      omega
    obtain ⟨rest, hrest⟩ :=
      foldSegsB_sound step (seg₂ :: segs) outs out root hlen'
        (Bool.and_eq_true_iff.mp h' |>.2)
    refine ⟨rest, ?_⟩
    rw [List.flatten_cons, Fold_append, h1]
    simpa only [Option.bind] using hrest

/-- **The segmented 6D checker**: the segments must concatenate to the
certificate's node list (Bool-checked), every node must satisfy the shape
precondition, the box must be ordered, the segment chain must evaluate to the
literal root, and the terminal slack of the root must be positive. -/
noncomputable def checkNLI6Seg {n : Nat} (pre : NNode n → Bool) (cert : NLICert n)
    (segs : List (List (NNode n))) (outs : List (List (Jet n))) (root : Jet n) : Bool :=
  nodesEqB segs.flatten cert.nodes && segs.all (fun seg => seg.all pre) &&
  dBoxOK cert && foldSegsB (evalStep cert) segs outs [] root &&
  dSlackOk cert.wq root

/-- `all` over the segments gives the shape precondition on the flattened list. -/
theorem all_all_flatten {n : Nat} (pre : NNode n → Bool) :
    ∀ (segs : List (List (NNode n))), segs.all (fun seg => seg.all pre) = true →
      ∀ nd ∈ segs.flatten, pre nd = true
  | [], _, nd, hmem => by simp at hmem
  | seg :: segs, h, nd, hmem => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatten_cons, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact List.all_eq_true.mp h.1 nd h1
    · exact all_all_flatten pre segs h.2 nd h2

/-- **`checkNLI6Seg_sound`**: a passing segmented certificate proves the
semantic root positive on the whole box.  (The statement is exactly
`checkNLI_sound`'s conclusion; the hypothesis is the segmented data check.) -/
theorem checkNLI6Seg_sound {n : Nat} (pre : NNode n → Bool) (cert : NLICert n)
    (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      pre nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep prev nd = some S ∧ S.X = X)
    (segs : List (List (NNode n))) (outs : List (List (Jet n))) (root : Jet n)
    (hlen : segs.length = outs.length + 1)
    (hcheck : checkNLI6Seg pre cert segs outs root = true) :
    ∀ x ∈ ctx.D, 0 < (sRoot cert ctx sStep).f x := by
  unfold checkNLI6Seg at hcheck
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Bool.and_eq_true_iff,
    Bool.and_eq_true_iff] at hcheck
  obtain ⟨⟨⟨⟨hnodes, hshape⟩, _hbox⟩, hfold⟩, hterm⟩ := hcheck
  have hnodes' : segs.flatten = cert.nodes := nodesEqB_eq hnodes
  have hshape' : ∀ nd ∈ cert.nodes, pre nd = true := by
    rw [← hnodes']
    exact all_all_flatten pre segs hshape
  have hfold' : ∃ rest, Fold (evalStep cert) cert.nodes [] = some (root :: rest) := by
    rw [← hnodes']
    exact foldSegsB_sound (evalStep cert) segs outs [] root hlen hfold
  obtain ⟨rest, hroot⟩ := hfold'
  obtain ⟨prev', hprev', hmap⟩ :=
    fold_sound (evalStep cert) sStep pre hstep cert.nodes [] [] hshape' rfl
      (root :: rest) hroot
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

end NLI6
end Kepler.Text.TaylorSecond
