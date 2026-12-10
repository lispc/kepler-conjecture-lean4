/-
Kepler.Text.TaylorSecond.NLI6.SegChain — lane `6d-segmented-fold-w1` (2026-11-30).

**Compressed head chain** — the second half of the segmented fold.

A full list comparison of a long *linear-sum* accumulator is depth-bound (each
`dAdd` level ≈ 16 depth units; measured: 11 adds decide, 21 fail).  The
terminal sum is therefore checked as a **chain of head-only segments over one
fixed literal base**:

```
Fold step firstSeg        base          = some (h1 :: _)
Fold step seg₂            (h1 :: base)  = some (h2 :: _)
...
Fold step seg_last        (h_{k-1} :: base) = some (last :: _)
```

The compressed accumulator `h :: base` is what the certificate's own `idxGetG`
expects for a linear sum: the chain reads its immediate predecessor (the head;
out-of-range indices are `Nat`-truncated to the head) and the terms (whose
cells sit in `base` at their original positions, because `nthOptG` counts from
the *end* of the accumulator).

Soundness (`foldLinksB_sound`) is local: given a semantic accumulator
`r :: baseSem` with `r.X = h` and `baseSem.map X = base`, the per-node
agreement `hstep` and the landed `fold_sound` produce the next semantic head
with `X = h'`.  Nothing here assumes that the compressed accumulator *is* the
literal full fold — every link is a kernel-evaluated fact.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.SegKit

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI)

set_option autoImplicit false

/-! ## The last element of a nonempty list (no `Inhabited` needed) -/

/-- The last element, given the head as the default. -/
def lastJet {n : Nat} (d : Jet n) : List (Jet n) → Jet n
  | [] => d
  | x :: xs => xs.foldl (fun _ y => y) x

theorem lastJet_cons {n : Nat} (d h : Jet n) : ∀ rest : List (Jet n),
    lastJet d (h :: rest) = lastJet h rest
  | [] => rfl
  | _ :: _ => rfl

/-! ## All-full segment chains (the arithmetic prefix) -/

/-- Fold every segment in full (`foldIsB`) from the previous literal hand-off;
returns the final accumulator. -/
def foldFullB {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n)) :
    List (List (NNode n)) → List (List (Jet n)) → List (Jet n) → Option (List (Jet n))
  | [], [], acc => some acc
  | seg :: segs, out :: outs, acc =>
    if foldIsB step seg acc out then foldFullB step segs outs out else none
  | _, _, _ => none

/-- **`foldFullB_sound`**: the chained full folds evaluate the flattened DAG. -/
theorem foldFullB_sound {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n)) :
    ∀ (segs : List (List (NNode n))) (outs : List (List (Jet n))) (acc res : List (Jet n)),
      segs.length = outs.length →
      foldFullB step segs outs acc = some res →
      Fold step segs.flatten acc = some res
  | [], [], acc, res, _, h => by
    simp only [foldFullB, Option.some.injEq] at h
    subst h
    simp only [List.flatten_nil, Fold]
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | seg :: segs, out :: outs, acc, res, hlen, h => by
    have hsplit : foldIsB step seg acc out = true ∧
        foldFullB step segs outs out = some res := by
      simp only [foldFullB] at h
      split at h
      · rename_i hb
        exact ⟨hb, h⟩
      · rename_i hb
        exact absurd h (by simp)
    obtain ⟨h1, h2⟩ := hsplit
    have hfold : Fold step seg acc = some out := foldIsB_sound step h1
    have hlen' : segs.length = outs.length := by simpa using hlen
    have hrec := foldFullB_sound step segs outs out res hlen' h2
    rw [List.flatten_cons, Fold_append, hfold]
    simpa only [Option.bind] using hrec

/-- The prefix chain, stated as a Bool aimed at a literal base. -/
def foldFullIsB {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n))
    (segs : List (List (NNode n))) (outs : List (List (Jet n))) (base : List (Jet n)) : Bool :=
  match foldFullB step segs outs [] with
  | some res => jetListEqB res base
  | none => false

theorem foldFullIsB_sound {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n))
    {segs : List (List (NNode n))} {outs : List (List (Jet n))} {base : List (Jet n)}
    (hlen : segs.length = outs.length)
    (h : foldFullIsB step segs outs base = true) :
    Fold step segs.flatten [] = some base := by
  unfold foldFullIsB at h
  split at h
  · rename_i res hres
    have := foldFullB_sound step segs outs [] res hlen hres
    rw [this, jetListEqB_eq h]
  · exact absurd h (by simp)

/-! ## The head chain over a fixed base -/

/-- The head chain: `hs = [h₁, …, hₖ]`; link `i` folds segment `i` from
`hᵢ :: base` and must produce the head `hᵢ₊₁` (so `hs` has one more element
than `segs`). -/
def foldLinksB {n : Nat} (step : List (Jet n) → NNode n → Option (Jet n))
    (base : List (Jet n)) : List (List (NNode n)) → List (Jet n) → Bool
  | [], _ => true
  | seg :: segs, h :: h' :: rest =>
    foldHeadIsB step seg (h :: base) h' && foldLinksB step base segs (h' :: rest)
  | _, _ => false

/-- **`foldLinksB_sound`**: every link is mirrored by the semantic step. -/
theorem foldLinksB_sound {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    (eStep : List (Jet n) → NNode n → Option (Jet n))
    (sStep : List (SJet D c wQ) → NNode n → Option (SJet D c wQ))
    (pre : NNode n → Bool)
    (hstep : ∀ (prev : List (SJet D c wQ)) (nd : NNode n) (X : Jet n), pre nd = true →
      eStep (prev.map (·.X)) nd = some X → ∃ S, sStep prev nd = some S ∧ S.X = X)
    (base : List (Jet n)) (baseSem : List (SJet D c wQ)) (hbase : baseSem.map (·.X) = base) :
    ∀ (segs : List (List (NNode n))) (h : Jet n) (rest : List (Jet n)) (r0 : SJet D c wQ),
      r0.X = h →
      rest.length = segs.length →
      (∀ nd ∈ segs.flatten, pre nd = true) →
      foldLinksB eStep base segs (h :: rest) = true →
      ∃ rLast : SJet D c wQ, rLast.X = lastJet h rest := by
  intro segs
  induction segs with
  | nil =>
    intro h rest r0 hr0 hlen _ _
    cases rest with
    | nil => exact ⟨r0, by simpa [lastJet] using hr0⟩
    | cons _ _ => simp at hlen
  | cons seg segs ih =>
    intro h rest r0 hr0 hlen hshape hcheck
    cases rest with
    | nil => simp at hlen
    | cons h' rest' =>
      have hsplit : foldHeadIsB eStep seg (h :: base) h' = true ∧
          foldLinksB eStep base segs (h' :: rest') = true := by
        have hh := hcheck
        simp only [foldLinksB] at hh
        exact Bool.and_eq_true_iff.mp hh
      obtain ⟨h1, h2⟩ := hsplit
      have hshape_seg : ∀ nd ∈ seg, pre nd = true := by
        intro nd hmem
        exact hshape nd (by simp [hmem])
      have hshape_rest : ∀ nd ∈ segs.flatten, pre nd = true := by
        intro nd hmem
        exact hshape nd (by
          simp only [List.flatten_cons, List.mem_append]
          exact Or.inr hmem)
      obtain ⟨ftail, hfoldData⟩ := foldHeadIsB_sound eStep h1
      have hacc : h :: base = (r0 :: baseSem).map (·.X) := by
        simp only [List.map_cons, hr0, hbase]
      obtain ⟨prev', hprev', hmap⟩ :=
        fold_sound eStep sStep pre hstep seg (r0 :: baseSem) (h :: base)
          hshape_seg hacc (h' :: ftail) hfoldData
      cases prev' with
      | nil => simp at hmap
      | cons r1 rs1 =>
        have hmap1 : r1.X = h' := by
          have hh := hmap
          simp only [List.map_cons, List.cons.injEq] at hh
          exact hh.1
        have hlen' : rest'.length = segs.length := by simpa using hlen
        have hres := ih h' rest' r1 hmap1 hlen' hshape_rest h2
        simpa only [lastJet_cons] using hres

/-! ## The concrete chain checker -/

/-- **The chain checker**: a full-compare prefix (all segments compared in full,
ending at the literal `base`), then the first head link from `base`, then the
head chain over `base`, then the terminal slack on the last head. -/
noncomputable def checkNLI6Chain {n : Nat} (pre : NNode n → Bool) (cert : NLICert n)
    (preSegs : List (List (NNode n))) (preOuts : List (List (Jet n)))
    (base : List (Jet n)) (firstSeg : List (NNode n)) (h0 : Jet n)
    (restSegs : List (List (NNode n))) (restHeads : List (Jet n)) : Bool :=
  nodesEqB (preSegs ++ (firstSeg :: restSegs)).flatten cert.nodes &&
  (preSegs ++ (firstSeg :: restSegs)).all (fun seg => seg.all pre) &&
  dBoxOK cert &&
  foldFullIsB (evalStep cert) preSegs preOuts base &&
  foldHeadIsB (evalStep cert) firstSeg base h0 &&
  foldLinksB (evalStep cert) base restSegs (h0 :: restHeads) &&
  dSlackOk cert.wq (lastJet h0 restHeads)

/-- **`checkNLI6Chain_sound`**: a passing chain certificate yields a semantic
root with the certified data, positive on the whole box. -/
theorem checkNLI6Chain_sound {n : Nat} (pre : NNode n → Bool) (cert : NLICert n)
    (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      pre nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep prev nd = some S ∧ S.X = X)
    (preSegs : List (List (NNode n))) (preOuts : List (List (Jet n)))
    (base : List (Jet n)) (firstSeg : List (NNode n)) (h0 : Jet n)
    (restSegs : List (List (NNode n))) (restHeads : List (Jet n))
    (hlen1 : preSegs.length = preOuts.length)
    (hlen2 : restHeads.length = restSegs.length)
    (hcheck : checkNLI6Chain pre cert preSegs preOuts base firstSeg h0 restSegs restHeads
      = true) :
    ∃ r : SJet ctx.D ctx.c ctx.wQ,
      r.X = lastJet h0 restHeads ∧ ∀ x ∈ ctx.D, 0 < r.f x := by
  unfold checkNLI6Chain at hcheck
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Bool.and_eq_true_iff,
    Bool.and_eq_true_iff, Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨hnodes, hshapeAll⟩, _hbox⟩, hfull⟩, hfirst⟩, hlinks⟩, hterm⟩ := hcheck
  have hnodes' : (preSegs ++ (firstSeg :: restSegs)).flatten = cert.nodes :=
    nodesEqB_eq hnodes
  -- shape precondition, per part of the segment list
  have hsplit : preSegs.all (fun seg => seg.all pre) = true ∧
      (firstSeg :: restSegs).all (fun seg => seg.all pre) = true := by
    have hh := hshapeAll
    rw [List.all_append] at hh
    exact Bool.and_eq_true_iff.mp hh
  have hsplit2 : firstSeg.all pre = true ∧ restSegs.all (fun seg => seg.all pre) = true := by
    have hh := hsplit.2
    rw [List.all_cons] at hh
    exact Bool.and_eq_true_iff.mp hh
  have memPre : ∀ nd ∈ preSegs.flatten, pre nd = true :=
    all_all_flatten pre preSegs hsplit.1
  have memFirst : ∀ nd ∈ firstSeg, pre nd = true :=
    fun nd hm => List.all_eq_true.mp hsplit2.1 nd hm
  have memRest : ∀ nd ∈ restSegs.flatten, pre nd = true :=
    all_all_flatten pre restSegs hsplit2.2
  -- the prefix fold is exactly `base`
  have hpre : Fold (evalStep cert) preSegs.flatten [] = some base :=
    foldFullIsB_sound (evalStep cert) hlen1 hfull
  obtain ⟨prevBase, _hprevBase, hmapBase⟩ :=
    fold_sound (evalStep cert) sStep pre hstep preSegs.flatten [] [] memPre rfl base hpre
  -- the first head link
  obtain ⟨ftail, hfoldFirst⟩ := foldHeadIsB_sound (evalStep cert) (by simpa using hfirst)
  obtain ⟨prev1, _hprev1, hmap1⟩ :=
    fold_sound (evalStep cert) sStep pre hstep firstSeg prevBase base
      memFirst hmapBase.symm (h0 :: ftail) hfoldFirst
  cases prev1 with
  | nil => simp at hmap1
  | cons r0 rs0 =>
    have hr0 : r0.X = h0 := by
      have hh := hmap1
      simp only [List.map_cons, List.cons.injEq] at hh
      exact hh.1
    obtain ⟨rLast, hrLast⟩ :=
      foldLinksB_sound (evalStep cert) sStep pre hstep base prevBase hmapBase
        restSegs h0 restHeads r0 hr0 hlen2 memRest (by simpa using hlinks)
    refine ⟨rLast, hrLast, ?_⟩
    have hsl : 0 < slackN rLast.J :=
      slack_of_checkN rLast.ok ctx.hW (by rw [hrLast]; exact hterm)
    exact pos_of_slackN rLast.J ctx.hconv ctx.hw hsl

end NLI6
end Kepler.Text.TaylorSecond
