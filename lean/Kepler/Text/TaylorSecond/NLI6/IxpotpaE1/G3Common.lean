/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Common — lane `ixpotpa-e1-close-w1` (2026-12-08).

Shared 3D box/tree cover (`Box3`, `PosTree3` with strict-upper-bound tracking),
single-decision `boxOkB3` context builder, packed K2 leaf terminals (`leafG3M1`, `leafG3M0`),
and zero-certificate pruning terminals (`symPruned3`, `etaPruned3`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3AlignM1
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3AlignM0
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace IxpotpaE1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero QR.toQ toQ_le toQ_lt toQ_sub toQ_dZero)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit (mkCtx nliBox)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. 3D exact-rational boxes and strict-upper-bound cover trees -/

structure Box3 where
  lo : Fin 3 → QR
  hi : Fin 3 → QR

namespace Box3

def mem (b : Box3) (x : Fin 3 → ℝ) : Prop :=
  ∀ i, ((b.lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((b.hi i).toQ : ℝ)

def memS (b : Box3) (shi : Fin 3 → Bool) (x : Fin 3 → ℝ) : Prop :=
  ∀ i, ((b.lo i).toQ : ℝ) ≤ x i ∧
    (if shi i then x i < ((b.hi i).toQ : ℝ) else x i ≤ ((b.hi i).toQ : ℝ))

theorem mem_of_memS {b : Box3} {shi : Fin 3 → Bool} {x : Fin 3 → ℝ}
    (h : b.memS shi x) : b.mem x := by
  intro i
  obtain ⟨hl, hr⟩ := h i
  refine ⟨hl, ?_⟩
  by_cases hs : shi i = true
  · rw [if_pos hs] at hr; exact le_of_lt hr
  · rw [if_neg hs] at hr; exact hr

theorem memS_false_of_mem {b : Box3} {x : Fin 3 → ℝ} (h : b.mem x) :
    b.memS (fun _ => false) x := by
  intro i
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact h i

end Box3

def splitOK3 (b bl br : Box3) (d : Fin 3) (c : QR) : Prop :=
  (∀ i, i ≠ d → bl.lo i = b.lo i ∧ bl.hi i = b.hi i ∧
                br.lo i = b.lo i ∧ br.hi i = b.hi i) ∧
  (bl.lo d = b.lo d ∧ bl.hi d = c ∧ br.lo d = c ∧ br.hi d = b.hi d)

def splitOKB3 (b bl br : Box3) (d : Fin 3) (c : QR) : Bool :=
  ((List.finRange 3).all fun i =>
      decide (i ≠ d → bl.lo i = b.lo i ∧ bl.hi i = b.hi i ∧
                        br.lo i = b.lo i ∧ br.hi i = b.hi i)) &&
    decide (bl.lo d = b.lo d ∧ bl.hi d = c ∧ br.lo d = c ∧ br.hi d = b.hi d)

theorem splitOKB3_sound {b bl br : Box3} {d : Fin 3} {c : QR}
    (h : splitOKB3 b bl br d c = true) : splitOK3 b bl br d c := by
  simp only [splitOKB3, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun i hi => of_decide_eq_true (h.1 i (List.mem_finRange i)) hi,
    of_decide_eq_true h.2⟩

def shiSplitOKB3 (shi shil shir : Fin 3 → Bool) (d : Fin 3) : Bool :=
  (List.finRange 3).all fun i =>
    decide (shil i = (if i = d then true else shi i) ∧ shir i = shi i)

inductive PosTree3 (P : (Fin 3 → ℝ) → Prop) where
  | leaf (b : Box3) (shi : Fin 3 → Bool) (h : ∀ x, b.memS shi x → P x) : PosTree3 P
  | node (b : Box3) (shi : Fin 3 → Bool) (d : Fin 3) (c : QR)
      (l r : PosTree3 P) : PosTree3 P

namespace PosTree3

def box {P : (Fin 3 → ℝ) → Prop} : PosTree3 P → Box3
  | .leaf b _ _ => b
  | .node b _ _ _ _ _ => b

def shi {P : (Fin 3 → ℝ) → Prop} : PosTree3 P → (Fin 3 → Bool)
  | .leaf _ s _ => s
  | .node _ s _ _ _ _ => s

def coversB {P : (Fin 3 → ℝ) → Prop} : PosTree3 P → Bool
  | .leaf _ _ _ => true
  | .node b s d c l r =>
      splitOKB3 b l.box r.box d c && shiSplitOKB3 s l.shi r.shi d &&
        l.coversB && r.coversB

theorem covers_point {P : (Fin 3 → ℝ) → Prop} (t : PosTree3 P)
    (hcov : t.coversB = true) {x : Fin 3 → ℝ} (hx : t.box.memS t.shi x) : P x := by
  induction t with
  | leaf b s hb => exact hb x hx
  | node b s d c l r ihl ihr =>
    have h' : (splitOKB3 b l.box r.box d c && shiSplitOKB3 s l.shi r.shi d &&
        l.coversB && r.coversB) = true := hcov
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨hs, hshi⟩, hl⟩, hr⟩ := h'
    have hs' := splitOKB3_sound hs
    have hshi' : ∀ i, l.shi i = (if i = d then true else s i) ∧ r.shi i = s i := fun i =>
      of_decide_eq_true (List.all_eq_true.mp hshi i (List.mem_finRange i))
    by_cases hcase : x d < (c.toQ : ℝ)
    · refine ihl hl ?_
      intro i
      rw [(hshi' i).1]
      by_cases hid : i = d
      · subst hid
        simp only [↓reduceIte]
        exact ⟨by rw [hs'.2.1]; exact (hx i).1, by rw [hs'.2.2.1]; exact hcase⟩
      · simp only [if_neg hid]
        obtain ⟨h1, h2, _, _⟩ := hs'.1 i hid
        rw [h1, h2]; exact hx i
    · refine ihr hr ?_
      intro i
      rw [(hshi' i).2]
      by_cases hid : i = d
      · subst hid
        exact ⟨by rw [hs'.2.2.2.1]; exact le_of_not_gt hcase,
          by rw [hs'.2.2.2.2]; exact (hx i).2⟩
      · obtain ⟨_, _, h3, h4⟩ := hs'.1 i hid
        rw [h3, h4]; exact hx i

end PosTree3

/-! ## 2. Certificate builders and single-decision `boxOkB3` -/

def mkCert3M1 (lo hi cq wq : Fin 3 → QR) (s0 s1 s2 s3 cTgt : QR) : NLICert 3 where
  lo := lo
  hi := hi
  cq := cq
  wq := wq
  nodes := nodesM1 s0 s1 s2 s3 cTgt

def mkCert3M0 (lo hi cq wq : Fin 3 → QR) (s0 s1 s2 s3 cTgt : QR) : NLICert 3 where
  lo := lo
  hi := hi
  cq := cq
  wq := wq
  nodes := nodesM0 s0 s1 s2 s3 cTgt

def boxOkB3 (lo hi cq wq : Fin 3 → QR) : Bool :=
  (List.finRange 3).all (fun i =>
    (lo i).le (cq i) && (cq i).le (hi i) &&
    ((cq i).sub (lo i)).le (wq i) && ((hi i).sub (cq i)).le (wq i) &&
    dZero.le (wq i))

theorem boxOkB3_all {lo hi cq wq : Fin 3 → QR} (h : boxOkB3 lo hi cq wq = true) (i : Fin 3) :
    (lo i).toQ ≤ (cq i).toQ ∧ (cq i).toQ ≤ (hi i).toQ ∧
    (cq i).toQ - (lo i).toQ ≤ (wq i).toQ ∧ (hi i).toQ - (cq i).toQ ≤ (wq i).toQ ∧
    (0 : ℚ) ≤ (wq i).toQ := by
  have hi_b := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at hi_b
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hi_b
  refine ⟨(toQ_le _ _).mp h1, (toQ_le _ _).mp h2, ?_, ?_, ?_⟩
  · have h3' := (toQ_le _ _).mp h3; rwa [toQ_sub] at h3'
  · have h4' := (toQ_le _ _).mp h4; rwa [toQ_sub] at h4'
  · have h5' := (toQ_le _ _).mp h5; rwa [toQ_dZero] at h5'

theorem dBoxOK3_of_boxOkB3 (cert : NLICert 3)
    (h : boxOkB3 cert.lo cert.hi cert.cq cert.wq = true) :
    dBoxOK cert = true := by
  unfold dBoxOK
  apply List.all_eq_true.mpr
  intro i _
  have ha := boxOkB3_all h i
  exact (toQ_le _ _).mpr (le_trans ha.1 ha.2.1)

noncomputable def mkCtx3 (cert : NLICert 3)
    (h : boxOkB3 cert.lo cert.hi cert.cq cert.wq = true) : NLCtx cert :=
  mkCtx cert
    (fun i => by exact_mod_cast (boxOkB3_all h i).1)
    (fun i => by exact_mod_cast (boxOkB3_all h i).2.1)
    (fun i => by exact_mod_cast (boxOkB3_all h i).2.2.1)
    (fun i => by exact_mod_cast (boxOkB3_all h i).2.2.2.1)

/-! ## 3. Uniform zone predicate and leaf terminals (certified, sym-pruned, eta-pruned) -/

/-- Uniform 3D zone goal on the `a ≤ b` half-domain: either `etaY² > 1.34²` or `g3Fun m > cTgt`. -/
def zoneProp (m : ℝ) (cTgt : QR) (x : Fin 3 → ℝ) : Prop :=
  x 1 ≤ x 2 →
    etaY (x 0) (x 1) (x 2) ^ 2 > (4489 : ℝ) / 2500 ∨
      ((cTgt.toQ : ℚ) : ℝ) < g3Fun m (x 0) (x 1) (x 2)

/-- Certified `m = 1` leaf terminal (`boxOkB3` + `pCheckFuseSymK2`). -/
theorem leafG3M1 (lo hi cq wq : Fin 3 → QR) (shi : Fin 3 → Bool) (s0 s1 s2 s3 cTgt : QR)
    (hok : boxOkB3 lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7PG3
      (wpG3 (mkCert3M1 lo hi cq wq s0 s1 s2 s3 cTgt))
      (mkCert3M1 lo hi cq wq s0 s1 s2 s3 cTgt) = true) :
    ∀ x, (Box3.mk lo hi).memS shi x → zoneProp 1 cTgt x := by
  let cert := mkCert3M1 lo hi cq wq s0 s1 s2 s3 cTgt
  obtain ⟨fs, hfun⟩ := fold_nodesM1 s0 s1 s2 s3 cTgt
  have hpos := checkG3_pos cert (mkCtx3 cert hok)
    (fun i => (boxOkB3_all hok i).2.2.2.2)
    (nodesM1_preG3 s0 s1 s2 s3 cTgt)
    (dBoxOK3_of_boxOkB3 cert hok)
    hpack hfun
  intro x hx _
  have hm : x ∈ (mkCtx3 cert hok).D := Box3.mem_of_memS hx
  have hlt := hpos x hm
  exact Or.inr (by linarith)

/-- Certified `m = 0` leaf terminal (`boxOkB3` + `pCheckFuseSymK2`). -/
theorem leafG3M0 (lo hi cq wq : Fin 3 → QR) (shi : Fin 3 → Bool) (s0 s1 s2 s3 cTgt : QR)
    (hok : boxOkB3 lo hi cq wq = true)
    (hpack : pCheckFuseSymK2 lit7PG3
      (wpG3 (mkCert3M0 lo hi cq wq s0 s1 s2 s3 cTgt))
      (mkCert3M0 lo hi cq wq s0 s1 s2 s3 cTgt) = true) :
    ∀ x, (Box3.mk lo hi).memS shi x → zoneProp 0 cTgt x := by
  let cert := mkCert3M0 lo hi cq wq s0 s1 s2 s3 cTgt
  obtain ⟨fs, hfun⟩ := fold_nodesM0 s0 s1 s2 s3 cTgt
  have hpos := checkG3_pos cert (mkCtx3 cert hok)
    (fun i => (boxOkB3_all hok i).2.2.2.2)
    (nodesM0_preG3 s0 s1 s2 s3 cTgt)
    (dBoxOK3_of_boxOkB3 cert hok)
    hpack hfun
  intro x hx _
  have hm : x ∈ (mkCtx3 cert hok).D := Box3.mem_of_memS hx
  have hlt := hpos x hm
  exact Or.inr (by linarith)

/-- Zero-certificate symmetry-pruned leaf (`a > b` throughout `b.memS shi`). -/
def symPrunedB3 (b : Box3) (shi : Fin 3 → Bool) : Bool :=
  (b.hi 2).lt (b.lo 1) || ((b.hi 2).le (b.lo 1) && shi 2)

theorem symPruned3 (m : ℝ) (cTgt : QR) (b : Box3) (shi : Fin 3 → Bool)
    (hsep : symPrunedB3 b shi = true) :
    ∀ x, b.memS shi x → zoneProp m cTgt x := by
  intro x hx hle
  have h1 : ((b.lo 1).toQ : ℝ) ≤ x 1 := (hx 1).1
  simp only [symPrunedB3, Bool.or_eq_true, Bool.and_eq_true] at hsep
  rcases hsep with hlt | ⟨hleq, hs2⟩
  · have h2 : x 2 ≤ ((b.hi 2).toQ : ℝ) := (Box3.mem_of_memS hx 2).2
    have hq : ((b.hi 2).toQ : ℝ) < ((b.lo 1).toQ : ℝ) := by exact_mod_cast (toQ_lt _ _).mp hlt
    linarith
  · have h2s := (hx 2).2
    rw [if_pos hs2] at h2s
    have hq : ((b.hi 2).toQ : ℝ) ≤ ((b.lo 1).toQ : ℝ) := by exact_mod_cast (toQ_le _ _).mp hleq
    linarith

/-- Exact integer cross-multiplied corner check for `etaY² > 4489/2500`. -/
def etaCornerOkB (t a b : QR) : Bool :=
  let p : Int := t.n * t.n
  let dp : Int := ((t.d + 1) * (t.d + 1) : Nat)
  let q : Int := a.n * a.n
  let dq : Int := ((a.d + 1) * (a.d + 1) : Nat)
  let r : Int := b.n * b.n
  let dr : Int := ((b.d + 1) * (b.d + 1) : Nat)
  let P : Int := p * dq * dr
  let Q : Int := q * dp * dr
  let R : Int := r * dp * dq
  let upsN : Int := 2 * (P * Q + P * R + Q * R) - (P * P + Q * Q + R * R)
  let numN : Int := p * q * r * (dp * dq * dr)
  decide (4489 * upsN < 2500 * numN)

def slabOkB3 (b : Box3) : Bool :=
  (⟨4927, 1999⟩ : QR).le (b.lo 0) && (b.lo 0).le (b.hi 0) && (b.hi 0).le ⟨6627, 2499⟩ &&
  (⟨2, 0⟩ : QR).le (b.lo 1) && (b.lo 1).le (b.hi 1) && (b.hi 1).le ⟨15397, 6249⟩ &&
  (⟨2, 0⟩ : QR).le (b.lo 2) && (b.lo 2).le (b.hi 2) && (b.hi 2).le ⟨15397, 6249⟩

private theorem etaCornerOkB_sound {t a b : QR} (h : etaCornerOkB t a b = true) :
    ((4489 : ℝ) / 2500) * upsX ((t.toQ : ℝ) * (t.toQ : ℝ))
        ((a.toQ : ℝ) * (a.toQ : ℝ)) ((b.toQ : ℝ) * (b.toQ : ℝ)) <
      ((t.toQ : ℝ) * (t.toQ : ℝ)) * ((a.toQ : ℝ) * (a.toQ : ℝ)) *
        ((b.toQ : ℝ) * (b.toQ : ℝ)) := by
  simp only [etaCornerOkB, decide_eq_true_eq] at h
  have hR : (4489 : ℝ) *
      (2 * (((t.n * t.n : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) *
            ((a.n * a.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) +
            ((t.n * t.n : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) *
            ((b.n * b.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int)) +
            ((a.n * a.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) *
            ((b.n * b.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int))) -
       (((t.n * t.n : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) *
        ((t.n * t.n : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) +
        ((a.n * a.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) *
        ((a.n * a.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) +
        ((b.n * b.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int)) *
        ((b.n * b.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int))) : Int) <
      (2500 : ℝ) *
      ((t.n * t.n : Int) * (a.n * a.n : Int) * (b.n * b.n : Int) *
       ((((t.d + 1) * (t.d + 1) : Nat) : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int) *
        (((b.d + 1) * (b.d + 1) : Nat) : Int)) : Int) := by exact_mod_cast h
  have hd0 : (0 : ℝ) < (t.d : ℝ) + 1 := by positivity
  have hd1 : (0 : ℝ) < (a.d : ℝ) + 1 := by positivity
  have hd2 : (0 : ℝ) < (b.d : ℝ) + 1 := by positivity
  have hD : (0 : ℝ) < ((t.d : ℝ) + 1) ^ 4 * ((a.d : ℝ) + 1) ^ 4 * ((b.d : ℝ) + 1) ^ 4 := by
    positivity
  have hmul := div_lt_div_of_pos_right hR
    (by positivity : (0 : ℝ) < 2500 * (((t.d : ℝ) + 1) ^ 4 * ((a.d : ℝ) + 1) ^ 4 * ((b.d : ℝ) + 1) ^ 4))
  have hlhs : ((4489 : ℝ) / 2500) * upsX ((t.toQ : ℝ) * (t.toQ : ℝ))
      ((a.toQ : ℝ) * (a.toQ : ℝ)) ((b.toQ : ℝ) * (b.toQ : ℝ)) =
      (4489 : ℝ) *
      (2 * (((t.n * t.n : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) *
            ((a.n * a.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) +
            ((t.n * t.n : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) *
            ((b.n * b.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int)) +
            ((a.n * a.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) *
            ((b.n * b.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int))) -
       (((t.n * t.n : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) *
        ((t.n * t.n : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) +
        ((a.n * a.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) *
        ((a.n * a.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((b.d + 1) * (b.d + 1) : Nat) : Int)) +
        ((b.n * b.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int)) *
        ((b.n * b.n : Int) * (((t.d + 1) * (t.d + 1) : Nat) : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int))) : Int) /
      (2500 * (((t.d : ℝ) + 1) ^ 4 * ((a.d : ℝ) + 1) ^ 4 * ((b.d : ℝ) + 1) ^ 4)) := by
    unfold upsX QR.toQ; push_cast; field_simp [ne_of_gt hd0, ne_of_gt hd1, ne_of_gt hd2]; ring
  have hrhs : ((t.toQ : ℝ) * (t.toQ : ℝ)) * ((a.toQ : ℝ) * (a.toQ : ℝ)) *
      ((b.toQ : ℝ) * (b.toQ : ℝ)) =
      (2500 : ℝ) *
      ((t.n * t.n : Int) * (a.n * a.n : Int) * (b.n * b.n : Int) *
       ((((t.d + 1) * (t.d + 1) : Nat) : Int) * (((a.d + 1) * (a.d + 1) : Nat) : Int) *
        (((b.d + 1) * (b.d + 1) : Nat) : Int)) : Int) /
      (2500 * (((t.d : ℝ) + 1) ^ 4 * ((a.d : ℝ) + 1) ^ 4 * ((b.d : ℝ) + 1) ^ 4)) := by
    unfold QR.toQ; push_cast; field_simp [ne_of_gt hd0, ne_of_gt hd1, ne_of_gt hd2]
  rw [hlhs, hrhs]; exact hmul

/-- Zero-certificate eta-pruned leaf (`etaY² > 4489/2500` via `IxpotpaEtaMono`). -/
theorem etaPruned3 (m : ℝ) (cTgt : QR) (b : Box3) (shi : Fin 3 → Bool)
    (hslab : slabOkB3 b = true)
    (heta : etaCornerOkB (b.lo 0) (b.lo 1) (b.lo 2) = true) :
    ∀ x, b.memS shi x → zoneProp m cTgt x := by
  simp only [slabOkB3, Bool.and_eq_true] at hslab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0l, h0m⟩, h0h⟩, h1l⟩, h1m⟩, h1h⟩, h2l⟩, h2m⟩, h2h⟩ := hslab
  have h0lR : (2.4635 : ℝ) ≤ (b.lo 0).toQ := by
    have hq := (toQ_le _ _).mp h0l
    have hc : (⟨4927, 1999⟩ : QR).toQ = 4927 / 2000 := by norm_num [QR.toQ]
    rw [hc] at hq; have hr : ((4927 / 2000 : ℚ) : ℝ) ≤ (b.lo 0).toQ := by exact_mod_cast hq
    linarith
  have h0hR : ((b.hi 0).toQ : ℝ) ≤ 2.6508 := by
    have hq := (toQ_le _ _).mp h0h
    have hc : (⟨6627, 2499⟩ : QR).toQ = 6627 / 2500 := by norm_num [QR.toQ]
    rw [hc] at hq; have hr : ((b.hi 0).toQ : ℝ) ≤ ((6627 / 2500 : ℚ) : ℝ) := by exact_mod_cast hq
    linarith
  have h1lR : (2 : ℝ) ≤ (b.lo 1).toQ := by
    have hq := (toQ_le _ _).mp h1l
    have hc : (⟨2, 0⟩ : QR).toQ = 2 := by norm_num [QR.toQ]
    rw [hc] at hq; exact_mod_cast hq
  have h1hR : ((b.hi 1).toQ : ℝ) ≤ 2.46352 := by
    have hq := (toQ_le _ _).mp h1h
    have hc : (⟨15397, 6249⟩ : QR).toQ = 15397 / 6250 := by norm_num [QR.toQ]
    rw [hc] at hq; have hr : ((b.hi 1).toQ : ℝ) ≤ ((15397 / 6250 : ℚ) : ℝ) := by exact_mod_cast hq
    linarith
  have h2lR : (2 : ℝ) ≤ (b.lo 2).toQ := by
    have hq := (toQ_le _ _).mp h2l
    have hc : (⟨2, 0⟩ : QR).toQ = 2 := by norm_num [QR.toQ]
    rw [hc] at hq; exact_mod_cast hq
  have h2hR : ((b.hi 2).toQ : ℝ) ≤ 2.46352 := by
    have hq := (toQ_le _ _).mp h2h
    have hc : (⟨15397, 6249⟩ : QR).toQ = 15397 / 6250 := by norm_num [QR.toQ]
    rw [hc] at hq; have hr : ((b.hi 2).toQ : ℝ) ≤ ((15397 / 6250 : ℚ) : ℝ) := by exact_mod_cast hq
    linarith
  have h0mR : ((b.lo 0).toQ : ℝ) ≤ (b.hi 0).toQ := by exact_mod_cast (toQ_le _ _).mp h0m
  have h1mR : ((b.lo 1).toQ : ℝ) ≤ (b.hi 1).toQ := by exact_mod_cast (toQ_le _ _).mp h1m
  have h2mR : ((b.lo 2).toQ : ℝ) ≤ (b.hi 2).toQ := by exact_mod_cast (toQ_le _ _).mp h2m
  have hups := upsX_pos_corner h0lR (le_trans h0mR h0hR) h1lR (le_trans h1mR h1hR) h2lR (le_trans h2mR h2hR)
  have hcorner := etaY_sq_gt_of_corner _ _ _ h1lR h2lR hups (etaCornerOkB_sound heta)
  intro x hx _
  have hm := Box3.mem_of_memS hx
  exact Or.inl (etaY_sq_gt_of_cell _ _ _ _ _ _
    h0lR (le_trans (hm 0).2 h0hR) h1lR (le_trans (hm 1).2 h1hR)
    h2lR (le_trans (hm 2).2 h2hR) (hm 0).1 (hm 1).1 (hm 2).1 hcorner)

#print axioms PosTree3.covers_point
#print axioms leafG3M1
#print axioms leafG3M0
#print axioms symPruned3
#print axioms etaPruned3

end IxpotpaE1
end NLI6
end Kepler.Text.TaylorSecond
