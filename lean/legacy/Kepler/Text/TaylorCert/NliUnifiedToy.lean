/-
Kepler.Text.TaylorCert.NliUnifiedToy — lane `taylor-cert-nli-unified-w1` (2026-12-02).

**A 6D end-to-end instance of the unified checker** (`nliCheckWithX`): the DAG

```
n0  coord x0
n1  tag 11  wide atan(x0)          (box x0 ∈ [2,3], so |x0| > 1)
n2  tag 7   π        (a = 0)       (the stdLit7 case)
n3  tag 7   1/2      (a = 1)       (an arbitrary per-cert literal)
n4  tag 2   n1 + n2                (atan x0 + π)
n5  tag 2   n4 + n3                (atan x0 + π + 1/2)
```

on the box `[2,3] × [0,1]^5`, centre `(5/2, 1/2, …, 1/2)`.  The tag-11 node
uses the wide `atan` value bracket (no `|t| ≤ 1` guard), so the toy exercises
the branch the landed `NliKit` checker lacks.

* `toyCheck` — `nliCheckWithX L.tab nliCert = true` (one kernel decision);
* `toyFoldData` — the `sStepX` fold succeeds on the same DAG and its `.X`
  column is the declared data fold;
* `toyRootEncl` / `toyValid` — the root `S1Encl` and `ValidA` through
  `nliValidAWithX` (no `r.J.e_mem`);
* `toyValidExists` — closed existence form;
* negative controls: `neg11Rev` (tag-11 value bracket reversed), `negLit7`
  (wrong per-cert tag-7 bracket), `negNoTag11` (the landed `nliCheck`, which
  has no tag `11`, rejects the same certificate), `neg11Index` (forward
  operand index on a tag-11 node).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.NliUnifiedX

namespace Kepler.Text.TaylorCert
namespace NliUnifiedToy

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI)
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.JetTrace (jpiV jpiV_mem)

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 0

/-! ## Rationals and the per-cert literals -/

/-- Rational numerals (`QR` stores `n / (d + 1)`). -/
abbrev q0 : QR := ⟨0, 0⟩
abbrev q1 : QR := ⟨1, 0⟩
abbrev q2 : QR := ⟨2, 0⟩
abbrev q3 : QR := ⟨3, 0⟩
abbrev q5h : QR := ⟨5, 1⟩
abbrev qh : QR := ⟨1, 1⟩

/-- The arbitrary tag-7 literal: the point bracket `[1/2, 1/2]`. -/
abbrev litQ : QI := QI.const qh
/-- The value of the arbitrary tag-7 literal. -/
abbrev litVal : ℝ := 1 / 2

theorem litMem : litQ.toQI.mem litVal := by
  constructor <;> norm_num [litQ, litVal, qh, QI.const, QI.toQI, QR.toQ]

/-- The wrong tag-7 bracket for the negative control: `[3/2, 3/2]`. -/
abbrev litQBad : QI := QI.const ⟨3, 1⟩
abbrev litValBad : ℝ := 3 / 2

theorem litMemBad : litQBad.toQI.mem litValBad := by
  constructor <;> norm_num [litQBad, litValBad, QI.const, QI.toQI, QR.toQ]

/-- The shared literal selection: `a = 0` is `π`, every other selector is `1/2`. -/
abbrev litQIOf (nd : NNode 6) : QI := if nd.a = 0 then (jpiV : QI) else litQ
abbrev litValOf (nd : NNode 6) : ℝ := if nd.a = 0 then Real.pi else litVal

/-- The per-cert literal table: `π` for `a = 0`, `1/2` otherwise. -/
def litTab (nd : NNode 6) : Option (Jet 6) :=
  if nd.op = 7 then some (dCst (n := 6) (litQIOf nd)) else none

/-- The per-cert `Lit7` for the toy (arbitrary literals, not just `π`). -/
def L : Lit7 6 where
  tab := litTab
  q := litQIOf
  val := litValOf
  eq := by
    intro nd h7
    simp only [litTab, h7, if_true]
  mem := by
    intro nd _
    by_cases ha : nd.a = 0
    · simp only [litQIOf, litValOf, if_pos ha]
      exact jpiV_mem
    · simp only [litQIOf, litValOf, if_neg ha]
      exact litMem

/-- The wrong table for the `negLit7` control. -/
def litTabBad (nd : NNode 6) : Option (Jet 6) :=
  if nd.op = 7 then
    some (dCst (n := 6) (if nd.a = 0 then (jpiV : QI) else litQBad))
  else none

/-- The wrong `Lit7` (`1/2` replaced by `3/2`). -/
def LBad : Lit7 6 where
  tab := litTabBad
  q := fun nd => if nd.a = 0 then (jpiV : QI) else litQBad
  val := fun nd => if nd.a = 0 then Real.pi else litValBad
  eq := by
    intro nd h7
    simp only [litTabBad, h7, if_true]
  mem := by
    intro nd _
    by_cases ha : nd.a = 0
    · simp only [if_pos ha]
      exact jpiV_mem
    · simp only [if_neg ha]
      exact litMemBad

/-! ## The DAG and the box -/

def nX0 : NNode 6 := ⟨1, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 6⟩
def nAtan : NNode 6 := ⟨11, 0, 0, q0, q0, q0, q0, 0, 0, dZeroJet 6⟩
def nPi : NNode 6 := ⟨7, 0, 0, q0, q0, q0, q0, 0, 0, dCst (n := 6) (jpiV : QI)⟩
def nHalf : NNode 6 := ⟨7, 1, 0, q0, q0, q0, q0, 0, 0, dCst (n := 6) litQ⟩
def nAdd1 : NNode 6 := ⟨2, 1, 2, q0, q0, q0, q0, 0, 0, dZeroJet 6⟩
def nAdd2 : NNode 6 := ⟨2, 4, 3, q0, q0, q0, q0, 0, 0, dZeroJet 6⟩

def toyNodes : List (NNode 6) := [nX0, nAtan, nPi, nHalf, nAdd1, nAdd2]

/-- The 6D certificate: box `[2,3] × [0,1]^5`, centre `(5/2, 1/2, …, 1/2)`. -/
def cert : NLICert 6 where
  lo := ![q2, q0, q0, q0, q0, q0]
  hi := ![q3, q1, q1, q1, q1, q1]
  cq := ![q5h, qh, qh, qh, qh, qh]
  wq := ![qh, qh, qh, qh, qh, qh]
  nodes := toyNodes

theorem cq_low (i : Fin 6) : ((cert.lo i).toQ : ℝ) ≤ ((cert.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, q0, q1, q2, q3, q5h, qh, QR.toQ]

theorem cq_high (i : Fin 6) : ((cert.cq i).toQ : ℝ) ≤ ((cert.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, q0, q1, q2, q3, q5h, qh, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, q0, q1, q2, q3, q5h, qh, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, q0, q1, q2, q3, q5h, qh, QR.toQ]

/-- The generic context (`mkCtx`). -/
def ctx : NLCtx cert := mkCtx cert cq_low cq_high w_ge_lo w_ge_hi

/-- The semantic jet type of the toy. -/
abbrev SJ : Type := SJet ctx.D ctx.c ctx.wQ

/-- The declared hints: the data fold (fold order, root first). -/
def hints : List (Jet 6) := (Fold (evalStep cert) cert.nodes []).getD []

/-- The generic certificate. -/
def nliCert : NliCert 6 := ⟨cert, hints⟩

/-- **The unified checker accepts the 6-node 6D trace** (tags `11` and two
different tag-7 literals together). -/
theorem toyCheck : nliCheckWithX L.tab nliCert = true := by decide +kernel

/-! ## Semantic agreement and the fold -/

/-- Decidable jet equality (all three channels). -/
def jetBEq {n : Nat} (X Y : Jet n) : Bool :=
  decide (X.v = Y.v) && (List.finRange n).all (fun i => decide (X.g i = Y.g i))
    && (List.finRange n).all (fun i =>
        (List.finRange n).all (fun j => decide (X.e i j = Y.e i j)))

/-- `jetBEq` is complete. -/
theorem jetBEq_eq {n : Nat} {X Y : Jet n} (h : jetBEq X Y = true) : X = Y := by
  simp only [jetBEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hv, hg⟩, he⟩ := h
  cases X with
  | mk v g e =>
    cases Y with
    | mk v' g' e' =>
      simp only [Jet.mk.injEq]
      refine ⟨hv, ?_, ?_⟩
      · funext i; exact hg i (List.mem_finRange i)
      · funext i j; exact he i (List.mem_finRange i) j (List.mem_finRange j)

/-- The node precondition: kit shape, a computable/extended tag, and for tag `7`
the literal is exactly the per-cert bracket. -/
def preX (nd : NNode 6) : Bool :=
  nodeOK nd &&
    (if nd.op = 7 then jetBEq nd.lit (dCst (n := 6) (litQIOf nd))
     else decide (nd.op ≤ 6) || decide (nd.op = 10) || decide (nd.op = 11))

theorem preX_all : ∀ nd ∈ cert.nodes, preX nd = true := by decide

/-- **Node-level agreement**: `sStepX` succeeds whenever `evalStep` does (on
the `preX` nodes) and its `.X` is the data result. -/
theorem stepAgree (prev : List SJ) (nd : NNode 6) (X : Jet 6)
    (hp : preX nd = true) (h : evalStep cert (prev.map (·.X)) nd = some X) :
    ∃ S, sStepX L cert ctx prev nd = some S ∧ S.X = X := by
  by_cases h7 : nd.op = 7
  · have hpre := hp
    simp only [preX, h7, if_true, Bool.and_eq_true] at hpre
    obtain ⟨_hok, hbeq⟩ := hpre
    have hlit : nd.lit = dCst (n := 6) (litQIOf nd) := jetBEq_eq hbeq
    have hX : X = nd.lit := by
      simp only [evalStep, h7, Option.some.injEq] at h
      exact h.symm
    refine ⟨litSJet ctx (litValOf nd) (litQIOf nd) (L.mem nd h7), ?_, ?_⟩
    · simp only [sStepX, dif_pos h7, L]
    · rw [hX, hlit]
      rfl
  · have hpre := hp
    simp only [preX, h7, if_false, Bool.and_eq_true] at hpre
    obtain ⟨hok, htag⟩ := hpre
    by_cases h6 : nd.op ≤ 6
    · have h89 : ¬ (nd.op = 8 ∨ nd.op = 9) := by omega
      have hstd : sStepX L cert ctx prev nd = stdStep cert ctx prev nd := by
        simp only [sStepX, dif_neg h7, if_neg h89]
      obtain ⟨S, hS, hSX⟩ := stdStep_sound cert ctx prev nd X hok h6 h
      exact ⟨S, by rw [hstd]; exact hS, hSX⟩
    · by_cases h10 : nd.op = 10
      · have h89 : ¬ (nd.op = 8 ∨ nd.op = 9) := by omega
        have hstd : sStepX L cert ctx prev nd = stdStep cert ctx prev nd := by
          simp only [sStepX, dif_neg h7, if_neg h89]
        obtain ⟨S, hS, hSX⟩ := stdStep_sound_atanW cert ctx prev nd X hok (Or.inr (Or.inl h10)) h
        exact ⟨S, by rw [hstd]; exact hS, hSX⟩
      · by_cases h11 : nd.op = 11
        · have h89 : ¬ (nd.op = 8 ∨ nd.op = 9) := by omega
          have hstd : sStepX L cert ctx prev nd = stdStep cert ctx prev nd := by
            simp only [sStepX, dif_neg h7, if_neg h89]
          obtain ⟨S, hS, hSX⟩ := stdStep_sound_atanW cert ctx prev nd X hok
            (Or.inr (Or.inr h11)) h
          exact ⟨S, by rw [hstd]; exact hS, hSX⟩
        · exfalso
          have hh := htag
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
          omega

/-- Fold existence from a `Nat` length (avoids `Jet` decidable equality). -/
theorem fold_exists_len {n : Nat} (c : NLICert n) {m : Nat}
    (h : (Fold (evalStep c) c.nodes []).map List.length = some (m + 1)) :
    ∃ root rest, Fold (evalStep c) c.nodes [] = some (root :: rest) := by
  cases hf : Fold (evalStep c) c.nodes [] with
  | none => simp only [hf, Option.map_none] at h; exact absurd h (by simp)
  | some acc =>
    rw [hf, Option.map_some, Option.some.injEq] at h
    cases acc with
    | nil => simp at h
    | cons r rs => exact ⟨r, rs, rfl⟩

/-- The data fold returns six jets. -/
theorem dataFoldLen : (Fold (evalStep cert) cert.nodes []).map List.length = some 6 := by
  decide +kernel

/-- **Semantic fold**: `sStepX` succeeds on the same DAG and its `.X` column is
the declared data fold. -/
theorem toyFoldData :
    ∃ (r : SJ) (rs : List SJ),
      Fold (sStepX L cert ctx) cert.nodes [] = some (r :: rs) ∧
        hints = r.X :: rs.map (·.X) := by
  obtain ⟨root, rest, hdata⟩ := fold_exists_len cert dataFoldLen
  have hpre : ∀ nd ∈ cert.nodes, preX nd = true := preX_all
  obtain ⟨preS, hpreS, hmap⟩ :=
    fold_sound (evalStep cert) (sStepX L cert ctx) preX stepAgree cert.nodes [] [] hpre
      rfl (root :: rest) hdata
  cases preS with
  | nil => simp at hmap
  | cons r rs =>
    have hhints : hints = root :: rest := by
      simp only [hints, hdata, Option.getD_some]
    refine ⟨r, rs, hpreS, ?_⟩
    rw [hhints]
    simpa only [List.map_cons, List.cons.injEq] using hmap.symm

/-! ## Root envelope and `ValidA` -/

/-- **Root envelope**: the declared root hint encloses the semantic root jet. -/
theorem toyRootEncl (r : SJ) (rs : List SJ) (root : Jet 6) (rest : List (Jet 6))
    (hhints : hints = root :: rest)
    (hfold : Fold (sStepX L cert ctx) cert.nodes [] = some (r :: rs)) :
    S1Encl ctx.D ctx.c ctx.wQ r.f root :=
  nliRootEnclWithX L nliCert ctx toyCheck hhints hfold

/-- **`ValidA` for the semantic root** through the unified checker. -/
theorem toyValid (r : SJ) (rs : List SJ) (root : Jet 6) (rest : List (Jet 6))
    (hhints : hints = root :: rest)
    (hfold : Fold (sStepX L cert ctx) cert.nodes [] = some (r :: rs)) :
    ValidA r.f (nliBox cert) (nliData cert root) :=
  nliValidAWithX L nliCert ctx toyCheck hhints hfold (by rfl)

/-- **Closed existence form**: some root function is `ValidA` on the toy box
with `h_mem` from the unified S1 chain. -/
theorem toyValidExists :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (root : Jet 6), ValidA f (nliBox cert) (nliData cert root) := by
  obtain ⟨r, rs, hfold, hhints⟩ := toyFoldData
  exact ⟨r.f, r.X, toyValid r rs r.X (rs.map (·.X)) hhints hfold⟩

/-! ## Negative controls -/

/-- Reverse a jet's value bracket. -/
def revV (X : Jet 6) : Jet 6 := { X with v := ⟨X.v.hi, X.v.lo⟩ }

/-- The tag-11 node is node `1`, i.e. hint index `4` (fold order). -/
def negCert11 : NliCert 6 :=
  ⟨cert, hints.set 4 (revV (hints.getD 4 (dZeroJet 6)))⟩

theorem neg11Rev : nliCheckWithX L.tab negCert11 = false := by
  decide +kernel

theorem negLit7 : nliCheckWithX LBad.tab nliCert = false := by
  decide +kernel

theorem negNoTag11 : nliCheck nliCert = false := by
  decide +kernel

/-- A tag-11 node with a forward (out-of-range) operand index. -/
def nAtanIdx : NNode 6 := ⟨11, 1, 0, q0, q0, q0, q0, 0, 0, dZeroJet 6⟩
def idxNodes : List (NNode 6) := [nX0, nAtanIdx]

def idxCert : NLICert 6 where
  lo := cert.lo
  hi := cert.hi
  cq := cert.cq
  wq := cert.wq
  nodes := idxNodes

def idxHints : List (Jet 6) := (Fold (evalStep idxCert) idxCert.nodes []).getD []

theorem neg11Index : nliCheckWithX L.tab ⟨idxCert, idxHints⟩ = false := by
  decide +kernel

#print axioms toyCheck
#print axioms stepAgree
#print axioms jetBEq_eq
#print axioms toyFoldData
#print axioms toyRootEncl
#print axioms toyValid
#print axioms toyValidExists
#print axioms neg11Rev
#print axioms negLit7
#print axioms negNoTag11
#print axioms neg11Index

end
end NliUnifiedToy
end Kepler.Text.TaylorCert
