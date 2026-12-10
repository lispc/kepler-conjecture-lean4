/-
Kepler.Text.TaylorSecond.Hess829.DagA — lane `829-hessian-dag-w1` (2026-12-03).

Arm B2 of the sharing A/B: the single-leaf shared atom environment
("DAG-lite": every distinct polynomial atom of the leaf is interval-evaluated
exactly once per box, the values live in one shared association environment,
and all `v`/`g`/`H` consumers read from it).  This is the same sharing
structure as the numeric mirror's `Atoms` class (`scripts/export_leaf.py`).

Value equality with the baseline is theorem-level, not definitional:
`hEvalA_eq` (atom lookups return exactly `pevT1 bx p`) lifts through the
assembly towers (`h2TermA_eq` … `checkLeafA_eq`), so the arm-B2 checker
returns **exactly** the baseline checker's value whenever the environment is
correct and covers the evaluated ASTs — both side conditions are decidable
and discharged by `decide` on the concrete leaf.

Grid, boxes, guard/reject semantics, certificate data: untouched.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.Hoist

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## Atom tables and boolean table equality -/

/-- The poly-atom tables of an AST (with duplicates). -/
def HExpr.tabs : HExpr → List Poly6
  | .poly p => [p]
  | .xvar _ | .const _ | .c1 => []
  | .add a b | .sub a b | .mul a b => a.tabs ++ b.tabs
  | .neg a | .sqrt a | .inv a => a.tabs

/-- Boolean exponent-vector equality. -/
def monoBeq (e f : Mono6) : Bool :=
  e 0 == f 0 && e 1 == f 1 && e 2 == f 2 && e 3 == f 3 && e 4 == f 4 && e 5 == f 5

theorem monoBeq_eq {e f : Mono6} (h : monoBeq e f = true) : e = f := by
  simp only [monoBeq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- Boolean table equality (length + pointwise). -/
def polyBeq (p q : Poly6) : Bool :=
  (p.length == q.length)
    && (List.zip p q).all fun (a, b) => monoBeq a.1 b.1 && (a.2 == b.2)

theorem polyBeq_eq {p q : Poly6} (h : polyBeq p q = true) : p = q := by
  simp only [polyBeq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hzip⟩ := h
  induction p generalizing q with
  | nil =>
      cases q with
      | nil => rfl
      | cons hd tl => simp at hlen
  | cons hd tl ih =>
      cases q with
      | nil => simp at hlen
      | cons hd' tl' =>
          obtain ⟨e, c⟩ := hd
          obtain ⟨e', c'⟩ := hd'
          have h0 := hzip ((e, c), (e', c')) (by simp)
          have he : e = e' := monoBeq_eq h0.1
          have hc : c = c' := h0.2
          have htl : tl = tl' := by
            apply ih
            · simpa using hlen
            · intro x hx
              exact hzip x (by simp [hx])
          rw [he, hc, htl]

/-! ## The atom environment -/

/-- Atom environment: each table paired with its (single) enclosure. -/
abbrev AtomEnv := List (Poly6 × QI)

/-- Lookup by boolean table equality. -/
def AtomEnv.lookup (A : AtomEnv) (p : Poly6) : Option QI :=
  (A.find? fun q => polyBeq p q.1).map Prod.snd

/-- The environment is correct over `bx`: every stored value is the real
`pevT1` of its key. -/
def AtomEnv.Correct (A : AtomEnv) (bx : QBox) : Prop :=
  ∀ p v, (p, v) ∈ A → v = pevT1 bx p

/-- Build the environment over a table list (each atom evaluated once). -/
def atomEnvOf (tabs : List Poly6) (bx : QBox) : AtomEnv :=
  tabs.map fun t => (t, pevT1 bx t)

theorem atomEnvOf_correct (tabs : List Poly6) (bx : QBox) :
    (atomEnvOf tabs bx).Correct bx := by
  intro p v hmem
  simp only [atomEnvOf, List.mem_map] at hmem
  obtain ⟨t, _, hteq⟩ := hmem
  have h1 : t = p := congrArg Prod.fst hteq
  have h2 : pevT1 bx t = v := congrArg Prod.snd hteq
  subst h1
  exact h2.symm

/-- Coverage transfer: tables listed in `tabs` are found in the built env. -/
theorem coversB_atomEnvOf (tabs : List Poly6) (bx : QBox) (e : HExpr)
    (h : (e.tabs.all fun p => tabs.any (polyBeq p)) = true) :
    (e.tabs.all fun p => ((atomEnvOf tabs bx).lookup p).isSome) = true := by
  rw [List.all_eq_true] at h ⊢
  intro p hp
  have hpt := h p hp
  rw [List.any_eq_true] at hpt
  obtain ⟨t, ht, hbeq⟩ := hpt
  simp only [AtomEnv.lookup, atomEnvOf, List.find?_map]
  have hcomp : ((fun q => polyBeq p q.1) ∘ fun t => (t, pevT1 bx t))
      = (fun t' => polyBeq p t') := rfl
  rw [hcomp]
  cases hf : tabs.find? (fun t' => polyBeq p t') with
  | none =>
      exfalso
      have hn := List.find?_eq_none.mp hf t ht
      rw [hbeq] at hn
      first
      | exact hn rfl
      | exact Bool.noConfusion hn
  | some t' => rfl

/-! ## The env-reading evaluator -/

/-- `hEval` with poly atoms read from the environment. -/
def hEvalA (bx : QBox) (A : AtomEnv) : HExpr → List QI → Option QI
  | .poly p, _ => A.lookup p
  | .xvar j, _ => some ⟨bx.lo j, bx.hi j⟩
  | .const q, _ => some (qconst (qrat q))
  | .c1, _ => some c1QI
  | .add a b, brs =>
      match hEvalA bx A a brs with
      | none => none
      | some A' =>
        match hEvalA bx A b brs with
        | none => none
        | some B => some (qadd A' B)
  | .sub a b, brs =>
      match hEvalA bx A a brs with
      | none => none
      | some A' =>
        match hEvalA bx A b brs with
        | none => none
        | some B => some (qsub A' B)
  | .neg a, brs =>
      match hEvalA bx A a brs with
      | none => none
      | some A' => some (qneg A')
  | .mul a b, brs =>
      match hEvalA bx A a brs with
      | none => none
      | some A' =>
        match hEvalA bx A b brs with
        | none => none
        | some B => some (qmul A' B)
  | .sqrt a, brs =>
      match hEvalA bx A a brs with
      | none => none
      | some A' =>
        match brs.find? (fun V => dSqrtOK A' V) with
        | none => none
        | some V => some V
  | .inv a, brs =>
      match hEvalA bx A a brs with
      | none => none
      | some A' => if dPos A'.lo then some (qinv A') else none

/-- **Atom-level value equality**: a correct, covering environment makes the
env-reading evaluator exactly the baseline evaluator. -/
theorem hEvalA_eq (bx : QBox) (A : AtomEnv) (hA : A.Correct bx) (e : HExpr) :
    ∀ (brs : List QI),
      (e.tabs.all fun p => (A.lookup p).isSome) = true →
      hEvalA bx A e brs = hEval bx e brs := by
  induction e with
  | poly p =>
      intro brs hcov
      simp only [HExpr.tabs, List.all_cons, List.all_nil, Bool.and_true] at hcov
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hcov
      simp only [AtomEnv.lookup] at hv
      cases hf : A.find? (fun q => polyBeq p q.1) with
      | none =>
          rw [hf] at hv
          simp at hv
      | some qv =>
          rw [hf] at hv
          simp only [Option.map_some, Option.some.injEq] at hv
          have hmem := List.mem_of_find?_eq_some hf
          have hbeq := List.find?_some hf
          have hp' : p = qv.1 := polyBeq_eq hbeq
          have hv_eq := hA qv.1 qv.2 hmem
          show (A.find? fun q => polyBeq p q.1).map Prod.snd = some (pevT1 bx p)
          rw [hf]
          show some qv.2 = some (pevT1 bx p)
          rw [hv_eq, ← hp']
  | xvar j =>
      intro brs _
      rfl
  | const q =>
      intro brs _
      rfl
  | c1 =>
      intro brs _
      rfl
  | add a b iha ihb =>
      intro brs hcov
      simp only [HExpr.tabs, List.all_append, Bool.and_eq_true] at hcov
      obtain ⟨ha, hb⟩ := hcov
      simp only [hEvalA, iha brs ha, ihb brs hb]
      rfl
  | sub a b iha ihb =>
      intro brs hcov
      simp only [HExpr.tabs, List.all_append, Bool.and_eq_true] at hcov
      obtain ⟨ha, hb⟩ := hcov
      simp only [hEvalA, iha brs ha, ihb brs hb]
      rfl
  | neg a iha =>
      intro brs hcov
      simp only [hEvalA, iha brs hcov]
      rfl
  | mul a b iha ihb =>
      intro brs hcov
      simp only [HExpr.tabs, List.all_append, Bool.and_eq_true] at hcov
      obtain ⟨ha, hb⟩ := hcov
      simp only [hEvalA, iha brs ha, ihb brs hb]
      rfl
  | sqrt a iha =>
      intro brs hcov
      simp only [hEvalA, iha brs hcov]
      rfl
  | inv a iha =>
      intro brs hcov
      simp only [hEvalA, iha brs hcov]
      rfl

/-! ## The table census of the leaf (box side and point side) -/

def allPairs : List (Fin 6 × Fin 6) :=
  [(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),
   (4,0),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]

/-- Boolean dedup of a table list. -/
def dedupBy (l : List Poly6) : List Poly6 :=
  l.foldl (fun acc p => if acc.any (polyBeq p) then acc else p :: acc) []

/-- Box-side atom source: all `hExpr`/`gExpr` leaves plus the guard/dih tables. -/
def boxTabSrc : List Poly6 :=
  (allPairs.flatMap fun (j, k) => [0, 1, 2].flatMap fun i => (hExpr i j k).tabs)
  ++ ([0, 1, 2].flatMap fun i => [0, 1, 2, 3, 4, 5].flatMap fun m => (gExpr i m).tabs)
  ++ [deltaT, d4T 0, d4T 1, d4T 2]
  ++ [0, 1, 2].flatMap fun i => [uaT i, ubT i]

/-- Point-side atom source. -/
def ptTabSrc : List Poly6 :=
  ([0, 1, 2, 3, 4, 5].flatMap fun j => [0, 1, 2].flatMap fun i => (gExpr i j).tabs)
  ++ [deltaT, d4T 0, d4T 1, d4T 2]

/-- The box-side atom list (42 tables on the concrete rotations). -/
def boxTabs : List Poly6 := dedupBy boxTabSrc

/-- The point-side atom list. -/
def ptTabs : List Poly6 := dedupBy ptTabSrc

/-- Coverage of the 21 evaluated Hessian ASTs (lower triangle) by an
environment, as a boolean. -/
def h2CoversB (A : AtomEnv) : Bool :=
  allPairs.all fun jk => (List.finRange 3).all fun i =>
    ((hExpr i jk.1 jk.2).tabs.all fun p => (A.lookup p).isSome)

/-! ## Arm-B2 Hessian assembly -/

/-- `h2TermH` with the Hessian AST read from the environment. -/
def h2TermA (bx : QBox) (A : AtomEnv) (i : Fin 3) (j k : Fin 6) (dihv : QI)
    (brs : List QI) (R DR D2 : Option QI) (gF : Fin 6 → Option QI) : Option QI :=
  match R with
  | none => none
  | some Rv =>
    match hEvalA bx A (hExpr i j k) brs with
    | none => none
    | some H =>
      if j = ax i then
        match DR with
        | none => none
        | some DRv =>
          match gF k with
          | none => none
          | some GK =>
            if k = ax i then
              match gF j with
              | none => none
              | some GJ =>
                match D2 with
                | none => none
                | some D2v =>
                  some (qadd (qadd (qadd (qneg (qmul Rv H)) (qneg (qmul DRv GK)))
                    (qneg (qmul DRv GJ))) (qneg (qmul D2v dihv)))
            else some (qadd (qneg (qmul Rv H)) (qneg (qmul DRv GK)))
    else if k = ax i then
      match DR with
      | none => none
      | some DRv =>
        match gF j with
        | none => none
        | some GJ => some (qadd (qneg (qmul Rv H)) (qneg (qmul DRv GJ)))
    else some (qneg (qmul Rv H))

set_option maxHeartbeats 1600000 in
theorem h2TermA_eq (bx : QBox) (A : AtomEnv) (hA : A.Correct bx) (i : Fin 3)
    (j k : Fin 6) (dihv : QI) (brs : List QI) (R DR D2 : Option QI)
    (gF : Fin 6 → Option QI)
    (hcov : ((hExpr i j k).tabs.all fun p => (A.lookup p).isSome) = true) :
    h2TermA bx A i j k dihv brs R DR D2 gF
      = h2TermH bx i j k dihv brs R DR D2 gF := by
  unfold h2TermA h2TermH
  rw [hEvalA_eq bx A hA (hExpr i j k) brs hcov]
  try rfl

/-- `h2EnclH` with the Hessian ASTs read from the environment. -/
def h2EnclA (bx : QBox) (A : AtomEnv) (j k : Fin 6) (dihv : Fin 3 → QI)
    (brs : List QI) (R DR D2 : Fin 3 → Option QI)
    (gF : Fin 3 → Fin 6 → Option QI) : Option QI :=
  match h2TermA bx A 0 j k (dihv 0) brs (R 0) (DR 0) (D2 0) (gF 0) with
  | none => none
  | some T0 =>
    match h2TermA bx A 1 j k (dihv 1) brs (R 1) (DR 1) (D2 1) (gF 1) with
    | none => none
    | some T1 =>
      match h2TermA bx A 2 j k (dihv 2) brs (R 2) (DR 2) (D2 2) (gF 2) with
      | none => none
      | some T2 => some (qadd (qadd T0 T1) T2)

set_option maxHeartbeats 1600000 in
theorem h2EnclA_eq (bx : QBox) (A : AtomEnv) (hA : A.Correct bx) (j k : Fin 6)
    (dihv : Fin 3 → QI) (brs : List QI) (R DR D2 : Fin 3 → Option QI)
    (gF : Fin 3 → Fin 6 → Option QI)
    (hH : ∀ i, ((hExpr i j k).tabs.all fun p => (A.lookup p).isSome) = true) :
    h2EnclA bx A j k dihv brs R DR D2 gF
      = h2EnclH bx j k dihv brs R DR D2 gF := by
  unfold h2EnclA h2EnclH
  rw [h2TermA_eq bx A hA 0 j k (dihv 0) brs (R 0) (DR 0) (D2 0) (gF 0) (hH 0),
    h2TermA_eq bx A hA 1 j k (dihv 1) brs (R 1) (DR 1) (D2 1) (gF 1) (hH 1),
    h2TermA_eq bx A hA 2 j k (dihv 2) brs (R 2) (DR 2) (D2 2) (gF 2) (hH 2)]
  try rfl

/-- All 21 Hessian enclosures reading atoms from the environment. -/
def h2AllA (bx : QBox) (A : AtomEnv) (dhv : Fin 3 → QI) (brs : List QI) :
    Option (Fin 6 → Fin 6 → QI) :=
  let R : Fin 3 → Option QI := fun i => hEval bx (rhoQ i) brs
  let DR : Fin 3 → Option QI := fun i => hEval bx (drhoQ i) brs
  let D2 : Fin 3 → Option QI := fun i => hEval bx (drho2Q i) brs
  let gF : Fin 3 → Fin 6 → Option QI := fun i m => hEvalA bx A (gExpr i m) brs
  match h2EnclA bx A 0 0 dhv brs R DR D2 gF with
  | none => none
  | some e00 =>
    match h2EnclA bx A 1 0 dhv brs R DR D2 gF with
    | none => none
    | some e10 =>
      match h2EnclA bx A 1 1 dhv brs R DR D2 gF with
      | none => none
      | some e11 =>
        match h2EnclA bx A 2 0 dhv brs R DR D2 gF with
        | none => none
        | some e20 =>
          match h2EnclA bx A 2 1 dhv brs R DR D2 gF with
          | none => none
          | some e21 =>
            match h2EnclA bx A 2 2 dhv brs R DR D2 gF with
            | none => none
            | some e22 =>
              match h2EnclA bx A 3 0 dhv brs R DR D2 gF with
              | none => none
              | some e30 =>
                match h2EnclA bx A 3 1 dhv brs R DR D2 gF with
                | none => none
                | some e31 =>
                  match h2EnclA bx A 3 2 dhv brs R DR D2 gF with
                  | none => none
                  | some e32 =>
                    match h2EnclA bx A 3 3 dhv brs R DR D2 gF with
                    | none => none
                    | some e33 =>
                      match h2EnclA bx A 4 0 dhv brs R DR D2 gF with
                      | none => none
                      | some e40 =>
                        match h2EnclA bx A 4 1 dhv brs R DR D2 gF with
                        | none => none
                        | some e41 =>
                          match h2EnclA bx A 4 2 dhv brs R DR D2 gF with
                          | none => none
                          | some e42 =>
                            match h2EnclA bx A 4 3 dhv brs R DR D2 gF with
                            | none => none
                            | some e43 =>
                              match h2EnclA bx A 4 4 dhv brs R DR D2 gF with
                              | none => none
                              | some e44 =>
                                match h2EnclA bx A 5 0 dhv brs R DR D2 gF with
                                | none => none
                                | some e50 =>
                                  match h2EnclA bx A 5 1 dhv brs R DR D2 gF with
                                  | none => none
                                  | some e51 =>
                                    match h2EnclA bx A 5 2 dhv brs R DR D2 gF with
                                    | none => none
                                    | some e52 =>
                                      match h2EnclA bx A 5 3 dhv brs R DR D2 gF with
                                      | none => none
                                      | some e53 =>
                                        match h2EnclA bx A 5 4 dhv brs R DR D2 gF with
                                        | none => none
                                        | some e54 =>
                                          match h2EnclA bx A 5 5 dhv brs R DR D2 gF with
                                          | none => none
                                          | some e55 =>
                                            some (h2Get e00 e10 e11 e20 e21 e22 e30 e31 e32 e33 e40 e41 e42 e43 e44 e50 e51 e52 e53 e54 e55)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem h2AllA_eq (bx : QBox) (A : AtomEnv) (hA : A.Correct bx)
    (dhv : Fin 3 → QI) (brs : List QI)
    (hH : h2CoversB A = true)
    (hG : ∀ i m, ((gExpr i m).tabs.all fun p => (A.lookup p).isSome) = true) :
    h2AllA bx A dhv brs = h2AllH bx dhv brs := by
  have hgeq : ∀ i m, hEvalA bx A (gExpr i m) brs = hEval bx (gExpr i m) brs :=
    fun i m => hEvalA_eq bx A hA (gExpr i m) brs (hG i m)
  have hmem : ∀ j k, (j, k) ∈ allPairs → ∀ i,
      ((hExpr i j k).tabs.all fun p => (A.lookup p).isSome) = true := by
    intro j k hjk i
    exact List.all_eq_true.mp (List.all_eq_true.mp hH (j, k) hjk) i
      (List.mem_finRange i)
  have henc : ∀ j k, (j, k) ∈ allPairs → h2EnclA bx A j k dhv brs
      (fun i => hEval bx (rhoQ i) brs) (fun i => hEval bx (drhoQ i) brs)
      (fun i => hEval bx (drho2Q i) brs) (fun i m => hEvalA bx A (gExpr i m) brs)
      = h2EnclH bx j k dhv brs
        (fun i => hEval bx (rhoQ i) brs) (fun i => hEval bx (drhoQ i) brs)
        (fun i => hEval bx (drho2Q i) brs) (fun i m => hEval bx (gExpr i m) brs) := by
    intro j k hjk
    have h1 := h2EnclA_eq bx A hA j k dhv brs
      (fun i => hEval bx (rhoQ i) brs) (fun i => hEval bx (drhoQ i) brs)
      (fun i => hEval bx (drho2Q i) brs) (fun i m => hEvalA bx A (gExpr i m) brs)
      (fun i => hmem j k hjk i)
    have hfeq : (fun i m => hEvalA bx A (gExpr i m) brs)
        = (fun i m => hEval bx (gExpr i m) brs) := by
      funext i m
      exact hgeq i m
    rw [h1, hfeq]
  unfold h2AllA h2AllH
  dsimp only
  rw [henc 0 0 (by decide), henc 1 0 (by decide), henc 1 1 (by decide),
    henc 2 0 (by decide), henc 2 1 (by decide), henc 2 2 (by decide),
    henc 3 0 (by decide), henc 3 1 (by decide), henc 3 2 (by decide),
    henc 3 3 (by decide), henc 4 0 (by decide), henc 4 1 (by decide),
    henc 4 2 (by decide), henc 4 3 (by decide), henc 4 4 (by decide),
    henc 5 0 (by decide), henc 5 1 (by decide), henc 5 2 (by decide),
    henc 5 3 (by decide), henc 5 4 (by decide), henc 5 5 (by decide)]
  try rfl

/-- Arm-B2 point gradients (atoms from the environment). -/
def g2AllA (pt : QBox) (A : AtomEnv) (dhv : Fin 3 → QI) (brs : List QI)
    (R DR : Fin 3 → Option QI) : Option (Fin 6 → QI) :=
  let gF : Fin 3 → Fin 6 → Option QI := fun i m => hEvalA pt A (gExpr i m) brs
  match g2EnclH pt 0 dhv brs R DR gF with
  | none => none
  | some g0 =>
    match g2EnclH pt 1 dhv brs R DR gF with
    | none => none
    | some g1 =>
      match g2EnclH pt 2 dhv brs R DR gF with
      | none => none
      | some g2 =>
        match g2EnclH pt 3 dhv brs R DR gF with
        | none => none
        | some g3 =>
          match g2EnclH pt 4 dhv brs R DR gF with
          | none => none
          | some g4 =>
            match g2EnclH pt 5 dhv brs R DR gF with
            | none => none
            | some g5 => some ![g0, g1, g2, g3, g4, g5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem g2AllA_eq (pt : QBox) (A : AtomEnv) (hA : A.Correct pt)
    (dhv : Fin 3 → QI) (brs : List QI) (R DR : Fin 3 → Option QI)
    (hG : ∀ i m, ((gExpr i m).tabs.all fun p => (A.lookup p).isSome) = true) :
    g2AllA pt A dhv brs R DR = g2AllH pt dhv brs R DR := by
  have hgeq : ∀ i m, hEvalA pt A (gExpr i m) brs = hEval pt (gExpr i m) brs :=
    fun i m => hEvalA_eq pt A hA (gExpr i m) brs (hG i m)
  unfold g2AllA g2AllH
  simp only [hgeq]
  try rfl

/-! ## The arm-B2 leaf checker -/

/-- The full leaf checker over a shared atom environment (arm B2). -/
def checkLeafA (bx : QBox) (tabsB tabsP : List Poly6) (brs : List QI) :
    Option (QI × (Fin 6 → QI) × (Fin 6 → Fin 6 → QI) × QR) :=
  let pt : QBox := ⟨bx.c, bx.c⟩
  let A := atomEnvOf tabsB bx
  let Ap := atomEnvOf tabsP pt
  let D := hEvalA bx A (.poly deltaT) brs
  let dB0 := hEvalA bx A (.poly (d4T 0)) brs
  let dB1 := hEvalA bx A (.poly (d4T 1)) brs
  let dB2 := hEvalA bx A (.poly (d4T 2)) brs
  let Dc := hEvalA pt Ap (.poly deltaT) brs
  let d40 := hEvalA pt Ap (.poly (d4T 0)) brs
  let d41 := hEvalA pt Ap (.poly (d4T 1)) brs
  let d42 := hEvalA pt Ap (.poly (d4T 2)) brs
  let Rp : Fin 3 → Option QI := fun i => hEval pt (rhoQ i) brs
  let DRp : Fin 3 → Option QI := fun i => hEval pt (drhoQ i) brs
  match guardLayerH D bx brs with
  | none => none
  | some _ =>
    match dihBoxAllH D dB0 dB1 dB2 bx brs with
    | none => none
    | some dhvB =>
      match h2AllA bx A dhvB brs with
      | none => none
      | some H2 =>
        match dihPointAllH Dc d40 d41 d42 bx brs with
        | none => none
        | some dhvC =>
          match g2AllA pt Ap dhvC brs Rp DRp with
          | none => none
          | some g2 =>
            match vEnclH bx brs Dc d40 d41 d42 Rp with
            | none => none
            | some v =>
              if ((v.hi.add (s1Of bx g2)).add (s2Of bx H2)).lt ⟨0, 0⟩ then
                some (v, g2, H2, (v.hi.add (s1Of bx g2)).add (s2Of bx H2))
              else none

/-- Coverage hypotheses for the concrete tab lists, as one bundle. -/
abbrev CoversOk (bx : QBox) (tabsB tabsP : List Poly6) : Prop :=
  (h2CoversB (atomEnvOf tabsB bx) = true)
  ∧ (∀ i m, ((gExpr i m).tabs.all fun p =>
      ((atomEnvOf tabsB bx).lookup p).isSome) = true)
  ∧ (∀ i m, ((gExpr i m).tabs.all fun p =>
      ((atomEnvOf tabsP ⟨bx.c, bx.c⟩).lookup p).isSome) = true)
  ∧ (((.poly deltaT : HExpr).tabs.all fun p =>
      ((atomEnvOf tabsB bx).lookup p).isSome) = true)
  ∧ (∀ i : Fin 3, ((.poly (d4T i) : HExpr).tabs.all fun p =>
      ((atomEnvOf tabsB bx).lookup p).isSome) = true)
  ∧ (((.poly deltaT : HExpr).tabs.all fun p =>
      ((atomEnvOf tabsP ⟨bx.c, bx.c⟩).lookup p).isSome) = true)
  ∧ (∀ i : Fin 3, ((.poly (d4T i) : HExpr).tabs.all fun p =>
      ((atomEnvOf tabsP ⟨bx.c, bx.c⟩).lookup p).isSome) = true)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
/-- **Value equality of the arm-B2 checker with the hoisted checker** (hence,
via `checkLeafH_eq`, with the baseline checker). -/
theorem checkLeafA_eq (bx : QBox) (tabsB tabsP : List Poly6) (brs : List QI)
    (hcov : CoversOk bx tabsB tabsP) :
    checkLeafA bx tabsB tabsP brs = checkLeafH bx brs := by
  obtain ⟨hcH, hcGB, hcGP, hcD, hcDB, hcDc, hcDc4⟩ := hcov
  have hA : (atomEnvOf tabsB bx).Correct bx := atomEnvOf_correct tabsB bx
  have hAp : (atomEnvOf tabsP ⟨bx.c, bx.c⟩).Correct ⟨bx.c, bx.c⟩ :=
    atomEnvOf_correct tabsP ⟨bx.c, bx.c⟩
  have eD : hEvalA bx (atomEnvOf tabsB bx) (.poly deltaT) brs
      = hEval bx (.poly deltaT) brs :=
    hEvalA_eq bx _ hA _ brs hcD
  have edB : ∀ i : Fin 3, hEvalA bx (atomEnvOf tabsB bx) (.poly (d4T i)) brs
      = hEval bx (.poly (d4T i)) brs :=
    fun i => hEvalA_eq bx _ hA _ brs (hcDB i)
  have eDc : hEvalA ⟨bx.c, bx.c⟩ (atomEnvOf tabsP ⟨bx.c, bx.c⟩) (.poly deltaT) brs
      = hEval ⟨bx.c, bx.c⟩ (.poly deltaT) brs :=
    hEvalA_eq ⟨bx.c, bx.c⟩ _ hAp _ brs hcDc
  have edC : ∀ i : Fin 3, hEvalA ⟨bx.c, bx.c⟩ (atomEnvOf tabsP ⟨bx.c, bx.c⟩)
      (.poly (d4T i)) brs = hEval ⟨bx.c, bx.c⟩ (.poly (d4T i)) brs :=
    fun i => hEvalA_eq ⟨bx.c, bx.c⟩ _ hAp _ brs (hcDc4 i)
  have eh2 : ∀ dhv, h2AllA bx (atomEnvOf tabsB bx) dhv brs = h2AllH bx dhv brs :=
    fun dhv => h2AllA_eq bx _ hA dhv brs hcH hcGB
  have eg2 : ∀ dhv, g2AllA ⟨bx.c, bx.c⟩ (atomEnvOf tabsP ⟨bx.c, bx.c⟩) dhv brs
      (fun i => hEval ⟨bx.c, bx.c⟩ (rhoQ i) brs)
      (fun i => hEval ⟨bx.c, bx.c⟩ (drhoQ i) brs)
      = g2AllH ⟨bx.c, bx.c⟩ dhv brs
      (fun i => hEval ⟨bx.c, bx.c⟩ (rhoQ i) brs)
      (fun i => hEval ⟨bx.c, bx.c⟩ (drhoQ i) brs) :=
    fun dhv => g2AllA_eq ⟨bx.c, bx.c⟩ _ hAp dhv brs _ _ hcGP
  unfold checkLeafA checkLeafH
  simp only [eD, edB 0, edB 1, edB 2, eDc, edC 0, edC 1, edC 2, eh2, eg2]
  try rfl

/-- **Soundness of the arm-B2 checker** (transported through both equalities;
statement unchanged). -/
theorem checkLeafA_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (tabsB tabsP : List Poly6) (brs : List QI) (hcov : CoversOk bx tabsB tabsP)
    (v : QI) (g2 : Fin 6 → QI) (H2 : Fin 6 → Fin 6 → QI) (ub : QR)
    (h : checkLeafA bx tabsB tabsP brs = some (v, g2, H2, ub)) :
    ∀ x ∈ bx.set, f2F x < 0 :=
  checkLeaf_sound bx hpos hne brs v g2 H2 ub
    (checkLeafH_eq bx brs ▸ checkLeafA_eq bx tabsB tabsP brs hcov ▸ h)

#print axioms hEvalA_eq
#print axioms checkLeafA_eq
#print axioms checkLeafA_sound

end Hess829
end Kepler.Text.TaylorSecond
