/-
Kepler.Text.TaylorCert.QitnpeaTermSound — lane `qitnpea-packed-terminal-w1` (2026-12-03).

**The packed terminal and its soundness** (part 3 of the route opened in
`QitnpeaPackedTerm`):

* `pCheckXTerm` — `pCheckNodesX` plus the *margin* on the packed fold's root
  (`(pInfl wp root).toQ + m < root.v.lo.toQ`), i.e. the packed analogue of
  `QitnpeaAlign.checkNLI6M`;
* `dSum2_toQ` / `dErr_toQ` / `dInfl_le_w` — the `QR`-fold values and the
  weight monotonicity of the kit's inflation;
* `pCheckXTerm_sound` — a passing packed terminal proves `m < ff x` on the
  whole certificate box, where `ff` is the aligned shape-fold root function
  (`FoldPS fStepPS pshapes [] = some (ff :: fs)`).

The proof route: the packed checker's trace decomposition
(`pCheckNodesX_soundWith`) gives the declared hints; `semTrace` builds the
semantic chain over them; the root hint encloses the root function
(`S1Encl`); the packed margin bounds the kit inflation on the root hint
(`pInfl_le` + `dInfl_le_w`); `slackN_margin` + `pos_of_slackN_margin` close
the positivity.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.QitnpeaPackedTerm

namespace Kepler.Text.TaylorCert
namespace QitnpeaTerm

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI dHalf QR.toQ QR.mul QR.add
  toQ_dZero toQ_add toQ_mul toQ_dHalf toQ_sub toQ_neg)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.QitnpeaAlign (slackN_margin pos_of_slackN_margin)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-! ## 1. The packed terminal -/

/-- **Single-pass packed check+fold**: the `pCheckNodes` guards and the
`pRuleWith` fold in one recursion (so the kernel evaluates the fold once). -/
noncomputable def pFoldChk (lit7 : NNode 6 → Option (PJet 6)) (wp : Fin 6 → PInt)
    (cert : NLICert 6) : List (NNode 6) → List (PJet 6) → Option (List (PJet 6))
  | [], pre => some pre
  | nd :: rest, pre =>
    match hR : pRuleWith lit7 wp cert pre nd with
    | some R =>
      if pKidsOK pre.length nd && (if pWfNeed nd then pjWfB R else true) then
        pFoldChk lit7 wp cert rest (R :: pre)
      else none
    | none => none

theorem pFoldChk_sound {lit7 : NNode 6 → Option (PJet 6)} {wp : Fin 6 → PInt}
    {cert : NLICert 6} :
    ∀ (nodes : List (NNode 6)) (pre out : List (PJet 6)),
      pFoldChk lit7 wp cert nodes pre = some out →
      Fold (pRuleWith lit7 wp cert) nodes pre = some out ∧
        pCheckNodes lit7 wp cert nodes pre = true
  | [], pre, out, h => by
      simp only [pFoldChk, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩
  | nd :: rest, pre, out, h => by
      simp only [pFoldChk] at h
      split at h
      · rename_i R hR
        by_cases hk : (pKidsOK pre.length nd && (if pWfNeed nd then pjWfB R else true)) = true
        · rw [if_pos hk] at h
          obtain ⟨hfold, hchk⟩ := pFoldChk_sound rest (R :: pre) out h
          obtain ⟨hk1, hk2⟩ := Bool.and_eq_true_iff.mp hk
          refine ⟨?_, ?_⟩
          · simp only [Fold, hR]; exact hfold
          · simp only [pCheckNodes, hR]
            rw [Bool.and_eq_true]
            exact ⟨hk1, by rw [Bool.and_eq_true]; exact ⟨hk2, hchk⟩⟩
        · rw [if_neg hk] at h
          exact absurd h (by simp)
      · exact absurd h (by simp)

/-- **The packed terminal check**: the single-pass packed rule walk plus the
root margin and validity on the packed fold root.

Uses the *delegating* packed rule (`pRuleWith`, whose tags `5`/`6`/`10` are the
kit's exact `evalStep` on the declared packed hints): the fully-packed
`pRuleXWith` gives the `atan` node the constant `[-1,1]` value bracket
(`PackedJetX.pAtanJet`), which loses the root slack; the delegating rule keeps
the kit's `atanBox`/`sqrt` brackets (up to the packed children's outward
rounding) and is the rule whose terminal is tight enough for the bank margin. -/
noncomputable def pCheckTerm (wp : Fin 6 → PInt) (cert : NLICert 6) (m : ℚ) : Bool :=
  dBoxOK cert &&
    (match pFoldChk lit7P wp cert cert.nodes [] with
     | some (root :: _) => (pInfl wp root).lt root.v.lo &&
         decide ((pInfl wp root).toQ + m < root.v.lo.toQ)
     | _ => false)

theorem pCheckTerm_elim {wp : Fin 6 → PInt} {cert : NLICert 6} {m : ℚ}
    (h : pCheckTerm wp cert m = true) :
    pCheckNodes lit7P wp cert cert.nodes [] = true ∧ dBoxOK cert = true ∧
    ∃ (root : PJet 6) (rest : List (PJet 6)),
      pFoldWith lit7P wp cert [] cert.nodes = some (root :: rest) ∧
      (pInfl wp root).toQ + m < root.v.lo.toQ := by
  unfold pCheckTerm at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hbox, h2⟩ := h
  split at h2
  next root rest heq =>
    rw [Bool.and_eq_true] at h2
    have hfold := (pFoldChk_sound cert.nodes [] (root :: rest) heq).1
    have hchk := (pFoldChk_sound cert.nodes [] (root :: rest) heq).2
    have hfold' : pFoldWith lit7P wp cert [] cert.nodes = some (root :: rest) := hfold
    exact ⟨hchk, hbox, root, rest, hfold', of_decide_eq_true h2.2⟩
  next heq => simp at h2

/-! ## 2. The `QR`-fold values and weight monotonicity -/

theorem dSum2_toQ {n : Nat} (w : Fin n → QR) (X : Jet n) :
    (dSum2 w X).toQ = ∑ i, (w i).toQ * ((X.g i).iabs).toQ := by
  rw [dSum2, ← List.foldl_map, toQ_foldl_add, toQ_dZero, List.foldl_map,
    foldl_finRange_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toQ_mul]

theorem dErr_toQ {n : Nat} (w : Fin n → QR) (X : Jet n) :
    (dErr w X).toQ = ∑ i, (w i).toQ * ∑ j, (w j).toQ * ((X.eL i j).iabs).toQ := by
  have hrow : ∀ i : Fin n,
      ((List.finRange n).foldl
        (fun racc j => QR.add racc (QR.mul (w j) ((X.eL i j).iabs))) dZero).toQ
        = ∑ j, (w j).toQ * ((X.eL i j).iabs).toQ := by
    intro i
    rw [← List.foldl_map, toQ_foldl_add, toQ_dZero, List.foldl_map,
      foldl_finRange_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toQ_mul]
  rw [dErr, ← List.foldl_map, toQ_foldl_add, toQ_dZero, List.foldl_map,
    foldl_finRange_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toQ_mul, hrow i]

/-- Validity of the symmetric accessor from the lower triangle. -/
theorem eL_valid {X : Jet 6} (h : ∀ i j, j ≤ i → (X.e i j).lo.toQ ≤ (X.e i j).hi.toQ)
    (i j : Fin 6) : (X.eL i j).lo.toQ ≤ (X.eL i j).hi.toQ := by
  unfold Jet.eL
  by_cases hij : j ≤ i
  · rw [dif_pos hij]; exact h i j hij
  · rw [dif_neg hij]; exact h j i (le_of_lt (lt_of_not_ge hij))

theorem dSum2_le_w {n : Nat} {w w' : Fin n → QR} (X : Jet n)
    (hW : ∀ i, (w i).toQ ≤ (w' i).toQ)
    (hg : ∀ i, (X.g i).lo.toQ ≤ (X.g i).hi.toQ) :
    (dSum2 w X).toQ ≤ (dSum2 w' X).toQ := by
  rw [dSum2_toQ, dSum2_toQ]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hW i) (iabs_nonneg (hg i))

theorem dErr_le_w {n : Nat} {w w' : Fin n → QR} (X : Jet n)
    (hW : ∀ i, (w i).toQ ≤ (w' i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (he : ∀ i j, (X.eL i j).lo.toQ ≤ (X.eL i j).hi.toQ) :
    (dErr w X).toQ ≤ (dErr w' X).toQ := by
  rw [dErr_toQ, dErr_toQ]
  refine Finset.sum_le_sum fun i _ => ?_
  have hinner : ∑ j, (w j).toQ * ((X.eL i j).iabs).toQ
      ≤ ∑ j, (w' j).toQ * ((X.eL i j).iabs).toQ :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hW j) (iabs_nonneg (he i j))
  have hnn : 0 ≤ ∑ j, (w j).toQ * ((X.eL i j).iabs).toQ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (iabs_nonneg (he i j))
  exact mul_le_mul (hW i) hinner hnn (le_trans (hw i) (hW i))

/-- **The kit inflation is monotone in the weight vector.** -/
theorem dInfl_le_w {n : Nat} {w w' : Fin n → QR} (X : Jet n)
    (hW : ∀ i, (w i).toQ ≤ (w' i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hg : ∀ i, (X.g i).lo.toQ ≤ (X.g i).hi.toQ)
    (he : ∀ i j, (X.eL i j).lo.toQ ≤ (X.eL i j).hi.toQ) :
    (dInfl w X).toQ ≤ (dInfl w' X).toQ := by
  unfold dInfl
  rw [toQ_add, toQ_add, toQ_mul, toQ_mul, toQ_dHalf]
  have h1 := dSum2_le_w X hW hg
  have h2 := dErr_le_w X hW hw he
  linarith

/-! ## 3. The terminal is sound -/

/-- **`pCheckTerm` is sound**: a passing packed terminal proves the margin
`m < ff` on the whole certificate box, for the aligned shape-fold root `ff`. -/
theorem pCheckTerm_sound {cert : NLICert 6} {ctx : NLCtx cert}
    {wp : Fin 6 → PInt} {m : ℚ} {pshapes : List PShape6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7)
    (hnpos : 0 < cert.nodes.length)
    (hshape : cert.nodes.map nodeShape = pshapes.map PShape6.src)
    (hpos : posOkS 0 pshapes)
    (hfoldF : FoldPS fStepPS pshapes [] = some (ff :: fs))
    (hcheck : pCheckTerm wp cert m = true) :
    ∀ x ∈ ctx.D, (m : ℝ) < ff x := by
  obtain ⟨hcheckNodes, _hboxOK, root, rest, hfoldTerm, hmargin⟩ := pCheckTerm_elim hcheck
  -- the packed checker's trace decomposition
  obtain ⟨outP, zs, hfold, houtP, hwf, htrace⟩ :=
    pCheckNodes_soundWith lit7P lit7E lit7_guard lit7_wf cert wp hW hw
      cert.nodes [] hvocab (fun A hA => by simp at hA) hcheckNodes
  have hOutEq : outP = root :: rest := by
    have hft := hfoldTerm
    unfold pFoldWith at hft
    rw [hfold] at hft
    exact Option.some.inj hft
  have hwfRoot : wfP root := hwf root (by rw [hOutEq]; exact List.mem_cons_self)
  -- the hint list is the packed recomputation in evaluation order
  have hlenZs : zs.length = cert.nodes.length := by
    have h1 : outP.length = cert.nodes.length + ([] : List (PJet 6)).length :=
      S1Trace.Fold_length (pRuleWith lit7P wp cert) cert.nodes [] outP hfold
    have h2 : outP.length = zs.length := by rw [houtP]; simp
    rw [h2] at h1
    simp at h1
    omega
  -- the semantic chain
  obtain ⟨out, outF, hlenOut, hmapX, hmapF, hfoldPS⟩ :=
    semTrace cert ctx cert.nodes (zs.map PJet.toJet) pshapes [] [] 0
      (by simp only [List.length_map]; exact hlenZs)
      hshape rfl rfl hpos (by simpa using htrace)
  cases out with
  | nil =>
    simp only [List.length_nil] at hlenOut
    omega
  | cons Sroot restS =>
    have hmapX' : Sroot.X :: restS.map (·.X) = (root :: rest).map PJet.toJet := by
      have h := hmapX
      simp only [List.map_cons, List.map_nil, List.append_nil] at h
      rw [h]
      have hz : zs.reverse = outP := by rw [houtP]; simp
      rw [← List.map_reverse, hz, hOutEq]
    have hSrootX : Sroot.X = root.toJet := (List.cons.inj hmapX').1
    have hS1 : S1Encl ctx.D ctx.c ctx.wQ Sroot.f root.toJet := by
      rw [← hSrootX]
      exact SJet.s1encl Sroot
    -- the packed margin bounds the kit inflation on the root hint
    have hve : ∀ i j, j ≤ i → (root.toJet.e i j).lo.toQ ≤ (root.toJet.e i j).hi.toQ :=
      (wfJet_toJet root hwfRoot).e
    have hvg : ∀ i, (root.toJet.g i).lo.toQ ≤ (root.toJet.g i).hi.toQ :=
      (wfJet_toJet root hwfRoot).g
    have hinfl : (dInfl cert.wq root.toJet).toQ ≤ (pInfl wp root).toQ := by
      have h1 : (dInfl cert.wq root.toJet).toQ ≤
          (dInfl (fun i => (wp i).toQR) root.toJet).toQ :=
        dInfl_le_w root.toJet (fun i => by rw [PInt.toQR_toQ]; exact hW i) hw hvg
          (fun i j => eL_valid hve i j)
      have h2 : (dInfl (fun i => (wp i).toQR) root.toJet).toQ ≤ (pInfl wp root).toQ := by
        refine pInfl_le (fun i => (wp i).toQR) wp root ?_ ?_ ?_ ?_
        · intro i; rw [PInt.toQR_toQ]
        · intro i; rw [PInt.toQR_toQ]; exact le_trans (hw i) (hW i)
        · intro i j; exact hwfRoot.2.2 i j
        · intro i; exact hwfRoot.2.1 i
      exact h1.trans h2
    have hmargin' : (dInfl cert.wq root.toJet).toQ + m < root.toJet.v.lo.toQ := by
      have hlo : root.toJet.v.lo.toQ = root.v.lo.toQ := PJet.toJet_v_lo root
      rw [hlo]
      linarith
    let J : HOL2JetN ctx.D ctx.c ctx.wQ Sroot.f := hS1.toJetN ctx.hc
    have hsl : (m : ℝ) < slackN J :=
      slackN_margin (J := J) (X := root.toJet) (w := cert.wq) (m := m)
        (hS1.jetEqN ctx.hc) (fun i => ctx.hW i) hmargin'
    have hposall : ∀ x ∈ ctx.D, (m : ℝ) < Sroot.f x :=
      pos_of_slackN_margin J ctx.hconv ctx.hw (m : ℝ) hsl
    -- the root function is the aligned shape-fold root
    have hff : Sroot.f = ff := by
      have h1 : outF = Sroot.f :: restS.map (·.f) := by
        rw [← hmapF]
        simp
      have h2 : outF = ff :: fs := by
        rw [hfoldF] at hfoldPS
        exact (Option.some.inj hfoldPS).symm
      rw [h2] at h1
      injection h1 with h _
      exact h.symm
    intro x hx
    have h := hposall x hx
    rw [hff] at h
    exact h


end QitnpeaTerm
end Kepler.Text.TaylorCert
