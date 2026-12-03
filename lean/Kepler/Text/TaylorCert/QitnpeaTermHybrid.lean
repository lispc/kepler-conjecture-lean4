/-
Kepler.Text.TaylorCert.QitnpeaTermHybrid — lane `qitnpea-packed-terminal-w1` (2026-12-03).

**The tight-and-fast packed rule** for the g4 terminal.

The landed `PackedRuleX.pRuleXWith` evaluates every tag in packed arithmetic,
but `PackedJetX.pAtanJet` gives the `atan` node the **constant `[-1,1]` value
bracket** — a value loss of ~1 per `atan` node (14 in the g4 DAG) against a bank
threshold of `0.0114`, so the fully-packed terminal is *false* on the g4 leaves
(measured).  The landed `PackedRule.pRuleWith` delegates tags `5`/`6`/`10` to the
kit's exact `evalStep`; that is sound and tight but ~34 s/leaf (the exact
`dSqrt`/`dInv` on packed data dominate).

`pRuleH` is the middle: tags `0`–`7` use `pRuleXWith` (packed; `pInvJet` /
`pSqrtJet` keep the kit's sign/bracket structure, so no tightness is lost) and
only tag `10` delegates to the kit's exact `evalStep` (keeping `atanBox`).
Measured on `L0000`: the terminal decides `true` in ≈12 s (vs ≈34 s delegating,
and `false` fully packed).

This module proves the whole chain for `pRuleH`: per-node dominance
(`pRuleH_sound`), the forward-walk checker (`pCheckNodesH`) and its trace
decomposition (`pCheckNodesH_soundWith`), the single-pass terminal
(`pCheckTermH`) with its soundness (`pCheckTermH_sound`) and the local bank form
(`pCheckTermH_bank`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.QitnpeaTermShape

namespace Kepler.Text.TaylorCert
namespace QitnpeaTerm

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI dHalf QR.toQ QR.mul QR.add)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.QitnpeaAlign

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-! ## 1. The hybrid rule and its per-node dominance -/

/-- **The hybrid packed rule**: `pRuleXWith` everywhere except tag `10`, which
delegates to the kit's exact `evalStep` on the declared packed hints (keeping
the kit's `atanBox` value bracket). -/
noncomputable def pRuleH (wp : Fin 6 → PInt) (cert : NLICert 6) (pre : List (PJet 6))
    (nd : NNode 6) : Option (PJet 6) :=
  match nd.op with
  | 10 => (evalStep cert (pre.map PJet.toJet) nd).map packJet
  | _ => pRuleXWith lit7P wp cert pre nd

theorem pRuleH_of_ne {wp : Fin 6 → PInt} {cert : NLICert 6} {pre : List (PJet 6)}
    {nd : NNode 6} (h10 : nd.op ≠ 10) :
    pRuleH wp cert pre nd = pRuleXWith lit7P wp cert pre nd := by
  unfold pRuleH
  split
  · rename_i h
    exact absurd h h10
  · rfl

/-- **Per-node dominance of the hybrid rule.** -/
theorem pRuleH_sound {cert : NLICert 6} {wp : Fin 6 → PInt}
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    {preP : List (PJet 6)} (hpre : ∀ A ∈ preP, wfP A) (nd : NNode 6) {Rp : PJet 6}
    (hR : pRuleH wp cert preP nd = some Rp)
    (hwfB : pWfNeed nd = true → pjWfB Rp = true)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7) :
    ∃ Re : Jet 6,
      nliRuleWith lit7E cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp := by
  by_cases h10 : nd.op = 10
  · -- the delegated `atan`
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h10
    subst h10
    simp only [pRuleH] at hR
    cases hE : evalStep cert (preP.map PJet.toJet) ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩ with
    | none => rw [hE] at hR; cases hR
    | some X =>
      rw [hE] at hR
      injection hR with hRp
      subst hRp
      have hok : s1TagOK (⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode 6) = true := by
        rfl
      have hrule : nliRuleWith lit7E cert (preP.map PJet.toJet)
          ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩ = some X := by
        rw [nliRuleWith, if_neg (show (10 : Nat) ≠ 7 by omega), if_pos hok]
        exact hE
      -- extract the exact `dAtan` from `evalStep`
      cases hA : idxGetG preP a with
      | none =>
        have hA' : idxGetG (preP.map PJet.toJet) a = none := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        simp only [evalStep, hA'] at hE
        cases hE
      | some A =>
        have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        simp only [evalStep, hA'] at hE
        by_cases han : dAtanOK cert.wq A.toJet = true
        · rw [dif_pos han] at hE
          have hX : X = dAtan cert.wq A.toJet := by
            injection hE with h
            exact h.symm
          subst hX
          refine ⟨dAtan cert.wq A.toJet, hrule, coversJet_packJet _, ?_⟩
          exact wfP_packJet_dAtan cert.wq A.toJet han
            (wfJet_toJet A (hpre A (mem_of_idxGetG hA)))
        · rw [dif_neg han] at hE
          cases hE
  · have hR' : pRuleXWith lit7P wp cert preP nd = some Rp := by
      rw [← pRuleH_of_ne h10]
      exact hR
    exact pRuleX_sound lit7P lit7E lit7_guard lit7_wf cert wp hW hw preP hpre nd hR' hwfB hvocab

/-! ## 2. The forward-walk checker for the hybrid rule -/

/-- **The hybrid checker** (recompute mode): `pCheckNodesX` with `pRuleH`. -/
noncomputable def pCheckNodesH (wp : Fin 6 → PInt) (cert : NLICert 6) :
    List (NNode 6) → List (PJet 6) → Bool
  | [], _ => true
  | nd :: rest, pre =>
      pKidsOK pre.length nd &&
        (match pRuleH wp cert pre nd with
         | some R =>
           (if pWfNeed nd then pjWfB R else true) && pCheckNodesH wp cert rest (R :: pre)
         | none => false)

/-- **The hybrid forward walk is a valid declarative trace.** -/
theorem pCheckNodesH_soundWith {cert : NLICert 6} {wp : Fin 6 → PInt}
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ) :
    ∀ (nodes : List (NNode 6)) (preP : List (PJet 6)),
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7) →
      (∀ A ∈ preP, wfP A) →
      pCheckNodesH wp cert nodes preP = true →
      ∃ outP zs : List (PJet 6),
        Fold (pRuleH wp cert) nodes preP = some outP ∧
        outP = zs.reverse ++ preP ∧
        (∀ A ∈ outP, wfP A) ∧
        nliCheckTraceWith lit7E cert (preP.map PJet.toJet)
          (nodes.zip (zs.map PJet.toJet)) = true
  | [], preP, _, hpre, _ => by
      exact ⟨preP, [], by simp [Fold], by simp, hpre, by simp [nliCheckTraceWith]⟩
  | nd :: rest, preP, hvocab, hpre, hcheck => by
      simp only [pCheckNodesH] at hcheck
      rw [Bool.and_eq_true] at hcheck
      obtain ⟨hkids, hrest⟩ := hcheck
      cases hR : pRuleH wp cert preP nd with
      | none => rw [hR] at hrest; cases hrest
      | some Rp =>
        rw [hR] at hrest
        rw [Bool.and_eq_true] at hrest
        obtain ⟨hwfB, hrest⟩ := hrest
        have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 := hvocab nd (by simp)
        obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleH_sound hW hw hpre nd hR
          (fun h => by rw [if_pos h] at hwfB; exact hwfB) hvocabNd
        have hnode : nliCheckNodeWith lit7E cert (preP.map PJet.toJet) Rp.toJet nd = true := by
          unfold nliCheckNodeWith
          rw [Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · have hk := pKidsOK_s1KidsOK nd preP.length hvocabNd hkids
            simpa only [List.length_map] using hk
          · rw [hRe]; exact hcov
        obtain ⟨outP, zs, hfold, hout, hwf, htrace⟩ :=
          pCheckNodesH_soundWith hW hw rest (Rp :: preP)
            (fun m hm => hvocab m (List.mem_cons_of_mem nd hm))
            (fun A hA => by
              rcases List.mem_cons.mp hA with rfl | hA
              · exact hwfRp
              · exact hpre A hA)
            hrest
        refine ⟨outP, Rp :: zs, ?_, ?_, hwf, ?_⟩
        · simp only [Fold, hR]; exact hfold
        · rw [hout]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        · simp only [List.map_cons, List.zip_cons_cons, nliCheckTraceWith, hnode, Bool.true_and]
          exact htrace

/-! ## 3. The single-pass hybrid terminal -/

/-- **Single-pass hybrid check+fold**. -/
noncomputable def pFoldChkH (wp : Fin 6 → PInt) (cert : NLICert 6) :
    List (NNode 6) → List (PJet 6) → Option (List (PJet 6))
  | [], pre => some pre
  | nd :: rest, pre =>
    match hR : pRuleH wp cert pre nd with
    | some R =>
      if pKidsOK pre.length nd && (if pWfNeed nd then pjWfB R else true) then
        pFoldChkH wp cert rest (R :: pre)
      else none
    | none => none

theorem pFoldChkH_sound {wp : Fin 6 → PInt} {cert : NLICert 6} :
    ∀ (nodes : List (NNode 6)) (pre out : List (PJet 6)),
      pFoldChkH wp cert nodes pre = some out →
      Fold (pRuleH wp cert) nodes pre = some out ∧
        pCheckNodesH wp cert nodes pre = true
  | [], pre, out, h => by
      simp only [pFoldChkH, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩
  | nd :: rest, pre, out, h => by
      simp only [pFoldChkH] at h
      split at h
      · rename_i R hR
        by_cases hk : (pKidsOK pre.length nd && (if pWfNeed nd then pjWfB R else true)) = true
        · rw [if_pos hk] at h
          obtain ⟨hfold, hchk⟩ := pFoldChkH_sound rest (R :: pre) out h
          obtain ⟨hk1, hk2⟩ := Bool.and_eq_true_iff.mp hk
          refine ⟨?_, ?_⟩
          · simp only [Fold, hR]; exact hfold
          · simp only [pCheckNodesH, hR]
            rw [Bool.and_eq_true]
            exact ⟨hk1, by rw [Bool.and_eq_true]; exact ⟨hk2, hchk⟩⟩
        · rw [if_neg hk] at h
          exact absurd h (by simp)
      · exact absurd h (by simp)

/-- **The hybrid packed terminal check**. -/
noncomputable def pCheckTermH (wp : Fin 6 → PInt) (cert : NLICert 6) (m : ℚ) : Bool :=
  dBoxOK cert &&
    (match pFoldChkH wp cert cert.nodes [] with
     | some (root :: _) => (pInfl wp root).lt root.v.lo &&
         decide ((pInfl wp root).toQ + m < root.v.lo.toQ)
     | _ => false)

theorem pCheckTermH_elim {wp : Fin 6 → PInt} {cert : NLICert 6} {m : ℚ}
    (h : pCheckTermH wp cert m = true) :
    pCheckNodesH wp cert cert.nodes [] = true ∧ dBoxOK cert = true ∧
    ∃ (root : PJet 6) (rest : List (PJet 6)),
      Fold (pRuleH wp cert) cert.nodes [] = some (root :: rest) ∧
      (pInfl wp root).toQ + m < root.v.lo.toQ := by
  unfold pCheckTermH at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hbox, h2⟩ := h
  split at h2
  next root rest heq =>
    rw [Bool.and_eq_true] at h2
    obtain ⟨hfold, hchk⟩ := pFoldChkH_sound cert.nodes [] (root :: rest) heq
    exact ⟨hchk, hbox, root, rest, hfold, of_decide_eq_true h2.2⟩
  next heq => simp at h2

/-! ## 4. Soundness of the hybrid terminal -/

/-- **`pCheckTermH` is sound**: a passing hybrid packed terminal proves the
margin `m < ff` on the whole certificate box, for the aligned shape-fold root
`ff`. -/
theorem pCheckTermH_sound {cert : NLICert 6} {ctx : NLCtx cert}
    {wp : Fin 6 → PInt} {m : ℚ} {pshapes : List PShape6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7)
    (hnpos : 0 < cert.nodes.length)
    (hshape : cert.nodes.map nodeShape = pshapes.map PShape6.src)
    (hpos : posOkS 0 pshapes)
    (hfoldF : FoldPS fStepPS pshapes [] = some (ff :: fs))
    (hcheck : pCheckTermH wp cert m = true) :
    ∀ x ∈ ctx.D, (m : ℝ) < ff x := by
  obtain ⟨hcheckNodes, _hboxOK, root, rest, hfoldTerm, hmargin⟩ := pCheckTermH_elim hcheck
  obtain ⟨outP, zs, hfold, houtP, hwf, htrace⟩ :=
    pCheckNodesH_soundWith hW hw cert.nodes [] hvocab (fun A hA => by simp at hA) hcheckNodes
  have hOutEq : outP = root :: rest := by
    rw [hfold] at hfoldTerm
    exact Option.some.inj hfoldTerm
  have hwfRoot : wfP root := hwf root (by rw [hOutEq]; exact List.mem_cons_self)
  have hlenZs : zs.length = cert.nodes.length := by
    have h1 : outP.length = cert.nodes.length + ([] : List (PJet 6)).length :=
      S1Trace.Fold_length (pRuleH wp cert) cert.nodes [] outP hfold
    have h2 : outP.length = zs.length := by rw [houtP]; simp
    rw [h2] at h1
    simp at h1
    omega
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

/-- **The hybrid terminal's local bank form**: `γ4 / 2 > 0.0057` on the leaf
box ∩ statement box. -/
theorem pCheckTermH_bank {cert : NLICert 6} {ctx : NLCtx cert} {wp : Fin 6 → PInt}
    {pshapes : List PShape6}
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7)
    (hnpos : 0 < cert.nodes.length)
    (hshape : cert.nodes.map nodeShape = pshapes.map PShape6.src)
    (hpos : posOkS 0 pshapes)
    (hfoldF : FoldPS fStepPS pshapes [] = some (f412 :: fTail))
    (hcheck : pCheckTermH wp cert (((57 : ℚ) / 5000)) = true)
    {x : Fin 6 → ℝ} (hx : x ∈ ctx.D) (hs : stmtBox x) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 := by
  have hleaf := pCheckTermH_sound hW hw hvocab hnpos hshape hpos hfoldF hcheck x hx
  obtain ⟨h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h⟩ := hs
  have heq : f412 x = gamma4Lin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
    Fcert_eq_target x h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rw [heq] at hleaf
  have hp0 : (0 : ℝ) < (x 0) := by linarith [h1l, two_hminus_bounds.1]
  have hp1 : (0 : ℝ) < (x 1) := by linarith
  have hp2 : (0 : ℝ) < (x 2) := by linarith [h3l, two_hminus_bounds.1]
  have hp3 : (0 : ℝ) < (x 3) := by linarith [h4l, hplus_eq]
  have hp4 : (0 : ℝ) < (x 4) := by linarith
  have hp5 : (0 : ℝ) < (x 5) := by linarith
  have hle := gamma4Lin_le_gamma4 hp0 hp1 hp2 hp3 hp4 hp5
  have h57 : (((57 : ℚ) / 5000 : ℚ) : ℝ) = 0.0114 := by norm_num
  rw [h57] at hleaf
  linarith


end QitnpeaTerm
end Kepler.Text.TaylorCert
