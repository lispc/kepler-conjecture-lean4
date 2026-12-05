/-
Kepler.Text.TaylorCert.QitnpeaTermSoundX — lane `ox-shared-terminal-pilot-w1`
(2026-12-05).

**The `WithX` semantic terminal** (the S-1 route of
`ox-shared-terminal-parity-w1`): `semTraceX` is `QitnpeaTerm.semTrace` with
`nliCheckTraceWith` → `nliCheckTraceWithX` and `nliRuleWith` → `nliRuleWithX`,
so tag `11` (wide `atan`) certificates get a semantic chain without the
`pCheckTerm_sound` vocabulary hypothesis `s1TagOK ∨ op = 7`.

* `sStepOf_exists_of_evalStepX` — the dim-6 semantic step `sStepOf` succeeds
  whenever `evalStep` does, for tags `≤ 6`/`10`/`11`;
* `semTraceX` — over the declared hints (the packed recomputation) the trace
  check `nliCheckTraceWithX` produces semantic jets whose `X` field is the
  declared hint, S1-enclosed by it, together with the shape fold
  `FoldPS fStepPS` output;
* `pCheckFuseTPS_pos` — the **shared-shape terminal**: a passing tight fused
  checker (`pCheckFuseTPS`, which yields `nliCheckWithX` plus the root
  `dSlackOk`), the shape fold `FoldPS fStepPS pshapes [] = some (ff :: fs)`
  and the shape/position facts prove `0 < ff` on the certificate box.
  No `Fold (sStepX …)` is used: the declared hints are the data.

Tag `11` nodes travel the same `sStepOf`/`stdStep` path as tags `0`–`6`/`10`
(`stdStep_sound_atanW`); tags `8`/`9` (the `matan` arms, absent from the Ox
`n1_i30` DAG) are excluded by the explicit `hn89` hypothesis.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.QitnpeaTermSound
import Kepler.Text.TaylorCert.NliUnifiedX
import Kepler.Text.TaylorCert.PackedFuseTight

namespace Kepler.Text.TaylorCert
namespace QitnpeaTermX

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI dHalf QR.toQ QR.mul QR.add)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.QitnpeaTerm (lit7P lit7E lit7_guard lit7_wf
  sStepOf_exists_of_evalStep nodeOK_of_evalStep sStepOf_lit)
open Kepler.Text.QitnpeaAlign (slackN_margin pos_of_slackN_margin)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-! ## 1. The semantic step for the extended vocabulary (tags ≤ 6, 10, 11) -/

/-- **The dim-6 semantic step exists whenever `evalStep` succeeds**, for tags
`≤ 6`/`10`/`11` (in particular tag `11`; no `s1TagOK` hypothesis). -/
theorem sStepOf_exists_of_evalStepX (cert : NLICert 6) (ctx : NLCtx cert)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)} {nd : NNode 6} {X : Jet 6}
    (hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11) (h7 : nd.op ≠ 7)
    (h : evalStep cert (preS.map (·.X)) nd = some X) :
    ∃ S, sStepOf ctx preS nd = some S ∧ S.X = X := by
  have h9 : nd.op ≠ 9 := by omega
  have hnode : nodeOK nd = true := nodeOK_of_evalStep h9 h
  obtain ⟨S, hS, hSX⟩ := stdStep_sound_atanW cert ctx preS nd X hnode hop h
  exact ⟨S, by simpa only [sStepOf, if_neg h7] using hS, hSX⟩

/-! ## 2. The semantic chain over the declared hints (`WithX`) -/

/-- **The semantic chain exists (extended checker).**  Over any declared-hint
list `hints` whose `nliCheckTraceWithX` trace check passes (tags `0`–`6`/`7`/
`10`/`11`, no `8`/`9`), the semantic step `sStepOf` produces a list of jets
(newest first) whose `X` field is exactly the declared hint, together with the
shape-fold output of `fStepPS`. -/
theorem semTraceX (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (nodes : List (NNode 6)) (hints : List (Jet 6)) (pshapes : List PShape6)
      (preS : List (SJet ctx.D ctx.c ctx.wQ))
      (prevF : List ((Fin 6 → ℝ) → ℝ)) (k : Nat),
      hints.length = nodes.length →
      nodes.map nodeShape = pshapes.map PShape6.src →
      preS.map (·.f) = prevF → preS.length = k → posOkS k pshapes →
      (∀ nd ∈ nodes, nd.op ≠ 8 ∧ nd.op ≠ 9) →
      nliCheckTraceWithX lit7E cert (preS.map (·.X)) (nodes.zip hints) = true →
      ∃ (out : List (SJet ctx.D ctx.c ctx.wQ)) (outF : List ((Fin 6 → ℝ) → ℝ)),
        out.length = preS.length + nodes.length ∧
        out.map (·.X) = hints.reverse ++ preS.map (·.X) ∧
        out.map (·.f) = outF ∧
        FoldPS fStepPS pshapes prevF = some outF
  | [], [], [], preS, prevF, k, _, _, hprev, _, _, _, _ => by
    exact ⟨preS, prevF, by simp, by simp, hprev, rfl⟩
  | [], [], _ :: _, _, _, _, _, hsh, _, _, _, _, _ => by simp at hsh
  | [], _ :: _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, _, _, hsh, _, _, _, _, _ => by simp at hsh
  | nd :: ns, Z :: zs, ps :: pss, preS, prevF, k, hlen, hsh, hprev, hlenk, hpos,
      hno89, htr => by
    -- trace check
    simp only [List.zip_cons_cons, nliCheckTraceWithX, Bool.and_eq_true] at htr
    obtain ⟨hnode, htail⟩ := htr
    simp only [nliCheckNodeWithX, Bool.and_eq_true] at hnode
    obtain ⟨_hkids, hnode⟩ := hnode
    cases hR : nliRuleWithX lit7E cert (preS.map (·.X)) nd with
    | none => rw [hR] at hnode; cases hnode
    | some R =>
      rw [hR] at hnode
      -- the semantic step for this node (its data is the declared-hint rule result)
      obtain ⟨S', hS', hS1Z⟩ : ∃ S' : SJet ctx.D ctx.c ctx.wQ,
          sStepOf ctx preS nd = some S' ∧ S1Encl ctx.D ctx.c ctx.wQ S'.f Z := by
        by_cases h7 : nd.op = 7
        · have hlit : lit7E nd = some R := by
            simpa only [nliRuleWithX, if_pos h7] using hR
          exact sStepOf_lit ctx h7 hlit hnode
        · have hok : s1TagOKX nd = true := by
            by_cases h : s1TagOKX nd = true
            · exact h
            · rw [nliRuleWithX, if_neg h7, if_neg h] at hR
              cases hR
          have hE : evalStep cert (preS.map (·.X)) nd = some R := by
            simpa only [nliRuleWithX, if_neg h7, if_pos hok] using hR
          -- tag-11 vocabulary from `s1TagOKX` minus the excluded `8`/`9`
          obtain ⟨hn8, hn9⟩ := hno89 nd (by simp)
          have hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 := by
            rcases (s1TagOKX_spec nd).mp hok with h | h | h | h | h
            · exact Or.inl h
            · exact absurd h hn8
            · exact absurd h hn9
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          obtain ⟨S', hS', hS'X⟩ := sStepOf_exists_of_evalStepX cert ctx hop h7 hE
          refine ⟨S', hS', ?_⟩
          have h1 : S1Encl ctx.D ctx.c ctx.wQ S'.f R := hS'X ▸ Kepler.Text.TaylorCert.QitnpeaTerm.SJet.s1encl S'
          exact S1Encl.mono h1 hnode
      -- the shape/function step
      simp only [List.map_cons, List.cons.injEq] at hsh
      obtain ⟨hps, hns⟩ := hsh
      obtain ⟨hpa, hpb, hpos'⟩ := hpos
      obtain ⟨sf, hsf, hS'f⟩ := sStepOf_f cert ctx preS prevF nd hprev S' hS'
      have hlenF : prevF.length = k := by rw [← hprev, List.length_map, hlenk]
      have hfps : fStepPS prevF ps = some sf := by
        rw [fStepPS_eq_fStepS prevF ps (by rw [hlenF]; exact hpa)
          (by rw [hlenF]; exact hpb)]
        rw [← hps]
        exact hsf
      -- the next semantic jet: the declared hint becomes the data
      let S : SJet ctx.D ctx.c ctx.wQ := ⟨S'.f, hS1Z.toJetN ctx.hc, Z, hS1Z.jetEqN ctx.hc⟩
      have hSf : S.f = S'.f := rfl
      have hSX : S.X = Z := rfl
      -- induction hypothesis
      obtain ⟨out, outF, hlenOut, hmapX, hmapF, hfoldPS⟩ :=
        semTraceX cert ctx ns zs pss (S :: preS) (sf :: prevF) (k + 1)
          (by simp only [List.length_cons] at hlen ⊢; omega)
          hns
          (by simp only [List.map_cons, hSf, hS'f, hprev])
          (by simp only [List.length_cons, hlenk])
          hpos'
          (fun m hm => hno89 m (List.mem_cons_of_mem nd hm))
          (by
            have hXeq : (S :: preS).map (·.X) = Z :: preS.map (·.X) := by
              simp only [List.map_cons, hSX]
            rw [hXeq]
            exact htail)
      have hlen' : out.length = preS.length + (nd :: ns).length := by
        rw [hlenOut]
        simp only [List.length_cons, hlenk]
        omega
      have hmapX' : out.map (·.X) = (Z :: zs).reverse ++ preS.map (·.X) := by
        rw [hmapX, List.map_cons, hSX, List.reverse_cons]
        simp only [List.append_assoc, List.singleton_append]
      have hfold' : FoldPS fStepPS (ps :: pss) prevF = some outF := by
        simp only [FoldPS, hfps]
        exact hfoldPS
      exact ⟨out, outF, hlen', hmapX', hmapF, hfold'⟩

/-! ## 3. The shared-shape terminal -/

/-- **The shared-shape semantic terminal.**  A passing tight fused checker
(`pCheckFuseTPS`) plus the shape fold and the shape/position facts prove the
strict positivity of the shape-fold root `ff` on the whole certificate box.

The route: `pCheckFuseTPS_nliCheck` gives `nliCheckWithX` on the packed
declared hints plus the root `dSlackOk`; `semTraceX` builds the semantic chain
over those hints (no `Fold (sStepX …)`); the root hint encloses the root
function (`S1Encl`); `slack_of_checkN` + `pos_of_slackN_margin` close the
positivity. -/
theorem pCheckFuseTPS_pos {cert : NLICert 6} {ctx : NLCtx cert}
    {wp : Fin 6 → PInt} {pshapes : List PShape6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hno89 : ∀ nd ∈ cert.nodes, nd.op ≠ 8 ∧ nd.op ≠ 9)
    (hshape : cert.nodes.map nodeShape = pshapes.map PShape6.src)
    (hpos : posOkS 0 pshapes)
    (hfoldF : FoldPS fStepPS pshapes [] = some (ff :: fs))
    (hcheck : pCheckFuseTPS lit7P wp cert = true) :
    ∀ x ∈ ctx.D, 0 < ff x := by
  obtain ⟨root, rest, hP, hck, hslack⟩ :=
    pCheckFuseTPS_nliCheck lit7P lit7E lit7_guard lit7_wf cert wp hW hw hvocab hcheck
  have hlen : (root :: rest).length = cert.nodes.length :=
    pFuseNodesTS_length lit7P wp cert cert.nodes [] (root :: rest) hP
  have hnpos : 0 < cert.nodes.length := by
    simp only [List.length_cons] at hlen
    omega
  -- the check gives the unified checker on the packed declared hints
  unfold nliCheckWithX at hck
  rw [Bool.and_eq_true] at hck
  obtain ⟨hlenHints, htrace⟩ := hck
  have htrace' : nliCheckTraceWithX lit7E cert []
      (cert.nodes.zip (((root :: rest).map PJet.toJet).reverse)) = true := by
    simpa only [NliCert.trace] using htrace
  have hlenH : (((root :: rest).map PJet.toJet).reverse).length = cert.nodes.length := by
    simpa only [List.length_reverse, List.length_map] using of_decide_eq_true hlenHints
  -- the semantic chain over the declared hints
  obtain ⟨out, outF, hlenOut, hmapX, hmapF, hfoldPS⟩ :=
    semTraceX cert ctx cert.nodes (((root :: rest).map PJet.toJet).reverse) pshapes [] [] 0
      hlenH hshape rfl rfl hpos hno89 htrace'
  cases out with
  | nil =>
    simp only [List.length_nil] at hlenOut
    omega
  | cons Sroot restS =>
    have hmapX' : Sroot.X :: restS.map (·.X) = (root :: rest).map PJet.toJet := by
      have h := hmapX
      simp only [List.map_cons, List.map_nil, List.append_nil] at h
      rw [h]
      simp only [List.reverse_reverse, List.map_cons]
    have hSrootX : Sroot.X = root.toJet := (List.cons.inj hmapX').1
    have hS1 : S1Encl ctx.D ctx.c ctx.wQ Sroot.f root.toJet := by
      rw [← hSrootX]
      exact Kepler.Text.TaylorCert.QitnpeaTerm.SJet.s1encl Sroot
    -- the kit root slack closes the positivity
    let J : HOL2JetN ctx.D ctx.c ctx.wQ Sroot.f := hS1.toJetN ctx.hc
    have hsl : (0 : ℝ) < slackN J :=
      slack_of_checkN (J := J) (X := root.toJet) (w := cert.wq)
        (hS1.jetEqN ctx.hc) (fun i => ctx.hW i) hslack
    have hposall : ∀ x ∈ ctx.D, (0 : ℝ) < Sroot.f x :=
      pos_of_slackN_margin J ctx.hconv ctx.hw (0 : ℝ) hsl
    -- the root function is the shape-fold root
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

#print axioms sStepOf_exists_of_evalStepX
#print axioms semTraceX
#print axioms pCheckFuseTPS_pos

end QitnpeaTermX
end Kepler.Text.TaylorCert
