/-
Bridge part 3 — the rule layer (`pRuleWith` / `pRuleXWith` / `pRuleXNT`), the
fused node pass (`pFuseNodesTS` / `pCheckFuseTPS`), and the master simulation
theorem `island_true_imp_landed_true`, followed by the production terminal
`island_validA` (island `true` ⇒ landed `ValidA`).
-/
import Kepler.OxIsland.Simulate

namespace Kepler.OxIslandBridge

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.QitnpeaTerm

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- Op-1 branch: the two `Fin` proofs of the same index are proof-irrelevant. -/
theorem c_coordK_same {n : Nat} (cq : Fin n → QR) (a : Nat) (h1 h2 : a < n) :
    NLI6.dCoordK (n := n) (cq ⟨a, h1⟩)
        (fun k => if k.val = a then QI.const dOne else dZeroI)
      = NLI6.dCoordK (n := n) (cq ⟨a, h2⟩)
        (fun k => if k.val = a then QI.const dOne else dZeroI) := by
  have h : (⟨a, h1⟩ : Fin n) = ⟨a, h2⟩ := Fin.ext rfl
  rw [h]

theorem c_packCoordK_same {n : Nat} (cq : Fin n → QR) (a : Nat) (h1 h2 : a < n) :
    packJet (NLI6.dCoordK (n := n) (cq ⟨a, h1⟩)
        (fun k => if k.val = a then QI.const dOne else dZeroI))
      = packJet (NLI6.dCoordK (n := n) (cq ⟨a, h2⟩)
        (fun k => if k.val = a then QI.const dOne else dZeroI)) := by
  have h : (⟨a, h1⟩ : Fin n) = ⟨a, h2⟩ := Fin.ext rfl
  rw [h]

theorem map_toJet_map {n : Nat} (pre : List (IPJet n)) :
    (pre.map OxI.PJet.toJet).map tJet = (pre.map tPJet).map PJet.toJet := by
  induction pre with
  | nil => rfl
  | cons x xs ih => simp [c_PJet_toJet, ih]

theorem map_toJet_map' {n : Nat} (pre : List (IPJet n)) :
    (pre.map OxI.PJet.toJet).map tJet = pre.map (fun x => (tPJet x).toJet) := by
  induction pre with
  | nil => rfl
  | cons x xs ih => simp [c_PJet_toJet, ih]

theorem option_map_pack {n : Nat} (o : Option (IJet n)) :
    Option.map (tPJet ∘ OxI.packJet) o = Option.map packJet (Option.map tJet o) := by
  cases o with
  | none => rfl
  | some J => simp [Function.comp_def, c_packJet]

theorem c_nthOptG_jet {n : Nat} : ∀ (l : List (IJet n)) (i : Nat),
    (OxI.nthOptG l i).map tJet = NLI6.nthOptG (l.map tJet) i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => c_nthOptG_jet xs k

theorem c_idxGetG_jet {n : Nat} (prev : List (IJet n)) (i : Nat) :
    (OxI.idxGetG prev i).map tJet = NLI6.idxGetG (prev.map tJet) i := by
  unfold OxI.idxGetG NLI6.idxGetG
  rw [List.length_map, c_nthOptG_jet]

theorem c_nthOptG_pjet {n : Nat} : ∀ (l : List (IPJet n)) (i : Nat),
    (OxI.nthOptG l i).map tPJet = NLI6.nthOptG (l.map tPJet) i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => c_nthOptG_pjet xs k

theorem c_idxGetG_pjet {n : Nat} (prev : List (IPJet n)) (i : Nat) :
    (OxI.idxGetG prev i).map tPJet = NLI6.idxGetG (prev.map tPJet) i := by
  unfold OxI.idxGetG NLI6.idxGetG
  rw [List.length_map, c_nthOptG_pjet]

theorem c_evalStep {n : Nat} (cert : INLICert n) (prev : List (IJet n)) (nd : INNode n) :
    (OxI.evalStep cert prev nd).map tJet =
      NLI6.evalStep (tNLICert cert) (prev.map tJet) (tNNode nd) := by
  unfold OxI.evalStep NLI6.evalStep
  split <;> simp_all [← c_idxGetG_jet]
  all_goals try (split <;> simp_all [← c_idxGetG_jet])
  all_goals try (cases h1 : OxI.idxGetG prev nd.a <;> cases h2 : OxI.idxGetG prev nd.b <;>
    simp_all [← c_idxGetG_jet])
  all_goals try (split <;> simp_all [← c_idxGetG_jet])
  all_goals try (exact c_coordK_same (fun i => tQR (cert.cq i)) nd.a _ _)

/-! ## `pRuleWith` -/
theorem c_pRuleWith {n : Nat} (litI : INNode n → Option (IPJet n))
    (litL : NNode n → Option (PJet n)) (hlit : ∀ nd, (litI nd).map tPJet = litL (tNNode nd))
    (w : Fin n → IPInt) (cert : INLICert n) (pre : List (IPJet n)) (nd : INNode n) :
    (OxI.pRuleWith litI w cert pre nd).map tPJet =
      pRuleWith litL (tWP w) (tNLICert cert) (pre.map tPJet) (tNNode nd) := by
  unfold OxI.pRuleWith pRuleWith
  split <;> simp_all [← c_idxGetG_pjet, hlit, Function.comp_def, c_packJet, List.map_map,
    map_toJet_map, ← Option.map_map, c_evalStep]
  all_goals try (cases h1 : OxI.idxGetG pre nd.a <;> cases h2 : OxI.idxGetG pre nd.b <;>
    simp_all [← c_idxGetG_pjet])
  all_goals try (split <;> simp_all [← c_idxGetG_pjet])
  all_goals try (exact c_packCoordK_same (fun i => tQR (cert.cq i)) nd.a _ _)
  all_goals simp [option_map_pack, c_evalStep, map_toJet_map', Option.map_map, ← List.map_map]

/-! ## `pRuleXWith` -/
theorem c_pRuleXWith {n : Nat} (litI : INNode n → Option (IPJet n))
    (litL : NNode n → Option (PJet n)) (hlit : ∀ nd, (litI nd).map tPJet = litL (tNNode nd))
    (w : Fin n → IPInt) (cert : INLICert n) (pre : List (IPJet n)) (nd : INNode n) :
    (OxI.pRuleXWith litI w cert pre nd).map tPJet =
      pRuleXWith litL (tWP w) (tNLICert cert) (pre.map tPJet) (tNNode nd) := by
  unfold OxI.pRuleXWith pRuleXWith
  split <;> simp_all [← c_idxGetG_pjet, c_pRuleWith litI litL hlit w cert pre nd,
    OxI.PJet.toJet, PJet.toJet, OxI.PQI.toQI, PQI.toQI]
  all_goals try (cases h1 : OxI.idxGetG pre nd.a <;>
    simp_all [← c_idxGetG_pjet, c_pRuleWith litI litL hlit w cert pre nd,
      OxI.PJet.toJet, PJet.toJet, OxI.PQI.toQI, PQI.toQI])
  all_goals try (split <;> simp_all [← c_idxGetG_pjet, c_pRuleWith litI litL hlit w cert pre nd,
    OxI.PJet.toJet, PJet.toJet, OxI.PQI.toQI, PQI.toQI])

/-! ## `pRuleXNT` -/
theorem c_pRuleXNT {n : Nat} (litI : INNode n → Option (IPJet n))
    (litL : NNode n → Option (PJet n)) (hlit : ∀ nd, (litI nd).map tPJet = litL (tNNode nd))
    (w : Fin n → IPInt) (cert : INLICert n) (pre : List (IPJet n)) (nd : INNode n) :
    (OxI.pRuleXNT litI w cert pre nd).map tPJet =
      pRuleXNT litL (tWP w) (tNLICert cert) (pre.map tPJet) (tNNode nd) := by
  unfold OxI.pRuleXNT pRuleXNT
  rw [show (tNNode nd).op = nd.op from rfl]
  by_cases h11 : nd.op = 11
  · rw [if_pos h11, if_pos h11]
    cases h1 : OxI.idxGetG pre nd.a <;> simp_all [← c_idxGetG_pjet]
  · rw [if_neg h11, if_neg h11]
    exact c_pRuleXWith litI litL hlit w cert pre nd

@[simp] theorem option_map_ite {α β : Type} (f : α → β) (p : Prop) [Decidable p] (X Y : Option α) :
    Option.map f (if p then X else Y) = if p then Option.map f X else Option.map f Y := by
  by_cases h : p <;> simp [h]

theorem option_map_ite_none {α β : Type} (f : α → β) (p : Prop) [Decidable p] (X : Option α) :
    Option.map f (if p then X else none) = if p then Option.map f X else none := by
  by_cases h : p <;> simp [h]

/-- The fused node pass commutes with the translation. -/
theorem c_pFuseNodesTS {n : Nat} (litI : INNode n → Option (IPJet n))
    (litL : NNode n → Option (PJet n)) (hlit : ∀ nd, (litI nd).map tPJet = litL (tNNode nd))
    (w : Fin n → IPInt) (cert : INLICert n) (nodes : List (INNode n))
    (pre : List (IPJet n)) :
    (OxI.pFuseNodesTS litI w cert nodes pre).map (List.map tPJet) =
      pFuseNodesTS litL (tWP w) (tNLICert cert) (nodes.map tNNode) (pre.map tPJet) := by
  induction nodes generalizing pre with
  | nil => rfl
  | cons nd rest ih =>
    simp only [OxI.pFuseNodesTS, pFuseNodesTS, List.map_cons, ← c_pKidsOK, List.length_map]
    by_cases hk : OxI.pKidsOK pre.length nd = true
    · simp only [hk, if_true]
      cases hR : OxI.pRuleXNT litI w cert pre nd with
      | none =>
        have hL : pRuleXNT litL (tWP w) (tNLICert cert) (pre.map tPJet) (tNNode nd) = none := by
          rw [← c_pRuleXNT litI litL hlit w cert pre nd, hR]; rfl
        simp [hR, hL]
      | some R =>
        have hL : pRuleXNT litL (tWP w) (tNLICert cert) (pre.map tPJet) (tNNode nd)
            = some (tPJet R) := by
          rw [← c_pRuleXNT litI litL hlit w cert pre nd, hR]; rfl
        simp only [hR, hL, c_pWfNeedT, c_pjWfB, option_map_ite]
        by_cases hw : pWfNeedT (tNNode nd) = true
        · simp only [hw, if_true]
          by_cases hj : pjWfB (tPJet R) = true
          · simp only [hj, if_true]
            exact ih (R :: pre)
          · simp [hj]
        · simp [hw]
          exact ih (R :: pre)
    · simp [hk, ← c_pKidsOK]

/-- **The general simulation of the packed checker.** -/
theorem c_pCheckFuseTPS {n : Nat} (litI : INNode n → Option (IPJet n))
    (litL : NNode n → Option (PJet n)) (hlit : ∀ nd, (litI nd).map tPJet = litL (tNNode nd))
    (w : Fin n → IPInt) (cert : INLICert n) :
    OxI.pCheckFuseTPS litI w cert = pCheckFuseTPS litL (tWP w) (tNLICert cert) := by
  unfold OxI.pCheckFuseTPS pCheckFuseTPS
  rw [show (tNLICert cert).nodes = cert.nodes.map tNNode from rfl]
  have hfuse := c_pFuseNodesTS litI litL hlit w cert cert.nodes []
  simp only [List.map_nil] at hfuse
  rw [← hfuse]
  cases h : OxI.pFuseNodesTS litI w cert cert.nodes [] with
  | none => simp [h]
  | some l =>
    cases l with
    | nil => simp [h]
    | cons root rest =>
      simp only [h, Option.map_some, List.map_cons]
      exact c_pSlackOk w root

/-- **Island-true ⇒ landed-true** (the general bridge). -/
theorem island_true_imp_landed_true {n : Nat} (litI : INNode n → Option (IPJet n))
    (litL : NNode n → Option (PJet n)) (hlit : ∀ nd, (litI nd).map tPJet = litL (tNNode nd))
    (w : Fin n → IPInt) (cert : INLICert n)
    (h : OxI.pCheckFuseTPS litI w cert = true) :
    pCheckFuseTPS litL (tWP w) (tNLICert cert) = true := by
  rw [← c_pCheckFuseTPS litI litL hlit w cert]
  exact h

/-! ## The concrete tag-7 literal table and the weight vector -/
/-- Island `lit7P` maps to the landed `lit7P` under the translation. -/
theorem c_lit7P (nd : INNode 6) : (OxI.lit7P nd).map tPJet = lit7P (tNNode nd) := by
  by_cases h0 : nd.a = 0
  · simp [OxI.lit7P, lit7P, option_map_ite, h0]
  · by_cases h2 : nd.a = 2
    · simp [OxI.lit7P, lit7P, option_map_ite, h0, h2]
    · simp [OxI.lit7P, lit7P, option_map_ite, h0, h2]

/-- Island `packQRup` maps to the landed `packQRup`. -/
theorem c_packQRup (q : IQR) : tPInt (OxI.packQRup q) = packQRup (tQR q) := by
  simp [OxI.packQRup, packQRup]

/-- Island `wOf` maps to the landed `wOf`. -/
theorem c_wOf {n : Nat} (cert : INLICert n) :
    tWP (fun i => OxI.packQRup (cert.wq i)) = fun i => packQRup ((tNLICert cert).wq i) := by
  funext i
  simp [tWP, c_packQRup]

end Kepler.OxIslandBridge
