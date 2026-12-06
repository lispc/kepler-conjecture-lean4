
/-
Kepler.Text.TaylorCert.PackedToNLI6Term — lane `t11-222-land-w1` (2026-12-06).

**C3 + C4: the slack transfer and `checkNLI6` assembly.**

* `dSlackOk_of_covers` (C3): the pass terminal `dInfl w X < X.v.lo` transfers
  from the wider jet to the narrower one (inflation is monotone under
  containment and the narrower `v.lo` is larger).
* `checkNLI_of_packedCheck` (C4): a passing packed check plus the branch-level
  literal/precondition facts yields `checkNLI pre cert = true` — the
  `match` on the exact data fold is discharged by rewriting with the C2 fold
  equation (`evalStep_fold_of_pFuseNodesSym`), never re-evaluated.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; this file only adds
definitions and lemmas.
-/
import Kepler.Text.TaylorCert.PackedToNLI6Fold

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI toQ_le toQ_lt)
open Kepler.Text.TaylorCert.S1Trace (coversJet coversJet_fst s1TagOK)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## C3: the slack transfers -/

theorem dSlackOk_of_covers {n : Nat} (w : Fin n → QR) (hw : ∀ i, 0 ≤ (w i).toQ)
    {P E : Jet n} (h : coversJet P E = true) (hP : NLI6.dSlackOk w P = true) :
    NLI6.dSlackOk w E = true := by
  have h1 : (NLI6.dInfl w E).toQ ≤ (NLI6.dInfl w P).toQ := dInfl_covers_mono w hw h
  have h2 : (NLI6.dInfl w P).toQ < P.v.lo.toQ := by
    have := (toQ_lt _ _).mp hP
    simpa only [NLI6.dSlackOk] using this
  have h3 : P.v.lo.toQ ≤ E.v.lo.toQ :=
    (toQ_le _ _).mp (Bool.and_eq_true_iff.mp (coversJet_fst h)).1
  exact (toQ_lt _ _).mpr (lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3))

/-! ## C4: `checkNLI6` from the packed check -/

/-- **C4**: a passing packed check yields the exact declarative checker. -/
theorem checkNLI_of_packedCheck {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (pre : NNode n → Bool)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hcovE : ∀ (nd : NNode n) (Re : Jet n), lit7E nd = some Re → coversJet Re nd.lit = true)
    (hwfE : ∀ (nd : NNode n), nd ∈ cert.nodes → ∀ (Re : Jet n),
      lit7E nd = some Re → wfJet Re)
    (hlitE : ∀ (nd : NNode n), lit7E nd = some nd.lit ∨ lit7E nd = none)
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLitP : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hOK : ∀ nd ∈ cert.nodes, nodeOK nd = true)
    (hno10 : ∀ nd ∈ cert.nodes, nd.op ≠ 10)
    (hpre : ∀ nd ∈ cert.nodes, pre nd = true)
    (hbox : dBoxOK cert = true)
    (hcheck : pCheckFuseSym lit7P wp cert = true) :
    checkNLI pre cert = true := by
  -- the packed root slack
  obtain ⟨root, rest, hwalk, _hck, hslack⟩ :=
    pCheckFuseSym_nliCheck lit7P lit7E hLit hwfLitP cert wp hW hw hvocab hcheck
  -- the exact data fold
  obtain ⟨outD, hfoldD, hlenD, hcov, _hwf⟩ :=
    evalStep_fold_of_pFuseNodesSym lit7P cert wp hW hw lit7E hcovE hlitE hLit hwfLitP
      cert.nodes [] [] (root :: rest) hvocab hOK hno10 hwfE rfl
      (fun a A A' hA _ => by simp only [idxGetG, List.length_nil, nthOptG] at hA; cases hA)
      (fun A hA => by simp only [List.not_mem_nil] at hA)
      (fun A' hA' => by simp only [List.not_mem_nil] at hA')
      hwalk
  -- the certificate is nonempty
  have hne : cert.nodes ≠ [] := by
    intro hnil
    have h := pFuseNodesSym_length lit7P wp cert cert.nodes [] (root :: rest) hwalk
    rw [hnil] at h
    simp only [List.length_nil, List.length_cons, Nat.add_zero] at h
    omega
  have hD_len : outD.length = cert.nodes.length := by
    have h := hlenD
    simp only [List.length_nil, Nat.zero_add] at h
    exact h
  have hlenPos : 0 < outD.length := by
    rw [hD_len]
    exact List.length_pos_iff.mpr hne
  cases houtD : outD with
  | nil => rw [houtD] at hlenPos; exact absurd hlenPos (by simp)
  | cons root' rest' =>
    -- `root` (packed head) at index `nodes.length - 1` and `root'` likewise
    have hP_len : (root :: rest).length = cert.nodes.length := by
      have h := pFuseNodesSym_length lit7P wp cert cert.nodes [] (root :: rest) hwalk
      simpa using h
    have hA : idxGetG (root :: rest) (cert.nodes.length - 1) = some root := by
      rw [← hP_len, show (root :: rest).length - 1 = rest.length from by simp]
      exact idxGetG_cons_new root rest
    have hidx : cert.nodes.length - 1 = rest'.length := by
      have h := hD_len
      rw [houtD] at h
      simp only [List.length_cons] at h
      omega
    have hB : idxGetG outD (cert.nodes.length - 1) = some root' := by
      rw [hidx, houtD]
      exact idxGetG_cons_new root' rest'
    have hcovRoot : coversJet root.toJet root' = true := hcov _ root root' hA hB
    have hslack' : NLI6.dSlackOk cert.wq root' = true :=
      dSlackOk_of_covers cert.wq hw hcovRoot hslack
    unfold checkNLI
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨List.all_eq_true.mpr hpre, hbox⟩, ?_⟩
    rw [hfoldD, houtD]
    exact hslack'

end Packed
end Kepler.Text.TaylorCert
