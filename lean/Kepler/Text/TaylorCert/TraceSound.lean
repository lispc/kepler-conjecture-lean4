/-
Kepler.Text.TaylorCert.TraceSound — lane `taylor-cert-hmem-trace-w1` (2026-12-02).

**Soundness of the trace checker.**

`nodeCheck_sound` decodes the local rational rule of one node: given real values
of the children inside their *declared* intervals (the induction hypothesis of
`traceCheckNodes_sound`), the node's real value lies in its declared interval.
`traceCheckNodes_sound` folds this over the node list; `traceCheck_node_sound`
extracts **every** node index (one trace, many roots) and `traceCheck_sound`
is the root corollary.

No analysis is hidden here: the only analytic inputs are `Trace.sqrt_local`
(endpoint squares), `Trace.inv_local` (`QInterval.mem_inv`), and
`Trace.atan_local` (`TraceAtan`'s rational arctan bound).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.Trace

namespace Kepler.Text.TaylorCert

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_le toQ_lt toQ_dZero
  toQI_add toQI_sub toQI_mul toQI_neg)

set_option autoImplicit false

/-- **Per-node soundness.**  A passing local rule, applied to real child values
inside the declared child intervals, contains the node's real value. -/
theorem nodeCheck_sound {n : Nat} {B : Box n} {preV : List ℝ} {qpre : List QI}
    {nd : Node n} {σ : Fin n → ℝ}
    (hσ : σ ∈ B.toSet)
    (hlen : preV.length = qpre.length)
    (hmem : List.Forall₂ (fun I v => I.toQI.mem v) qpre preV)
    (hck : nodeCheck B qpre.length qpre nd = true) :
    nd.out.toQI.mem (nd.sem σ preV) := by
  obtain ⟨op, kids, out⟩ := nd
  simp only [nodeCheck, Bool.and_eq_true] at hck
  obtain ⟨⟨_harity, hok⟩, hcore⟩ := hck
  have hchild : ∀ k ∈ kids, (qpre.getD k izero).toQI.mem (preV.getD k 0) :=
    fun k hk => forall₂_getD hmem k (kidOk_spec hok k hk)
  cases op with
  | const q =>
      cases kids with
      | nil =>
          simp only [coreCheck, Bool.and_eq_true] at hcore
          show out.toQI.mem ((q.toQ : ℝ))
          exact ⟨by exact_mod_cast (toQ_le out.lo q).mp hcore.1,
            by exact_mod_cast (toQ_le q out.hi).mp hcore.2⟩
      | cons k ks => simp [coreCheck] at hcore
  | coord i =>
      cases kids with
      | nil =>
          simp only [coreCheck, Bool.and_eq_true] at hcore
          have h1 := (toQ_le out.lo (B.lo i)).mp hcore.1
          have h2 := (toQ_le (B.hi i) out.hi).mp hcore.2
          show out.toQI.mem (σ i)
          exact ⟨le_trans (by exact_mod_cast h1) (hσ i).1,
            le_trans (hσ i).2 (by exact_mod_cast h2)⟩
      | cons k ks => simp [coreCheck] at hcore
  | add =>
      cases kids with
      | nil => simp [coreCheck] at hcore
      | cons a rest =>
          cases rest with
          | nil => simp [coreCheck] at hcore
          | cons b rest' =>
              cases rest' with
              | cons c rest'' => simp [coreCheck] at hcore
              | nil =>
                  simp only [coreCheck, Bool.and_eq_true] at hcore
                  show out.toQI.mem (preV.getD a 0 + preV.getD b 0)
                  exact covers_sound hcore (by
                    rw [toQI_add]
                    exact QInterval.mem_add (hchild a (by simp)) (hchild b (by simp)))
  | sub =>
      cases kids with
      | nil => simp [coreCheck] at hcore
      | cons a rest =>
          cases rest with
          | nil => simp [coreCheck] at hcore
          | cons b rest' =>
              cases rest' with
              | cons c rest'' => simp [coreCheck] at hcore
              | nil =>
                  simp only [coreCheck, Bool.and_eq_true] at hcore
                  show out.toQI.mem (preV.getD a 0 - preV.getD b 0)
                  exact covers_sound hcore (by
                    rw [toQI_sub]
                    exact QInterval.mem_sub (hchild a (by simp)) (hchild b (by simp)))
  | mul =>
      cases kids with
      | nil => simp [coreCheck] at hcore
      | cons a rest =>
          cases rest with
          | nil => simp [coreCheck] at hcore
          | cons b rest' =>
              cases rest' with
              | cons c rest'' => simp [coreCheck] at hcore
              | nil =>
                  simp only [coreCheck, Bool.and_eq_true] at hcore
                  show out.toQI.mem (preV.getD a 0 * preV.getD b 0)
                  exact covers_sound hcore (by
                    rw [toQI_mul]
                    exact QInterval.mem_mul (hchild a (by simp)) (hchild b (by simp)))
  | neg =>
      cases kids with
      | nil => simp [coreCheck] at hcore
      | cons a rest =>
          cases rest with
          | cons b rest' => simp [coreCheck] at hcore
          | nil =>
              simp only [coreCheck, Bool.and_eq_true] at hcore
              show out.toQI.mem (-(preV.getD a 0))
              exact covers_sound hcore (by
                rw [toQI_neg]
                exact QInterval.mem_neg (hchild a (by simp)))
  | inv =>
      cases kids with
      | nil => simp [coreCheck] at hcore
      | cons a rest =>
          cases rest with
          | cons b rest' => simp [coreCheck] at hcore
          | nil =>
              simp only [coreCheck, Bool.and_eq_true, Bool.or_eq_true] at hcore
              obtain ⟨hsign, hcov⟩ := hcore
              show out.toQI.mem ((preV.getD a 0)⁻¹)
              refine inv_local (hchild a (by simp)) ?_ hcov
              rcases hsign with hs | hs
              · left
                have h := (toQ_lt dZero (qpre.getD a izero).lo).mp hs
                rwa [toQ_dZero] at h
              · right
                have h := (toQ_lt (qpre.getD a izero).hi dZero).mp hs
                rwa [toQ_dZero] at h
  | sqrt =>
      cases kids with
      | nil => simp [coreCheck] at hcore
      | cons a rest =>
          cases rest with
          | cons b rest' => simp [coreCheck] at hcore
          | nil =>
              simp only [coreCheck, Bool.and_eq_true, Bool.or_eq_true] at hcore
              obtain ⟨⟨⟨hJ, hlo⟩, hhi0⟩, hhi⟩ := hcore
              show out.toQI.mem (Real.sqrt (preV.getD a 0))
              refine sqrt_local (hchild a (by simp)) ?_ ?_ ?_ ?_
              · have h := (toQ_le dZero (qpre.getD a izero).lo).mp hJ
                rwa [toQ_dZero] at h
              · rcases hlo with h0 | h0
                · left
                  have h := (toQ_le out.lo dZero).mp h0
                  rwa [toQ_dZero] at h
                · exact Or.inr ((toQ_le _ _).mp h0)
              · have h := (toQ_le dZero out.hi).mp hhi0
                rwa [toQ_dZero] at h
              · exact (toQ_le _ _).mp hhi
  | atan =>
      cases kids with
      | nil => simp [coreCheck] at hcore
      | cons a rest =>
          cases rest with
          | cons b rest' => simp [coreCheck] at hcore
          | nil =>
              simp only [coreCheck, Bool.and_eq_true] at hcore
              show out.toQI.mem (Real.arctan (preV.getD a 0))
              exact atan_local (hchild a (by simp))
                ((toQ_le out.lo _).mp hcore.1) ((toQ_le _ out.hi).mp hcore.2)

/-! ## Whole-trace soundness -/

theorem traceCheckNodes_sound {n : Nat} {B : Box n} {σ : Fin n → ℝ}
    (hσ : σ ∈ B.toSet) :
    ∀ (ns : List (Node n)) (preV : List ℝ) (qpre : List QI),
      preV.length = qpre.length →
      List.Forall₂ (fun I v => I.toQI.mem v) qpre preV →
      traceCheckNodes B qpre ns = true →
      List.Forall₂ (fun I v => I.toQI.mem v) (qpre ++ ns.map Node.out)
        (preV ++ evalFrom σ preV ns)
  | [], preV, qpre, _hlen, hmem, _ => by
      simpa [evalFrom] using hmem
  | nd :: rest, preV, qpre, hlen, hmem, hck => by
      rw [traceCheckNodes] at hck
      simp only [Bool.and_eq_true] at hck
      obtain ⟨hnd, hrest⟩ := hck
      have hsem : nd.out.toQI.mem (nd.sem σ preV) := nodeCheck_sound hσ hlen hmem hnd
      have hlen' : (preV ++ [nd.sem σ preV]).length = (qpre ++ [nd.out]).length := by
        simp only [List.length_append, List.length_singleton, hlen]
      have hmem' : List.Forall₂ (fun I v => I.toQI.mem v) (qpre ++ [nd.out])
          (preV ++ [nd.sem σ preV]) := forall₂_append_singleton hmem hsem
      have ih := traceCheckNodes_sound hσ rest (preV ++ [nd.sem σ preV])
        (qpre ++ [nd.out]) hlen' hmem' hrest
      simpa [evalFrom, List.append_assoc] using ih

/-- **Per-node soundness of a checked trace** (all node indices). -/
theorem traceCheck_node_sound {n : Nat} {B : Box n} {t : Trace n}
    (hck : traceCheck B t = true) :
    ∀ x ∈ B.toSet, ∀ k, k < t.nodes.length →
      (t.ivs.getD k izero).toQI.mem (SemAt t k x) := by
  intro x hx k hk
  unfold traceCheck at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  have hall := traceCheckNodes_sound hx t.nodes [] [] (by simp) List.Forall₂.nil hck.2
  have hk' : k < t.ivs.length := by simpa [Trace.ivs] using hk
  have := forall₂_getD hall k hk'
  simpa [SemAt, Trace.ivs] using this

/-- **Root soundness of a checked trace.** -/
theorem traceCheck_sound {n : Nat} {B : Box n} {t : Trace n}
    (hck : traceCheck B t = true) :
    ∀ x ∈ B.toSet, (t.rootOut).toQI.mem (SemAt t t.root x) := by
  intro x hx
  unfold traceCheck at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  have hck' : traceCheck B t = true := by simp [traceCheck, hck]
  have h := traceCheck_node_sound hck' x hx t.root hck.1
  simpa [Trace.rootOut] using h

/-! ## Axiom audit -/

#print axioms traceCheck_sound
#print axioms traceCheck_node_sound

end Kepler.Text.TaylorCert
