/-
Kepler.Text.TaylorCert.JetTraceCheck — lane `taylor-cert-jet-trace-w1` (2026-12-02).

**From the local rules to the checker theorem.**

`jrule_sound` decodes the tag dispatch of `jrule` (10 branches) and applies the
per-op soundness lemmas of `JetTraceSound` to the declared child intervals
obtained from the prefix invariant `List.Forall₂ (Encl B) pre preF`.
`jcheckNodes_sound` folds it along the node list; `jetTraceCheck_sound` is the
root statement (`pre = []`), and `jetTraceCheck_node_sound` extracts any node
index (one DAG, many roots).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.JetTraceSound

namespace Kepler.Text.TaylorCert
namespace JetTrace

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI dOne dPos dNeg dInvOK
  toQ_le toQ_dOne)

set_option autoImplicit false

/-! ## Prefix plumbing -/

theorem forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {l₁' : List α} {l₂' : List β},
      List.Forall₂ R l₁ l₂ → List.Forall₂ R l₁' l₂' →
      List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂')
  | _, _, _, _, List.Forall₂.nil, h2 => by simpa using h2
  | _, _, _, _, List.Forall₂.cons h h', h2 => by
      simpa using List.Forall₂.cons h (forall₂_append h' h2)

theorem forall₂_kid {n : Nat} {B : Box n} {l₁ : List (JetQI n)} {l₂ : List (Fn n)}
    (h : List.Forall₂ (Encl B) l₁ l₂) {a : Nat} {X : JetQI n} (hx : l₁[a]? = some X) :
    ∃ F, l₂[a]? = some F ∧ Encl B X F := by
  revert a X
  induction h with
  | nil => intro a X hx; simp at hx
  | cons hhead _ ih =>
      intro a X hx
      cases a with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          exact ⟨_, rfl, hhead⟩
      | succ a =>
          simp only [List.getElem?_cons_succ] at hx
          exact ih hx

theorem forall₂_getD {n : Nat} {B : Box n} {l₁ : List (JetQI n)} {l₂ : List (Fn n)}
    (h : List.Forall₂ (Encl B) l₁ l₂) :
    ∀ k, k < l₁.length → Encl B (l₁.getD k (JetQI.zero n)) (l₂.getD k (fun _ => 0)) := by
  induction h with
  | nil => intro k hk; simp at hk
  | cons hhead _ ih =>
      intro k hk
      cases k with
      | zero => simpa using hhead
      | succ k =>
          simp only [List.length_cons] at hk
          simp only [List.getD_cons_succ]
          exact ih k (Nat.lt_of_succ_lt_succ hk)

/-! ## Local rule soundness (tag dispatch) -/

theorem jrule_sound {n : Nat} {B : Box n} {pre : List (JetQI n)} {preF : List (Fn n)}
    {nd : NNode n} {R : JetQI n}
    (hII : List.Forall₂ (Encl B) pre preF) (hR : jrule B pre nd = some R) :
    Encl B R (jfn preF nd) := by
  unfold jrule jruleTag at hR
  split at hR
  · -- tag 0 : const
    rename_i htag
    simp only [Option.some.injEq] at hR
    subst hR
    rw [jfn_const htag]
    exact const_sound nd.p0
  · -- tag 7 : pi
    rename_i htag
    simp only [Option.some.injEq] at hR
    subst hR
    rw [jfn_pi htag]
    exact pi_sound
  · -- tag 1 : coord
    rename_i htag
    split at hR
    · rename_i hlt
      simp only [Option.some.injEq] at hR
      subst hR
      rw [jfn_coord htag, dif_pos hlt]
      exact coord_sound ⟨nd.a, hlt⟩
    · simp at hR
  · -- tag 2 : add
    rename_i htag
    split at hR
    · simp at hR
    · rename_i A hA
      split at hR
      · simp at hR
      · rename_i C hC
        simp only [Option.some.injEq] at hR
        subst hR
        simp only [kid] at hA hC
        obtain ⟨FA, hFA, hEA⟩ := forall₂_kid hII hA
        obtain ⟨FC, hFC, hEC⟩ := forall₂_kid hII hC
        rw [jfn_add htag]
        simp only [lk, hFA, hFC]
        exact add_sound hEA hEC
  · -- tag 3 : sub
    rename_i htag
    split at hR
    · simp at hR
    · rename_i A hA
      split at hR
      · simp at hR
      · rename_i C hC
        simp only [Option.some.injEq] at hR
        subst hR
        simp only [kid] at hA hC
        obtain ⟨FA, hFA, hEA⟩ := forall₂_kid hII hA
        obtain ⟨FC, hFC, hEC⟩ := forall₂_kid hII hC
        rw [jfn_sub htag]
        simp only [lk, hFA, hFC]
        exact sub_sound hEA hEC
  · -- tag 4 : mul
    rename_i htag
    split at hR
    · simp at hR
    · rename_i A hA
      split at hR
      · simp at hR
      · rename_i C hC
        simp only [Option.some.injEq] at hR
        subst hR
        simp only [kid] at hA hC
        obtain ⟨FA, hFA, hEA⟩ := forall₂_kid hII hA
        obtain ⟨FC, hFC, hEC⟩ := forall₂_kid hII hC
        rw [jfn_mul htag]
        simp only [lk, hFA, hFC]
        exact mul_sound hEA hEC
  · -- tag 5 : inv
    rename_i htag
    split at hR
    · simp at hR
    · rename_i A hA
      by_cases hok : dInvOK A.v = true
      · rw [if_pos hok] at hR
        simp only [Option.some.injEq] at hR
        subst hR
        simp only [kid] at hA
        obtain ⟨FA, hFA, hEA⟩ := forall₂_kid hII hA
        rw [jfn_inv htag]
        simp only [lk, hFA]
        exact inv_sound hEA hok
      · rw [if_neg hok] at hR
        simp at hR
  · -- tag 6 : sqrt
    rename_i htag
    split at hR
    · simp at hR
    · rename_i A hA
      by_cases hok : (dPos A.v.lo && dPos (⟨nd.p2, nd.p3⟩ : QI).lo
          && QR.le (⟨nd.p2, nd.p3⟩ : QI).lo (⟨nd.p2, nd.p3⟩ : QI).hi
          && QR.le A.v.lo A.v.hi
          && QR.le ((⟨nd.p2, nd.p3⟩ : QI).lo.mul (⟨nd.p2, nd.p3⟩ : QI).lo) A.v.lo
          && QR.le A.v.hi ((⟨nd.p2, nd.p3⟩ : QI).hi.mul (⟨nd.p2, nd.p3⟩ : QI).hi)) = true
      · rw [if_pos hok] at hR
        simp only [Option.some.injEq] at hR
        subst hR
        simp only [kid] at hA
        obtain ⟨FA, hFA, hEA⟩ := forall₂_kid hII hA
        rw [jfn_sqrt htag]
        simp only [lk, hFA]
        have h1 : dPos A.v.lo = true :=
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
            (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).1).1).1).1).1
        have h2 : dPos (⟨nd.p2, nd.p3⟩ : QI).lo = true :=
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
            (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).1).1).1).1).2
        have h3 : QR.le (⟨nd.p2, nd.p3⟩ : QI).lo (⟨nd.p2, nd.p3⟩ : QI).hi = true :=
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
            (Bool.and_eq_true_iff.mp hok).1).1).1).2
        have h3' : QR.le A.v.lo A.v.hi = true :=
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
            (Bool.and_eq_true_iff.mp hok).1).1).2
        have h4 : QR.le ((⟨nd.p2, nd.p3⟩ : QI).lo.mul (⟨nd.p2, nd.p3⟩ : QI).lo) A.v.lo
            = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).1).2
        have h5 : QR.le A.v.hi ((⟨nd.p2, nd.p3⟩ : QI).hi.mul (⟨nd.p2, nd.p3⟩ : QI).hi)
            = true := (Bool.and_eq_true_iff.mp hok).2
        exact sqrt_sound (⟨nd.p2, nd.p3⟩ : QI) hEA h1 h2 h3 h3' h4 h5
      · rw [if_neg hok] at hR
        simp at hR
  · -- tag 10 : atan
    rename_i htag
    split at hR
    · simp at hR
    · rename_i A hA
      by_cases hok : ((dPos A.v.lo || dNeg A.v.hi) && QR.le (atanR A.v) dOne) = true
      · rw [if_pos hok] at hR
        simp only [Option.some.injEq] at hR
        subst hR
        simp only [kid] at hA
        obtain ⟨FA, hFA, hEA⟩ := forall₂_kid hII hA
        rw [jfn_atan htag]
        simp only [lk, hFA]
        have hsign : (dPos A.v.lo || dNeg A.v.hi) = true := (Bool.and_eq_true_iff.mp hok).1
        have hR1 : QR.le (atanR A.v) dOne = true := (Bool.and_eq_true_iff.mp hok).2
        refine atan_sound hEA hsign ?_
        have h := (toQ_le _ _).mp hR1
        rwa [toQ_dOne] at h
      · rw [if_neg hok] at hR
        simp at hR
  · -- unsupported tag
    simp at hR

/-! ## Checker soundness -/

theorem jcheckNode_sound {n : Nat} {B : Box n} {pre : List (JetQI n)} {preF : List (Fn n)}
    {X : JetQI n} {nd : NNode n}
    (hII : List.Forall₂ (Encl B) pre preF) (h : jcheckNode B pre X nd = true) :
    Encl B X (jfn preF nd) := by
  unfold jcheckNode at h
  split at h
  · rename_i R hR
    exact coversJI_sound h (jrule_sound hII hR)
  · simp at h

theorem jcheckNodes_sound {n : Nat} {B : Box n} :
    ∀ (nodes : List (NNode n)) (pre : List (JetQI n)) (preF : List (Fn n))
      (hints : List (JetQI n)),
      List.Forall₂ (Encl B) pre preF →
      jcheckNodes B pre nodes hints = true →
      List.Forall₂ (Encl B) (pre ++ hints) (jfnAll preF nodes)
  | [], pre, preF, hints, hII, h => by
      cases hints with
      | nil => simpa only [List.append_nil, jfnAll] using hII
      | cons X xs => simp [jcheckNodes] at h
  | nd :: rest, pre, preF, hints, hII, h => by
      cases hints with
      | nil => simp [jcheckNodes] at h
      | cons X xs =>
          simp only [jcheckNodes, Bool.and_eq_true] at h
          obtain ⟨h1, h2⟩ := h
          have hX : Encl B X (jfn preF nd) := jcheckNode_sound hII h1
          have hII' : List.Forall₂ (Encl B) (pre ++ [X]) (preF ++ [jfn preF nd]) :=
            forall₂_append hII (List.Forall₂.cons hX List.Forall₂.nil)
          have ih := jcheckNodes_sound rest (pre ++ [X]) (preF ++ [jfn preF nd]) xs hII' h2
          simpa only [jfnAll, List.append_assoc, List.singleton_append] using ih

/-- **The checker theorem**: a passing trace encloses every node's jet. -/
theorem jetTraceCheck_sound {n : Nat} {B : Box n} {nodes : List (NNode n)}
    {hints : List (JetQI n)} (h : jcheckNodes B [] nodes hints = true) :
    List.Forall₂ (Encl B) hints (jfnAll [] nodes) := by
  simpa only [List.nil_append] using jcheckNodes_sound nodes [] [] hints List.Forall₂.nil h

/-- **Per-node extraction**: every node index of a passing trace. -/
theorem jfnAll_length {n : Nat} (pre : List (Fn n)) (nodes : List (NNode n)) :
    (jfnAll pre nodes).length = pre.length + nodes.length := by
  induction nodes generalizing pre with
  | nil => simp only [jfnAll, List.length_nil, Nat.add_zero]
  | cons nd rest ih =>
      rw [jfnAll, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

theorem jetTraceCheck_node_sound {n : Nat} {B : Box n} {nodes : List (NNode n)}
    {hints : List (JetQI n)} (h : jcheckNodes B [] nodes hints = true)
    (k : Nat) (hk : k < nodes.length) :
    Encl B (hints.getD k (JetQI.zero n)) ((jfnAll [] nodes).getD k (fun _ => 0)) := by
  have h2 := jetTraceCheck_sound h
  have hlen : hints.length = nodes.length := by
    have h3 := List.Forall₂.length_eq h2
    rw [jfnAll_length] at h3
    simpa using h3
  have hk' : k < hints.length := by rw [hlen]; exact hk
  exact forall₂_getD h2 k hk'

#print axioms jrule_sound
#print axioms jetTraceCheck_sound
#print axioms jetTraceCheck_node_sound

end JetTrace
end Kepler.Text.TaylorCert
