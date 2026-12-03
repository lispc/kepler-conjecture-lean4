/-
Kepler.Text.TaylorCert.QitnpeaTermShape — lane `qitnpea-packed-terminal-w1` (2026-12-03).

**Shape-derived per-leaf facts**: the certificate's node-shape alignment with the
shared `pshapes` template implies the S1 vocabulary (`s1TagOK ∨ op = 7`) and
node-count positivity, so the 512-leaf fleet pays only one cheap shape `decide`
per leaf instead of a 413-node vocabulary `decide`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaTermBank

namespace Kepler.Text.TaylorCert
namespace QitnpeaTerm

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.QitnpeaAlign

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- A decidable vocabulary test on the shape template. -/
def opsOKB (pshapes : List PShape6) : Bool :=
  pshapes.all (fun ps =>
    decide (ps.src.op ≤ 6) || decide (ps.src.op = 10) || decide (ps.src.op = 7))

theorem opsOK_of_opsOKB {pshapes : List PShape6} (h : opsOKB pshapes = true) :
    ∀ ps ∈ pshapes, ps.src.op ≤ 6 ∨ ps.src.op = 10 ∨ ps.src.op = 7 := by
  intro ps hps
  have h' := List.all_eq_true.mp h ps hps
  rw [Bool.or_eq_true, Bool.or_eq_true] at h'
  rcases h' with (h1 | h1) | h1
  · exact Or.inl (of_decide_eq_true h1)
  · exact Or.inr (Or.inl (of_decide_eq_true h1))
  · exact Or.inr (Or.inr (of_decide_eq_true h1))

/-- **Vocabulary from the shape alignment** (plus the shared template test). -/
theorem vocab_of_shape {cert : NLICert 6} {pshapes : List PShape6}
    (hshape : cert.nodes.map nodeShape = pshapes.map PShape6.src)
    (hops : ∀ ps ∈ pshapes, ps.src.op ≤ 6 ∨ ps.src.op = 10 ∨ ps.src.op = 7) :
    ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 := by
  intro nd hnd
  have hmem : nodeShape nd ∈ pshapes.map PShape6.src := by
    rw [← hshape]
    exact List.mem_map_of_mem hnd
  obtain ⟨ps, hps, hps_eq⟩ := List.mem_map.mp hmem
  have hop_eq : ps.src.op = nd.op := by rw [hps_eq]; rfl
  rcases hops ps hps with h | h | h
  · left
    have h' : nd.op ≤ 6 := by rw [← hop_eq]; exact h
    simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq]
    omega
  · left
    have h' : nd.op = 10 := by rw [← hop_eq]; exact h
    simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq]
    omega
  · right
    rw [← hop_eq]
    exact h

/-- **Node-count positivity from the shape alignment**. -/
theorem nodesPos_of_shape {cert : NLICert 6} {pshapes : List PShape6}
    (hshape : cert.nodes.map nodeShape = pshapes.map PShape6.src)
    (hlen : 0 < pshapes.length) : 0 < cert.nodes.length := by
  have h := congrArg List.length hshape
  simp only [List.length_map] at h
  omega

/-! ## The shared facts for the landed `pshapes` template -/

theorem posShapes_ops : ∀ ps ∈ pshapes, ps.src.op ≤ 6 ∨ ps.src.op = 10 ∨ ps.src.op = 7 :=
  opsOK_of_opsOKB (by decide +kernel)

theorem posShapes_len : 0 < pshapes.length := by decide +kernel


end QitnpeaTerm
end Kepler.Text.TaylorCert
