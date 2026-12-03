/-
Kepler.Text.TaylorCert.QitnpeaRad2Common — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

**Shared prelude of the rad2 half**: the certificate builder over the shared
92-node DAG, the packed width table, the template shape facts, and the generic
bank form of a passing packed terminal (`pCheckTerm wp cert 0`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaRad2Align
import Kepler.Text.TaylorCert.QitnpeaTermShape

namespace Kepler.Text.QitnpeaRad2

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.QitnpeaTerm

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- A rad2 leaf certificate: the per-leaf box and widths over the shared DAG. -/
def mkRad2Cert (lo hi cq wq : Fin 6 → QR) : NLICert6 where
  lo := lo
  hi := hi
  cq := cq
  wq := wq
  nodes := rad2Nodes

/-- The packed width table of a certificate. -/
def rad2W (cert : NLICert 6) : Fin 6 → PInt := fun i => packQRup (cert.wq i)

theorem rad2W_le (cert : NLICert 6) :
    ∀ i, (cert.wq i).toQ ≤ (rad2W cert i).toQ := fun i => packQRup_le _

/-- The template's node shapes are all in the S1 vocabulary (kernel-checked). -/
theorem pshapes_opsB : opsOKB pshapes = true := by decide +kernel

theorem pshapes_ops : ∀ ps ∈ pshapes, ps.src.op ≤ 6 ∨ ps.src.op = 10 ∨ ps.src.op = 7 :=
  opsOK_of_opsOKB pshapes_opsB

theorem pshapes_len : 0 < pshapes.length := by decide +kernel

/-- **The rad2 bank from a passing packed terminal**: on the certificate box,
`yOfX rad2X > 2`. -/
theorem pCheckTerm_rad2_bank {cert : NLICert 6} {ctx : NLCtx cert} {wp : Fin 6 → PInt}
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hshape : cert.nodes.map nodeShape = pshapes.map PShape6.src)
    (hcheck : pCheckTerm wp cert 0 = true) :
    ∀ x ∈ ctx.D, yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 :=
    Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape hshape pshapes_ops
  have hnpos : 0 < cert.nodes.length :=
    Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape hshape pshapes_len
  have hterm := pCheckTerm_sound (ctx := ctx) hW hw hvocab hnpos hshape hpos hfoldPS hcheck
  intro x hx
  have h := hterm x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2
