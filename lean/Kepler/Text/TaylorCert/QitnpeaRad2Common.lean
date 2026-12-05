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

/-! ## Compact-fleet support (lane `qitnpea-fleet-compact-w1`) -/

/-- The certificate's node shapes match the shared `pshapes` template: one
kernel decision for the whole fleet (the builder always uses `rad2Nodes`). -/
theorem rad2Shape : rad2Nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

/-- The leaf-box side conditions, stated over `ℚ` so that one `decide` covers
all five families. -/
structure BoxOk {lo hi cq wq : Fin 6 → QR} : Prop where
  lo_le_cq : ∀ i, (lo i).toQ ≤ (cq i).toQ
  cq_le_hi : ∀ i, (cq i).toQ ≤ (hi i).toQ
  cq_sub_lo_le_wq : ∀ i, (cq i).toQ - (lo i).toQ ≤ (wq i).toQ
  hi_sub_cq_le_wq : ∀ i, (hi i).toQ - (cq i).toQ ≤ (wq i).toQ
  wq_nonneg : ∀ i, (0 : ℚ) ≤ (wq i).toQ

/-- One decidable kernel check for the four endpoint pairs and width positivity. -/
def boxOkB (lo hi cq wq : Fin 6 → QR) : Bool :=
  (List.finRange 6).all (fun i => decide ((lo i).toQ ≤ (cq i).toQ)) &&
  (List.finRange 6).all (fun i => decide ((cq i).toQ ≤ (hi i).toQ)) &&
  (List.finRange 6).all (fun i => decide ((cq i).toQ - (lo i).toQ ≤ (wq i).toQ)) &&
  (List.finRange 6).all (fun i => decide ((hi i).toQ - (cq i).toQ ≤ (wq i).toQ)) &&
  (List.finRange 6).all (fun i => decide ((0 : ℚ) ≤ (wq i).toQ))

theorem boxOkB_spec {lo hi cq wq : Fin 6 → QR} (h : boxOkB lo hi cq wq = true) :
    BoxOk (lo := lo) (hi := hi) (cq := cq) (wq := wq) := by
  unfold boxOkB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact of_decide_eq_true (List.all_eq_true.mp h.1.1.1.1 i (List.mem_finRange i))
  · exact of_decide_eq_true (List.all_eq_true.mp h.1.1.1.2 i (List.mem_finRange i))
  · exact of_decide_eq_true (List.all_eq_true.mp h.1.1.2 i (List.mem_finRange i))
  · exact of_decide_eq_true (List.all_eq_true.mp h.1.2 i (List.mem_finRange i))
  · exact of_decide_eq_true (List.all_eq_true.mp h.2 i (List.mem_finRange i))

/-- **The leaf context from one box check**: the four endpoint adapter facts of
`T11Pilot.mkCtx` are extracted from `boxOkB`. -/
noncomputable def mkCtxOf (cert : NLICert 6) (hok : boxOkB cert.lo cert.hi cert.cq cert.wq = true) :
    NLCtx cert :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.mkCtx cert
    (fun i => by exact_mod_cast (boxOkB_spec hok).lo_le_cq i)
    (fun i => by exact_mod_cast (boxOkB_spec hok).cq_le_hi i)
    (fun i => by exact_mod_cast (boxOkB_spec hok).cq_sub_lo_le_wq i)
    (fun i => by exact_mod_cast (boxOkB_spec hok).hi_sub_cq_le_wq i)

/-- **The rad2 leaf bank from one box check and one packed terminal check**. -/
theorem rad2LeafBank (lo hi cq wq : Fin 6 → QR) (ctx : NLCtx (mkRad2Cert lo hi cq wq))
    (hok : boxOkB lo hi cq wq = true)
    (hcheck : pCheckTerm (rad2W (mkRad2Cert lo hi cq wq)) (mkRad2Cert lo hi cq wq) 0 = true)
    (x : Fin 6 → ℝ) (hx : x ∈ ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  pCheckTerm_rad2_bank (cert := mkRad2Cert lo hi cq wq) (ctx := ctx)
    (wp := rad2W (mkRad2Cert lo hi cq wq))
    (fun i => rad2W_le (mkRad2Cert lo hi cq wq) i) (boxOkB_spec hok).wq_nonneg rad2Shape hcheck x hx

end Kepler.Text.QitnpeaRad2
