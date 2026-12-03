/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_014 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

rad2 cover leaves (bank form) over the shared 92-node DAG: each leaf's packed
terminal `pCheckTerm W Cert 0 = true` (one kernel decision) and its `yOfX rad2X > 2`
bank theorem on the leaf box.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaRad2Common

namespace Kepler.Text.QitnpeaRad2Fleet

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.QitnpeaTerm
open Kepler.Text.QitnpeaRad2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-! ## L0224 -/

def L0224Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0224Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0224Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0224Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0224Cert : NLICert6 := mkRad2Cert L0224Lo L0224Hi L0224Cq L0224Wq

def L0224W : Fin 6 → PInt := rad2W L0224Cert

theorem L0224W_le : ∀ i, (L0224Cert.wq i).toQ ≤ (L0224W i).toQ := rad2W_le _

theorem L0224W_nonneg : ∀ i, 0 ≤ (L0224Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0224Wq i).toQ := by fin_cases i <;> norm_num [L0224Wq, QR.toQ]
  exact h

theorem L0224Shape : L0224Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0224Hlo : ∀ i, ((L0224Lo i).toQ : ℝ) ≤ ((L0224Cq i).toQ : ℝ) := by
  intro i
  have h : (L0224Lo i).toQ ≤ (L0224Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0224Hhi : ∀ i, ((L0224Cq i).toQ : ℝ) ≤ ((L0224Hi i).toQ : ℝ) := by
  intro i
  have h : (L0224Cq i).toQ ≤ (L0224Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0224Hwlo : ∀ i, ((L0224Cq i).toQ : ℝ) - ((L0224Lo i).toQ : ℝ) ≤ ((L0224Wq i).toQ : ℝ) := by
  intro i
  have h : (L0224Cq i).toQ - (L0224Lo i).toQ ≤ (L0224Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0224Hwhi : ∀ i, ((L0224Hi i).toQ : ℝ) - ((L0224Cq i).toQ : ℝ) ≤ ((L0224Wq i).toQ : ℝ) := by
  intro i
  have h : (L0224Hi i).toQ - (L0224Cq i).toQ ≤ (L0224Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0224Ctx : NLCtx L0224Cert :=
  mkCtx L0224Cert L0224Hlo L0224Hhi L0224Hwlo L0224Hwhi

/-- **The packed terminal accepts `L0224`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0224Term : pCheckTerm L0224W L0224Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0224TermPos : ∀ x ∈ L0224Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0224Ctx) L0224W_le L0224W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0224Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0224Shape pshapes_len)
    L0224Shape hpos hfoldPS L0224Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0224Bank {x : Fin 6 → ℝ} (hx : x ∈ L0224Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0224TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0225 -/

def L0225Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0225Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0225Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0225Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0225Cert : NLICert6 := mkRad2Cert L0225Lo L0225Hi L0225Cq L0225Wq

def L0225W : Fin 6 → PInt := rad2W L0225Cert

theorem L0225W_le : ∀ i, (L0225Cert.wq i).toQ ≤ (L0225W i).toQ := rad2W_le _

theorem L0225W_nonneg : ∀ i, 0 ≤ (L0225Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0225Wq i).toQ := by fin_cases i <;> norm_num [L0225Wq, QR.toQ]
  exact h

theorem L0225Shape : L0225Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0225Hlo : ∀ i, ((L0225Lo i).toQ : ℝ) ≤ ((L0225Cq i).toQ : ℝ) := by
  intro i
  have h : (L0225Lo i).toQ ≤ (L0225Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0225Hhi : ∀ i, ((L0225Cq i).toQ : ℝ) ≤ ((L0225Hi i).toQ : ℝ) := by
  intro i
  have h : (L0225Cq i).toQ ≤ (L0225Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0225Hwlo : ∀ i, ((L0225Cq i).toQ : ℝ) - ((L0225Lo i).toQ : ℝ) ≤ ((L0225Wq i).toQ : ℝ) := by
  intro i
  have h : (L0225Cq i).toQ - (L0225Lo i).toQ ≤ (L0225Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0225Hwhi : ∀ i, ((L0225Hi i).toQ : ℝ) - ((L0225Cq i).toQ : ℝ) ≤ ((L0225Wq i).toQ : ℝ) := by
  intro i
  have h : (L0225Hi i).toQ - (L0225Cq i).toQ ≤ (L0225Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0225Ctx : NLCtx L0225Cert :=
  mkCtx L0225Cert L0225Hlo L0225Hhi L0225Hwlo L0225Hwhi

/-- **The packed terminal accepts `L0225`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0225Term : pCheckTerm L0225W L0225Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0225TermPos : ∀ x ∈ L0225Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0225Ctx) L0225W_le L0225W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0225Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0225Shape pshapes_len)
    L0225Shape hpos hfoldPS L0225Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0225Bank {x : Fin 6 → ℝ} (hx : x ∈ L0225Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0225TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0226 -/

def L0226Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0226Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0226Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0226Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0226Cert : NLICert6 := mkRad2Cert L0226Lo L0226Hi L0226Cq L0226Wq

def L0226W : Fin 6 → PInt := rad2W L0226Cert

theorem L0226W_le : ∀ i, (L0226Cert.wq i).toQ ≤ (L0226W i).toQ := rad2W_le _

theorem L0226W_nonneg : ∀ i, 0 ≤ (L0226Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0226Wq i).toQ := by fin_cases i <;> norm_num [L0226Wq, QR.toQ]
  exact h

theorem L0226Shape : L0226Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0226Hlo : ∀ i, ((L0226Lo i).toQ : ℝ) ≤ ((L0226Cq i).toQ : ℝ) := by
  intro i
  have h : (L0226Lo i).toQ ≤ (L0226Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0226Hhi : ∀ i, ((L0226Cq i).toQ : ℝ) ≤ ((L0226Hi i).toQ : ℝ) := by
  intro i
  have h : (L0226Cq i).toQ ≤ (L0226Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0226Hwlo : ∀ i, ((L0226Cq i).toQ : ℝ) - ((L0226Lo i).toQ : ℝ) ≤ ((L0226Wq i).toQ : ℝ) := by
  intro i
  have h : (L0226Cq i).toQ - (L0226Lo i).toQ ≤ (L0226Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0226Hwhi : ∀ i, ((L0226Hi i).toQ : ℝ) - ((L0226Cq i).toQ : ℝ) ≤ ((L0226Wq i).toQ : ℝ) := by
  intro i
  have h : (L0226Hi i).toQ - (L0226Cq i).toQ ≤ (L0226Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0226Ctx : NLCtx L0226Cert :=
  mkCtx L0226Cert L0226Hlo L0226Hhi L0226Hwlo L0226Hwhi

/-- **The packed terminal accepts `L0226`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0226Term : pCheckTerm L0226W L0226Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0226TermPos : ∀ x ∈ L0226Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0226Ctx) L0226W_le L0226W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0226Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0226Shape pshapes_len)
    L0226Shape hpos hfoldPS L0226Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0226Bank {x : Fin 6 → ℝ} (hx : x ∈ L0226Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0226TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0227 -/

def L0227Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0227Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0227Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0227Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0227Cert : NLICert6 := mkRad2Cert L0227Lo L0227Hi L0227Cq L0227Wq

def L0227W : Fin 6 → PInt := rad2W L0227Cert

theorem L0227W_le : ∀ i, (L0227Cert.wq i).toQ ≤ (L0227W i).toQ := rad2W_le _

theorem L0227W_nonneg : ∀ i, 0 ≤ (L0227Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0227Wq i).toQ := by fin_cases i <;> norm_num [L0227Wq, QR.toQ]
  exact h

theorem L0227Shape : L0227Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0227Hlo : ∀ i, ((L0227Lo i).toQ : ℝ) ≤ ((L0227Cq i).toQ : ℝ) := by
  intro i
  have h : (L0227Lo i).toQ ≤ (L0227Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0227Hhi : ∀ i, ((L0227Cq i).toQ : ℝ) ≤ ((L0227Hi i).toQ : ℝ) := by
  intro i
  have h : (L0227Cq i).toQ ≤ (L0227Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0227Hwlo : ∀ i, ((L0227Cq i).toQ : ℝ) - ((L0227Lo i).toQ : ℝ) ≤ ((L0227Wq i).toQ : ℝ) := by
  intro i
  have h : (L0227Cq i).toQ - (L0227Lo i).toQ ≤ (L0227Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0227Hwhi : ∀ i, ((L0227Hi i).toQ : ℝ) - ((L0227Cq i).toQ : ℝ) ≤ ((L0227Wq i).toQ : ℝ) := by
  intro i
  have h : (L0227Hi i).toQ - (L0227Cq i).toQ ≤ (L0227Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0227Ctx : NLCtx L0227Cert :=
  mkCtx L0227Cert L0227Hlo L0227Hhi L0227Hwlo L0227Hwhi

/-- **The packed terminal accepts `L0227`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0227Term : pCheckTerm L0227W L0227Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0227TermPos : ∀ x ∈ L0227Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0227Ctx) L0227W_le L0227W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0227Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0227Shape pshapes_len)
    L0227Shape hpos hfoldPS L0227Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0227Bank {x : Fin 6 → ℝ} (hx : x ∈ L0227Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0227TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0228 -/

def L0228Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0228Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0228Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0228Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0228Cert : NLICert6 := mkRad2Cert L0228Lo L0228Hi L0228Cq L0228Wq

def L0228W : Fin 6 → PInt := rad2W L0228Cert

theorem L0228W_le : ∀ i, (L0228Cert.wq i).toQ ≤ (L0228W i).toQ := rad2W_le _

theorem L0228W_nonneg : ∀ i, 0 ≤ (L0228Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0228Wq i).toQ := by fin_cases i <;> norm_num [L0228Wq, QR.toQ]
  exact h

theorem L0228Shape : L0228Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0228Hlo : ∀ i, ((L0228Lo i).toQ : ℝ) ≤ ((L0228Cq i).toQ : ℝ) := by
  intro i
  have h : (L0228Lo i).toQ ≤ (L0228Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0228Hhi : ∀ i, ((L0228Cq i).toQ : ℝ) ≤ ((L0228Hi i).toQ : ℝ) := by
  intro i
  have h : (L0228Cq i).toQ ≤ (L0228Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0228Hwlo : ∀ i, ((L0228Cq i).toQ : ℝ) - ((L0228Lo i).toQ : ℝ) ≤ ((L0228Wq i).toQ : ℝ) := by
  intro i
  have h : (L0228Cq i).toQ - (L0228Lo i).toQ ≤ (L0228Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0228Hwhi : ∀ i, ((L0228Hi i).toQ : ℝ) - ((L0228Cq i).toQ : ℝ) ≤ ((L0228Wq i).toQ : ℝ) := by
  intro i
  have h : (L0228Hi i).toQ - (L0228Cq i).toQ ≤ (L0228Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0228Ctx : NLCtx L0228Cert :=
  mkCtx L0228Cert L0228Hlo L0228Hhi L0228Hwlo L0228Hwhi

/-- **The packed terminal accepts `L0228`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0228Term : pCheckTerm L0228W L0228Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0228TermPos : ∀ x ∈ L0228Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0228Ctx) L0228W_le L0228W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0228Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0228Shape pshapes_len)
    L0228Shape hpos hfoldPS L0228Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0228Bank {x : Fin 6 → ℝ} (hx : x ∈ L0228Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0228TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0229 -/

def L0229Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0229Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0229Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0229Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0229Cert : NLICert6 := mkRad2Cert L0229Lo L0229Hi L0229Cq L0229Wq

def L0229W : Fin 6 → PInt := rad2W L0229Cert

theorem L0229W_le : ∀ i, (L0229Cert.wq i).toQ ≤ (L0229W i).toQ := rad2W_le _

theorem L0229W_nonneg : ∀ i, 0 ≤ (L0229Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0229Wq i).toQ := by fin_cases i <;> norm_num [L0229Wq, QR.toQ]
  exact h

theorem L0229Shape : L0229Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0229Hlo : ∀ i, ((L0229Lo i).toQ : ℝ) ≤ ((L0229Cq i).toQ : ℝ) := by
  intro i
  have h : (L0229Lo i).toQ ≤ (L0229Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0229Hhi : ∀ i, ((L0229Cq i).toQ : ℝ) ≤ ((L0229Hi i).toQ : ℝ) := by
  intro i
  have h : (L0229Cq i).toQ ≤ (L0229Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0229Hwlo : ∀ i, ((L0229Cq i).toQ : ℝ) - ((L0229Lo i).toQ : ℝ) ≤ ((L0229Wq i).toQ : ℝ) := by
  intro i
  have h : (L0229Cq i).toQ - (L0229Lo i).toQ ≤ (L0229Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0229Hwhi : ∀ i, ((L0229Hi i).toQ : ℝ) - ((L0229Cq i).toQ : ℝ) ≤ ((L0229Wq i).toQ : ℝ) := by
  intro i
  have h : (L0229Hi i).toQ - (L0229Cq i).toQ ≤ (L0229Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0229Ctx : NLCtx L0229Cert :=
  mkCtx L0229Cert L0229Hlo L0229Hhi L0229Hwlo L0229Hwhi

/-- **The packed terminal accepts `L0229`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0229Term : pCheckTerm L0229W L0229Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0229TermPos : ∀ x ∈ L0229Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0229Ctx) L0229W_le L0229W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0229Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0229Shape pshapes_len)
    L0229Shape hpos hfoldPS L0229Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0229Bank {x : Fin 6 → ℝ} (hx : x ∈ L0229Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0229TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0230 -/

def L0230Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0230Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0230Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0230Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0230Cert : NLICert6 := mkRad2Cert L0230Lo L0230Hi L0230Cq L0230Wq

def L0230W : Fin 6 → PInt := rad2W L0230Cert

theorem L0230W_le : ∀ i, (L0230Cert.wq i).toQ ≤ (L0230W i).toQ := rad2W_le _

theorem L0230W_nonneg : ∀ i, 0 ≤ (L0230Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0230Wq i).toQ := by fin_cases i <;> norm_num [L0230Wq, QR.toQ]
  exact h

theorem L0230Shape : L0230Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0230Hlo : ∀ i, ((L0230Lo i).toQ : ℝ) ≤ ((L0230Cq i).toQ : ℝ) := by
  intro i
  have h : (L0230Lo i).toQ ≤ (L0230Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0230Hhi : ∀ i, ((L0230Cq i).toQ : ℝ) ≤ ((L0230Hi i).toQ : ℝ) := by
  intro i
  have h : (L0230Cq i).toQ ≤ (L0230Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0230Hwlo : ∀ i, ((L0230Cq i).toQ : ℝ) - ((L0230Lo i).toQ : ℝ) ≤ ((L0230Wq i).toQ : ℝ) := by
  intro i
  have h : (L0230Cq i).toQ - (L0230Lo i).toQ ≤ (L0230Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0230Hwhi : ∀ i, ((L0230Hi i).toQ : ℝ) - ((L0230Cq i).toQ : ℝ) ≤ ((L0230Wq i).toQ : ℝ) := by
  intro i
  have h : (L0230Hi i).toQ - (L0230Cq i).toQ ≤ (L0230Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0230Ctx : NLCtx L0230Cert :=
  mkCtx L0230Cert L0230Hlo L0230Hhi L0230Hwlo L0230Hwhi

/-- **The packed terminal accepts `L0230`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0230Term : pCheckTerm L0230W L0230Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0230TermPos : ∀ x ∈ L0230Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0230Ctx) L0230W_le L0230W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0230Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0230Shape pshapes_len)
    L0230Shape hpos hfoldPS L0230Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0230Bank {x : Fin 6 → ℝ} (hx : x ∈ L0230Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0230TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0231 -/

def L0231Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0231Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0231Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0231Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0231Cert : NLICert6 := mkRad2Cert L0231Lo L0231Hi L0231Cq L0231Wq

def L0231W : Fin 6 → PInt := rad2W L0231Cert

theorem L0231W_le : ∀ i, (L0231Cert.wq i).toQ ≤ (L0231W i).toQ := rad2W_le _

theorem L0231W_nonneg : ∀ i, 0 ≤ (L0231Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0231Wq i).toQ := by fin_cases i <;> norm_num [L0231Wq, QR.toQ]
  exact h

theorem L0231Shape : L0231Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0231Hlo : ∀ i, ((L0231Lo i).toQ : ℝ) ≤ ((L0231Cq i).toQ : ℝ) := by
  intro i
  have h : (L0231Lo i).toQ ≤ (L0231Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0231Hhi : ∀ i, ((L0231Cq i).toQ : ℝ) ≤ ((L0231Hi i).toQ : ℝ) := by
  intro i
  have h : (L0231Cq i).toQ ≤ (L0231Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0231Hwlo : ∀ i, ((L0231Cq i).toQ : ℝ) - ((L0231Lo i).toQ : ℝ) ≤ ((L0231Wq i).toQ : ℝ) := by
  intro i
  have h : (L0231Cq i).toQ - (L0231Lo i).toQ ≤ (L0231Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0231Hwhi : ∀ i, ((L0231Hi i).toQ : ℝ) - ((L0231Cq i).toQ : ℝ) ≤ ((L0231Wq i).toQ : ℝ) := by
  intro i
  have h : (L0231Hi i).toQ - (L0231Cq i).toQ ≤ (L0231Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0231Ctx : NLCtx L0231Cert :=
  mkCtx L0231Cert L0231Hlo L0231Hhi L0231Hwlo L0231Hwhi

/-- **The packed terminal accepts `L0231`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0231Term : pCheckTerm L0231W L0231Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0231TermPos : ∀ x ∈ L0231Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0231Ctx) L0231W_le L0231W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0231Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0231Shape pshapes_len)
    L0231Shape hpos hfoldPS L0231Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0231Bank {x : Fin 6 → ℝ} (hx : x ∈ L0231Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0231TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0232 -/

def L0232Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0232Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0232Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0232Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0232Cert : NLICert6 := mkRad2Cert L0232Lo L0232Hi L0232Cq L0232Wq

def L0232W : Fin 6 → PInt := rad2W L0232Cert

theorem L0232W_le : ∀ i, (L0232Cert.wq i).toQ ≤ (L0232W i).toQ := rad2W_le _

theorem L0232W_nonneg : ∀ i, 0 ≤ (L0232Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0232Wq i).toQ := by fin_cases i <;> norm_num [L0232Wq, QR.toQ]
  exact h

theorem L0232Shape : L0232Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0232Hlo : ∀ i, ((L0232Lo i).toQ : ℝ) ≤ ((L0232Cq i).toQ : ℝ) := by
  intro i
  have h : (L0232Lo i).toQ ≤ (L0232Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0232Hhi : ∀ i, ((L0232Cq i).toQ : ℝ) ≤ ((L0232Hi i).toQ : ℝ) := by
  intro i
  have h : (L0232Cq i).toQ ≤ (L0232Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0232Hwlo : ∀ i, ((L0232Cq i).toQ : ℝ) - ((L0232Lo i).toQ : ℝ) ≤ ((L0232Wq i).toQ : ℝ) := by
  intro i
  have h : (L0232Cq i).toQ - (L0232Lo i).toQ ≤ (L0232Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0232Hwhi : ∀ i, ((L0232Hi i).toQ : ℝ) - ((L0232Cq i).toQ : ℝ) ≤ ((L0232Wq i).toQ : ℝ) := by
  intro i
  have h : (L0232Hi i).toQ - (L0232Cq i).toQ ≤ (L0232Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0232Ctx : NLCtx L0232Cert :=
  mkCtx L0232Cert L0232Hlo L0232Hhi L0232Hwlo L0232Hwhi

/-- **The packed terminal accepts `L0232`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0232Term : pCheckTerm L0232W L0232Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0232TermPos : ∀ x ∈ L0232Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0232Ctx) L0232W_le L0232W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0232Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0232Shape pshapes_len)
    L0232Shape hpos hfoldPS L0232Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0232Bank {x : Fin 6 → ℝ} (hx : x ∈ L0232Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0232TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0233 -/

def L0233Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0233Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0233Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0233Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0233Cert : NLICert6 := mkRad2Cert L0233Lo L0233Hi L0233Cq L0233Wq

def L0233W : Fin 6 → PInt := rad2W L0233Cert

theorem L0233W_le : ∀ i, (L0233Cert.wq i).toQ ≤ (L0233W i).toQ := rad2W_le _

theorem L0233W_nonneg : ∀ i, 0 ≤ (L0233Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0233Wq i).toQ := by fin_cases i <;> norm_num [L0233Wq, QR.toQ]
  exact h

theorem L0233Shape : L0233Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0233Hlo : ∀ i, ((L0233Lo i).toQ : ℝ) ≤ ((L0233Cq i).toQ : ℝ) := by
  intro i
  have h : (L0233Lo i).toQ ≤ (L0233Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0233Hhi : ∀ i, ((L0233Cq i).toQ : ℝ) ≤ ((L0233Hi i).toQ : ℝ) := by
  intro i
  have h : (L0233Cq i).toQ ≤ (L0233Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0233Hwlo : ∀ i, ((L0233Cq i).toQ : ℝ) - ((L0233Lo i).toQ : ℝ) ≤ ((L0233Wq i).toQ : ℝ) := by
  intro i
  have h : (L0233Cq i).toQ - (L0233Lo i).toQ ≤ (L0233Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0233Hwhi : ∀ i, ((L0233Hi i).toQ : ℝ) - ((L0233Cq i).toQ : ℝ) ≤ ((L0233Wq i).toQ : ℝ) := by
  intro i
  have h : (L0233Hi i).toQ - (L0233Cq i).toQ ≤ (L0233Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0233Ctx : NLCtx L0233Cert :=
  mkCtx L0233Cert L0233Hlo L0233Hhi L0233Hwlo L0233Hwhi

/-- **The packed terminal accepts `L0233`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0233Term : pCheckTerm L0233W L0233Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0233TermPos : ∀ x ∈ L0233Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0233Ctx) L0233W_le L0233W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0233Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0233Shape pshapes_len)
    L0233Shape hpos hfoldPS L0233Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0233Bank {x : Fin 6 → ℝ} (hx : x ∈ L0233Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0233TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0234 -/

def L0234Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0234Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0234Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0234Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0234Cert : NLICert6 := mkRad2Cert L0234Lo L0234Hi L0234Cq L0234Wq

def L0234W : Fin 6 → PInt := rad2W L0234Cert

theorem L0234W_le : ∀ i, (L0234Cert.wq i).toQ ≤ (L0234W i).toQ := rad2W_le _

theorem L0234W_nonneg : ∀ i, 0 ≤ (L0234Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0234Wq i).toQ := by fin_cases i <;> norm_num [L0234Wq, QR.toQ]
  exact h

theorem L0234Shape : L0234Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0234Hlo : ∀ i, ((L0234Lo i).toQ : ℝ) ≤ ((L0234Cq i).toQ : ℝ) := by
  intro i
  have h : (L0234Lo i).toQ ≤ (L0234Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0234Hhi : ∀ i, ((L0234Cq i).toQ : ℝ) ≤ ((L0234Hi i).toQ : ℝ) := by
  intro i
  have h : (L0234Cq i).toQ ≤ (L0234Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0234Hwlo : ∀ i, ((L0234Cq i).toQ : ℝ) - ((L0234Lo i).toQ : ℝ) ≤ ((L0234Wq i).toQ : ℝ) := by
  intro i
  have h : (L0234Cq i).toQ - (L0234Lo i).toQ ≤ (L0234Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0234Hwhi : ∀ i, ((L0234Hi i).toQ : ℝ) - ((L0234Cq i).toQ : ℝ) ≤ ((L0234Wq i).toQ : ℝ) := by
  intro i
  have h : (L0234Hi i).toQ - (L0234Cq i).toQ ≤ (L0234Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0234Ctx : NLCtx L0234Cert :=
  mkCtx L0234Cert L0234Hlo L0234Hhi L0234Hwlo L0234Hwhi

/-- **The packed terminal accepts `L0234`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0234Term : pCheckTerm L0234W L0234Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0234TermPos : ∀ x ∈ L0234Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0234Ctx) L0234W_le L0234W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0234Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0234Shape pshapes_len)
    L0234Shape hpos hfoldPS L0234Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0234Bank {x : Fin 6 → ℝ} (hx : x ∈ L0234Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0234TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0235 -/

def L0235Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0235Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0235Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0235Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0235Cert : NLICert6 := mkRad2Cert L0235Lo L0235Hi L0235Cq L0235Wq

def L0235W : Fin 6 → PInt := rad2W L0235Cert

theorem L0235W_le : ∀ i, (L0235Cert.wq i).toQ ≤ (L0235W i).toQ := rad2W_le _

theorem L0235W_nonneg : ∀ i, 0 ≤ (L0235Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0235Wq i).toQ := by fin_cases i <;> norm_num [L0235Wq, QR.toQ]
  exact h

theorem L0235Shape : L0235Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0235Hlo : ∀ i, ((L0235Lo i).toQ : ℝ) ≤ ((L0235Cq i).toQ : ℝ) := by
  intro i
  have h : (L0235Lo i).toQ ≤ (L0235Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0235Hhi : ∀ i, ((L0235Cq i).toQ : ℝ) ≤ ((L0235Hi i).toQ : ℝ) := by
  intro i
  have h : (L0235Cq i).toQ ≤ (L0235Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0235Hwlo : ∀ i, ((L0235Cq i).toQ : ℝ) - ((L0235Lo i).toQ : ℝ) ≤ ((L0235Wq i).toQ : ℝ) := by
  intro i
  have h : (L0235Cq i).toQ - (L0235Lo i).toQ ≤ (L0235Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0235Hwhi : ∀ i, ((L0235Hi i).toQ : ℝ) - ((L0235Cq i).toQ : ℝ) ≤ ((L0235Wq i).toQ : ℝ) := by
  intro i
  have h : (L0235Hi i).toQ - (L0235Cq i).toQ ≤ (L0235Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0235Ctx : NLCtx L0235Cert :=
  mkCtx L0235Cert L0235Hlo L0235Hhi L0235Hwlo L0235Hwhi

/-- **The packed terminal accepts `L0235`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0235Term : pCheckTerm L0235W L0235Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0235TermPos : ∀ x ∈ L0235Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0235Ctx) L0235W_le L0235W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0235Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0235Shape pshapes_len)
    L0235Shape hpos hfoldPS L0235Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0235Bank {x : Fin 6 → ℝ} (hx : x ∈ L0235Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0235TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0236 -/

def L0236Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0236Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0236Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0236Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0236Cert : NLICert6 := mkRad2Cert L0236Lo L0236Hi L0236Cq L0236Wq

def L0236W : Fin 6 → PInt := rad2W L0236Cert

theorem L0236W_le : ∀ i, (L0236Cert.wq i).toQ ≤ (L0236W i).toQ := rad2W_le _

theorem L0236W_nonneg : ∀ i, 0 ≤ (L0236Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0236Wq i).toQ := by fin_cases i <;> norm_num [L0236Wq, QR.toQ]
  exact h

theorem L0236Shape : L0236Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0236Hlo : ∀ i, ((L0236Lo i).toQ : ℝ) ≤ ((L0236Cq i).toQ : ℝ) := by
  intro i
  have h : (L0236Lo i).toQ ≤ (L0236Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0236Hhi : ∀ i, ((L0236Cq i).toQ : ℝ) ≤ ((L0236Hi i).toQ : ℝ) := by
  intro i
  have h : (L0236Cq i).toQ ≤ (L0236Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0236Hwlo : ∀ i, ((L0236Cq i).toQ : ℝ) - ((L0236Lo i).toQ : ℝ) ≤ ((L0236Wq i).toQ : ℝ) := by
  intro i
  have h : (L0236Cq i).toQ - (L0236Lo i).toQ ≤ (L0236Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0236Hwhi : ∀ i, ((L0236Hi i).toQ : ℝ) - ((L0236Cq i).toQ : ℝ) ≤ ((L0236Wq i).toQ : ℝ) := by
  intro i
  have h : (L0236Hi i).toQ - (L0236Cq i).toQ ≤ (L0236Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0236Ctx : NLCtx L0236Cert :=
  mkCtx L0236Cert L0236Hlo L0236Hhi L0236Hwlo L0236Hwhi

/-- **The packed terminal accepts `L0236`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0236Term : pCheckTerm L0236W L0236Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0236TermPos : ∀ x ∈ L0236Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0236Ctx) L0236W_le L0236W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0236Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0236Shape pshapes_len)
    L0236Shape hpos hfoldPS L0236Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0236Bank {x : Fin 6 → ℝ} (hx : x ∈ L0236Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0236TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0237 -/

def L0237Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0237Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0237Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0237Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0237Cert : NLICert6 := mkRad2Cert L0237Lo L0237Hi L0237Cq L0237Wq

def L0237W : Fin 6 → PInt := rad2W L0237Cert

theorem L0237W_le : ∀ i, (L0237Cert.wq i).toQ ≤ (L0237W i).toQ := rad2W_le _

theorem L0237W_nonneg : ∀ i, 0 ≤ (L0237Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0237Wq i).toQ := by fin_cases i <;> norm_num [L0237Wq, QR.toQ]
  exact h

theorem L0237Shape : L0237Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0237Hlo : ∀ i, ((L0237Lo i).toQ : ℝ) ≤ ((L0237Cq i).toQ : ℝ) := by
  intro i
  have h : (L0237Lo i).toQ ≤ (L0237Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0237Hhi : ∀ i, ((L0237Cq i).toQ : ℝ) ≤ ((L0237Hi i).toQ : ℝ) := by
  intro i
  have h : (L0237Cq i).toQ ≤ (L0237Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0237Hwlo : ∀ i, ((L0237Cq i).toQ : ℝ) - ((L0237Lo i).toQ : ℝ) ≤ ((L0237Wq i).toQ : ℝ) := by
  intro i
  have h : (L0237Cq i).toQ - (L0237Lo i).toQ ≤ (L0237Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0237Hwhi : ∀ i, ((L0237Hi i).toQ : ℝ) - ((L0237Cq i).toQ : ℝ) ≤ ((L0237Wq i).toQ : ℝ) := by
  intro i
  have h : (L0237Hi i).toQ - (L0237Cq i).toQ ≤ (L0237Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0237Ctx : NLCtx L0237Cert :=
  mkCtx L0237Cert L0237Hlo L0237Hhi L0237Hwlo L0237Hwhi

/-- **The packed terminal accepts `L0237`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0237Term : pCheckTerm L0237W L0237Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0237TermPos : ∀ x ∈ L0237Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0237Ctx) L0237W_le L0237W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0237Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0237Shape pshapes_len)
    L0237Shape hpos hfoldPS L0237Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0237Bank {x : Fin 6 → ℝ} (hx : x ∈ L0237Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0237TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0238 -/

def L0238Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0238Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0238Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0238Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0238Cert : NLICert6 := mkRad2Cert L0238Lo L0238Hi L0238Cq L0238Wq

def L0238W : Fin 6 → PInt := rad2W L0238Cert

theorem L0238W_le : ∀ i, (L0238Cert.wq i).toQ ≤ (L0238W i).toQ := rad2W_le _

theorem L0238W_nonneg : ∀ i, 0 ≤ (L0238Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0238Wq i).toQ := by fin_cases i <;> norm_num [L0238Wq, QR.toQ]
  exact h

theorem L0238Shape : L0238Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0238Hlo : ∀ i, ((L0238Lo i).toQ : ℝ) ≤ ((L0238Cq i).toQ : ℝ) := by
  intro i
  have h : (L0238Lo i).toQ ≤ (L0238Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0238Hhi : ∀ i, ((L0238Cq i).toQ : ℝ) ≤ ((L0238Hi i).toQ : ℝ) := by
  intro i
  have h : (L0238Cq i).toQ ≤ (L0238Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0238Hwlo : ∀ i, ((L0238Cq i).toQ : ℝ) - ((L0238Lo i).toQ : ℝ) ≤ ((L0238Wq i).toQ : ℝ) := by
  intro i
  have h : (L0238Cq i).toQ - (L0238Lo i).toQ ≤ (L0238Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0238Hwhi : ∀ i, ((L0238Hi i).toQ : ℝ) - ((L0238Cq i).toQ : ℝ) ≤ ((L0238Wq i).toQ : ℝ) := by
  intro i
  have h : (L0238Hi i).toQ - (L0238Cq i).toQ ≤ (L0238Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0238Ctx : NLCtx L0238Cert :=
  mkCtx L0238Cert L0238Hlo L0238Hhi L0238Hwlo L0238Hwhi

/-- **The packed terminal accepts `L0238`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0238Term : pCheckTerm L0238W L0238Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0238TermPos : ∀ x ∈ L0238Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0238Ctx) L0238W_le L0238W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0238Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0238Shape pshapes_len)
    L0238Shape hpos hfoldPS L0238Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0238Bank {x : Fin 6 → ℝ} (hx : x ∈ L0238Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0238TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0239 -/

def L0239Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0239Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0239Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0239Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0239Cert : NLICert6 := mkRad2Cert L0239Lo L0239Hi L0239Cq L0239Wq

def L0239W : Fin 6 → PInt := rad2W L0239Cert

theorem L0239W_le : ∀ i, (L0239Cert.wq i).toQ ≤ (L0239W i).toQ := rad2W_le _

theorem L0239W_nonneg : ∀ i, 0 ≤ (L0239Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0239Wq i).toQ := by fin_cases i <;> norm_num [L0239Wq, QR.toQ]
  exact h

theorem L0239Shape : L0239Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0239Hlo : ∀ i, ((L0239Lo i).toQ : ℝ) ≤ ((L0239Cq i).toQ : ℝ) := by
  intro i
  have h : (L0239Lo i).toQ ≤ (L0239Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0239Hhi : ∀ i, ((L0239Cq i).toQ : ℝ) ≤ ((L0239Hi i).toQ : ℝ) := by
  intro i
  have h : (L0239Cq i).toQ ≤ (L0239Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0239Hwlo : ∀ i, ((L0239Cq i).toQ : ℝ) - ((L0239Lo i).toQ : ℝ) ≤ ((L0239Wq i).toQ : ℝ) := by
  intro i
  have h : (L0239Cq i).toQ - (L0239Lo i).toQ ≤ (L0239Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0239Hwhi : ∀ i, ((L0239Hi i).toQ : ℝ) - ((L0239Cq i).toQ : ℝ) ≤ ((L0239Wq i).toQ : ℝ) := by
  intro i
  have h : (L0239Hi i).toQ - (L0239Cq i).toQ ≤ (L0239Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0239Ctx : NLCtx L0239Cert :=
  mkCtx L0239Cert L0239Hlo L0239Hhi L0239Hwlo L0239Hwhi

/-- **The packed terminal accepts `L0239`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0239Term : pCheckTerm L0239W L0239Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0239TermPos : ∀ x ∈ L0239Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0239Ctx) L0239W_le L0239W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0239Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0239Shape pshapes_len)
    L0239Shape hpos hfoldPS L0239Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0239Bank {x : Fin 6 → ℝ} (hx : x ∈ L0239Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0239TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
