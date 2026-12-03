/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_029 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0464 -/

def L0464Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0464Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0464Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0464Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0464Cert : NLICert6 := mkRad2Cert L0464Lo L0464Hi L0464Cq L0464Wq

def L0464W : Fin 6 → PInt := rad2W L0464Cert

theorem L0464W_le : ∀ i, (L0464Cert.wq i).toQ ≤ (L0464W i).toQ := rad2W_le _

theorem L0464W_nonneg : ∀ i, 0 ≤ (L0464Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0464Wq i).toQ := by fin_cases i <;> norm_num [L0464Wq, QR.toQ]
  exact h

theorem L0464Shape : L0464Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0464Hlo : ∀ i, ((L0464Lo i).toQ : ℝ) ≤ ((L0464Cq i).toQ : ℝ) := by
  intro i
  have h : (L0464Lo i).toQ ≤ (L0464Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0464Hhi : ∀ i, ((L0464Cq i).toQ : ℝ) ≤ ((L0464Hi i).toQ : ℝ) := by
  intro i
  have h : (L0464Cq i).toQ ≤ (L0464Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0464Hwlo : ∀ i, ((L0464Cq i).toQ : ℝ) - ((L0464Lo i).toQ : ℝ) ≤ ((L0464Wq i).toQ : ℝ) := by
  intro i
  have h : (L0464Cq i).toQ - (L0464Lo i).toQ ≤ (L0464Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0464Hwhi : ∀ i, ((L0464Hi i).toQ : ℝ) - ((L0464Cq i).toQ : ℝ) ≤ ((L0464Wq i).toQ : ℝ) := by
  intro i
  have h : (L0464Hi i).toQ - (L0464Cq i).toQ ≤ (L0464Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0464Ctx : NLCtx L0464Cert :=
  mkCtx L0464Cert L0464Hlo L0464Hhi L0464Hwlo L0464Hwhi

/-- **The packed terminal accepts `L0464`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0464Term : pCheckTerm L0464W L0464Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0464TermPos : ∀ x ∈ L0464Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0464Ctx) L0464W_le L0464W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0464Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0464Shape pshapes_len)
    L0464Shape hpos hfoldPS L0464Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0464Bank {x : Fin 6 → ℝ} (hx : x ∈ L0464Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0464TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0465 -/

def L0465Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0465Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0465Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0465Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0465Cert : NLICert6 := mkRad2Cert L0465Lo L0465Hi L0465Cq L0465Wq

def L0465W : Fin 6 → PInt := rad2W L0465Cert

theorem L0465W_le : ∀ i, (L0465Cert.wq i).toQ ≤ (L0465W i).toQ := rad2W_le _

theorem L0465W_nonneg : ∀ i, 0 ≤ (L0465Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0465Wq i).toQ := by fin_cases i <;> norm_num [L0465Wq, QR.toQ]
  exact h

theorem L0465Shape : L0465Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0465Hlo : ∀ i, ((L0465Lo i).toQ : ℝ) ≤ ((L0465Cq i).toQ : ℝ) := by
  intro i
  have h : (L0465Lo i).toQ ≤ (L0465Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0465Hhi : ∀ i, ((L0465Cq i).toQ : ℝ) ≤ ((L0465Hi i).toQ : ℝ) := by
  intro i
  have h : (L0465Cq i).toQ ≤ (L0465Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0465Hwlo : ∀ i, ((L0465Cq i).toQ : ℝ) - ((L0465Lo i).toQ : ℝ) ≤ ((L0465Wq i).toQ : ℝ) := by
  intro i
  have h : (L0465Cq i).toQ - (L0465Lo i).toQ ≤ (L0465Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0465Hwhi : ∀ i, ((L0465Hi i).toQ : ℝ) - ((L0465Cq i).toQ : ℝ) ≤ ((L0465Wq i).toQ : ℝ) := by
  intro i
  have h : (L0465Hi i).toQ - (L0465Cq i).toQ ≤ (L0465Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0465Ctx : NLCtx L0465Cert :=
  mkCtx L0465Cert L0465Hlo L0465Hhi L0465Hwlo L0465Hwhi

/-- **The packed terminal accepts `L0465`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0465Term : pCheckTerm L0465W L0465Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0465TermPos : ∀ x ∈ L0465Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0465Ctx) L0465W_le L0465W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0465Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0465Shape pshapes_len)
    L0465Shape hpos hfoldPS L0465Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0465Bank {x : Fin 6 → ℝ} (hx : x ∈ L0465Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0465TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0466 -/

def L0466Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0466Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0466Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0466Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0466Cert : NLICert6 := mkRad2Cert L0466Lo L0466Hi L0466Cq L0466Wq

def L0466W : Fin 6 → PInt := rad2W L0466Cert

theorem L0466W_le : ∀ i, (L0466Cert.wq i).toQ ≤ (L0466W i).toQ := rad2W_le _

theorem L0466W_nonneg : ∀ i, 0 ≤ (L0466Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0466Wq i).toQ := by fin_cases i <;> norm_num [L0466Wq, QR.toQ]
  exact h

theorem L0466Shape : L0466Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0466Hlo : ∀ i, ((L0466Lo i).toQ : ℝ) ≤ ((L0466Cq i).toQ : ℝ) := by
  intro i
  have h : (L0466Lo i).toQ ≤ (L0466Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0466Hhi : ∀ i, ((L0466Cq i).toQ : ℝ) ≤ ((L0466Hi i).toQ : ℝ) := by
  intro i
  have h : (L0466Cq i).toQ ≤ (L0466Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0466Hwlo : ∀ i, ((L0466Cq i).toQ : ℝ) - ((L0466Lo i).toQ : ℝ) ≤ ((L0466Wq i).toQ : ℝ) := by
  intro i
  have h : (L0466Cq i).toQ - (L0466Lo i).toQ ≤ (L0466Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0466Hwhi : ∀ i, ((L0466Hi i).toQ : ℝ) - ((L0466Cq i).toQ : ℝ) ≤ ((L0466Wq i).toQ : ℝ) := by
  intro i
  have h : (L0466Hi i).toQ - (L0466Cq i).toQ ≤ (L0466Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0466Ctx : NLCtx L0466Cert :=
  mkCtx L0466Cert L0466Hlo L0466Hhi L0466Hwlo L0466Hwhi

/-- **The packed terminal accepts `L0466`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0466Term : pCheckTerm L0466W L0466Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0466TermPos : ∀ x ∈ L0466Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0466Ctx) L0466W_le L0466W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0466Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0466Shape pshapes_len)
    L0466Shape hpos hfoldPS L0466Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0466Bank {x : Fin 6 → ℝ} (hx : x ∈ L0466Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0466TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0467 -/

def L0467Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0467Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0467Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0467Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0467Cert : NLICert6 := mkRad2Cert L0467Lo L0467Hi L0467Cq L0467Wq

def L0467W : Fin 6 → PInt := rad2W L0467Cert

theorem L0467W_le : ∀ i, (L0467Cert.wq i).toQ ≤ (L0467W i).toQ := rad2W_le _

theorem L0467W_nonneg : ∀ i, 0 ≤ (L0467Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0467Wq i).toQ := by fin_cases i <;> norm_num [L0467Wq, QR.toQ]
  exact h

theorem L0467Shape : L0467Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0467Hlo : ∀ i, ((L0467Lo i).toQ : ℝ) ≤ ((L0467Cq i).toQ : ℝ) := by
  intro i
  have h : (L0467Lo i).toQ ≤ (L0467Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0467Hhi : ∀ i, ((L0467Cq i).toQ : ℝ) ≤ ((L0467Hi i).toQ : ℝ) := by
  intro i
  have h : (L0467Cq i).toQ ≤ (L0467Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0467Hwlo : ∀ i, ((L0467Cq i).toQ : ℝ) - ((L0467Lo i).toQ : ℝ) ≤ ((L0467Wq i).toQ : ℝ) := by
  intro i
  have h : (L0467Cq i).toQ - (L0467Lo i).toQ ≤ (L0467Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0467Hwhi : ∀ i, ((L0467Hi i).toQ : ℝ) - ((L0467Cq i).toQ : ℝ) ≤ ((L0467Wq i).toQ : ℝ) := by
  intro i
  have h : (L0467Hi i).toQ - (L0467Cq i).toQ ≤ (L0467Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0467Ctx : NLCtx L0467Cert :=
  mkCtx L0467Cert L0467Hlo L0467Hhi L0467Hwlo L0467Hwhi

/-- **The packed terminal accepts `L0467`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0467Term : pCheckTerm L0467W L0467Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0467TermPos : ∀ x ∈ L0467Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0467Ctx) L0467W_le L0467W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0467Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0467Shape pshapes_len)
    L0467Shape hpos hfoldPS L0467Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0467Bank {x : Fin 6 → ℝ} (hx : x ∈ L0467Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0467TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0468 -/

def L0468Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0468Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0468Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0468Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0468Cert : NLICert6 := mkRad2Cert L0468Lo L0468Hi L0468Cq L0468Wq

def L0468W : Fin 6 → PInt := rad2W L0468Cert

theorem L0468W_le : ∀ i, (L0468Cert.wq i).toQ ≤ (L0468W i).toQ := rad2W_le _

theorem L0468W_nonneg : ∀ i, 0 ≤ (L0468Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0468Wq i).toQ := by fin_cases i <;> norm_num [L0468Wq, QR.toQ]
  exact h

theorem L0468Shape : L0468Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0468Hlo : ∀ i, ((L0468Lo i).toQ : ℝ) ≤ ((L0468Cq i).toQ : ℝ) := by
  intro i
  have h : (L0468Lo i).toQ ≤ (L0468Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0468Hhi : ∀ i, ((L0468Cq i).toQ : ℝ) ≤ ((L0468Hi i).toQ : ℝ) := by
  intro i
  have h : (L0468Cq i).toQ ≤ (L0468Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0468Hwlo : ∀ i, ((L0468Cq i).toQ : ℝ) - ((L0468Lo i).toQ : ℝ) ≤ ((L0468Wq i).toQ : ℝ) := by
  intro i
  have h : (L0468Cq i).toQ - (L0468Lo i).toQ ≤ (L0468Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0468Hwhi : ∀ i, ((L0468Hi i).toQ : ℝ) - ((L0468Cq i).toQ : ℝ) ≤ ((L0468Wq i).toQ : ℝ) := by
  intro i
  have h : (L0468Hi i).toQ - (L0468Cq i).toQ ≤ (L0468Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0468Ctx : NLCtx L0468Cert :=
  mkCtx L0468Cert L0468Hlo L0468Hhi L0468Hwlo L0468Hwhi

/-- **The packed terminal accepts `L0468`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0468Term : pCheckTerm L0468W L0468Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0468TermPos : ∀ x ∈ L0468Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0468Ctx) L0468W_le L0468W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0468Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0468Shape pshapes_len)
    L0468Shape hpos hfoldPS L0468Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0468Bank {x : Fin 6 → ℝ} (hx : x ∈ L0468Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0468TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0469 -/

def L0469Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0469Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0469Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0469Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0469Cert : NLICert6 := mkRad2Cert L0469Lo L0469Hi L0469Cq L0469Wq

def L0469W : Fin 6 → PInt := rad2W L0469Cert

theorem L0469W_le : ∀ i, (L0469Cert.wq i).toQ ≤ (L0469W i).toQ := rad2W_le _

theorem L0469W_nonneg : ∀ i, 0 ≤ (L0469Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0469Wq i).toQ := by fin_cases i <;> norm_num [L0469Wq, QR.toQ]
  exact h

theorem L0469Shape : L0469Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0469Hlo : ∀ i, ((L0469Lo i).toQ : ℝ) ≤ ((L0469Cq i).toQ : ℝ) := by
  intro i
  have h : (L0469Lo i).toQ ≤ (L0469Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0469Hhi : ∀ i, ((L0469Cq i).toQ : ℝ) ≤ ((L0469Hi i).toQ : ℝ) := by
  intro i
  have h : (L0469Cq i).toQ ≤ (L0469Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0469Hwlo : ∀ i, ((L0469Cq i).toQ : ℝ) - ((L0469Lo i).toQ : ℝ) ≤ ((L0469Wq i).toQ : ℝ) := by
  intro i
  have h : (L0469Cq i).toQ - (L0469Lo i).toQ ≤ (L0469Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0469Hwhi : ∀ i, ((L0469Hi i).toQ : ℝ) - ((L0469Cq i).toQ : ℝ) ≤ ((L0469Wq i).toQ : ℝ) := by
  intro i
  have h : (L0469Hi i).toQ - (L0469Cq i).toQ ≤ (L0469Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0469Ctx : NLCtx L0469Cert :=
  mkCtx L0469Cert L0469Hlo L0469Hhi L0469Hwlo L0469Hwhi

/-- **The packed terminal accepts `L0469`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0469Term : pCheckTerm L0469W L0469Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0469TermPos : ∀ x ∈ L0469Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0469Ctx) L0469W_le L0469W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0469Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0469Shape pshapes_len)
    L0469Shape hpos hfoldPS L0469Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0469Bank {x : Fin 6 → ℝ} (hx : x ∈ L0469Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0469TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0470 -/

def L0470Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0470Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0470Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0470Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0470Cert : NLICert6 := mkRad2Cert L0470Lo L0470Hi L0470Cq L0470Wq

def L0470W : Fin 6 → PInt := rad2W L0470Cert

theorem L0470W_le : ∀ i, (L0470Cert.wq i).toQ ≤ (L0470W i).toQ := rad2W_le _

theorem L0470W_nonneg : ∀ i, 0 ≤ (L0470Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0470Wq i).toQ := by fin_cases i <;> norm_num [L0470Wq, QR.toQ]
  exact h

theorem L0470Shape : L0470Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0470Hlo : ∀ i, ((L0470Lo i).toQ : ℝ) ≤ ((L0470Cq i).toQ : ℝ) := by
  intro i
  have h : (L0470Lo i).toQ ≤ (L0470Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0470Hhi : ∀ i, ((L0470Cq i).toQ : ℝ) ≤ ((L0470Hi i).toQ : ℝ) := by
  intro i
  have h : (L0470Cq i).toQ ≤ (L0470Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0470Hwlo : ∀ i, ((L0470Cq i).toQ : ℝ) - ((L0470Lo i).toQ : ℝ) ≤ ((L0470Wq i).toQ : ℝ) := by
  intro i
  have h : (L0470Cq i).toQ - (L0470Lo i).toQ ≤ (L0470Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0470Hwhi : ∀ i, ((L0470Hi i).toQ : ℝ) - ((L0470Cq i).toQ : ℝ) ≤ ((L0470Wq i).toQ : ℝ) := by
  intro i
  have h : (L0470Hi i).toQ - (L0470Cq i).toQ ≤ (L0470Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0470Ctx : NLCtx L0470Cert :=
  mkCtx L0470Cert L0470Hlo L0470Hhi L0470Hwlo L0470Hwhi

/-- **The packed terminal accepts `L0470`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0470Term : pCheckTerm L0470W L0470Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0470TermPos : ∀ x ∈ L0470Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0470Ctx) L0470W_le L0470W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0470Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0470Shape pshapes_len)
    L0470Shape hpos hfoldPS L0470Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0470Bank {x : Fin 6 → ℝ} (hx : x ∈ L0470Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0470TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0471 -/

def L0471Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0471Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0471Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0471Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0471Cert : NLICert6 := mkRad2Cert L0471Lo L0471Hi L0471Cq L0471Wq

def L0471W : Fin 6 → PInt := rad2W L0471Cert

theorem L0471W_le : ∀ i, (L0471Cert.wq i).toQ ≤ (L0471W i).toQ := rad2W_le _

theorem L0471W_nonneg : ∀ i, 0 ≤ (L0471Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0471Wq i).toQ := by fin_cases i <;> norm_num [L0471Wq, QR.toQ]
  exact h

theorem L0471Shape : L0471Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0471Hlo : ∀ i, ((L0471Lo i).toQ : ℝ) ≤ ((L0471Cq i).toQ : ℝ) := by
  intro i
  have h : (L0471Lo i).toQ ≤ (L0471Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0471Hhi : ∀ i, ((L0471Cq i).toQ : ℝ) ≤ ((L0471Hi i).toQ : ℝ) := by
  intro i
  have h : (L0471Cq i).toQ ≤ (L0471Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0471Hwlo : ∀ i, ((L0471Cq i).toQ : ℝ) - ((L0471Lo i).toQ : ℝ) ≤ ((L0471Wq i).toQ : ℝ) := by
  intro i
  have h : (L0471Cq i).toQ - (L0471Lo i).toQ ≤ (L0471Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0471Hwhi : ∀ i, ((L0471Hi i).toQ : ℝ) - ((L0471Cq i).toQ : ℝ) ≤ ((L0471Wq i).toQ : ℝ) := by
  intro i
  have h : (L0471Hi i).toQ - (L0471Cq i).toQ ≤ (L0471Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0471Ctx : NLCtx L0471Cert :=
  mkCtx L0471Cert L0471Hlo L0471Hhi L0471Hwlo L0471Hwhi

/-- **The packed terminal accepts `L0471`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0471Term : pCheckTerm L0471W L0471Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0471TermPos : ∀ x ∈ L0471Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0471Ctx) L0471W_le L0471W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0471Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0471Shape pshapes_len)
    L0471Shape hpos hfoldPS L0471Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0471Bank {x : Fin 6 → ℝ} (hx : x ∈ L0471Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0471TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0472 -/

def L0472Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0472Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0472Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0472Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0472Cert : NLICert6 := mkRad2Cert L0472Lo L0472Hi L0472Cq L0472Wq

def L0472W : Fin 6 → PInt := rad2W L0472Cert

theorem L0472W_le : ∀ i, (L0472Cert.wq i).toQ ≤ (L0472W i).toQ := rad2W_le _

theorem L0472W_nonneg : ∀ i, 0 ≤ (L0472Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0472Wq i).toQ := by fin_cases i <;> norm_num [L0472Wq, QR.toQ]
  exact h

theorem L0472Shape : L0472Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0472Hlo : ∀ i, ((L0472Lo i).toQ : ℝ) ≤ ((L0472Cq i).toQ : ℝ) := by
  intro i
  have h : (L0472Lo i).toQ ≤ (L0472Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0472Hhi : ∀ i, ((L0472Cq i).toQ : ℝ) ≤ ((L0472Hi i).toQ : ℝ) := by
  intro i
  have h : (L0472Cq i).toQ ≤ (L0472Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0472Hwlo : ∀ i, ((L0472Cq i).toQ : ℝ) - ((L0472Lo i).toQ : ℝ) ≤ ((L0472Wq i).toQ : ℝ) := by
  intro i
  have h : (L0472Cq i).toQ - (L0472Lo i).toQ ≤ (L0472Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0472Hwhi : ∀ i, ((L0472Hi i).toQ : ℝ) - ((L0472Cq i).toQ : ℝ) ≤ ((L0472Wq i).toQ : ℝ) := by
  intro i
  have h : (L0472Hi i).toQ - (L0472Cq i).toQ ≤ (L0472Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0472Ctx : NLCtx L0472Cert :=
  mkCtx L0472Cert L0472Hlo L0472Hhi L0472Hwlo L0472Hwhi

/-- **The packed terminal accepts `L0472`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0472Term : pCheckTerm L0472W L0472Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0472TermPos : ∀ x ∈ L0472Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0472Ctx) L0472W_le L0472W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0472Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0472Shape pshapes_len)
    L0472Shape hpos hfoldPS L0472Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0472Bank {x : Fin 6 → ℝ} (hx : x ∈ L0472Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0472TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0473 -/

def L0473Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0473Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0473Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0473Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0473Cert : NLICert6 := mkRad2Cert L0473Lo L0473Hi L0473Cq L0473Wq

def L0473W : Fin 6 → PInt := rad2W L0473Cert

theorem L0473W_le : ∀ i, (L0473Cert.wq i).toQ ≤ (L0473W i).toQ := rad2W_le _

theorem L0473W_nonneg : ∀ i, 0 ≤ (L0473Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0473Wq i).toQ := by fin_cases i <;> norm_num [L0473Wq, QR.toQ]
  exact h

theorem L0473Shape : L0473Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0473Hlo : ∀ i, ((L0473Lo i).toQ : ℝ) ≤ ((L0473Cq i).toQ : ℝ) := by
  intro i
  have h : (L0473Lo i).toQ ≤ (L0473Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0473Hhi : ∀ i, ((L0473Cq i).toQ : ℝ) ≤ ((L0473Hi i).toQ : ℝ) := by
  intro i
  have h : (L0473Cq i).toQ ≤ (L0473Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0473Hwlo : ∀ i, ((L0473Cq i).toQ : ℝ) - ((L0473Lo i).toQ : ℝ) ≤ ((L0473Wq i).toQ : ℝ) := by
  intro i
  have h : (L0473Cq i).toQ - (L0473Lo i).toQ ≤ (L0473Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0473Hwhi : ∀ i, ((L0473Hi i).toQ : ℝ) - ((L0473Cq i).toQ : ℝ) ≤ ((L0473Wq i).toQ : ℝ) := by
  intro i
  have h : (L0473Hi i).toQ - (L0473Cq i).toQ ≤ (L0473Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0473Ctx : NLCtx L0473Cert :=
  mkCtx L0473Cert L0473Hlo L0473Hhi L0473Hwlo L0473Hwhi

/-- **The packed terminal accepts `L0473`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0473Term : pCheckTerm L0473W L0473Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0473TermPos : ∀ x ∈ L0473Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0473Ctx) L0473W_le L0473W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0473Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0473Shape pshapes_len)
    L0473Shape hpos hfoldPS L0473Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0473Bank {x : Fin 6 → ℝ} (hx : x ∈ L0473Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0473TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0474 -/

def L0474Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0474Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0474Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0474Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0474Cert : NLICert6 := mkRad2Cert L0474Lo L0474Hi L0474Cq L0474Wq

def L0474W : Fin 6 → PInt := rad2W L0474Cert

theorem L0474W_le : ∀ i, (L0474Cert.wq i).toQ ≤ (L0474W i).toQ := rad2W_le _

theorem L0474W_nonneg : ∀ i, 0 ≤ (L0474Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0474Wq i).toQ := by fin_cases i <;> norm_num [L0474Wq, QR.toQ]
  exact h

theorem L0474Shape : L0474Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0474Hlo : ∀ i, ((L0474Lo i).toQ : ℝ) ≤ ((L0474Cq i).toQ : ℝ) := by
  intro i
  have h : (L0474Lo i).toQ ≤ (L0474Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0474Hhi : ∀ i, ((L0474Cq i).toQ : ℝ) ≤ ((L0474Hi i).toQ : ℝ) := by
  intro i
  have h : (L0474Cq i).toQ ≤ (L0474Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0474Hwlo : ∀ i, ((L0474Cq i).toQ : ℝ) - ((L0474Lo i).toQ : ℝ) ≤ ((L0474Wq i).toQ : ℝ) := by
  intro i
  have h : (L0474Cq i).toQ - (L0474Lo i).toQ ≤ (L0474Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0474Hwhi : ∀ i, ((L0474Hi i).toQ : ℝ) - ((L0474Cq i).toQ : ℝ) ≤ ((L0474Wq i).toQ : ℝ) := by
  intro i
  have h : (L0474Hi i).toQ - (L0474Cq i).toQ ≤ (L0474Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0474Ctx : NLCtx L0474Cert :=
  mkCtx L0474Cert L0474Hlo L0474Hhi L0474Hwlo L0474Hwhi

/-- **The packed terminal accepts `L0474`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0474Term : pCheckTerm L0474W L0474Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0474TermPos : ∀ x ∈ L0474Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0474Ctx) L0474W_le L0474W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0474Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0474Shape pshapes_len)
    L0474Shape hpos hfoldPS L0474Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0474Bank {x : Fin 6 → ℝ} (hx : x ∈ L0474Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0474TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0475 -/

def L0475Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0475Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0475Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0475Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0475Cert : NLICert6 := mkRad2Cert L0475Lo L0475Hi L0475Cq L0475Wq

def L0475W : Fin 6 → PInt := rad2W L0475Cert

theorem L0475W_le : ∀ i, (L0475Cert.wq i).toQ ≤ (L0475W i).toQ := rad2W_le _

theorem L0475W_nonneg : ∀ i, 0 ≤ (L0475Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0475Wq i).toQ := by fin_cases i <;> norm_num [L0475Wq, QR.toQ]
  exact h

theorem L0475Shape : L0475Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0475Hlo : ∀ i, ((L0475Lo i).toQ : ℝ) ≤ ((L0475Cq i).toQ : ℝ) := by
  intro i
  have h : (L0475Lo i).toQ ≤ (L0475Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0475Hhi : ∀ i, ((L0475Cq i).toQ : ℝ) ≤ ((L0475Hi i).toQ : ℝ) := by
  intro i
  have h : (L0475Cq i).toQ ≤ (L0475Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0475Hwlo : ∀ i, ((L0475Cq i).toQ : ℝ) - ((L0475Lo i).toQ : ℝ) ≤ ((L0475Wq i).toQ : ℝ) := by
  intro i
  have h : (L0475Cq i).toQ - (L0475Lo i).toQ ≤ (L0475Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0475Hwhi : ∀ i, ((L0475Hi i).toQ : ℝ) - ((L0475Cq i).toQ : ℝ) ≤ ((L0475Wq i).toQ : ℝ) := by
  intro i
  have h : (L0475Hi i).toQ - (L0475Cq i).toQ ≤ (L0475Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0475Ctx : NLCtx L0475Cert :=
  mkCtx L0475Cert L0475Hlo L0475Hhi L0475Hwlo L0475Hwhi

/-- **The packed terminal accepts `L0475`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0475Term : pCheckTerm L0475W L0475Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0475TermPos : ∀ x ∈ L0475Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0475Ctx) L0475W_le L0475W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0475Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0475Shape pshapes_len)
    L0475Shape hpos hfoldPS L0475Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0475Bank {x : Fin 6 → ℝ} (hx : x ∈ L0475Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0475TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0476 -/

def L0476Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0476Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0476Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0476Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0476Cert : NLICert6 := mkRad2Cert L0476Lo L0476Hi L0476Cq L0476Wq

def L0476W : Fin 6 → PInt := rad2W L0476Cert

theorem L0476W_le : ∀ i, (L0476Cert.wq i).toQ ≤ (L0476W i).toQ := rad2W_le _

theorem L0476W_nonneg : ∀ i, 0 ≤ (L0476Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0476Wq i).toQ := by fin_cases i <;> norm_num [L0476Wq, QR.toQ]
  exact h

theorem L0476Shape : L0476Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0476Hlo : ∀ i, ((L0476Lo i).toQ : ℝ) ≤ ((L0476Cq i).toQ : ℝ) := by
  intro i
  have h : (L0476Lo i).toQ ≤ (L0476Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0476Hhi : ∀ i, ((L0476Cq i).toQ : ℝ) ≤ ((L0476Hi i).toQ : ℝ) := by
  intro i
  have h : (L0476Cq i).toQ ≤ (L0476Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0476Hwlo : ∀ i, ((L0476Cq i).toQ : ℝ) - ((L0476Lo i).toQ : ℝ) ≤ ((L0476Wq i).toQ : ℝ) := by
  intro i
  have h : (L0476Cq i).toQ - (L0476Lo i).toQ ≤ (L0476Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0476Hwhi : ∀ i, ((L0476Hi i).toQ : ℝ) - ((L0476Cq i).toQ : ℝ) ≤ ((L0476Wq i).toQ : ℝ) := by
  intro i
  have h : (L0476Hi i).toQ - (L0476Cq i).toQ ≤ (L0476Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0476Ctx : NLCtx L0476Cert :=
  mkCtx L0476Cert L0476Hlo L0476Hhi L0476Hwlo L0476Hwhi

/-- **The packed terminal accepts `L0476`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0476Term : pCheckTerm L0476W L0476Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0476TermPos : ∀ x ∈ L0476Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0476Ctx) L0476W_le L0476W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0476Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0476Shape pshapes_len)
    L0476Shape hpos hfoldPS L0476Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0476Bank {x : Fin 6 → ℝ} (hx : x ∈ L0476Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0476TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0477 -/

def L0477Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0477Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0477Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0477Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0477Cert : NLICert6 := mkRad2Cert L0477Lo L0477Hi L0477Cq L0477Wq

def L0477W : Fin 6 → PInt := rad2W L0477Cert

theorem L0477W_le : ∀ i, (L0477Cert.wq i).toQ ≤ (L0477W i).toQ := rad2W_le _

theorem L0477W_nonneg : ∀ i, 0 ≤ (L0477Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0477Wq i).toQ := by fin_cases i <;> norm_num [L0477Wq, QR.toQ]
  exact h

theorem L0477Shape : L0477Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0477Hlo : ∀ i, ((L0477Lo i).toQ : ℝ) ≤ ((L0477Cq i).toQ : ℝ) := by
  intro i
  have h : (L0477Lo i).toQ ≤ (L0477Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0477Hhi : ∀ i, ((L0477Cq i).toQ : ℝ) ≤ ((L0477Hi i).toQ : ℝ) := by
  intro i
  have h : (L0477Cq i).toQ ≤ (L0477Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0477Hwlo : ∀ i, ((L0477Cq i).toQ : ℝ) - ((L0477Lo i).toQ : ℝ) ≤ ((L0477Wq i).toQ : ℝ) := by
  intro i
  have h : (L0477Cq i).toQ - (L0477Lo i).toQ ≤ (L0477Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0477Hwhi : ∀ i, ((L0477Hi i).toQ : ℝ) - ((L0477Cq i).toQ : ℝ) ≤ ((L0477Wq i).toQ : ℝ) := by
  intro i
  have h : (L0477Hi i).toQ - (L0477Cq i).toQ ≤ (L0477Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0477Ctx : NLCtx L0477Cert :=
  mkCtx L0477Cert L0477Hlo L0477Hhi L0477Hwlo L0477Hwhi

/-- **The packed terminal accepts `L0477`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0477Term : pCheckTerm L0477W L0477Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0477TermPos : ∀ x ∈ L0477Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0477Ctx) L0477W_le L0477W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0477Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0477Shape pshapes_len)
    L0477Shape hpos hfoldPS L0477Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0477Bank {x : Fin 6 → ℝ} (hx : x ∈ L0477Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0477TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0478 -/

def L0478Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0478Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0478Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0478Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0478Cert : NLICert6 := mkRad2Cert L0478Lo L0478Hi L0478Cq L0478Wq

def L0478W : Fin 6 → PInt := rad2W L0478Cert

theorem L0478W_le : ∀ i, (L0478Cert.wq i).toQ ≤ (L0478W i).toQ := rad2W_le _

theorem L0478W_nonneg : ∀ i, 0 ≤ (L0478Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0478Wq i).toQ := by fin_cases i <;> norm_num [L0478Wq, QR.toQ]
  exact h

theorem L0478Shape : L0478Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0478Hlo : ∀ i, ((L0478Lo i).toQ : ℝ) ≤ ((L0478Cq i).toQ : ℝ) := by
  intro i
  have h : (L0478Lo i).toQ ≤ (L0478Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0478Hhi : ∀ i, ((L0478Cq i).toQ : ℝ) ≤ ((L0478Hi i).toQ : ℝ) := by
  intro i
  have h : (L0478Cq i).toQ ≤ (L0478Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0478Hwlo : ∀ i, ((L0478Cq i).toQ : ℝ) - ((L0478Lo i).toQ : ℝ) ≤ ((L0478Wq i).toQ : ℝ) := by
  intro i
  have h : (L0478Cq i).toQ - (L0478Lo i).toQ ≤ (L0478Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0478Hwhi : ∀ i, ((L0478Hi i).toQ : ℝ) - ((L0478Cq i).toQ : ℝ) ≤ ((L0478Wq i).toQ : ℝ) := by
  intro i
  have h : (L0478Hi i).toQ - (L0478Cq i).toQ ≤ (L0478Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0478Ctx : NLCtx L0478Cert :=
  mkCtx L0478Cert L0478Hlo L0478Hhi L0478Hwlo L0478Hwhi

/-- **The packed terminal accepts `L0478`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0478Term : pCheckTerm L0478W L0478Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0478TermPos : ∀ x ∈ L0478Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0478Ctx) L0478W_le L0478W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0478Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0478Shape pshapes_len)
    L0478Shape hpos hfoldPS L0478Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0478Bank {x : Fin 6 → ℝ} (hx : x ∈ L0478Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0478TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0479 -/

def L0479Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0479Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0479Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0479Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0479Cert : NLICert6 := mkRad2Cert L0479Lo L0479Hi L0479Cq L0479Wq

def L0479W : Fin 6 → PInt := rad2W L0479Cert

theorem L0479W_le : ∀ i, (L0479Cert.wq i).toQ ≤ (L0479W i).toQ := rad2W_le _

theorem L0479W_nonneg : ∀ i, 0 ≤ (L0479Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0479Wq i).toQ := by fin_cases i <;> norm_num [L0479Wq, QR.toQ]
  exact h

theorem L0479Shape : L0479Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0479Hlo : ∀ i, ((L0479Lo i).toQ : ℝ) ≤ ((L0479Cq i).toQ : ℝ) := by
  intro i
  have h : (L0479Lo i).toQ ≤ (L0479Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0479Hhi : ∀ i, ((L0479Cq i).toQ : ℝ) ≤ ((L0479Hi i).toQ : ℝ) := by
  intro i
  have h : (L0479Cq i).toQ ≤ (L0479Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0479Hwlo : ∀ i, ((L0479Cq i).toQ : ℝ) - ((L0479Lo i).toQ : ℝ) ≤ ((L0479Wq i).toQ : ℝ) := by
  intro i
  have h : (L0479Cq i).toQ - (L0479Lo i).toQ ≤ (L0479Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0479Hwhi : ∀ i, ((L0479Hi i).toQ : ℝ) - ((L0479Cq i).toQ : ℝ) ≤ ((L0479Wq i).toQ : ℝ) := by
  intro i
  have h : (L0479Hi i).toQ - (L0479Cq i).toQ ≤ (L0479Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0479Ctx : NLCtx L0479Cert :=
  mkCtx L0479Cert L0479Hlo L0479Hhi L0479Hwlo L0479Hwhi

/-- **The packed terminal accepts `L0479`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0479Term : pCheckTerm L0479W L0479Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0479TermPos : ∀ x ∈ L0479Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0479Ctx) L0479W_le L0479W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0479Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0479Shape pshapes_len)
    L0479Shape hpos hfoldPS L0479Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0479Bank {x : Fin 6 → ℝ} (hx : x ∈ L0479Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0479TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
