/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_139 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2224 -/

def L2224Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2224Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2224Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2224Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2224Cert : NLICert6 := mkRad2Cert L2224Lo L2224Hi L2224Cq L2224Wq

def L2224W : Fin 6 → PInt := rad2W L2224Cert

theorem L2224W_le : ∀ i, (L2224Cert.wq i).toQ ≤ (L2224W i).toQ := rad2W_le _

theorem L2224W_nonneg : ∀ i, 0 ≤ (L2224Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2224Wq i).toQ := by fin_cases i <;> norm_num [L2224Wq, QR.toQ]
  exact h

theorem L2224Shape : L2224Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2224Hlo : ∀ i, ((L2224Lo i).toQ : ℝ) ≤ ((L2224Cq i).toQ : ℝ) := by
  intro i
  have h : (L2224Lo i).toQ ≤ (L2224Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2224Hhi : ∀ i, ((L2224Cq i).toQ : ℝ) ≤ ((L2224Hi i).toQ : ℝ) := by
  intro i
  have h : (L2224Cq i).toQ ≤ (L2224Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2224Hwlo : ∀ i, ((L2224Cq i).toQ : ℝ) - ((L2224Lo i).toQ : ℝ) ≤ ((L2224Wq i).toQ : ℝ) := by
  intro i
  have h : (L2224Cq i).toQ - (L2224Lo i).toQ ≤ (L2224Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2224Hwhi : ∀ i, ((L2224Hi i).toQ : ℝ) - ((L2224Cq i).toQ : ℝ) ≤ ((L2224Wq i).toQ : ℝ) := by
  intro i
  have h : (L2224Hi i).toQ - (L2224Cq i).toQ ≤ (L2224Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2224Ctx : NLCtx L2224Cert :=
  mkCtx L2224Cert L2224Hlo L2224Hhi L2224Hwlo L2224Hwhi

/-- **The packed terminal accepts `L2224`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2224Term : pCheckTerm L2224W L2224Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2224TermPos : ∀ x ∈ L2224Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2224Ctx) L2224W_le L2224W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2224Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2224Shape pshapes_len)
    L2224Shape hpos hfoldPS L2224Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2224Bank {x : Fin 6 → ℝ} (hx : x ∈ L2224Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2224TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2225 -/

def L2225Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2225Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2225Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2225Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2225Cert : NLICert6 := mkRad2Cert L2225Lo L2225Hi L2225Cq L2225Wq

def L2225W : Fin 6 → PInt := rad2W L2225Cert

theorem L2225W_le : ∀ i, (L2225Cert.wq i).toQ ≤ (L2225W i).toQ := rad2W_le _

theorem L2225W_nonneg : ∀ i, 0 ≤ (L2225Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2225Wq i).toQ := by fin_cases i <;> norm_num [L2225Wq, QR.toQ]
  exact h

theorem L2225Shape : L2225Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2225Hlo : ∀ i, ((L2225Lo i).toQ : ℝ) ≤ ((L2225Cq i).toQ : ℝ) := by
  intro i
  have h : (L2225Lo i).toQ ≤ (L2225Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2225Hhi : ∀ i, ((L2225Cq i).toQ : ℝ) ≤ ((L2225Hi i).toQ : ℝ) := by
  intro i
  have h : (L2225Cq i).toQ ≤ (L2225Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2225Hwlo : ∀ i, ((L2225Cq i).toQ : ℝ) - ((L2225Lo i).toQ : ℝ) ≤ ((L2225Wq i).toQ : ℝ) := by
  intro i
  have h : (L2225Cq i).toQ - (L2225Lo i).toQ ≤ (L2225Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2225Hwhi : ∀ i, ((L2225Hi i).toQ : ℝ) - ((L2225Cq i).toQ : ℝ) ≤ ((L2225Wq i).toQ : ℝ) := by
  intro i
  have h : (L2225Hi i).toQ - (L2225Cq i).toQ ≤ (L2225Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2225Ctx : NLCtx L2225Cert :=
  mkCtx L2225Cert L2225Hlo L2225Hhi L2225Hwlo L2225Hwhi

/-- **The packed terminal accepts `L2225`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2225Term : pCheckTerm L2225W L2225Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2225TermPos : ∀ x ∈ L2225Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2225Ctx) L2225W_le L2225W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2225Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2225Shape pshapes_len)
    L2225Shape hpos hfoldPS L2225Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2225Bank {x : Fin 6 → ℝ} (hx : x ∈ L2225Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2225TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2226 -/

def L2226Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2226Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2226Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2226Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2226Cert : NLICert6 := mkRad2Cert L2226Lo L2226Hi L2226Cq L2226Wq

def L2226W : Fin 6 → PInt := rad2W L2226Cert

theorem L2226W_le : ∀ i, (L2226Cert.wq i).toQ ≤ (L2226W i).toQ := rad2W_le _

theorem L2226W_nonneg : ∀ i, 0 ≤ (L2226Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2226Wq i).toQ := by fin_cases i <;> norm_num [L2226Wq, QR.toQ]
  exact h

theorem L2226Shape : L2226Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2226Hlo : ∀ i, ((L2226Lo i).toQ : ℝ) ≤ ((L2226Cq i).toQ : ℝ) := by
  intro i
  have h : (L2226Lo i).toQ ≤ (L2226Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2226Hhi : ∀ i, ((L2226Cq i).toQ : ℝ) ≤ ((L2226Hi i).toQ : ℝ) := by
  intro i
  have h : (L2226Cq i).toQ ≤ (L2226Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2226Hwlo : ∀ i, ((L2226Cq i).toQ : ℝ) - ((L2226Lo i).toQ : ℝ) ≤ ((L2226Wq i).toQ : ℝ) := by
  intro i
  have h : (L2226Cq i).toQ - (L2226Lo i).toQ ≤ (L2226Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2226Hwhi : ∀ i, ((L2226Hi i).toQ : ℝ) - ((L2226Cq i).toQ : ℝ) ≤ ((L2226Wq i).toQ : ℝ) := by
  intro i
  have h : (L2226Hi i).toQ - (L2226Cq i).toQ ≤ (L2226Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2226Ctx : NLCtx L2226Cert :=
  mkCtx L2226Cert L2226Hlo L2226Hhi L2226Hwlo L2226Hwhi

/-- **The packed terminal accepts `L2226`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2226Term : pCheckTerm L2226W L2226Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2226TermPos : ∀ x ∈ L2226Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2226Ctx) L2226W_le L2226W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2226Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2226Shape pshapes_len)
    L2226Shape hpos hfoldPS L2226Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2226Bank {x : Fin 6 → ℝ} (hx : x ∈ L2226Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2226TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2227 -/

def L2227Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2227Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2227Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2227Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2227Cert : NLICert6 := mkRad2Cert L2227Lo L2227Hi L2227Cq L2227Wq

def L2227W : Fin 6 → PInt := rad2W L2227Cert

theorem L2227W_le : ∀ i, (L2227Cert.wq i).toQ ≤ (L2227W i).toQ := rad2W_le _

theorem L2227W_nonneg : ∀ i, 0 ≤ (L2227Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2227Wq i).toQ := by fin_cases i <;> norm_num [L2227Wq, QR.toQ]
  exact h

theorem L2227Shape : L2227Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2227Hlo : ∀ i, ((L2227Lo i).toQ : ℝ) ≤ ((L2227Cq i).toQ : ℝ) := by
  intro i
  have h : (L2227Lo i).toQ ≤ (L2227Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2227Hhi : ∀ i, ((L2227Cq i).toQ : ℝ) ≤ ((L2227Hi i).toQ : ℝ) := by
  intro i
  have h : (L2227Cq i).toQ ≤ (L2227Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2227Hwlo : ∀ i, ((L2227Cq i).toQ : ℝ) - ((L2227Lo i).toQ : ℝ) ≤ ((L2227Wq i).toQ : ℝ) := by
  intro i
  have h : (L2227Cq i).toQ - (L2227Lo i).toQ ≤ (L2227Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2227Hwhi : ∀ i, ((L2227Hi i).toQ : ℝ) - ((L2227Cq i).toQ : ℝ) ≤ ((L2227Wq i).toQ : ℝ) := by
  intro i
  have h : (L2227Hi i).toQ - (L2227Cq i).toQ ≤ (L2227Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2227Ctx : NLCtx L2227Cert :=
  mkCtx L2227Cert L2227Hlo L2227Hhi L2227Hwlo L2227Hwhi

/-- **The packed terminal accepts `L2227`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2227Term : pCheckTerm L2227W L2227Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2227TermPos : ∀ x ∈ L2227Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2227Ctx) L2227W_le L2227W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2227Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2227Shape pshapes_len)
    L2227Shape hpos hfoldPS L2227Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2227Bank {x : Fin 6 → ℝ} (hx : x ∈ L2227Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2227TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2228 -/

def L2228Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2228Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2228Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2228Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2228Cert : NLICert6 := mkRad2Cert L2228Lo L2228Hi L2228Cq L2228Wq

def L2228W : Fin 6 → PInt := rad2W L2228Cert

theorem L2228W_le : ∀ i, (L2228Cert.wq i).toQ ≤ (L2228W i).toQ := rad2W_le _

theorem L2228W_nonneg : ∀ i, 0 ≤ (L2228Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2228Wq i).toQ := by fin_cases i <;> norm_num [L2228Wq, QR.toQ]
  exact h

theorem L2228Shape : L2228Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2228Hlo : ∀ i, ((L2228Lo i).toQ : ℝ) ≤ ((L2228Cq i).toQ : ℝ) := by
  intro i
  have h : (L2228Lo i).toQ ≤ (L2228Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2228Hhi : ∀ i, ((L2228Cq i).toQ : ℝ) ≤ ((L2228Hi i).toQ : ℝ) := by
  intro i
  have h : (L2228Cq i).toQ ≤ (L2228Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2228Hwlo : ∀ i, ((L2228Cq i).toQ : ℝ) - ((L2228Lo i).toQ : ℝ) ≤ ((L2228Wq i).toQ : ℝ) := by
  intro i
  have h : (L2228Cq i).toQ - (L2228Lo i).toQ ≤ (L2228Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2228Hwhi : ∀ i, ((L2228Hi i).toQ : ℝ) - ((L2228Cq i).toQ : ℝ) ≤ ((L2228Wq i).toQ : ℝ) := by
  intro i
  have h : (L2228Hi i).toQ - (L2228Cq i).toQ ≤ (L2228Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2228Ctx : NLCtx L2228Cert :=
  mkCtx L2228Cert L2228Hlo L2228Hhi L2228Hwlo L2228Hwhi

/-- **The packed terminal accepts `L2228`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2228Term : pCheckTerm L2228W L2228Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2228TermPos : ∀ x ∈ L2228Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2228Ctx) L2228W_le L2228W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2228Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2228Shape pshapes_len)
    L2228Shape hpos hfoldPS L2228Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2228Bank {x : Fin 6 → ℝ} (hx : x ∈ L2228Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2228TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2229 -/

def L2229Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2229Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2229Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2229Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2229Cert : NLICert6 := mkRad2Cert L2229Lo L2229Hi L2229Cq L2229Wq

def L2229W : Fin 6 → PInt := rad2W L2229Cert

theorem L2229W_le : ∀ i, (L2229Cert.wq i).toQ ≤ (L2229W i).toQ := rad2W_le _

theorem L2229W_nonneg : ∀ i, 0 ≤ (L2229Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2229Wq i).toQ := by fin_cases i <;> norm_num [L2229Wq, QR.toQ]
  exact h

theorem L2229Shape : L2229Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2229Hlo : ∀ i, ((L2229Lo i).toQ : ℝ) ≤ ((L2229Cq i).toQ : ℝ) := by
  intro i
  have h : (L2229Lo i).toQ ≤ (L2229Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2229Hhi : ∀ i, ((L2229Cq i).toQ : ℝ) ≤ ((L2229Hi i).toQ : ℝ) := by
  intro i
  have h : (L2229Cq i).toQ ≤ (L2229Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2229Hwlo : ∀ i, ((L2229Cq i).toQ : ℝ) - ((L2229Lo i).toQ : ℝ) ≤ ((L2229Wq i).toQ : ℝ) := by
  intro i
  have h : (L2229Cq i).toQ - (L2229Lo i).toQ ≤ (L2229Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2229Hwhi : ∀ i, ((L2229Hi i).toQ : ℝ) - ((L2229Cq i).toQ : ℝ) ≤ ((L2229Wq i).toQ : ℝ) := by
  intro i
  have h : (L2229Hi i).toQ - (L2229Cq i).toQ ≤ (L2229Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2229Ctx : NLCtx L2229Cert :=
  mkCtx L2229Cert L2229Hlo L2229Hhi L2229Hwlo L2229Hwhi

/-- **The packed terminal accepts `L2229`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2229Term : pCheckTerm L2229W L2229Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2229TermPos : ∀ x ∈ L2229Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2229Ctx) L2229W_le L2229W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2229Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2229Shape pshapes_len)
    L2229Shape hpos hfoldPS L2229Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2229Bank {x : Fin 6 → ℝ} (hx : x ∈ L2229Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2229TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2230 -/

def L2230Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2230Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2230Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2230Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2230Cert : NLICert6 := mkRad2Cert L2230Lo L2230Hi L2230Cq L2230Wq

def L2230W : Fin 6 → PInt := rad2W L2230Cert

theorem L2230W_le : ∀ i, (L2230Cert.wq i).toQ ≤ (L2230W i).toQ := rad2W_le _

theorem L2230W_nonneg : ∀ i, 0 ≤ (L2230Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2230Wq i).toQ := by fin_cases i <;> norm_num [L2230Wq, QR.toQ]
  exact h

theorem L2230Shape : L2230Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2230Hlo : ∀ i, ((L2230Lo i).toQ : ℝ) ≤ ((L2230Cq i).toQ : ℝ) := by
  intro i
  have h : (L2230Lo i).toQ ≤ (L2230Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2230Hhi : ∀ i, ((L2230Cq i).toQ : ℝ) ≤ ((L2230Hi i).toQ : ℝ) := by
  intro i
  have h : (L2230Cq i).toQ ≤ (L2230Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2230Hwlo : ∀ i, ((L2230Cq i).toQ : ℝ) - ((L2230Lo i).toQ : ℝ) ≤ ((L2230Wq i).toQ : ℝ) := by
  intro i
  have h : (L2230Cq i).toQ - (L2230Lo i).toQ ≤ (L2230Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2230Hwhi : ∀ i, ((L2230Hi i).toQ : ℝ) - ((L2230Cq i).toQ : ℝ) ≤ ((L2230Wq i).toQ : ℝ) := by
  intro i
  have h : (L2230Hi i).toQ - (L2230Cq i).toQ ≤ (L2230Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2230Ctx : NLCtx L2230Cert :=
  mkCtx L2230Cert L2230Hlo L2230Hhi L2230Hwlo L2230Hwhi

/-- **The packed terminal accepts `L2230`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2230Term : pCheckTerm L2230W L2230Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2230TermPos : ∀ x ∈ L2230Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2230Ctx) L2230W_le L2230W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2230Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2230Shape pshapes_len)
    L2230Shape hpos hfoldPS L2230Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2230Bank {x : Fin 6 → ℝ} (hx : x ∈ L2230Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2230TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2231 -/

def L2231Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2231Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2231Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2231Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2231Cert : NLICert6 := mkRad2Cert L2231Lo L2231Hi L2231Cq L2231Wq

def L2231W : Fin 6 → PInt := rad2W L2231Cert

theorem L2231W_le : ∀ i, (L2231Cert.wq i).toQ ≤ (L2231W i).toQ := rad2W_le _

theorem L2231W_nonneg : ∀ i, 0 ≤ (L2231Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2231Wq i).toQ := by fin_cases i <;> norm_num [L2231Wq, QR.toQ]
  exact h

theorem L2231Shape : L2231Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2231Hlo : ∀ i, ((L2231Lo i).toQ : ℝ) ≤ ((L2231Cq i).toQ : ℝ) := by
  intro i
  have h : (L2231Lo i).toQ ≤ (L2231Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2231Hhi : ∀ i, ((L2231Cq i).toQ : ℝ) ≤ ((L2231Hi i).toQ : ℝ) := by
  intro i
  have h : (L2231Cq i).toQ ≤ (L2231Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2231Hwlo : ∀ i, ((L2231Cq i).toQ : ℝ) - ((L2231Lo i).toQ : ℝ) ≤ ((L2231Wq i).toQ : ℝ) := by
  intro i
  have h : (L2231Cq i).toQ - (L2231Lo i).toQ ≤ (L2231Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2231Hwhi : ∀ i, ((L2231Hi i).toQ : ℝ) - ((L2231Cq i).toQ : ℝ) ≤ ((L2231Wq i).toQ : ℝ) := by
  intro i
  have h : (L2231Hi i).toQ - (L2231Cq i).toQ ≤ (L2231Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2231Ctx : NLCtx L2231Cert :=
  mkCtx L2231Cert L2231Hlo L2231Hhi L2231Hwlo L2231Hwhi

/-- **The packed terminal accepts `L2231`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2231Term : pCheckTerm L2231W L2231Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2231TermPos : ∀ x ∈ L2231Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2231Ctx) L2231W_le L2231W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2231Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2231Shape pshapes_len)
    L2231Shape hpos hfoldPS L2231Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2231Bank {x : Fin 6 → ℝ} (hx : x ∈ L2231Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2231TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2232 -/

def L2232Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2232Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2232Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2232Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2232Cert : NLICert6 := mkRad2Cert L2232Lo L2232Hi L2232Cq L2232Wq

def L2232W : Fin 6 → PInt := rad2W L2232Cert

theorem L2232W_le : ∀ i, (L2232Cert.wq i).toQ ≤ (L2232W i).toQ := rad2W_le _

theorem L2232W_nonneg : ∀ i, 0 ≤ (L2232Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2232Wq i).toQ := by fin_cases i <;> norm_num [L2232Wq, QR.toQ]
  exact h

theorem L2232Shape : L2232Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2232Hlo : ∀ i, ((L2232Lo i).toQ : ℝ) ≤ ((L2232Cq i).toQ : ℝ) := by
  intro i
  have h : (L2232Lo i).toQ ≤ (L2232Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2232Hhi : ∀ i, ((L2232Cq i).toQ : ℝ) ≤ ((L2232Hi i).toQ : ℝ) := by
  intro i
  have h : (L2232Cq i).toQ ≤ (L2232Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2232Hwlo : ∀ i, ((L2232Cq i).toQ : ℝ) - ((L2232Lo i).toQ : ℝ) ≤ ((L2232Wq i).toQ : ℝ) := by
  intro i
  have h : (L2232Cq i).toQ - (L2232Lo i).toQ ≤ (L2232Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2232Hwhi : ∀ i, ((L2232Hi i).toQ : ℝ) - ((L2232Cq i).toQ : ℝ) ≤ ((L2232Wq i).toQ : ℝ) := by
  intro i
  have h : (L2232Hi i).toQ - (L2232Cq i).toQ ≤ (L2232Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2232Ctx : NLCtx L2232Cert :=
  mkCtx L2232Cert L2232Hlo L2232Hhi L2232Hwlo L2232Hwhi

/-- **The packed terminal accepts `L2232`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2232Term : pCheckTerm L2232W L2232Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2232TermPos : ∀ x ∈ L2232Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2232Ctx) L2232W_le L2232W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2232Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2232Shape pshapes_len)
    L2232Shape hpos hfoldPS L2232Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2232Bank {x : Fin 6 → ℝ} (hx : x ∈ L2232Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2232TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2233 -/

def L2233Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2233Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2233Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2233Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2233Cert : NLICert6 := mkRad2Cert L2233Lo L2233Hi L2233Cq L2233Wq

def L2233W : Fin 6 → PInt := rad2W L2233Cert

theorem L2233W_le : ∀ i, (L2233Cert.wq i).toQ ≤ (L2233W i).toQ := rad2W_le _

theorem L2233W_nonneg : ∀ i, 0 ≤ (L2233Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2233Wq i).toQ := by fin_cases i <;> norm_num [L2233Wq, QR.toQ]
  exact h

theorem L2233Shape : L2233Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2233Hlo : ∀ i, ((L2233Lo i).toQ : ℝ) ≤ ((L2233Cq i).toQ : ℝ) := by
  intro i
  have h : (L2233Lo i).toQ ≤ (L2233Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2233Hhi : ∀ i, ((L2233Cq i).toQ : ℝ) ≤ ((L2233Hi i).toQ : ℝ) := by
  intro i
  have h : (L2233Cq i).toQ ≤ (L2233Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2233Hwlo : ∀ i, ((L2233Cq i).toQ : ℝ) - ((L2233Lo i).toQ : ℝ) ≤ ((L2233Wq i).toQ : ℝ) := by
  intro i
  have h : (L2233Cq i).toQ - (L2233Lo i).toQ ≤ (L2233Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2233Hwhi : ∀ i, ((L2233Hi i).toQ : ℝ) - ((L2233Cq i).toQ : ℝ) ≤ ((L2233Wq i).toQ : ℝ) := by
  intro i
  have h : (L2233Hi i).toQ - (L2233Cq i).toQ ≤ (L2233Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2233Ctx : NLCtx L2233Cert :=
  mkCtx L2233Cert L2233Hlo L2233Hhi L2233Hwlo L2233Hwhi

/-- **The packed terminal accepts `L2233`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2233Term : pCheckTerm L2233W L2233Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2233TermPos : ∀ x ∈ L2233Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2233Ctx) L2233W_le L2233W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2233Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2233Shape pshapes_len)
    L2233Shape hpos hfoldPS L2233Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2233Bank {x : Fin 6 → ℝ} (hx : x ∈ L2233Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2233TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2234 -/

def L2234Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2234Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2234Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2234Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2234Cert : NLICert6 := mkRad2Cert L2234Lo L2234Hi L2234Cq L2234Wq

def L2234W : Fin 6 → PInt := rad2W L2234Cert

theorem L2234W_le : ∀ i, (L2234Cert.wq i).toQ ≤ (L2234W i).toQ := rad2W_le _

theorem L2234W_nonneg : ∀ i, 0 ≤ (L2234Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2234Wq i).toQ := by fin_cases i <;> norm_num [L2234Wq, QR.toQ]
  exact h

theorem L2234Shape : L2234Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2234Hlo : ∀ i, ((L2234Lo i).toQ : ℝ) ≤ ((L2234Cq i).toQ : ℝ) := by
  intro i
  have h : (L2234Lo i).toQ ≤ (L2234Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2234Hhi : ∀ i, ((L2234Cq i).toQ : ℝ) ≤ ((L2234Hi i).toQ : ℝ) := by
  intro i
  have h : (L2234Cq i).toQ ≤ (L2234Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2234Hwlo : ∀ i, ((L2234Cq i).toQ : ℝ) - ((L2234Lo i).toQ : ℝ) ≤ ((L2234Wq i).toQ : ℝ) := by
  intro i
  have h : (L2234Cq i).toQ - (L2234Lo i).toQ ≤ (L2234Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2234Hwhi : ∀ i, ((L2234Hi i).toQ : ℝ) - ((L2234Cq i).toQ : ℝ) ≤ ((L2234Wq i).toQ : ℝ) := by
  intro i
  have h : (L2234Hi i).toQ - (L2234Cq i).toQ ≤ (L2234Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2234Ctx : NLCtx L2234Cert :=
  mkCtx L2234Cert L2234Hlo L2234Hhi L2234Hwlo L2234Hwhi

/-- **The packed terminal accepts `L2234`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2234Term : pCheckTerm L2234W L2234Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2234TermPos : ∀ x ∈ L2234Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2234Ctx) L2234W_le L2234W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2234Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2234Shape pshapes_len)
    L2234Shape hpos hfoldPS L2234Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2234Bank {x : Fin 6 → ℝ} (hx : x ∈ L2234Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2234TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2235 -/

def L2235Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2235Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2235Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2235Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2235Cert : NLICert6 := mkRad2Cert L2235Lo L2235Hi L2235Cq L2235Wq

def L2235W : Fin 6 → PInt := rad2W L2235Cert

theorem L2235W_le : ∀ i, (L2235Cert.wq i).toQ ≤ (L2235W i).toQ := rad2W_le _

theorem L2235W_nonneg : ∀ i, 0 ≤ (L2235Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2235Wq i).toQ := by fin_cases i <;> norm_num [L2235Wq, QR.toQ]
  exact h

theorem L2235Shape : L2235Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2235Hlo : ∀ i, ((L2235Lo i).toQ : ℝ) ≤ ((L2235Cq i).toQ : ℝ) := by
  intro i
  have h : (L2235Lo i).toQ ≤ (L2235Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2235Hhi : ∀ i, ((L2235Cq i).toQ : ℝ) ≤ ((L2235Hi i).toQ : ℝ) := by
  intro i
  have h : (L2235Cq i).toQ ≤ (L2235Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2235Hwlo : ∀ i, ((L2235Cq i).toQ : ℝ) - ((L2235Lo i).toQ : ℝ) ≤ ((L2235Wq i).toQ : ℝ) := by
  intro i
  have h : (L2235Cq i).toQ - (L2235Lo i).toQ ≤ (L2235Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2235Hwhi : ∀ i, ((L2235Hi i).toQ : ℝ) - ((L2235Cq i).toQ : ℝ) ≤ ((L2235Wq i).toQ : ℝ) := by
  intro i
  have h : (L2235Hi i).toQ - (L2235Cq i).toQ ≤ (L2235Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2235Ctx : NLCtx L2235Cert :=
  mkCtx L2235Cert L2235Hlo L2235Hhi L2235Hwlo L2235Hwhi

/-- **The packed terminal accepts `L2235`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2235Term : pCheckTerm L2235W L2235Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2235TermPos : ∀ x ∈ L2235Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2235Ctx) L2235W_le L2235W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2235Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2235Shape pshapes_len)
    L2235Shape hpos hfoldPS L2235Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2235Bank {x : Fin 6 → ℝ} (hx : x ∈ L2235Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2235TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2236 -/

def L2236Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2236Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2236Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2236Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2236Cert : NLICert6 := mkRad2Cert L2236Lo L2236Hi L2236Cq L2236Wq

def L2236W : Fin 6 → PInt := rad2W L2236Cert

theorem L2236W_le : ∀ i, (L2236Cert.wq i).toQ ≤ (L2236W i).toQ := rad2W_le _

theorem L2236W_nonneg : ∀ i, 0 ≤ (L2236Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2236Wq i).toQ := by fin_cases i <;> norm_num [L2236Wq, QR.toQ]
  exact h

theorem L2236Shape : L2236Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2236Hlo : ∀ i, ((L2236Lo i).toQ : ℝ) ≤ ((L2236Cq i).toQ : ℝ) := by
  intro i
  have h : (L2236Lo i).toQ ≤ (L2236Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2236Hhi : ∀ i, ((L2236Cq i).toQ : ℝ) ≤ ((L2236Hi i).toQ : ℝ) := by
  intro i
  have h : (L2236Cq i).toQ ≤ (L2236Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2236Hwlo : ∀ i, ((L2236Cq i).toQ : ℝ) - ((L2236Lo i).toQ : ℝ) ≤ ((L2236Wq i).toQ : ℝ) := by
  intro i
  have h : (L2236Cq i).toQ - (L2236Lo i).toQ ≤ (L2236Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2236Hwhi : ∀ i, ((L2236Hi i).toQ : ℝ) - ((L2236Cq i).toQ : ℝ) ≤ ((L2236Wq i).toQ : ℝ) := by
  intro i
  have h : (L2236Hi i).toQ - (L2236Cq i).toQ ≤ (L2236Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2236Ctx : NLCtx L2236Cert :=
  mkCtx L2236Cert L2236Hlo L2236Hhi L2236Hwlo L2236Hwhi

/-- **The packed terminal accepts `L2236`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2236Term : pCheckTerm L2236W L2236Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2236TermPos : ∀ x ∈ L2236Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2236Ctx) L2236W_le L2236W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2236Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2236Shape pshapes_len)
    L2236Shape hpos hfoldPS L2236Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2236Bank {x : Fin 6 → ℝ} (hx : x ∈ L2236Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2236TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2237 -/

def L2237Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2237Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2237Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2237Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2237Cert : NLICert6 := mkRad2Cert L2237Lo L2237Hi L2237Cq L2237Wq

def L2237W : Fin 6 → PInt := rad2W L2237Cert

theorem L2237W_le : ∀ i, (L2237Cert.wq i).toQ ≤ (L2237W i).toQ := rad2W_le _

theorem L2237W_nonneg : ∀ i, 0 ≤ (L2237Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2237Wq i).toQ := by fin_cases i <;> norm_num [L2237Wq, QR.toQ]
  exact h

theorem L2237Shape : L2237Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2237Hlo : ∀ i, ((L2237Lo i).toQ : ℝ) ≤ ((L2237Cq i).toQ : ℝ) := by
  intro i
  have h : (L2237Lo i).toQ ≤ (L2237Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2237Hhi : ∀ i, ((L2237Cq i).toQ : ℝ) ≤ ((L2237Hi i).toQ : ℝ) := by
  intro i
  have h : (L2237Cq i).toQ ≤ (L2237Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2237Hwlo : ∀ i, ((L2237Cq i).toQ : ℝ) - ((L2237Lo i).toQ : ℝ) ≤ ((L2237Wq i).toQ : ℝ) := by
  intro i
  have h : (L2237Cq i).toQ - (L2237Lo i).toQ ≤ (L2237Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2237Hwhi : ∀ i, ((L2237Hi i).toQ : ℝ) - ((L2237Cq i).toQ : ℝ) ≤ ((L2237Wq i).toQ : ℝ) := by
  intro i
  have h : (L2237Hi i).toQ - (L2237Cq i).toQ ≤ (L2237Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2237Ctx : NLCtx L2237Cert :=
  mkCtx L2237Cert L2237Hlo L2237Hhi L2237Hwlo L2237Hwhi

/-- **The packed terminal accepts `L2237`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2237Term : pCheckTerm L2237W L2237Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2237TermPos : ∀ x ∈ L2237Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2237Ctx) L2237W_le L2237W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2237Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2237Shape pshapes_len)
    L2237Shape hpos hfoldPS L2237Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2237Bank {x : Fin 6 → ℝ} (hx : x ∈ L2237Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2237TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2238 -/

def L2238Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2238Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2238Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2238Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2238Cert : NLICert6 := mkRad2Cert L2238Lo L2238Hi L2238Cq L2238Wq

def L2238W : Fin 6 → PInt := rad2W L2238Cert

theorem L2238W_le : ∀ i, (L2238Cert.wq i).toQ ≤ (L2238W i).toQ := rad2W_le _

theorem L2238W_nonneg : ∀ i, 0 ≤ (L2238Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2238Wq i).toQ := by fin_cases i <;> norm_num [L2238Wq, QR.toQ]
  exact h

theorem L2238Shape : L2238Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2238Hlo : ∀ i, ((L2238Lo i).toQ : ℝ) ≤ ((L2238Cq i).toQ : ℝ) := by
  intro i
  have h : (L2238Lo i).toQ ≤ (L2238Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2238Hhi : ∀ i, ((L2238Cq i).toQ : ℝ) ≤ ((L2238Hi i).toQ : ℝ) := by
  intro i
  have h : (L2238Cq i).toQ ≤ (L2238Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2238Hwlo : ∀ i, ((L2238Cq i).toQ : ℝ) - ((L2238Lo i).toQ : ℝ) ≤ ((L2238Wq i).toQ : ℝ) := by
  intro i
  have h : (L2238Cq i).toQ - (L2238Lo i).toQ ≤ (L2238Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2238Hwhi : ∀ i, ((L2238Hi i).toQ : ℝ) - ((L2238Cq i).toQ : ℝ) ≤ ((L2238Wq i).toQ : ℝ) := by
  intro i
  have h : (L2238Hi i).toQ - (L2238Cq i).toQ ≤ (L2238Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2238Ctx : NLCtx L2238Cert :=
  mkCtx L2238Cert L2238Hlo L2238Hhi L2238Hwlo L2238Hwhi

/-- **The packed terminal accepts `L2238`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2238Term : pCheckTerm L2238W L2238Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2238TermPos : ∀ x ∈ L2238Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2238Ctx) L2238W_le L2238W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2238Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2238Shape pshapes_len)
    L2238Shape hpos hfoldPS L2238Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2238Bank {x : Fin 6 → ℝ} (hx : x ∈ L2238Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2238TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2239 -/

def L2239Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2239Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2239Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2239Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2239Cert : NLICert6 := mkRad2Cert L2239Lo L2239Hi L2239Cq L2239Wq

def L2239W : Fin 6 → PInt := rad2W L2239Cert

theorem L2239W_le : ∀ i, (L2239Cert.wq i).toQ ≤ (L2239W i).toQ := rad2W_le _

theorem L2239W_nonneg : ∀ i, 0 ≤ (L2239Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2239Wq i).toQ := by fin_cases i <;> norm_num [L2239Wq, QR.toQ]
  exact h

theorem L2239Shape : L2239Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2239Hlo : ∀ i, ((L2239Lo i).toQ : ℝ) ≤ ((L2239Cq i).toQ : ℝ) := by
  intro i
  have h : (L2239Lo i).toQ ≤ (L2239Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2239Hhi : ∀ i, ((L2239Cq i).toQ : ℝ) ≤ ((L2239Hi i).toQ : ℝ) := by
  intro i
  have h : (L2239Cq i).toQ ≤ (L2239Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2239Hwlo : ∀ i, ((L2239Cq i).toQ : ℝ) - ((L2239Lo i).toQ : ℝ) ≤ ((L2239Wq i).toQ : ℝ) := by
  intro i
  have h : (L2239Cq i).toQ - (L2239Lo i).toQ ≤ (L2239Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2239Hwhi : ∀ i, ((L2239Hi i).toQ : ℝ) - ((L2239Cq i).toQ : ℝ) ≤ ((L2239Wq i).toQ : ℝ) := by
  intro i
  have h : (L2239Hi i).toQ - (L2239Cq i).toQ ≤ (L2239Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2239Ctx : NLCtx L2239Cert :=
  mkCtx L2239Cert L2239Hlo L2239Hhi L2239Hwlo L2239Hwhi

/-- **The packed terminal accepts `L2239`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2239Term : pCheckTerm L2239W L2239Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2239TermPos : ∀ x ∈ L2239Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2239Ctx) L2239W_le L2239W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2239Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2239Shape pshapes_len)
    L2239Shape hpos hfoldPS L2239Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2239Bank {x : Fin 6 → ℝ} (hx : x ∈ L2239Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2239TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
