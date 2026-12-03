/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_016 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0256 -/

def L0256Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0256Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0256Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0256Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0256Cert : NLICert6 := mkRad2Cert L0256Lo L0256Hi L0256Cq L0256Wq

def L0256W : Fin 6 → PInt := rad2W L0256Cert

theorem L0256W_le : ∀ i, (L0256Cert.wq i).toQ ≤ (L0256W i).toQ := rad2W_le _

theorem L0256W_nonneg : ∀ i, 0 ≤ (L0256Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0256Wq i).toQ := by fin_cases i <;> norm_num [L0256Wq, QR.toQ]
  exact h

theorem L0256Shape : L0256Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0256Hlo : ∀ i, ((L0256Lo i).toQ : ℝ) ≤ ((L0256Cq i).toQ : ℝ) := by
  intro i
  have h : (L0256Lo i).toQ ≤ (L0256Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0256Hhi : ∀ i, ((L0256Cq i).toQ : ℝ) ≤ ((L0256Hi i).toQ : ℝ) := by
  intro i
  have h : (L0256Cq i).toQ ≤ (L0256Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0256Hwlo : ∀ i, ((L0256Cq i).toQ : ℝ) - ((L0256Lo i).toQ : ℝ) ≤ ((L0256Wq i).toQ : ℝ) := by
  intro i
  have h : (L0256Cq i).toQ - (L0256Lo i).toQ ≤ (L0256Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0256Hwhi : ∀ i, ((L0256Hi i).toQ : ℝ) - ((L0256Cq i).toQ : ℝ) ≤ ((L0256Wq i).toQ : ℝ) := by
  intro i
  have h : (L0256Hi i).toQ - (L0256Cq i).toQ ≤ (L0256Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0256Ctx : NLCtx L0256Cert :=
  mkCtx L0256Cert L0256Hlo L0256Hhi L0256Hwlo L0256Hwhi

/-- **The packed terminal accepts `L0256`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0256Term : pCheckTerm L0256W L0256Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0256TermPos : ∀ x ∈ L0256Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0256Ctx) L0256W_le L0256W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0256Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0256Shape pshapes_len)
    L0256Shape hpos hfoldPS L0256Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0256Bank {x : Fin 6 → ℝ} (hx : x ∈ L0256Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0256TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0257 -/

def L0257Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0257Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0257Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0257Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0257Cert : NLICert6 := mkRad2Cert L0257Lo L0257Hi L0257Cq L0257Wq

def L0257W : Fin 6 → PInt := rad2W L0257Cert

theorem L0257W_le : ∀ i, (L0257Cert.wq i).toQ ≤ (L0257W i).toQ := rad2W_le _

theorem L0257W_nonneg : ∀ i, 0 ≤ (L0257Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0257Wq i).toQ := by fin_cases i <;> norm_num [L0257Wq, QR.toQ]
  exact h

theorem L0257Shape : L0257Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0257Hlo : ∀ i, ((L0257Lo i).toQ : ℝ) ≤ ((L0257Cq i).toQ : ℝ) := by
  intro i
  have h : (L0257Lo i).toQ ≤ (L0257Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0257Hhi : ∀ i, ((L0257Cq i).toQ : ℝ) ≤ ((L0257Hi i).toQ : ℝ) := by
  intro i
  have h : (L0257Cq i).toQ ≤ (L0257Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0257Hwlo : ∀ i, ((L0257Cq i).toQ : ℝ) - ((L0257Lo i).toQ : ℝ) ≤ ((L0257Wq i).toQ : ℝ) := by
  intro i
  have h : (L0257Cq i).toQ - (L0257Lo i).toQ ≤ (L0257Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0257Hwhi : ∀ i, ((L0257Hi i).toQ : ℝ) - ((L0257Cq i).toQ : ℝ) ≤ ((L0257Wq i).toQ : ℝ) := by
  intro i
  have h : (L0257Hi i).toQ - (L0257Cq i).toQ ≤ (L0257Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0257Ctx : NLCtx L0257Cert :=
  mkCtx L0257Cert L0257Hlo L0257Hhi L0257Hwlo L0257Hwhi

/-- **The packed terminal accepts `L0257`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0257Term : pCheckTerm L0257W L0257Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0257TermPos : ∀ x ∈ L0257Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0257Ctx) L0257W_le L0257W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0257Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0257Shape pshapes_len)
    L0257Shape hpos hfoldPS L0257Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0257Bank {x : Fin 6 → ℝ} (hx : x ∈ L0257Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0257TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0258 -/

def L0258Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0258Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0258Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0258Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0258Cert : NLICert6 := mkRad2Cert L0258Lo L0258Hi L0258Cq L0258Wq

def L0258W : Fin 6 → PInt := rad2W L0258Cert

theorem L0258W_le : ∀ i, (L0258Cert.wq i).toQ ≤ (L0258W i).toQ := rad2W_le _

theorem L0258W_nonneg : ∀ i, 0 ≤ (L0258Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0258Wq i).toQ := by fin_cases i <;> norm_num [L0258Wq, QR.toQ]
  exact h

theorem L0258Shape : L0258Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0258Hlo : ∀ i, ((L0258Lo i).toQ : ℝ) ≤ ((L0258Cq i).toQ : ℝ) := by
  intro i
  have h : (L0258Lo i).toQ ≤ (L0258Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0258Hhi : ∀ i, ((L0258Cq i).toQ : ℝ) ≤ ((L0258Hi i).toQ : ℝ) := by
  intro i
  have h : (L0258Cq i).toQ ≤ (L0258Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0258Hwlo : ∀ i, ((L0258Cq i).toQ : ℝ) - ((L0258Lo i).toQ : ℝ) ≤ ((L0258Wq i).toQ : ℝ) := by
  intro i
  have h : (L0258Cq i).toQ - (L0258Lo i).toQ ≤ (L0258Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0258Hwhi : ∀ i, ((L0258Hi i).toQ : ℝ) - ((L0258Cq i).toQ : ℝ) ≤ ((L0258Wq i).toQ : ℝ) := by
  intro i
  have h : (L0258Hi i).toQ - (L0258Cq i).toQ ≤ (L0258Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0258Ctx : NLCtx L0258Cert :=
  mkCtx L0258Cert L0258Hlo L0258Hhi L0258Hwlo L0258Hwhi

/-- **The packed terminal accepts `L0258`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0258Term : pCheckTerm L0258W L0258Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0258TermPos : ∀ x ∈ L0258Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0258Ctx) L0258W_le L0258W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0258Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0258Shape pshapes_len)
    L0258Shape hpos hfoldPS L0258Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0258Bank {x : Fin 6 → ℝ} (hx : x ∈ L0258Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0258TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0259 -/

def L0259Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0259Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0259Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0259Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0259Cert : NLICert6 := mkRad2Cert L0259Lo L0259Hi L0259Cq L0259Wq

def L0259W : Fin 6 → PInt := rad2W L0259Cert

theorem L0259W_le : ∀ i, (L0259Cert.wq i).toQ ≤ (L0259W i).toQ := rad2W_le _

theorem L0259W_nonneg : ∀ i, 0 ≤ (L0259Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0259Wq i).toQ := by fin_cases i <;> norm_num [L0259Wq, QR.toQ]
  exact h

theorem L0259Shape : L0259Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0259Hlo : ∀ i, ((L0259Lo i).toQ : ℝ) ≤ ((L0259Cq i).toQ : ℝ) := by
  intro i
  have h : (L0259Lo i).toQ ≤ (L0259Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0259Hhi : ∀ i, ((L0259Cq i).toQ : ℝ) ≤ ((L0259Hi i).toQ : ℝ) := by
  intro i
  have h : (L0259Cq i).toQ ≤ (L0259Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0259Hwlo : ∀ i, ((L0259Cq i).toQ : ℝ) - ((L0259Lo i).toQ : ℝ) ≤ ((L0259Wq i).toQ : ℝ) := by
  intro i
  have h : (L0259Cq i).toQ - (L0259Lo i).toQ ≤ (L0259Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0259Hwhi : ∀ i, ((L0259Hi i).toQ : ℝ) - ((L0259Cq i).toQ : ℝ) ≤ ((L0259Wq i).toQ : ℝ) := by
  intro i
  have h : (L0259Hi i).toQ - (L0259Cq i).toQ ≤ (L0259Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0259Ctx : NLCtx L0259Cert :=
  mkCtx L0259Cert L0259Hlo L0259Hhi L0259Hwlo L0259Hwhi

/-- **The packed terminal accepts `L0259`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0259Term : pCheckTerm L0259W L0259Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0259TermPos : ∀ x ∈ L0259Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0259Ctx) L0259W_le L0259W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0259Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0259Shape pshapes_len)
    L0259Shape hpos hfoldPS L0259Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0259Bank {x : Fin 6 → ℝ} (hx : x ∈ L0259Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0259TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0260 -/

def L0260Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0260Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0260Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0260Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0260Cert : NLICert6 := mkRad2Cert L0260Lo L0260Hi L0260Cq L0260Wq

def L0260W : Fin 6 → PInt := rad2W L0260Cert

theorem L0260W_le : ∀ i, (L0260Cert.wq i).toQ ≤ (L0260W i).toQ := rad2W_le _

theorem L0260W_nonneg : ∀ i, 0 ≤ (L0260Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0260Wq i).toQ := by fin_cases i <;> norm_num [L0260Wq, QR.toQ]
  exact h

theorem L0260Shape : L0260Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0260Hlo : ∀ i, ((L0260Lo i).toQ : ℝ) ≤ ((L0260Cq i).toQ : ℝ) := by
  intro i
  have h : (L0260Lo i).toQ ≤ (L0260Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0260Hhi : ∀ i, ((L0260Cq i).toQ : ℝ) ≤ ((L0260Hi i).toQ : ℝ) := by
  intro i
  have h : (L0260Cq i).toQ ≤ (L0260Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0260Hwlo : ∀ i, ((L0260Cq i).toQ : ℝ) - ((L0260Lo i).toQ : ℝ) ≤ ((L0260Wq i).toQ : ℝ) := by
  intro i
  have h : (L0260Cq i).toQ - (L0260Lo i).toQ ≤ (L0260Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0260Hwhi : ∀ i, ((L0260Hi i).toQ : ℝ) - ((L0260Cq i).toQ : ℝ) ≤ ((L0260Wq i).toQ : ℝ) := by
  intro i
  have h : (L0260Hi i).toQ - (L0260Cq i).toQ ≤ (L0260Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0260Ctx : NLCtx L0260Cert :=
  mkCtx L0260Cert L0260Hlo L0260Hhi L0260Hwlo L0260Hwhi

/-- **The packed terminal accepts `L0260`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0260Term : pCheckTerm L0260W L0260Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0260TermPos : ∀ x ∈ L0260Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0260Ctx) L0260W_le L0260W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0260Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0260Shape pshapes_len)
    L0260Shape hpos hfoldPS L0260Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0260Bank {x : Fin 6 → ℝ} (hx : x ∈ L0260Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0260TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0261 -/

def L0261Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0261Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0261Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0261Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0261Cert : NLICert6 := mkRad2Cert L0261Lo L0261Hi L0261Cq L0261Wq

def L0261W : Fin 6 → PInt := rad2W L0261Cert

theorem L0261W_le : ∀ i, (L0261Cert.wq i).toQ ≤ (L0261W i).toQ := rad2W_le _

theorem L0261W_nonneg : ∀ i, 0 ≤ (L0261Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0261Wq i).toQ := by fin_cases i <;> norm_num [L0261Wq, QR.toQ]
  exact h

theorem L0261Shape : L0261Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0261Hlo : ∀ i, ((L0261Lo i).toQ : ℝ) ≤ ((L0261Cq i).toQ : ℝ) := by
  intro i
  have h : (L0261Lo i).toQ ≤ (L0261Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0261Hhi : ∀ i, ((L0261Cq i).toQ : ℝ) ≤ ((L0261Hi i).toQ : ℝ) := by
  intro i
  have h : (L0261Cq i).toQ ≤ (L0261Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0261Hwlo : ∀ i, ((L0261Cq i).toQ : ℝ) - ((L0261Lo i).toQ : ℝ) ≤ ((L0261Wq i).toQ : ℝ) := by
  intro i
  have h : (L0261Cq i).toQ - (L0261Lo i).toQ ≤ (L0261Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0261Hwhi : ∀ i, ((L0261Hi i).toQ : ℝ) - ((L0261Cq i).toQ : ℝ) ≤ ((L0261Wq i).toQ : ℝ) := by
  intro i
  have h : (L0261Hi i).toQ - (L0261Cq i).toQ ≤ (L0261Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0261Ctx : NLCtx L0261Cert :=
  mkCtx L0261Cert L0261Hlo L0261Hhi L0261Hwlo L0261Hwhi

/-- **The packed terminal accepts `L0261`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0261Term : pCheckTerm L0261W L0261Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0261TermPos : ∀ x ∈ L0261Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0261Ctx) L0261W_le L0261W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0261Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0261Shape pshapes_len)
    L0261Shape hpos hfoldPS L0261Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0261Bank {x : Fin 6 → ℝ} (hx : x ∈ L0261Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0261TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0262 -/

def L0262Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0262Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0262Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0262Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0262Cert : NLICert6 := mkRad2Cert L0262Lo L0262Hi L0262Cq L0262Wq

def L0262W : Fin 6 → PInt := rad2W L0262Cert

theorem L0262W_le : ∀ i, (L0262Cert.wq i).toQ ≤ (L0262W i).toQ := rad2W_le _

theorem L0262W_nonneg : ∀ i, 0 ≤ (L0262Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0262Wq i).toQ := by fin_cases i <;> norm_num [L0262Wq, QR.toQ]
  exact h

theorem L0262Shape : L0262Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0262Hlo : ∀ i, ((L0262Lo i).toQ : ℝ) ≤ ((L0262Cq i).toQ : ℝ) := by
  intro i
  have h : (L0262Lo i).toQ ≤ (L0262Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0262Hhi : ∀ i, ((L0262Cq i).toQ : ℝ) ≤ ((L0262Hi i).toQ : ℝ) := by
  intro i
  have h : (L0262Cq i).toQ ≤ (L0262Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0262Hwlo : ∀ i, ((L0262Cq i).toQ : ℝ) - ((L0262Lo i).toQ : ℝ) ≤ ((L0262Wq i).toQ : ℝ) := by
  intro i
  have h : (L0262Cq i).toQ - (L0262Lo i).toQ ≤ (L0262Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0262Hwhi : ∀ i, ((L0262Hi i).toQ : ℝ) - ((L0262Cq i).toQ : ℝ) ≤ ((L0262Wq i).toQ : ℝ) := by
  intro i
  have h : (L0262Hi i).toQ - (L0262Cq i).toQ ≤ (L0262Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0262Ctx : NLCtx L0262Cert :=
  mkCtx L0262Cert L0262Hlo L0262Hhi L0262Hwlo L0262Hwhi

/-- **The packed terminal accepts `L0262`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0262Term : pCheckTerm L0262W L0262Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0262TermPos : ∀ x ∈ L0262Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0262Ctx) L0262W_le L0262W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0262Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0262Shape pshapes_len)
    L0262Shape hpos hfoldPS L0262Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0262Bank {x : Fin 6 → ℝ} (hx : x ∈ L0262Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0262TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0263 -/

def L0263Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0263Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0263Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0263Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0263Cert : NLICert6 := mkRad2Cert L0263Lo L0263Hi L0263Cq L0263Wq

def L0263W : Fin 6 → PInt := rad2W L0263Cert

theorem L0263W_le : ∀ i, (L0263Cert.wq i).toQ ≤ (L0263W i).toQ := rad2W_le _

theorem L0263W_nonneg : ∀ i, 0 ≤ (L0263Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0263Wq i).toQ := by fin_cases i <;> norm_num [L0263Wq, QR.toQ]
  exact h

theorem L0263Shape : L0263Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0263Hlo : ∀ i, ((L0263Lo i).toQ : ℝ) ≤ ((L0263Cq i).toQ : ℝ) := by
  intro i
  have h : (L0263Lo i).toQ ≤ (L0263Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0263Hhi : ∀ i, ((L0263Cq i).toQ : ℝ) ≤ ((L0263Hi i).toQ : ℝ) := by
  intro i
  have h : (L0263Cq i).toQ ≤ (L0263Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0263Hwlo : ∀ i, ((L0263Cq i).toQ : ℝ) - ((L0263Lo i).toQ : ℝ) ≤ ((L0263Wq i).toQ : ℝ) := by
  intro i
  have h : (L0263Cq i).toQ - (L0263Lo i).toQ ≤ (L0263Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0263Hwhi : ∀ i, ((L0263Hi i).toQ : ℝ) - ((L0263Cq i).toQ : ℝ) ≤ ((L0263Wq i).toQ : ℝ) := by
  intro i
  have h : (L0263Hi i).toQ - (L0263Cq i).toQ ≤ (L0263Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0263Ctx : NLCtx L0263Cert :=
  mkCtx L0263Cert L0263Hlo L0263Hhi L0263Hwlo L0263Hwhi

/-- **The packed terminal accepts `L0263`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0263Term : pCheckTerm L0263W L0263Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0263TermPos : ∀ x ∈ L0263Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0263Ctx) L0263W_le L0263W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0263Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0263Shape pshapes_len)
    L0263Shape hpos hfoldPS L0263Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0263Bank {x : Fin 6 → ℝ} (hx : x ∈ L0263Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0263TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0264 -/

def L0264Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0264Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0264Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0264Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0264Cert : NLICert6 := mkRad2Cert L0264Lo L0264Hi L0264Cq L0264Wq

def L0264W : Fin 6 → PInt := rad2W L0264Cert

theorem L0264W_le : ∀ i, (L0264Cert.wq i).toQ ≤ (L0264W i).toQ := rad2W_le _

theorem L0264W_nonneg : ∀ i, 0 ≤ (L0264Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0264Wq i).toQ := by fin_cases i <;> norm_num [L0264Wq, QR.toQ]
  exact h

theorem L0264Shape : L0264Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0264Hlo : ∀ i, ((L0264Lo i).toQ : ℝ) ≤ ((L0264Cq i).toQ : ℝ) := by
  intro i
  have h : (L0264Lo i).toQ ≤ (L0264Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0264Hhi : ∀ i, ((L0264Cq i).toQ : ℝ) ≤ ((L0264Hi i).toQ : ℝ) := by
  intro i
  have h : (L0264Cq i).toQ ≤ (L0264Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0264Hwlo : ∀ i, ((L0264Cq i).toQ : ℝ) - ((L0264Lo i).toQ : ℝ) ≤ ((L0264Wq i).toQ : ℝ) := by
  intro i
  have h : (L0264Cq i).toQ - (L0264Lo i).toQ ≤ (L0264Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0264Hwhi : ∀ i, ((L0264Hi i).toQ : ℝ) - ((L0264Cq i).toQ : ℝ) ≤ ((L0264Wq i).toQ : ℝ) := by
  intro i
  have h : (L0264Hi i).toQ - (L0264Cq i).toQ ≤ (L0264Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0264Ctx : NLCtx L0264Cert :=
  mkCtx L0264Cert L0264Hlo L0264Hhi L0264Hwlo L0264Hwhi

/-- **The packed terminal accepts `L0264`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0264Term : pCheckTerm L0264W L0264Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0264TermPos : ∀ x ∈ L0264Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0264Ctx) L0264W_le L0264W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0264Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0264Shape pshapes_len)
    L0264Shape hpos hfoldPS L0264Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0264Bank {x : Fin 6 → ℝ} (hx : x ∈ L0264Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0264TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0265 -/

def L0265Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0265Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0265Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0265Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0265Cert : NLICert6 := mkRad2Cert L0265Lo L0265Hi L0265Cq L0265Wq

def L0265W : Fin 6 → PInt := rad2W L0265Cert

theorem L0265W_le : ∀ i, (L0265Cert.wq i).toQ ≤ (L0265W i).toQ := rad2W_le _

theorem L0265W_nonneg : ∀ i, 0 ≤ (L0265Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0265Wq i).toQ := by fin_cases i <;> norm_num [L0265Wq, QR.toQ]
  exact h

theorem L0265Shape : L0265Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0265Hlo : ∀ i, ((L0265Lo i).toQ : ℝ) ≤ ((L0265Cq i).toQ : ℝ) := by
  intro i
  have h : (L0265Lo i).toQ ≤ (L0265Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0265Hhi : ∀ i, ((L0265Cq i).toQ : ℝ) ≤ ((L0265Hi i).toQ : ℝ) := by
  intro i
  have h : (L0265Cq i).toQ ≤ (L0265Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0265Hwlo : ∀ i, ((L0265Cq i).toQ : ℝ) - ((L0265Lo i).toQ : ℝ) ≤ ((L0265Wq i).toQ : ℝ) := by
  intro i
  have h : (L0265Cq i).toQ - (L0265Lo i).toQ ≤ (L0265Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0265Hwhi : ∀ i, ((L0265Hi i).toQ : ℝ) - ((L0265Cq i).toQ : ℝ) ≤ ((L0265Wq i).toQ : ℝ) := by
  intro i
  have h : (L0265Hi i).toQ - (L0265Cq i).toQ ≤ (L0265Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0265Ctx : NLCtx L0265Cert :=
  mkCtx L0265Cert L0265Hlo L0265Hhi L0265Hwlo L0265Hwhi

/-- **The packed terminal accepts `L0265`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0265Term : pCheckTerm L0265W L0265Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0265TermPos : ∀ x ∈ L0265Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0265Ctx) L0265W_le L0265W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0265Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0265Shape pshapes_len)
    L0265Shape hpos hfoldPS L0265Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0265Bank {x : Fin 6 → ℝ} (hx : x ∈ L0265Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0265TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0266 -/

def L0266Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0266Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0266Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0266Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0266Cert : NLICert6 := mkRad2Cert L0266Lo L0266Hi L0266Cq L0266Wq

def L0266W : Fin 6 → PInt := rad2W L0266Cert

theorem L0266W_le : ∀ i, (L0266Cert.wq i).toQ ≤ (L0266W i).toQ := rad2W_le _

theorem L0266W_nonneg : ∀ i, 0 ≤ (L0266Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0266Wq i).toQ := by fin_cases i <;> norm_num [L0266Wq, QR.toQ]
  exact h

theorem L0266Shape : L0266Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0266Hlo : ∀ i, ((L0266Lo i).toQ : ℝ) ≤ ((L0266Cq i).toQ : ℝ) := by
  intro i
  have h : (L0266Lo i).toQ ≤ (L0266Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0266Hhi : ∀ i, ((L0266Cq i).toQ : ℝ) ≤ ((L0266Hi i).toQ : ℝ) := by
  intro i
  have h : (L0266Cq i).toQ ≤ (L0266Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0266Hwlo : ∀ i, ((L0266Cq i).toQ : ℝ) - ((L0266Lo i).toQ : ℝ) ≤ ((L0266Wq i).toQ : ℝ) := by
  intro i
  have h : (L0266Cq i).toQ - (L0266Lo i).toQ ≤ (L0266Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0266Hwhi : ∀ i, ((L0266Hi i).toQ : ℝ) - ((L0266Cq i).toQ : ℝ) ≤ ((L0266Wq i).toQ : ℝ) := by
  intro i
  have h : (L0266Hi i).toQ - (L0266Cq i).toQ ≤ (L0266Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0266Ctx : NLCtx L0266Cert :=
  mkCtx L0266Cert L0266Hlo L0266Hhi L0266Hwlo L0266Hwhi

/-- **The packed terminal accepts `L0266`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0266Term : pCheckTerm L0266W L0266Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0266TermPos : ∀ x ∈ L0266Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0266Ctx) L0266W_le L0266W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0266Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0266Shape pshapes_len)
    L0266Shape hpos hfoldPS L0266Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0266Bank {x : Fin 6 → ℝ} (hx : x ∈ L0266Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0266TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0267 -/

def L0267Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0267Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0267Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0267Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0267Cert : NLICert6 := mkRad2Cert L0267Lo L0267Hi L0267Cq L0267Wq

def L0267W : Fin 6 → PInt := rad2W L0267Cert

theorem L0267W_le : ∀ i, (L0267Cert.wq i).toQ ≤ (L0267W i).toQ := rad2W_le _

theorem L0267W_nonneg : ∀ i, 0 ≤ (L0267Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0267Wq i).toQ := by fin_cases i <;> norm_num [L0267Wq, QR.toQ]
  exact h

theorem L0267Shape : L0267Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0267Hlo : ∀ i, ((L0267Lo i).toQ : ℝ) ≤ ((L0267Cq i).toQ : ℝ) := by
  intro i
  have h : (L0267Lo i).toQ ≤ (L0267Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0267Hhi : ∀ i, ((L0267Cq i).toQ : ℝ) ≤ ((L0267Hi i).toQ : ℝ) := by
  intro i
  have h : (L0267Cq i).toQ ≤ (L0267Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0267Hwlo : ∀ i, ((L0267Cq i).toQ : ℝ) - ((L0267Lo i).toQ : ℝ) ≤ ((L0267Wq i).toQ : ℝ) := by
  intro i
  have h : (L0267Cq i).toQ - (L0267Lo i).toQ ≤ (L0267Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0267Hwhi : ∀ i, ((L0267Hi i).toQ : ℝ) - ((L0267Cq i).toQ : ℝ) ≤ ((L0267Wq i).toQ : ℝ) := by
  intro i
  have h : (L0267Hi i).toQ - (L0267Cq i).toQ ≤ (L0267Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0267Ctx : NLCtx L0267Cert :=
  mkCtx L0267Cert L0267Hlo L0267Hhi L0267Hwlo L0267Hwhi

/-- **The packed terminal accepts `L0267`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0267Term : pCheckTerm L0267W L0267Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0267TermPos : ∀ x ∈ L0267Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0267Ctx) L0267W_le L0267W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0267Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0267Shape pshapes_len)
    L0267Shape hpos hfoldPS L0267Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0267Bank {x : Fin 6 → ℝ} (hx : x ∈ L0267Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0267TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0268 -/

def L0268Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0268Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0268Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0268Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0268Cert : NLICert6 := mkRad2Cert L0268Lo L0268Hi L0268Cq L0268Wq

def L0268W : Fin 6 → PInt := rad2W L0268Cert

theorem L0268W_le : ∀ i, (L0268Cert.wq i).toQ ≤ (L0268W i).toQ := rad2W_le _

theorem L0268W_nonneg : ∀ i, 0 ≤ (L0268Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0268Wq i).toQ := by fin_cases i <;> norm_num [L0268Wq, QR.toQ]
  exact h

theorem L0268Shape : L0268Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0268Hlo : ∀ i, ((L0268Lo i).toQ : ℝ) ≤ ((L0268Cq i).toQ : ℝ) := by
  intro i
  have h : (L0268Lo i).toQ ≤ (L0268Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0268Hhi : ∀ i, ((L0268Cq i).toQ : ℝ) ≤ ((L0268Hi i).toQ : ℝ) := by
  intro i
  have h : (L0268Cq i).toQ ≤ (L0268Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0268Hwlo : ∀ i, ((L0268Cq i).toQ : ℝ) - ((L0268Lo i).toQ : ℝ) ≤ ((L0268Wq i).toQ : ℝ) := by
  intro i
  have h : (L0268Cq i).toQ - (L0268Lo i).toQ ≤ (L0268Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0268Hwhi : ∀ i, ((L0268Hi i).toQ : ℝ) - ((L0268Cq i).toQ : ℝ) ≤ ((L0268Wq i).toQ : ℝ) := by
  intro i
  have h : (L0268Hi i).toQ - (L0268Cq i).toQ ≤ (L0268Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0268Ctx : NLCtx L0268Cert :=
  mkCtx L0268Cert L0268Hlo L0268Hhi L0268Hwlo L0268Hwhi

/-- **The packed terminal accepts `L0268`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0268Term : pCheckTerm L0268W L0268Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0268TermPos : ∀ x ∈ L0268Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0268Ctx) L0268W_le L0268W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0268Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0268Shape pshapes_len)
    L0268Shape hpos hfoldPS L0268Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0268Bank {x : Fin 6 → ℝ} (hx : x ∈ L0268Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0268TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0269 -/

def L0269Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0269Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0269Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(5412617 : Int), 1999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0269Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0269Cert : NLICert6 := mkRad2Cert L0269Lo L0269Hi L0269Cq L0269Wq

def L0269W : Fin 6 → PInt := rad2W L0269Cert

theorem L0269W_le : ∀ i, (L0269Cert.wq i).toQ ≤ (L0269W i).toQ := rad2W_le _

theorem L0269W_nonneg : ∀ i, 0 ≤ (L0269Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0269Wq i).toQ := by fin_cases i <;> norm_num [L0269Wq, QR.toQ]
  exact h

theorem L0269Shape : L0269Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0269Hlo : ∀ i, ((L0269Lo i).toQ : ℝ) ≤ ((L0269Cq i).toQ : ℝ) := by
  intro i
  have h : (L0269Lo i).toQ ≤ (L0269Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0269Hhi : ∀ i, ((L0269Cq i).toQ : ℝ) ≤ ((L0269Hi i).toQ : ℝ) := by
  intro i
  have h : (L0269Cq i).toQ ≤ (L0269Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0269Hwlo : ∀ i, ((L0269Cq i).toQ : ℝ) - ((L0269Lo i).toQ : ℝ) ≤ ((L0269Wq i).toQ : ℝ) := by
  intro i
  have h : (L0269Cq i).toQ - (L0269Lo i).toQ ≤ (L0269Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0269Hwhi : ∀ i, ((L0269Hi i).toQ : ℝ) - ((L0269Cq i).toQ : ℝ) ≤ ((L0269Wq i).toQ : ℝ) := by
  intro i
  have h : (L0269Hi i).toQ - (L0269Cq i).toQ ≤ (L0269Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0269Ctx : NLCtx L0269Cert :=
  mkCtx L0269Cert L0269Hlo L0269Hhi L0269Hwlo L0269Hwhi

/-- **The packed terminal accepts `L0269`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0269Term : pCheckTerm L0269W L0269Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0269TermPos : ∀ x ∈ L0269Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0269Ctx) L0269W_le L0269W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0269Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0269Shape pshapes_len)
    L0269Shape hpos hfoldPS L0269Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0269Bank {x : Fin 6 → ℝ} (hx : x ∈ L0269Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0269TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0270 -/

def L0270Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0270Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0270Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(27285119 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0270Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0270Cert : NLICert6 := mkRad2Cert L0270Lo L0270Hi L0270Cq L0270Wq

def L0270W : Fin 6 → PInt := rad2W L0270Cert

theorem L0270W_le : ∀ i, (L0270Cert.wq i).toQ ≤ (L0270W i).toQ := rad2W_le _

theorem L0270W_nonneg : ∀ i, 0 ≤ (L0270Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0270Wq i).toQ := by fin_cases i <;> norm_num [L0270Wq, QR.toQ]
  exact h

theorem L0270Shape : L0270Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0270Hlo : ∀ i, ((L0270Lo i).toQ : ℝ) ≤ ((L0270Cq i).toQ : ℝ) := by
  intro i
  have h : (L0270Lo i).toQ ≤ (L0270Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0270Hhi : ∀ i, ((L0270Cq i).toQ : ℝ) ≤ ((L0270Hi i).toQ : ℝ) := by
  intro i
  have h : (L0270Cq i).toQ ≤ (L0270Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0270Hwlo : ∀ i, ((L0270Cq i).toQ : ℝ) - ((L0270Lo i).toQ : ℝ) ≤ ((L0270Wq i).toQ : ℝ) := by
  intro i
  have h : (L0270Cq i).toQ - (L0270Lo i).toQ ≤ (L0270Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0270Hwhi : ∀ i, ((L0270Hi i).toQ : ℝ) - ((L0270Cq i).toQ : ℝ) ≤ ((L0270Wq i).toQ : ℝ) := by
  intro i
  have h : (L0270Hi i).toQ - (L0270Cq i).toQ ≤ (L0270Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0270Ctx : NLCtx L0270Cert :=
  mkCtx L0270Cert L0270Hlo L0270Hhi L0270Hwlo L0270Hwhi

/-- **The packed terminal accepts `L0270`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0270Term : pCheckTerm L0270W L0270Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0270TermPos : ∀ x ∈ L0270Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0270Ctx) L0270W_le L0270W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0270Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0270Shape pshapes_len)
    L0270Shape hpos hfoldPS L0270Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0270Bank {x : Fin 6 → ℝ} (hx : x ∈ L0270Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0270TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0271 -/

def L0271Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0271Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0271Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0271Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0271Cert : NLICert6 := mkRad2Cert L0271Lo L0271Hi L0271Cq L0271Wq

def L0271W : Fin 6 → PInt := rad2W L0271Cert

theorem L0271W_le : ∀ i, (L0271Cert.wq i).toQ ≤ (L0271W i).toQ := rad2W_le _

theorem L0271W_nonneg : ∀ i, 0 ≤ (L0271Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0271Wq i).toQ := by fin_cases i <;> norm_num [L0271Wq, QR.toQ]
  exact h

theorem L0271Shape : L0271Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0271Hlo : ∀ i, ((L0271Lo i).toQ : ℝ) ≤ ((L0271Cq i).toQ : ℝ) := by
  intro i
  have h : (L0271Lo i).toQ ≤ (L0271Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0271Hhi : ∀ i, ((L0271Cq i).toQ : ℝ) ≤ ((L0271Hi i).toQ : ℝ) := by
  intro i
  have h : (L0271Cq i).toQ ≤ (L0271Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0271Hwlo : ∀ i, ((L0271Cq i).toQ : ℝ) - ((L0271Lo i).toQ : ℝ) ≤ ((L0271Wq i).toQ : ℝ) := by
  intro i
  have h : (L0271Cq i).toQ - (L0271Lo i).toQ ≤ (L0271Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0271Hwhi : ∀ i, ((L0271Hi i).toQ : ℝ) - ((L0271Cq i).toQ : ℝ) ≤ ((L0271Wq i).toQ : ℝ) := by
  intro i
  have h : (L0271Hi i).toQ - (L0271Cq i).toQ ≤ (L0271Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0271Ctx : NLCtx L0271Cert :=
  mkCtx L0271Cert L0271Hlo L0271Hhi L0271Hwlo L0271Hwhi

/-- **The packed terminal accepts `L0271`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0271Term : pCheckTerm L0271W L0271Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0271TermPos : ∀ x ∈ L0271Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0271Ctx) L0271W_le L0271W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0271Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0271Shape pshapes_len)
    L0271Shape hpos hfoldPS L0271Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0271Bank {x : Fin 6 → ℝ} (hx : x ∈ L0271Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0271TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
