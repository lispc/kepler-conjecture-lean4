/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_187 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2992 -/

def L2992Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2992Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2992Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2992Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2992Cert : NLICert6 := mkRad2Cert L2992Lo L2992Hi L2992Cq L2992Wq

def L2992W : Fin 6 → PInt := rad2W L2992Cert

theorem L2992W_le : ∀ i, (L2992Cert.wq i).toQ ≤ (L2992W i).toQ := rad2W_le _

theorem L2992W_nonneg : ∀ i, 0 ≤ (L2992Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2992Wq i).toQ := by fin_cases i <;> norm_num [L2992Wq, QR.toQ]
  exact h

theorem L2992Shape : L2992Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2992Hlo : ∀ i, ((L2992Lo i).toQ : ℝ) ≤ ((L2992Cq i).toQ : ℝ) := by
  intro i
  have h : (L2992Lo i).toQ ≤ (L2992Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2992Hhi : ∀ i, ((L2992Cq i).toQ : ℝ) ≤ ((L2992Hi i).toQ : ℝ) := by
  intro i
  have h : (L2992Cq i).toQ ≤ (L2992Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2992Hwlo : ∀ i, ((L2992Cq i).toQ : ℝ) - ((L2992Lo i).toQ : ℝ) ≤ ((L2992Wq i).toQ : ℝ) := by
  intro i
  have h : (L2992Cq i).toQ - (L2992Lo i).toQ ≤ (L2992Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2992Hwhi : ∀ i, ((L2992Hi i).toQ : ℝ) - ((L2992Cq i).toQ : ℝ) ≤ ((L2992Wq i).toQ : ℝ) := by
  intro i
  have h : (L2992Hi i).toQ - (L2992Cq i).toQ ≤ (L2992Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2992Ctx : NLCtx L2992Cert :=
  mkCtx L2992Cert L2992Hlo L2992Hhi L2992Hwlo L2992Hwhi

/-- **The packed terminal accepts `L2992`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2992Term : pCheckTerm L2992W L2992Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2992TermPos : ∀ x ∈ L2992Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2992Ctx) L2992W_le L2992W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2992Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2992Shape pshapes_len)
    L2992Shape hpos hfoldPS L2992Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2992Bank {x : Fin 6 → ℝ} (hx : x ∈ L2992Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2992TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2993 -/

def L2993Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2993Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2993Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2993Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2993Cert : NLICert6 := mkRad2Cert L2993Lo L2993Hi L2993Cq L2993Wq

def L2993W : Fin 6 → PInt := rad2W L2993Cert

theorem L2993W_le : ∀ i, (L2993Cert.wq i).toQ ≤ (L2993W i).toQ := rad2W_le _

theorem L2993W_nonneg : ∀ i, 0 ≤ (L2993Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2993Wq i).toQ := by fin_cases i <;> norm_num [L2993Wq, QR.toQ]
  exact h

theorem L2993Shape : L2993Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2993Hlo : ∀ i, ((L2993Lo i).toQ : ℝ) ≤ ((L2993Cq i).toQ : ℝ) := by
  intro i
  have h : (L2993Lo i).toQ ≤ (L2993Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2993Hhi : ∀ i, ((L2993Cq i).toQ : ℝ) ≤ ((L2993Hi i).toQ : ℝ) := by
  intro i
  have h : (L2993Cq i).toQ ≤ (L2993Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2993Hwlo : ∀ i, ((L2993Cq i).toQ : ℝ) - ((L2993Lo i).toQ : ℝ) ≤ ((L2993Wq i).toQ : ℝ) := by
  intro i
  have h : (L2993Cq i).toQ - (L2993Lo i).toQ ≤ (L2993Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2993Hwhi : ∀ i, ((L2993Hi i).toQ : ℝ) - ((L2993Cq i).toQ : ℝ) ≤ ((L2993Wq i).toQ : ℝ) := by
  intro i
  have h : (L2993Hi i).toQ - (L2993Cq i).toQ ≤ (L2993Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2993Ctx : NLCtx L2993Cert :=
  mkCtx L2993Cert L2993Hlo L2993Hhi L2993Hwlo L2993Hwhi

/-- **The packed terminal accepts `L2993`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2993Term : pCheckTerm L2993W L2993Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2993TermPos : ∀ x ∈ L2993Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2993Ctx) L2993W_le L2993W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2993Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2993Shape pshapes_len)
    L2993Shape hpos hfoldPS L2993Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2993Bank {x : Fin 6 → ℝ} (hx : x ∈ L2993Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2993TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2994 -/

def L2994Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2994Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2994Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2994Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2994Cert : NLICert6 := mkRad2Cert L2994Lo L2994Hi L2994Cq L2994Wq

def L2994W : Fin 6 → PInt := rad2W L2994Cert

theorem L2994W_le : ∀ i, (L2994Cert.wq i).toQ ≤ (L2994W i).toQ := rad2W_le _

theorem L2994W_nonneg : ∀ i, 0 ≤ (L2994Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2994Wq i).toQ := by fin_cases i <;> norm_num [L2994Wq, QR.toQ]
  exact h

theorem L2994Shape : L2994Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2994Hlo : ∀ i, ((L2994Lo i).toQ : ℝ) ≤ ((L2994Cq i).toQ : ℝ) := by
  intro i
  have h : (L2994Lo i).toQ ≤ (L2994Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2994Hhi : ∀ i, ((L2994Cq i).toQ : ℝ) ≤ ((L2994Hi i).toQ : ℝ) := by
  intro i
  have h : (L2994Cq i).toQ ≤ (L2994Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2994Hwlo : ∀ i, ((L2994Cq i).toQ : ℝ) - ((L2994Lo i).toQ : ℝ) ≤ ((L2994Wq i).toQ : ℝ) := by
  intro i
  have h : (L2994Cq i).toQ - (L2994Lo i).toQ ≤ (L2994Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2994Hwhi : ∀ i, ((L2994Hi i).toQ : ℝ) - ((L2994Cq i).toQ : ℝ) ≤ ((L2994Wq i).toQ : ℝ) := by
  intro i
  have h : (L2994Hi i).toQ - (L2994Cq i).toQ ≤ (L2994Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2994Ctx : NLCtx L2994Cert :=
  mkCtx L2994Cert L2994Hlo L2994Hhi L2994Hwlo L2994Hwhi

/-- **The packed terminal accepts `L2994`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2994Term : pCheckTerm L2994W L2994Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2994TermPos : ∀ x ∈ L2994Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2994Ctx) L2994W_le L2994W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2994Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2994Shape pshapes_len)
    L2994Shape hpos hfoldPS L2994Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2994Bank {x : Fin 6 → ℝ} (hx : x ∈ L2994Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2994TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2995 -/

def L2995Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2995Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2995Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2995Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2995Cert : NLICert6 := mkRad2Cert L2995Lo L2995Hi L2995Cq L2995Wq

def L2995W : Fin 6 → PInt := rad2W L2995Cert

theorem L2995W_le : ∀ i, (L2995Cert.wq i).toQ ≤ (L2995W i).toQ := rad2W_le _

theorem L2995W_nonneg : ∀ i, 0 ≤ (L2995Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2995Wq i).toQ := by fin_cases i <;> norm_num [L2995Wq, QR.toQ]
  exact h

theorem L2995Shape : L2995Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2995Hlo : ∀ i, ((L2995Lo i).toQ : ℝ) ≤ ((L2995Cq i).toQ : ℝ) := by
  intro i
  have h : (L2995Lo i).toQ ≤ (L2995Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2995Hhi : ∀ i, ((L2995Cq i).toQ : ℝ) ≤ ((L2995Hi i).toQ : ℝ) := by
  intro i
  have h : (L2995Cq i).toQ ≤ (L2995Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2995Hwlo : ∀ i, ((L2995Cq i).toQ : ℝ) - ((L2995Lo i).toQ : ℝ) ≤ ((L2995Wq i).toQ : ℝ) := by
  intro i
  have h : (L2995Cq i).toQ - (L2995Lo i).toQ ≤ (L2995Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2995Hwhi : ∀ i, ((L2995Hi i).toQ : ℝ) - ((L2995Cq i).toQ : ℝ) ≤ ((L2995Wq i).toQ : ℝ) := by
  intro i
  have h : (L2995Hi i).toQ - (L2995Cq i).toQ ≤ (L2995Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2995Ctx : NLCtx L2995Cert :=
  mkCtx L2995Cert L2995Hlo L2995Hhi L2995Hwlo L2995Hwhi

/-- **The packed terminal accepts `L2995`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2995Term : pCheckTerm L2995W L2995Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2995TermPos : ∀ x ∈ L2995Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2995Ctx) L2995W_le L2995W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2995Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2995Shape pshapes_len)
    L2995Shape hpos hfoldPS L2995Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2995Bank {x : Fin 6 → ℝ} (hx : x ∈ L2995Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2995TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2996 -/

def L2996Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2996Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2996Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2996Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2996Cert : NLICert6 := mkRad2Cert L2996Lo L2996Hi L2996Cq L2996Wq

def L2996W : Fin 6 → PInt := rad2W L2996Cert

theorem L2996W_le : ∀ i, (L2996Cert.wq i).toQ ≤ (L2996W i).toQ := rad2W_le _

theorem L2996W_nonneg : ∀ i, 0 ≤ (L2996Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2996Wq i).toQ := by fin_cases i <;> norm_num [L2996Wq, QR.toQ]
  exact h

theorem L2996Shape : L2996Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2996Hlo : ∀ i, ((L2996Lo i).toQ : ℝ) ≤ ((L2996Cq i).toQ : ℝ) := by
  intro i
  have h : (L2996Lo i).toQ ≤ (L2996Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2996Hhi : ∀ i, ((L2996Cq i).toQ : ℝ) ≤ ((L2996Hi i).toQ : ℝ) := by
  intro i
  have h : (L2996Cq i).toQ ≤ (L2996Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2996Hwlo : ∀ i, ((L2996Cq i).toQ : ℝ) - ((L2996Lo i).toQ : ℝ) ≤ ((L2996Wq i).toQ : ℝ) := by
  intro i
  have h : (L2996Cq i).toQ - (L2996Lo i).toQ ≤ (L2996Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2996Hwhi : ∀ i, ((L2996Hi i).toQ : ℝ) - ((L2996Cq i).toQ : ℝ) ≤ ((L2996Wq i).toQ : ℝ) := by
  intro i
  have h : (L2996Hi i).toQ - (L2996Cq i).toQ ≤ (L2996Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2996Ctx : NLCtx L2996Cert :=
  mkCtx L2996Cert L2996Hlo L2996Hhi L2996Hwlo L2996Hwhi

/-- **The packed terminal accepts `L2996`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2996Term : pCheckTerm L2996W L2996Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2996TermPos : ∀ x ∈ L2996Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2996Ctx) L2996W_le L2996W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2996Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2996Shape pshapes_len)
    L2996Shape hpos hfoldPS L2996Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2996Bank {x : Fin 6 → ℝ} (hx : x ∈ L2996Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2996TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2997 -/

def L2997Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2997Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2997Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2997Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2997Cert : NLICert6 := mkRad2Cert L2997Lo L2997Hi L2997Cq L2997Wq

def L2997W : Fin 6 → PInt := rad2W L2997Cert

theorem L2997W_le : ∀ i, (L2997Cert.wq i).toQ ≤ (L2997W i).toQ := rad2W_le _

theorem L2997W_nonneg : ∀ i, 0 ≤ (L2997Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2997Wq i).toQ := by fin_cases i <;> norm_num [L2997Wq, QR.toQ]
  exact h

theorem L2997Shape : L2997Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2997Hlo : ∀ i, ((L2997Lo i).toQ : ℝ) ≤ ((L2997Cq i).toQ : ℝ) := by
  intro i
  have h : (L2997Lo i).toQ ≤ (L2997Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2997Hhi : ∀ i, ((L2997Cq i).toQ : ℝ) ≤ ((L2997Hi i).toQ : ℝ) := by
  intro i
  have h : (L2997Cq i).toQ ≤ (L2997Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2997Hwlo : ∀ i, ((L2997Cq i).toQ : ℝ) - ((L2997Lo i).toQ : ℝ) ≤ ((L2997Wq i).toQ : ℝ) := by
  intro i
  have h : (L2997Cq i).toQ - (L2997Lo i).toQ ≤ (L2997Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2997Hwhi : ∀ i, ((L2997Hi i).toQ : ℝ) - ((L2997Cq i).toQ : ℝ) ≤ ((L2997Wq i).toQ : ℝ) := by
  intro i
  have h : (L2997Hi i).toQ - (L2997Cq i).toQ ≤ (L2997Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2997Ctx : NLCtx L2997Cert :=
  mkCtx L2997Cert L2997Hlo L2997Hhi L2997Hwlo L2997Hwhi

/-- **The packed terminal accepts `L2997`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2997Term : pCheckTerm L2997W L2997Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2997TermPos : ∀ x ∈ L2997Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2997Ctx) L2997W_le L2997W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2997Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2997Shape pshapes_len)
    L2997Shape hpos hfoldPS L2997Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2997Bank {x : Fin 6 → ℝ} (hx : x ∈ L2997Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2997TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2998 -/

def L2998Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2998Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2998Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2998Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2998Cert : NLICert6 := mkRad2Cert L2998Lo L2998Hi L2998Cq L2998Wq

def L2998W : Fin 6 → PInt := rad2W L2998Cert

theorem L2998W_le : ∀ i, (L2998Cert.wq i).toQ ≤ (L2998W i).toQ := rad2W_le _

theorem L2998W_nonneg : ∀ i, 0 ≤ (L2998Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2998Wq i).toQ := by fin_cases i <;> norm_num [L2998Wq, QR.toQ]
  exact h

theorem L2998Shape : L2998Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2998Hlo : ∀ i, ((L2998Lo i).toQ : ℝ) ≤ ((L2998Cq i).toQ : ℝ) := by
  intro i
  have h : (L2998Lo i).toQ ≤ (L2998Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2998Hhi : ∀ i, ((L2998Cq i).toQ : ℝ) ≤ ((L2998Hi i).toQ : ℝ) := by
  intro i
  have h : (L2998Cq i).toQ ≤ (L2998Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2998Hwlo : ∀ i, ((L2998Cq i).toQ : ℝ) - ((L2998Lo i).toQ : ℝ) ≤ ((L2998Wq i).toQ : ℝ) := by
  intro i
  have h : (L2998Cq i).toQ - (L2998Lo i).toQ ≤ (L2998Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2998Hwhi : ∀ i, ((L2998Hi i).toQ : ℝ) - ((L2998Cq i).toQ : ℝ) ≤ ((L2998Wq i).toQ : ℝ) := by
  intro i
  have h : (L2998Hi i).toQ - (L2998Cq i).toQ ≤ (L2998Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2998Ctx : NLCtx L2998Cert :=
  mkCtx L2998Cert L2998Hlo L2998Hhi L2998Hwlo L2998Hwhi

/-- **The packed terminal accepts `L2998`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2998Term : pCheckTerm L2998W L2998Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2998TermPos : ∀ x ∈ L2998Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2998Ctx) L2998W_le L2998W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2998Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2998Shape pshapes_len)
    L2998Shape hpos hfoldPS L2998Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2998Bank {x : Fin 6 → ℝ} (hx : x ∈ L2998Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2998TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2999 -/

def L2999Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2999Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2999Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2999Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2999Cert : NLICert6 := mkRad2Cert L2999Lo L2999Hi L2999Cq L2999Wq

def L2999W : Fin 6 → PInt := rad2W L2999Cert

theorem L2999W_le : ∀ i, (L2999Cert.wq i).toQ ≤ (L2999W i).toQ := rad2W_le _

theorem L2999W_nonneg : ∀ i, 0 ≤ (L2999Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2999Wq i).toQ := by fin_cases i <;> norm_num [L2999Wq, QR.toQ]
  exact h

theorem L2999Shape : L2999Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2999Hlo : ∀ i, ((L2999Lo i).toQ : ℝ) ≤ ((L2999Cq i).toQ : ℝ) := by
  intro i
  have h : (L2999Lo i).toQ ≤ (L2999Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2999Hhi : ∀ i, ((L2999Cq i).toQ : ℝ) ≤ ((L2999Hi i).toQ : ℝ) := by
  intro i
  have h : (L2999Cq i).toQ ≤ (L2999Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2999Hwlo : ∀ i, ((L2999Cq i).toQ : ℝ) - ((L2999Lo i).toQ : ℝ) ≤ ((L2999Wq i).toQ : ℝ) := by
  intro i
  have h : (L2999Cq i).toQ - (L2999Lo i).toQ ≤ (L2999Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2999Hwhi : ∀ i, ((L2999Hi i).toQ : ℝ) - ((L2999Cq i).toQ : ℝ) ≤ ((L2999Wq i).toQ : ℝ) := by
  intro i
  have h : (L2999Hi i).toQ - (L2999Cq i).toQ ≤ (L2999Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2999Ctx : NLCtx L2999Cert :=
  mkCtx L2999Cert L2999Hlo L2999Hhi L2999Hwlo L2999Hwhi

/-- **The packed terminal accepts `L2999`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2999Term : pCheckTerm L2999W L2999Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2999TermPos : ∀ x ∈ L2999Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2999Ctx) L2999W_le L2999W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2999Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2999Shape pshapes_len)
    L2999Shape hpos hfoldPS L2999Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2999Bank {x : Fin 6 → ℝ} (hx : x ∈ L2999Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2999TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3000 -/

def L3000Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3000Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3000Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3000Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3000Cert : NLICert6 := mkRad2Cert L3000Lo L3000Hi L3000Cq L3000Wq

def L3000W : Fin 6 → PInt := rad2W L3000Cert

theorem L3000W_le : ∀ i, (L3000Cert.wq i).toQ ≤ (L3000W i).toQ := rad2W_le _

theorem L3000W_nonneg : ∀ i, 0 ≤ (L3000Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3000Wq i).toQ := by fin_cases i <;> norm_num [L3000Wq, QR.toQ]
  exact h

theorem L3000Shape : L3000Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3000Hlo : ∀ i, ((L3000Lo i).toQ : ℝ) ≤ ((L3000Cq i).toQ : ℝ) := by
  intro i
  have h : (L3000Lo i).toQ ≤ (L3000Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3000Hhi : ∀ i, ((L3000Cq i).toQ : ℝ) ≤ ((L3000Hi i).toQ : ℝ) := by
  intro i
  have h : (L3000Cq i).toQ ≤ (L3000Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3000Hwlo : ∀ i, ((L3000Cq i).toQ : ℝ) - ((L3000Lo i).toQ : ℝ) ≤ ((L3000Wq i).toQ : ℝ) := by
  intro i
  have h : (L3000Cq i).toQ - (L3000Lo i).toQ ≤ (L3000Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3000Hwhi : ∀ i, ((L3000Hi i).toQ : ℝ) - ((L3000Cq i).toQ : ℝ) ≤ ((L3000Wq i).toQ : ℝ) := by
  intro i
  have h : (L3000Hi i).toQ - (L3000Cq i).toQ ≤ (L3000Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3000Ctx : NLCtx L3000Cert :=
  mkCtx L3000Cert L3000Hlo L3000Hhi L3000Hwlo L3000Hwhi

/-- **The packed terminal accepts `L3000`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3000Term : pCheckTerm L3000W L3000Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3000TermPos : ∀ x ∈ L3000Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3000Ctx) L3000W_le L3000W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3000Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3000Shape pshapes_len)
    L3000Shape hpos hfoldPS L3000Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3000Bank {x : Fin 6 → ℝ} (hx : x ∈ L3000Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3000TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3001 -/

def L3001Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3001Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3001Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3001Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3001Cert : NLICert6 := mkRad2Cert L3001Lo L3001Hi L3001Cq L3001Wq

def L3001W : Fin 6 → PInt := rad2W L3001Cert

theorem L3001W_le : ∀ i, (L3001Cert.wq i).toQ ≤ (L3001W i).toQ := rad2W_le _

theorem L3001W_nonneg : ∀ i, 0 ≤ (L3001Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3001Wq i).toQ := by fin_cases i <;> norm_num [L3001Wq, QR.toQ]
  exact h

theorem L3001Shape : L3001Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3001Hlo : ∀ i, ((L3001Lo i).toQ : ℝ) ≤ ((L3001Cq i).toQ : ℝ) := by
  intro i
  have h : (L3001Lo i).toQ ≤ (L3001Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3001Hhi : ∀ i, ((L3001Cq i).toQ : ℝ) ≤ ((L3001Hi i).toQ : ℝ) := by
  intro i
  have h : (L3001Cq i).toQ ≤ (L3001Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3001Hwlo : ∀ i, ((L3001Cq i).toQ : ℝ) - ((L3001Lo i).toQ : ℝ) ≤ ((L3001Wq i).toQ : ℝ) := by
  intro i
  have h : (L3001Cq i).toQ - (L3001Lo i).toQ ≤ (L3001Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3001Hwhi : ∀ i, ((L3001Hi i).toQ : ℝ) - ((L3001Cq i).toQ : ℝ) ≤ ((L3001Wq i).toQ : ℝ) := by
  intro i
  have h : (L3001Hi i).toQ - (L3001Cq i).toQ ≤ (L3001Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3001Ctx : NLCtx L3001Cert :=
  mkCtx L3001Cert L3001Hlo L3001Hhi L3001Hwlo L3001Hwhi

/-- **The packed terminal accepts `L3001`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3001Term : pCheckTerm L3001W L3001Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3001TermPos : ∀ x ∈ L3001Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3001Ctx) L3001W_le L3001W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3001Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3001Shape pshapes_len)
    L3001Shape hpos hfoldPS L3001Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3001Bank {x : Fin 6 → ℝ} (hx : x ∈ L3001Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3001TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3002 -/

def L3002Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3002Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3002Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3002Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3002Cert : NLICert6 := mkRad2Cert L3002Lo L3002Hi L3002Cq L3002Wq

def L3002W : Fin 6 → PInt := rad2W L3002Cert

theorem L3002W_le : ∀ i, (L3002Cert.wq i).toQ ≤ (L3002W i).toQ := rad2W_le _

theorem L3002W_nonneg : ∀ i, 0 ≤ (L3002Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3002Wq i).toQ := by fin_cases i <;> norm_num [L3002Wq, QR.toQ]
  exact h

theorem L3002Shape : L3002Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3002Hlo : ∀ i, ((L3002Lo i).toQ : ℝ) ≤ ((L3002Cq i).toQ : ℝ) := by
  intro i
  have h : (L3002Lo i).toQ ≤ (L3002Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3002Hhi : ∀ i, ((L3002Cq i).toQ : ℝ) ≤ ((L3002Hi i).toQ : ℝ) := by
  intro i
  have h : (L3002Cq i).toQ ≤ (L3002Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3002Hwlo : ∀ i, ((L3002Cq i).toQ : ℝ) - ((L3002Lo i).toQ : ℝ) ≤ ((L3002Wq i).toQ : ℝ) := by
  intro i
  have h : (L3002Cq i).toQ - (L3002Lo i).toQ ≤ (L3002Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3002Hwhi : ∀ i, ((L3002Hi i).toQ : ℝ) - ((L3002Cq i).toQ : ℝ) ≤ ((L3002Wq i).toQ : ℝ) := by
  intro i
  have h : (L3002Hi i).toQ - (L3002Cq i).toQ ≤ (L3002Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3002Ctx : NLCtx L3002Cert :=
  mkCtx L3002Cert L3002Hlo L3002Hhi L3002Hwlo L3002Hwhi

/-- **The packed terminal accepts `L3002`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3002Term : pCheckTerm L3002W L3002Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3002TermPos : ∀ x ∈ L3002Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3002Ctx) L3002W_le L3002W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3002Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3002Shape pshapes_len)
    L3002Shape hpos hfoldPS L3002Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3002Bank {x : Fin 6 → ℝ} (hx : x ∈ L3002Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3002TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3003 -/

def L3003Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3003Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3003Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3003Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3003Cert : NLICert6 := mkRad2Cert L3003Lo L3003Hi L3003Cq L3003Wq

def L3003W : Fin 6 → PInt := rad2W L3003Cert

theorem L3003W_le : ∀ i, (L3003Cert.wq i).toQ ≤ (L3003W i).toQ := rad2W_le _

theorem L3003W_nonneg : ∀ i, 0 ≤ (L3003Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3003Wq i).toQ := by fin_cases i <;> norm_num [L3003Wq, QR.toQ]
  exact h

theorem L3003Shape : L3003Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3003Hlo : ∀ i, ((L3003Lo i).toQ : ℝ) ≤ ((L3003Cq i).toQ : ℝ) := by
  intro i
  have h : (L3003Lo i).toQ ≤ (L3003Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3003Hhi : ∀ i, ((L3003Cq i).toQ : ℝ) ≤ ((L3003Hi i).toQ : ℝ) := by
  intro i
  have h : (L3003Cq i).toQ ≤ (L3003Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3003Hwlo : ∀ i, ((L3003Cq i).toQ : ℝ) - ((L3003Lo i).toQ : ℝ) ≤ ((L3003Wq i).toQ : ℝ) := by
  intro i
  have h : (L3003Cq i).toQ - (L3003Lo i).toQ ≤ (L3003Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3003Hwhi : ∀ i, ((L3003Hi i).toQ : ℝ) - ((L3003Cq i).toQ : ℝ) ≤ ((L3003Wq i).toQ : ℝ) := by
  intro i
  have h : (L3003Hi i).toQ - (L3003Cq i).toQ ≤ (L3003Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3003Ctx : NLCtx L3003Cert :=
  mkCtx L3003Cert L3003Hlo L3003Hhi L3003Hwlo L3003Hwhi

/-- **The packed terminal accepts `L3003`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3003Term : pCheckTerm L3003W L3003Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3003TermPos : ∀ x ∈ L3003Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3003Ctx) L3003W_le L3003W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3003Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3003Shape pshapes_len)
    L3003Shape hpos hfoldPS L3003Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3003Bank {x : Fin 6 → ℝ} (hx : x ∈ L3003Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3003TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3004 -/

def L3004Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3004Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3004Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3004Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3004Cert : NLICert6 := mkRad2Cert L3004Lo L3004Hi L3004Cq L3004Wq

def L3004W : Fin 6 → PInt := rad2W L3004Cert

theorem L3004W_le : ∀ i, (L3004Cert.wq i).toQ ≤ (L3004W i).toQ := rad2W_le _

theorem L3004W_nonneg : ∀ i, 0 ≤ (L3004Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3004Wq i).toQ := by fin_cases i <;> norm_num [L3004Wq, QR.toQ]
  exact h

theorem L3004Shape : L3004Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3004Hlo : ∀ i, ((L3004Lo i).toQ : ℝ) ≤ ((L3004Cq i).toQ : ℝ) := by
  intro i
  have h : (L3004Lo i).toQ ≤ (L3004Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3004Hhi : ∀ i, ((L3004Cq i).toQ : ℝ) ≤ ((L3004Hi i).toQ : ℝ) := by
  intro i
  have h : (L3004Cq i).toQ ≤ (L3004Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3004Hwlo : ∀ i, ((L3004Cq i).toQ : ℝ) - ((L3004Lo i).toQ : ℝ) ≤ ((L3004Wq i).toQ : ℝ) := by
  intro i
  have h : (L3004Cq i).toQ - (L3004Lo i).toQ ≤ (L3004Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3004Hwhi : ∀ i, ((L3004Hi i).toQ : ℝ) - ((L3004Cq i).toQ : ℝ) ≤ ((L3004Wq i).toQ : ℝ) := by
  intro i
  have h : (L3004Hi i).toQ - (L3004Cq i).toQ ≤ (L3004Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3004Ctx : NLCtx L3004Cert :=
  mkCtx L3004Cert L3004Hlo L3004Hhi L3004Hwlo L3004Hwhi

/-- **The packed terminal accepts `L3004`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3004Term : pCheckTerm L3004W L3004Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3004TermPos : ∀ x ∈ L3004Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3004Ctx) L3004W_le L3004W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3004Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3004Shape pshapes_len)
    L3004Shape hpos hfoldPS L3004Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3004Bank {x : Fin 6 → ℝ} (hx : x ∈ L3004Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3004TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3005 -/

def L3005Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3005Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3005Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3005Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3005Cert : NLICert6 := mkRad2Cert L3005Lo L3005Hi L3005Cq L3005Wq

def L3005W : Fin 6 → PInt := rad2W L3005Cert

theorem L3005W_le : ∀ i, (L3005Cert.wq i).toQ ≤ (L3005W i).toQ := rad2W_le _

theorem L3005W_nonneg : ∀ i, 0 ≤ (L3005Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3005Wq i).toQ := by fin_cases i <;> norm_num [L3005Wq, QR.toQ]
  exact h

theorem L3005Shape : L3005Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3005Hlo : ∀ i, ((L3005Lo i).toQ : ℝ) ≤ ((L3005Cq i).toQ : ℝ) := by
  intro i
  have h : (L3005Lo i).toQ ≤ (L3005Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3005Hhi : ∀ i, ((L3005Cq i).toQ : ℝ) ≤ ((L3005Hi i).toQ : ℝ) := by
  intro i
  have h : (L3005Cq i).toQ ≤ (L3005Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3005Hwlo : ∀ i, ((L3005Cq i).toQ : ℝ) - ((L3005Lo i).toQ : ℝ) ≤ ((L3005Wq i).toQ : ℝ) := by
  intro i
  have h : (L3005Cq i).toQ - (L3005Lo i).toQ ≤ (L3005Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3005Hwhi : ∀ i, ((L3005Hi i).toQ : ℝ) - ((L3005Cq i).toQ : ℝ) ≤ ((L3005Wq i).toQ : ℝ) := by
  intro i
  have h : (L3005Hi i).toQ - (L3005Cq i).toQ ≤ (L3005Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3005Ctx : NLCtx L3005Cert :=
  mkCtx L3005Cert L3005Hlo L3005Hhi L3005Hwlo L3005Hwhi

/-- **The packed terminal accepts `L3005`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3005Term : pCheckTerm L3005W L3005Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3005TermPos : ∀ x ∈ L3005Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3005Ctx) L3005W_le L3005W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3005Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3005Shape pshapes_len)
    L3005Shape hpos hfoldPS L3005Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3005Bank {x : Fin 6 → ℝ} (hx : x ∈ L3005Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3005TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3006 -/

def L3006Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3006Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3006Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3006Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3006Cert : NLICert6 := mkRad2Cert L3006Lo L3006Hi L3006Cq L3006Wq

def L3006W : Fin 6 → PInt := rad2W L3006Cert

theorem L3006W_le : ∀ i, (L3006Cert.wq i).toQ ≤ (L3006W i).toQ := rad2W_le _

theorem L3006W_nonneg : ∀ i, 0 ≤ (L3006Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3006Wq i).toQ := by fin_cases i <;> norm_num [L3006Wq, QR.toQ]
  exact h

theorem L3006Shape : L3006Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3006Hlo : ∀ i, ((L3006Lo i).toQ : ℝ) ≤ ((L3006Cq i).toQ : ℝ) := by
  intro i
  have h : (L3006Lo i).toQ ≤ (L3006Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3006Hhi : ∀ i, ((L3006Cq i).toQ : ℝ) ≤ ((L3006Hi i).toQ : ℝ) := by
  intro i
  have h : (L3006Cq i).toQ ≤ (L3006Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3006Hwlo : ∀ i, ((L3006Cq i).toQ : ℝ) - ((L3006Lo i).toQ : ℝ) ≤ ((L3006Wq i).toQ : ℝ) := by
  intro i
  have h : (L3006Cq i).toQ - (L3006Lo i).toQ ≤ (L3006Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3006Hwhi : ∀ i, ((L3006Hi i).toQ : ℝ) - ((L3006Cq i).toQ : ℝ) ≤ ((L3006Wq i).toQ : ℝ) := by
  intro i
  have h : (L3006Hi i).toQ - (L3006Cq i).toQ ≤ (L3006Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3006Ctx : NLCtx L3006Cert :=
  mkCtx L3006Cert L3006Hlo L3006Hhi L3006Hwlo L3006Hwhi

/-- **The packed terminal accepts `L3006`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3006Term : pCheckTerm L3006W L3006Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3006TermPos : ∀ x ∈ L3006Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3006Ctx) L3006W_le L3006W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3006Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3006Shape pshapes_len)
    L3006Shape hpos hfoldPS L3006Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3006Bank {x : Fin 6 → ℝ} (hx : x ∈ L3006Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3006TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3007 -/

def L3007Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3007Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3007Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3007Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3007Cert : NLICert6 := mkRad2Cert L3007Lo L3007Hi L3007Cq L3007Wq

def L3007W : Fin 6 → PInt := rad2W L3007Cert

theorem L3007W_le : ∀ i, (L3007Cert.wq i).toQ ≤ (L3007W i).toQ := rad2W_le _

theorem L3007W_nonneg : ∀ i, 0 ≤ (L3007Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3007Wq i).toQ := by fin_cases i <;> norm_num [L3007Wq, QR.toQ]
  exact h

theorem L3007Shape : L3007Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3007Hlo : ∀ i, ((L3007Lo i).toQ : ℝ) ≤ ((L3007Cq i).toQ : ℝ) := by
  intro i
  have h : (L3007Lo i).toQ ≤ (L3007Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3007Hhi : ∀ i, ((L3007Cq i).toQ : ℝ) ≤ ((L3007Hi i).toQ : ℝ) := by
  intro i
  have h : (L3007Cq i).toQ ≤ (L3007Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3007Hwlo : ∀ i, ((L3007Cq i).toQ : ℝ) - ((L3007Lo i).toQ : ℝ) ≤ ((L3007Wq i).toQ : ℝ) := by
  intro i
  have h : (L3007Cq i).toQ - (L3007Lo i).toQ ≤ (L3007Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3007Hwhi : ∀ i, ((L3007Hi i).toQ : ℝ) - ((L3007Cq i).toQ : ℝ) ≤ ((L3007Wq i).toQ : ℝ) := by
  intro i
  have h : (L3007Hi i).toQ - (L3007Cq i).toQ ≤ (L3007Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3007Ctx : NLCtx L3007Cert :=
  mkCtx L3007Cert L3007Hlo L3007Hhi L3007Hwlo L3007Hwhi

/-- **The packed terminal accepts `L3007`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3007Term : pCheckTerm L3007W L3007Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3007TermPos : ∀ x ∈ L3007Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3007Ctx) L3007W_le L3007W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3007Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3007Shape pshapes_len)
    L3007Shape hpos hfoldPS L3007Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3007Bank {x : Fin 6 → ℝ} (hx : x ∈ L3007Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3007TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
