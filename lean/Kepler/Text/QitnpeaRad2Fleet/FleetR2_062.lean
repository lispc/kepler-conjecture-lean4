/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_062 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0992 -/

def L0992Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0992Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0992Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L0992Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0992Cert : NLICert6 := mkRad2Cert L0992Lo L0992Hi L0992Cq L0992Wq

def L0992W : Fin 6 → PInt := rad2W L0992Cert

theorem L0992W_le : ∀ i, (L0992Cert.wq i).toQ ≤ (L0992W i).toQ := rad2W_le _

theorem L0992W_nonneg : ∀ i, 0 ≤ (L0992Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0992Wq i).toQ := by fin_cases i <;> norm_num [L0992Wq, QR.toQ]
  exact h

theorem L0992Shape : L0992Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0992Hlo : ∀ i, ((L0992Lo i).toQ : ℝ) ≤ ((L0992Cq i).toQ : ℝ) := by
  intro i
  have h : (L0992Lo i).toQ ≤ (L0992Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0992Hhi : ∀ i, ((L0992Cq i).toQ : ℝ) ≤ ((L0992Hi i).toQ : ℝ) := by
  intro i
  have h : (L0992Cq i).toQ ≤ (L0992Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0992Hwlo : ∀ i, ((L0992Cq i).toQ : ℝ) - ((L0992Lo i).toQ : ℝ) ≤ ((L0992Wq i).toQ : ℝ) := by
  intro i
  have h : (L0992Cq i).toQ - (L0992Lo i).toQ ≤ (L0992Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0992Hwhi : ∀ i, ((L0992Hi i).toQ : ℝ) - ((L0992Cq i).toQ : ℝ) ≤ ((L0992Wq i).toQ : ℝ) := by
  intro i
  have h : (L0992Hi i).toQ - (L0992Cq i).toQ ≤ (L0992Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0992Ctx : NLCtx L0992Cert :=
  mkCtx L0992Cert L0992Hlo L0992Hhi L0992Hwlo L0992Hwhi

/-- **The packed terminal accepts `L0992`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0992Term : pCheckTerm L0992W L0992Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0992TermPos : ∀ x ∈ L0992Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0992Ctx) L0992W_le L0992W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0992Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0992Shape pshapes_len)
    L0992Shape hpos hfoldPS L0992Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0992Bank {x : Fin 6 → ℝ} (hx : x ∈ L0992Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0992TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0993 -/

def L0993Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0993Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0993Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L0993Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0993Cert : NLICert6 := mkRad2Cert L0993Lo L0993Hi L0993Cq L0993Wq

def L0993W : Fin 6 → PInt := rad2W L0993Cert

theorem L0993W_le : ∀ i, (L0993Cert.wq i).toQ ≤ (L0993W i).toQ := rad2W_le _

theorem L0993W_nonneg : ∀ i, 0 ≤ (L0993Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0993Wq i).toQ := by fin_cases i <;> norm_num [L0993Wq, QR.toQ]
  exact h

theorem L0993Shape : L0993Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0993Hlo : ∀ i, ((L0993Lo i).toQ : ℝ) ≤ ((L0993Cq i).toQ : ℝ) := by
  intro i
  have h : (L0993Lo i).toQ ≤ (L0993Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0993Hhi : ∀ i, ((L0993Cq i).toQ : ℝ) ≤ ((L0993Hi i).toQ : ℝ) := by
  intro i
  have h : (L0993Cq i).toQ ≤ (L0993Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0993Hwlo : ∀ i, ((L0993Cq i).toQ : ℝ) - ((L0993Lo i).toQ : ℝ) ≤ ((L0993Wq i).toQ : ℝ) := by
  intro i
  have h : (L0993Cq i).toQ - (L0993Lo i).toQ ≤ (L0993Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0993Hwhi : ∀ i, ((L0993Hi i).toQ : ℝ) - ((L0993Cq i).toQ : ℝ) ≤ ((L0993Wq i).toQ : ℝ) := by
  intro i
  have h : (L0993Hi i).toQ - (L0993Cq i).toQ ≤ (L0993Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0993Ctx : NLCtx L0993Cert :=
  mkCtx L0993Cert L0993Hlo L0993Hhi L0993Hwlo L0993Hwhi

/-- **The packed terminal accepts `L0993`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0993Term : pCheckTerm L0993W L0993Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0993TermPos : ∀ x ∈ L0993Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0993Ctx) L0993W_le L0993W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0993Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0993Shape pshapes_len)
    L0993Shape hpos hfoldPS L0993Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0993Bank {x : Fin 6 → ℝ} (hx : x ∈ L0993Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0993TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0994 -/

def L0994Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0994Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0994Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0994Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0994Cert : NLICert6 := mkRad2Cert L0994Lo L0994Hi L0994Cq L0994Wq

def L0994W : Fin 6 → PInt := rad2W L0994Cert

theorem L0994W_le : ∀ i, (L0994Cert.wq i).toQ ≤ (L0994W i).toQ := rad2W_le _

theorem L0994W_nonneg : ∀ i, 0 ≤ (L0994Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0994Wq i).toQ := by fin_cases i <;> norm_num [L0994Wq, QR.toQ]
  exact h

theorem L0994Shape : L0994Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0994Hlo : ∀ i, ((L0994Lo i).toQ : ℝ) ≤ ((L0994Cq i).toQ : ℝ) := by
  intro i
  have h : (L0994Lo i).toQ ≤ (L0994Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0994Hhi : ∀ i, ((L0994Cq i).toQ : ℝ) ≤ ((L0994Hi i).toQ : ℝ) := by
  intro i
  have h : (L0994Cq i).toQ ≤ (L0994Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0994Hwlo : ∀ i, ((L0994Cq i).toQ : ℝ) - ((L0994Lo i).toQ : ℝ) ≤ ((L0994Wq i).toQ : ℝ) := by
  intro i
  have h : (L0994Cq i).toQ - (L0994Lo i).toQ ≤ (L0994Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0994Hwhi : ∀ i, ((L0994Hi i).toQ : ℝ) - ((L0994Cq i).toQ : ℝ) ≤ ((L0994Wq i).toQ : ℝ) := by
  intro i
  have h : (L0994Hi i).toQ - (L0994Cq i).toQ ≤ (L0994Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0994Ctx : NLCtx L0994Cert :=
  mkCtx L0994Cert L0994Hlo L0994Hhi L0994Hwlo L0994Hwhi

/-- **The packed terminal accepts `L0994`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0994Term : pCheckTerm L0994W L0994Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0994TermPos : ∀ x ∈ L0994Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0994Ctx) L0994W_le L0994W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0994Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0994Shape pshapes_len)
    L0994Shape hpos hfoldPS L0994Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0994Bank {x : Fin 6 → ℝ} (hx : x ∈ L0994Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0994TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0995 -/

def L0995Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0995Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0995Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0995Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0995Cert : NLICert6 := mkRad2Cert L0995Lo L0995Hi L0995Cq L0995Wq

def L0995W : Fin 6 → PInt := rad2W L0995Cert

theorem L0995W_le : ∀ i, (L0995Cert.wq i).toQ ≤ (L0995W i).toQ := rad2W_le _

theorem L0995W_nonneg : ∀ i, 0 ≤ (L0995Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0995Wq i).toQ := by fin_cases i <;> norm_num [L0995Wq, QR.toQ]
  exact h

theorem L0995Shape : L0995Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0995Hlo : ∀ i, ((L0995Lo i).toQ : ℝ) ≤ ((L0995Cq i).toQ : ℝ) := by
  intro i
  have h : (L0995Lo i).toQ ≤ (L0995Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0995Hhi : ∀ i, ((L0995Cq i).toQ : ℝ) ≤ ((L0995Hi i).toQ : ℝ) := by
  intro i
  have h : (L0995Cq i).toQ ≤ (L0995Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0995Hwlo : ∀ i, ((L0995Cq i).toQ : ℝ) - ((L0995Lo i).toQ : ℝ) ≤ ((L0995Wq i).toQ : ℝ) := by
  intro i
  have h : (L0995Cq i).toQ - (L0995Lo i).toQ ≤ (L0995Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0995Hwhi : ∀ i, ((L0995Hi i).toQ : ℝ) - ((L0995Cq i).toQ : ℝ) ≤ ((L0995Wq i).toQ : ℝ) := by
  intro i
  have h : (L0995Hi i).toQ - (L0995Cq i).toQ ≤ (L0995Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0995Ctx : NLCtx L0995Cert :=
  mkCtx L0995Cert L0995Hlo L0995Hhi L0995Hwlo L0995Hwhi

/-- **The packed terminal accepts `L0995`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0995Term : pCheckTerm L0995W L0995Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0995TermPos : ∀ x ∈ L0995Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0995Ctx) L0995W_le L0995W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0995Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0995Shape pshapes_len)
    L0995Shape hpos hfoldPS L0995Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0995Bank {x : Fin 6 → ℝ} (hx : x ∈ L0995Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0995TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0996 -/

def L0996Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0996Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0996Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0996Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0996Cert : NLICert6 := mkRad2Cert L0996Lo L0996Hi L0996Cq L0996Wq

def L0996W : Fin 6 → PInt := rad2W L0996Cert

theorem L0996W_le : ∀ i, (L0996Cert.wq i).toQ ≤ (L0996W i).toQ := rad2W_le _

theorem L0996W_nonneg : ∀ i, 0 ≤ (L0996Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0996Wq i).toQ := by fin_cases i <;> norm_num [L0996Wq, QR.toQ]
  exact h

theorem L0996Shape : L0996Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0996Hlo : ∀ i, ((L0996Lo i).toQ : ℝ) ≤ ((L0996Cq i).toQ : ℝ) := by
  intro i
  have h : (L0996Lo i).toQ ≤ (L0996Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0996Hhi : ∀ i, ((L0996Cq i).toQ : ℝ) ≤ ((L0996Hi i).toQ : ℝ) := by
  intro i
  have h : (L0996Cq i).toQ ≤ (L0996Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0996Hwlo : ∀ i, ((L0996Cq i).toQ : ℝ) - ((L0996Lo i).toQ : ℝ) ≤ ((L0996Wq i).toQ : ℝ) := by
  intro i
  have h : (L0996Cq i).toQ - (L0996Lo i).toQ ≤ (L0996Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0996Hwhi : ∀ i, ((L0996Hi i).toQ : ℝ) - ((L0996Cq i).toQ : ℝ) ≤ ((L0996Wq i).toQ : ℝ) := by
  intro i
  have h : (L0996Hi i).toQ - (L0996Cq i).toQ ≤ (L0996Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0996Ctx : NLCtx L0996Cert :=
  mkCtx L0996Cert L0996Hlo L0996Hhi L0996Hwlo L0996Hwhi

/-- **The packed terminal accepts `L0996`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0996Term : pCheckTerm L0996W L0996Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0996TermPos : ∀ x ∈ L0996Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0996Ctx) L0996W_le L0996W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0996Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0996Shape pshapes_len)
    L0996Shape hpos hfoldPS L0996Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0996Bank {x : Fin 6 → ℝ} (hx : x ∈ L0996Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0996TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0997 -/

def L0997Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0997Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0997Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L0997Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0997Cert : NLICert6 := mkRad2Cert L0997Lo L0997Hi L0997Cq L0997Wq

def L0997W : Fin 6 → PInt := rad2W L0997Cert

theorem L0997W_le : ∀ i, (L0997Cert.wq i).toQ ≤ (L0997W i).toQ := rad2W_le _

theorem L0997W_nonneg : ∀ i, 0 ≤ (L0997Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0997Wq i).toQ := by fin_cases i <;> norm_num [L0997Wq, QR.toQ]
  exact h

theorem L0997Shape : L0997Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0997Hlo : ∀ i, ((L0997Lo i).toQ : ℝ) ≤ ((L0997Cq i).toQ : ℝ) := by
  intro i
  have h : (L0997Lo i).toQ ≤ (L0997Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0997Hhi : ∀ i, ((L0997Cq i).toQ : ℝ) ≤ ((L0997Hi i).toQ : ℝ) := by
  intro i
  have h : (L0997Cq i).toQ ≤ (L0997Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0997Hwlo : ∀ i, ((L0997Cq i).toQ : ℝ) - ((L0997Lo i).toQ : ℝ) ≤ ((L0997Wq i).toQ : ℝ) := by
  intro i
  have h : (L0997Cq i).toQ - (L0997Lo i).toQ ≤ (L0997Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0997Hwhi : ∀ i, ((L0997Hi i).toQ : ℝ) - ((L0997Cq i).toQ : ℝ) ≤ ((L0997Wq i).toQ : ℝ) := by
  intro i
  have h : (L0997Hi i).toQ - (L0997Cq i).toQ ≤ (L0997Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0997Ctx : NLCtx L0997Cert :=
  mkCtx L0997Cert L0997Hlo L0997Hhi L0997Hwlo L0997Hwhi

/-- **The packed terminal accepts `L0997`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0997Term : pCheckTerm L0997W L0997Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0997TermPos : ∀ x ∈ L0997Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0997Ctx) L0997W_le L0997W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0997Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0997Shape pshapes_len)
    L0997Shape hpos hfoldPS L0997Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0997Bank {x : Fin 6 → ℝ} (hx : x ∈ L0997Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0997TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0998 -/

def L0998Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0998Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0998Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L0998Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0998Cert : NLICert6 := mkRad2Cert L0998Lo L0998Hi L0998Cq L0998Wq

def L0998W : Fin 6 → PInt := rad2W L0998Cert

theorem L0998W_le : ∀ i, (L0998Cert.wq i).toQ ≤ (L0998W i).toQ := rad2W_le _

theorem L0998W_nonneg : ∀ i, 0 ≤ (L0998Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0998Wq i).toQ := by fin_cases i <;> norm_num [L0998Wq, QR.toQ]
  exact h

theorem L0998Shape : L0998Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0998Hlo : ∀ i, ((L0998Lo i).toQ : ℝ) ≤ ((L0998Cq i).toQ : ℝ) := by
  intro i
  have h : (L0998Lo i).toQ ≤ (L0998Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0998Hhi : ∀ i, ((L0998Cq i).toQ : ℝ) ≤ ((L0998Hi i).toQ : ℝ) := by
  intro i
  have h : (L0998Cq i).toQ ≤ (L0998Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0998Hwlo : ∀ i, ((L0998Cq i).toQ : ℝ) - ((L0998Lo i).toQ : ℝ) ≤ ((L0998Wq i).toQ : ℝ) := by
  intro i
  have h : (L0998Cq i).toQ - (L0998Lo i).toQ ≤ (L0998Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0998Hwhi : ∀ i, ((L0998Hi i).toQ : ℝ) - ((L0998Cq i).toQ : ℝ) ≤ ((L0998Wq i).toQ : ℝ) := by
  intro i
  have h : (L0998Hi i).toQ - (L0998Cq i).toQ ≤ (L0998Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0998Ctx : NLCtx L0998Cert :=
  mkCtx L0998Cert L0998Hlo L0998Hhi L0998Hwlo L0998Hwhi

/-- **The packed terminal accepts `L0998`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0998Term : pCheckTerm L0998W L0998Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0998TermPos : ∀ x ∈ L0998Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0998Ctx) L0998W_le L0998W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0998Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0998Shape pshapes_len)
    L0998Shape hpos hfoldPS L0998Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0998Bank {x : Fin 6 → ℝ} (hx : x ∈ L0998Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0998TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0999 -/

def L0999Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0999Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0999Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0999Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0999Cert : NLICert6 := mkRad2Cert L0999Lo L0999Hi L0999Cq L0999Wq

def L0999W : Fin 6 → PInt := rad2W L0999Cert

theorem L0999W_le : ∀ i, (L0999Cert.wq i).toQ ≤ (L0999W i).toQ := rad2W_le _

theorem L0999W_nonneg : ∀ i, 0 ≤ (L0999Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0999Wq i).toQ := by fin_cases i <;> norm_num [L0999Wq, QR.toQ]
  exact h

theorem L0999Shape : L0999Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0999Hlo : ∀ i, ((L0999Lo i).toQ : ℝ) ≤ ((L0999Cq i).toQ : ℝ) := by
  intro i
  have h : (L0999Lo i).toQ ≤ (L0999Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0999Hhi : ∀ i, ((L0999Cq i).toQ : ℝ) ≤ ((L0999Hi i).toQ : ℝ) := by
  intro i
  have h : (L0999Cq i).toQ ≤ (L0999Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0999Hwlo : ∀ i, ((L0999Cq i).toQ : ℝ) - ((L0999Lo i).toQ : ℝ) ≤ ((L0999Wq i).toQ : ℝ) := by
  intro i
  have h : (L0999Cq i).toQ - (L0999Lo i).toQ ≤ (L0999Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0999Hwhi : ∀ i, ((L0999Hi i).toQ : ℝ) - ((L0999Cq i).toQ : ℝ) ≤ ((L0999Wq i).toQ : ℝ) := by
  intro i
  have h : (L0999Hi i).toQ - (L0999Cq i).toQ ≤ (L0999Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0999Ctx : NLCtx L0999Cert :=
  mkCtx L0999Cert L0999Hlo L0999Hhi L0999Hwlo L0999Hwhi

/-- **The packed terminal accepts `L0999`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0999Term : pCheckTerm L0999W L0999Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0999TermPos : ∀ x ∈ L0999Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0999Ctx) L0999W_le L0999W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0999Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0999Shape pshapes_len)
    L0999Shape hpos hfoldPS L0999Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0999Bank {x : Fin 6 → ℝ} (hx : x ∈ L0999Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0999TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1000 -/

def L1000Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1000Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1000Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1000Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1000Cert : NLICert6 := mkRad2Cert L1000Lo L1000Hi L1000Cq L1000Wq

def L1000W : Fin 6 → PInt := rad2W L1000Cert

theorem L1000W_le : ∀ i, (L1000Cert.wq i).toQ ≤ (L1000W i).toQ := rad2W_le _

theorem L1000W_nonneg : ∀ i, 0 ≤ (L1000Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1000Wq i).toQ := by fin_cases i <;> norm_num [L1000Wq, QR.toQ]
  exact h

theorem L1000Shape : L1000Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1000Hlo : ∀ i, ((L1000Lo i).toQ : ℝ) ≤ ((L1000Cq i).toQ : ℝ) := by
  intro i
  have h : (L1000Lo i).toQ ≤ (L1000Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1000Hhi : ∀ i, ((L1000Cq i).toQ : ℝ) ≤ ((L1000Hi i).toQ : ℝ) := by
  intro i
  have h : (L1000Cq i).toQ ≤ (L1000Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1000Hwlo : ∀ i, ((L1000Cq i).toQ : ℝ) - ((L1000Lo i).toQ : ℝ) ≤ ((L1000Wq i).toQ : ℝ) := by
  intro i
  have h : (L1000Cq i).toQ - (L1000Lo i).toQ ≤ (L1000Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1000Hwhi : ∀ i, ((L1000Hi i).toQ : ℝ) - ((L1000Cq i).toQ : ℝ) ≤ ((L1000Wq i).toQ : ℝ) := by
  intro i
  have h : (L1000Hi i).toQ - (L1000Cq i).toQ ≤ (L1000Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1000Ctx : NLCtx L1000Cert :=
  mkCtx L1000Cert L1000Hlo L1000Hhi L1000Hwlo L1000Hwhi

/-- **The packed terminal accepts `L1000`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1000Term : pCheckTerm L1000W L1000Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1000TermPos : ∀ x ∈ L1000Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1000Ctx) L1000W_le L1000W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1000Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1000Shape pshapes_len)
    L1000Shape hpos hfoldPS L1000Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1000Bank {x : Fin 6 → ℝ} (hx : x ∈ L1000Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1000TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1001 -/

def L1001Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1001Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1001Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1001Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1001Cert : NLICert6 := mkRad2Cert L1001Lo L1001Hi L1001Cq L1001Wq

def L1001W : Fin 6 → PInt := rad2W L1001Cert

theorem L1001W_le : ∀ i, (L1001Cert.wq i).toQ ≤ (L1001W i).toQ := rad2W_le _

theorem L1001W_nonneg : ∀ i, 0 ≤ (L1001Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1001Wq i).toQ := by fin_cases i <;> norm_num [L1001Wq, QR.toQ]
  exact h

theorem L1001Shape : L1001Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1001Hlo : ∀ i, ((L1001Lo i).toQ : ℝ) ≤ ((L1001Cq i).toQ : ℝ) := by
  intro i
  have h : (L1001Lo i).toQ ≤ (L1001Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1001Hhi : ∀ i, ((L1001Cq i).toQ : ℝ) ≤ ((L1001Hi i).toQ : ℝ) := by
  intro i
  have h : (L1001Cq i).toQ ≤ (L1001Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1001Hwlo : ∀ i, ((L1001Cq i).toQ : ℝ) - ((L1001Lo i).toQ : ℝ) ≤ ((L1001Wq i).toQ : ℝ) := by
  intro i
  have h : (L1001Cq i).toQ - (L1001Lo i).toQ ≤ (L1001Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1001Hwhi : ∀ i, ((L1001Hi i).toQ : ℝ) - ((L1001Cq i).toQ : ℝ) ≤ ((L1001Wq i).toQ : ℝ) := by
  intro i
  have h : (L1001Hi i).toQ - (L1001Cq i).toQ ≤ (L1001Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1001Ctx : NLCtx L1001Cert :=
  mkCtx L1001Cert L1001Hlo L1001Hhi L1001Hwlo L1001Hwhi

/-- **The packed terminal accepts `L1001`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1001Term : pCheckTerm L1001W L1001Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1001TermPos : ∀ x ∈ L1001Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1001Ctx) L1001W_le L1001W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1001Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1001Shape pshapes_len)
    L1001Shape hpos hfoldPS L1001Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1001Bank {x : Fin 6 → ℝ} (hx : x ∈ L1001Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1001TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1002 -/

def L1002Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1002Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1002Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1002Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1002Cert : NLICert6 := mkRad2Cert L1002Lo L1002Hi L1002Cq L1002Wq

def L1002W : Fin 6 → PInt := rad2W L1002Cert

theorem L1002W_le : ∀ i, (L1002Cert.wq i).toQ ≤ (L1002W i).toQ := rad2W_le _

theorem L1002W_nonneg : ∀ i, 0 ≤ (L1002Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1002Wq i).toQ := by fin_cases i <;> norm_num [L1002Wq, QR.toQ]
  exact h

theorem L1002Shape : L1002Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1002Hlo : ∀ i, ((L1002Lo i).toQ : ℝ) ≤ ((L1002Cq i).toQ : ℝ) := by
  intro i
  have h : (L1002Lo i).toQ ≤ (L1002Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1002Hhi : ∀ i, ((L1002Cq i).toQ : ℝ) ≤ ((L1002Hi i).toQ : ℝ) := by
  intro i
  have h : (L1002Cq i).toQ ≤ (L1002Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1002Hwlo : ∀ i, ((L1002Cq i).toQ : ℝ) - ((L1002Lo i).toQ : ℝ) ≤ ((L1002Wq i).toQ : ℝ) := by
  intro i
  have h : (L1002Cq i).toQ - (L1002Lo i).toQ ≤ (L1002Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1002Hwhi : ∀ i, ((L1002Hi i).toQ : ℝ) - ((L1002Cq i).toQ : ℝ) ≤ ((L1002Wq i).toQ : ℝ) := by
  intro i
  have h : (L1002Hi i).toQ - (L1002Cq i).toQ ≤ (L1002Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1002Ctx : NLCtx L1002Cert :=
  mkCtx L1002Cert L1002Hlo L1002Hhi L1002Hwlo L1002Hwhi

/-- **The packed terminal accepts `L1002`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1002Term : pCheckTerm L1002W L1002Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1002TermPos : ∀ x ∈ L1002Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1002Ctx) L1002W_le L1002W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1002Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1002Shape pshapes_len)
    L1002Shape hpos hfoldPS L1002Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1002Bank {x : Fin 6 → ℝ} (hx : x ∈ L1002Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1002TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1003 -/

def L1003Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1003Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1003Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1003Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1003Cert : NLICert6 := mkRad2Cert L1003Lo L1003Hi L1003Cq L1003Wq

def L1003W : Fin 6 → PInt := rad2W L1003Cert

theorem L1003W_le : ∀ i, (L1003Cert.wq i).toQ ≤ (L1003W i).toQ := rad2W_le _

theorem L1003W_nonneg : ∀ i, 0 ≤ (L1003Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1003Wq i).toQ := by fin_cases i <;> norm_num [L1003Wq, QR.toQ]
  exact h

theorem L1003Shape : L1003Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1003Hlo : ∀ i, ((L1003Lo i).toQ : ℝ) ≤ ((L1003Cq i).toQ : ℝ) := by
  intro i
  have h : (L1003Lo i).toQ ≤ (L1003Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1003Hhi : ∀ i, ((L1003Cq i).toQ : ℝ) ≤ ((L1003Hi i).toQ : ℝ) := by
  intro i
  have h : (L1003Cq i).toQ ≤ (L1003Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1003Hwlo : ∀ i, ((L1003Cq i).toQ : ℝ) - ((L1003Lo i).toQ : ℝ) ≤ ((L1003Wq i).toQ : ℝ) := by
  intro i
  have h : (L1003Cq i).toQ - (L1003Lo i).toQ ≤ (L1003Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1003Hwhi : ∀ i, ((L1003Hi i).toQ : ℝ) - ((L1003Cq i).toQ : ℝ) ≤ ((L1003Wq i).toQ : ℝ) := by
  intro i
  have h : (L1003Hi i).toQ - (L1003Cq i).toQ ≤ (L1003Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1003Ctx : NLCtx L1003Cert :=
  mkCtx L1003Cert L1003Hlo L1003Hhi L1003Hwlo L1003Hwhi

/-- **The packed terminal accepts `L1003`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1003Term : pCheckTerm L1003W L1003Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1003TermPos : ∀ x ∈ L1003Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1003Ctx) L1003W_le L1003W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1003Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1003Shape pshapes_len)
    L1003Shape hpos hfoldPS L1003Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1003Bank {x : Fin 6 → ℝ} (hx : x ∈ L1003Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1003TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1004 -/

def L1004Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1004Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1004Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1004Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1004Cert : NLICert6 := mkRad2Cert L1004Lo L1004Hi L1004Cq L1004Wq

def L1004W : Fin 6 → PInt := rad2W L1004Cert

theorem L1004W_le : ∀ i, (L1004Cert.wq i).toQ ≤ (L1004W i).toQ := rad2W_le _

theorem L1004W_nonneg : ∀ i, 0 ≤ (L1004Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1004Wq i).toQ := by fin_cases i <;> norm_num [L1004Wq, QR.toQ]
  exact h

theorem L1004Shape : L1004Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1004Hlo : ∀ i, ((L1004Lo i).toQ : ℝ) ≤ ((L1004Cq i).toQ : ℝ) := by
  intro i
  have h : (L1004Lo i).toQ ≤ (L1004Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1004Hhi : ∀ i, ((L1004Cq i).toQ : ℝ) ≤ ((L1004Hi i).toQ : ℝ) := by
  intro i
  have h : (L1004Cq i).toQ ≤ (L1004Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1004Hwlo : ∀ i, ((L1004Cq i).toQ : ℝ) - ((L1004Lo i).toQ : ℝ) ≤ ((L1004Wq i).toQ : ℝ) := by
  intro i
  have h : (L1004Cq i).toQ - (L1004Lo i).toQ ≤ (L1004Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1004Hwhi : ∀ i, ((L1004Hi i).toQ : ℝ) - ((L1004Cq i).toQ : ℝ) ≤ ((L1004Wq i).toQ : ℝ) := by
  intro i
  have h : (L1004Hi i).toQ - (L1004Cq i).toQ ≤ (L1004Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1004Ctx : NLCtx L1004Cert :=
  mkCtx L1004Cert L1004Hlo L1004Hhi L1004Hwlo L1004Hwhi

/-- **The packed terminal accepts `L1004`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1004Term : pCheckTerm L1004W L1004Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1004TermPos : ∀ x ∈ L1004Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1004Ctx) L1004W_le L1004W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1004Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1004Shape pshapes_len)
    L1004Shape hpos hfoldPS L1004Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1004Bank {x : Fin 6 → ℝ} (hx : x ∈ L1004Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1004TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1005 -/

def L1005Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1005Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1005Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1005Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1005Cert : NLICert6 := mkRad2Cert L1005Lo L1005Hi L1005Cq L1005Wq

def L1005W : Fin 6 → PInt := rad2W L1005Cert

theorem L1005W_le : ∀ i, (L1005Cert.wq i).toQ ≤ (L1005W i).toQ := rad2W_le _

theorem L1005W_nonneg : ∀ i, 0 ≤ (L1005Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1005Wq i).toQ := by fin_cases i <;> norm_num [L1005Wq, QR.toQ]
  exact h

theorem L1005Shape : L1005Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1005Hlo : ∀ i, ((L1005Lo i).toQ : ℝ) ≤ ((L1005Cq i).toQ : ℝ) := by
  intro i
  have h : (L1005Lo i).toQ ≤ (L1005Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1005Hhi : ∀ i, ((L1005Cq i).toQ : ℝ) ≤ ((L1005Hi i).toQ : ℝ) := by
  intro i
  have h : (L1005Cq i).toQ ≤ (L1005Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1005Hwlo : ∀ i, ((L1005Cq i).toQ : ℝ) - ((L1005Lo i).toQ : ℝ) ≤ ((L1005Wq i).toQ : ℝ) := by
  intro i
  have h : (L1005Cq i).toQ - (L1005Lo i).toQ ≤ (L1005Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1005Hwhi : ∀ i, ((L1005Hi i).toQ : ℝ) - ((L1005Cq i).toQ : ℝ) ≤ ((L1005Wq i).toQ : ℝ) := by
  intro i
  have h : (L1005Hi i).toQ - (L1005Cq i).toQ ≤ (L1005Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1005Ctx : NLCtx L1005Cert :=
  mkCtx L1005Cert L1005Hlo L1005Hhi L1005Hwlo L1005Hwhi

/-- **The packed terminal accepts `L1005`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1005Term : pCheckTerm L1005W L1005Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1005TermPos : ∀ x ∈ L1005Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1005Ctx) L1005W_le L1005W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1005Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1005Shape pshapes_len)
    L1005Shape hpos hfoldPS L1005Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1005Bank {x : Fin 6 → ℝ} (hx : x ∈ L1005Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1005TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1006 -/

def L1006Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1006Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1006Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1006Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1006Cert : NLICert6 := mkRad2Cert L1006Lo L1006Hi L1006Cq L1006Wq

def L1006W : Fin 6 → PInt := rad2W L1006Cert

theorem L1006W_le : ∀ i, (L1006Cert.wq i).toQ ≤ (L1006W i).toQ := rad2W_le _

theorem L1006W_nonneg : ∀ i, 0 ≤ (L1006Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1006Wq i).toQ := by fin_cases i <;> norm_num [L1006Wq, QR.toQ]
  exact h

theorem L1006Shape : L1006Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1006Hlo : ∀ i, ((L1006Lo i).toQ : ℝ) ≤ ((L1006Cq i).toQ : ℝ) := by
  intro i
  have h : (L1006Lo i).toQ ≤ (L1006Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1006Hhi : ∀ i, ((L1006Cq i).toQ : ℝ) ≤ ((L1006Hi i).toQ : ℝ) := by
  intro i
  have h : (L1006Cq i).toQ ≤ (L1006Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1006Hwlo : ∀ i, ((L1006Cq i).toQ : ℝ) - ((L1006Lo i).toQ : ℝ) ≤ ((L1006Wq i).toQ : ℝ) := by
  intro i
  have h : (L1006Cq i).toQ - (L1006Lo i).toQ ≤ (L1006Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1006Hwhi : ∀ i, ((L1006Hi i).toQ : ℝ) - ((L1006Cq i).toQ : ℝ) ≤ ((L1006Wq i).toQ : ℝ) := by
  intro i
  have h : (L1006Hi i).toQ - (L1006Cq i).toQ ≤ (L1006Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1006Ctx : NLCtx L1006Cert :=
  mkCtx L1006Cert L1006Hlo L1006Hhi L1006Hwlo L1006Hwhi

/-- **The packed terminal accepts `L1006`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1006Term : pCheckTerm L1006W L1006Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1006TermPos : ∀ x ∈ L1006Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1006Ctx) L1006W_le L1006W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1006Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1006Shape pshapes_len)
    L1006Shape hpos hfoldPS L1006Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1006Bank {x : Fin 6 → ℝ} (hx : x ∈ L1006Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1006TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1007 -/

def L1007Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1007Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1007Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1007Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1007Cert : NLICert6 := mkRad2Cert L1007Lo L1007Hi L1007Cq L1007Wq

def L1007W : Fin 6 → PInt := rad2W L1007Cert

theorem L1007W_le : ∀ i, (L1007Cert.wq i).toQ ≤ (L1007W i).toQ := rad2W_le _

theorem L1007W_nonneg : ∀ i, 0 ≤ (L1007Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1007Wq i).toQ := by fin_cases i <;> norm_num [L1007Wq, QR.toQ]
  exact h

theorem L1007Shape : L1007Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1007Hlo : ∀ i, ((L1007Lo i).toQ : ℝ) ≤ ((L1007Cq i).toQ : ℝ) := by
  intro i
  have h : (L1007Lo i).toQ ≤ (L1007Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1007Hhi : ∀ i, ((L1007Cq i).toQ : ℝ) ≤ ((L1007Hi i).toQ : ℝ) := by
  intro i
  have h : (L1007Cq i).toQ ≤ (L1007Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1007Hwlo : ∀ i, ((L1007Cq i).toQ : ℝ) - ((L1007Lo i).toQ : ℝ) ≤ ((L1007Wq i).toQ : ℝ) := by
  intro i
  have h : (L1007Cq i).toQ - (L1007Lo i).toQ ≤ (L1007Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1007Hwhi : ∀ i, ((L1007Hi i).toQ : ℝ) - ((L1007Cq i).toQ : ℝ) ≤ ((L1007Wq i).toQ : ℝ) := by
  intro i
  have h : (L1007Hi i).toQ - (L1007Cq i).toQ ≤ (L1007Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1007Ctx : NLCtx L1007Cert :=
  mkCtx L1007Cert L1007Hlo L1007Hhi L1007Hwlo L1007Hwhi

/-- **The packed terminal accepts `L1007`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1007Term : pCheckTerm L1007W L1007Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1007TermPos : ∀ x ∈ L1007Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1007Ctx) L1007W_le L1007W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1007Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1007Shape pshapes_len)
    L1007Shape hpos hfoldPS L1007Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1007Bank {x : Fin 6 → ℝ} (hx : x ∈ L1007Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1007TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
