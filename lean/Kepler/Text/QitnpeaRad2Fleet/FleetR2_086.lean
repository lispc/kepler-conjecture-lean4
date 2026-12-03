/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_086 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1376 -/

def L1376Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1376Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1376Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1376Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1376Cert : NLICert6 := mkRad2Cert L1376Lo L1376Hi L1376Cq L1376Wq

def L1376W : Fin 6 → PInt := rad2W L1376Cert

theorem L1376W_le : ∀ i, (L1376Cert.wq i).toQ ≤ (L1376W i).toQ := rad2W_le _

theorem L1376W_nonneg : ∀ i, 0 ≤ (L1376Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1376Wq i).toQ := by fin_cases i <;> norm_num [L1376Wq, QR.toQ]
  exact h

theorem L1376Shape : L1376Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1376Hlo : ∀ i, ((L1376Lo i).toQ : ℝ) ≤ ((L1376Cq i).toQ : ℝ) := by
  intro i
  have h : (L1376Lo i).toQ ≤ (L1376Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1376Hhi : ∀ i, ((L1376Cq i).toQ : ℝ) ≤ ((L1376Hi i).toQ : ℝ) := by
  intro i
  have h : (L1376Cq i).toQ ≤ (L1376Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1376Hwlo : ∀ i, ((L1376Cq i).toQ : ℝ) - ((L1376Lo i).toQ : ℝ) ≤ ((L1376Wq i).toQ : ℝ) := by
  intro i
  have h : (L1376Cq i).toQ - (L1376Lo i).toQ ≤ (L1376Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1376Hwhi : ∀ i, ((L1376Hi i).toQ : ℝ) - ((L1376Cq i).toQ : ℝ) ≤ ((L1376Wq i).toQ : ℝ) := by
  intro i
  have h : (L1376Hi i).toQ - (L1376Cq i).toQ ≤ (L1376Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1376Ctx : NLCtx L1376Cert :=
  mkCtx L1376Cert L1376Hlo L1376Hhi L1376Hwlo L1376Hwhi

/-- **The packed terminal accepts `L1376`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1376Term : pCheckTerm L1376W L1376Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1376TermPos : ∀ x ∈ L1376Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1376Ctx) L1376W_le L1376W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1376Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1376Shape pshapes_len)
    L1376Shape hpos hfoldPS L1376Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1376Bank {x : Fin 6 → ℝ} (hx : x ∈ L1376Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1376TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1377 -/

def L1377Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1377Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1377Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1377Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1377Cert : NLICert6 := mkRad2Cert L1377Lo L1377Hi L1377Cq L1377Wq

def L1377W : Fin 6 → PInt := rad2W L1377Cert

theorem L1377W_le : ∀ i, (L1377Cert.wq i).toQ ≤ (L1377W i).toQ := rad2W_le _

theorem L1377W_nonneg : ∀ i, 0 ≤ (L1377Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1377Wq i).toQ := by fin_cases i <;> norm_num [L1377Wq, QR.toQ]
  exact h

theorem L1377Shape : L1377Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1377Hlo : ∀ i, ((L1377Lo i).toQ : ℝ) ≤ ((L1377Cq i).toQ : ℝ) := by
  intro i
  have h : (L1377Lo i).toQ ≤ (L1377Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1377Hhi : ∀ i, ((L1377Cq i).toQ : ℝ) ≤ ((L1377Hi i).toQ : ℝ) := by
  intro i
  have h : (L1377Cq i).toQ ≤ (L1377Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1377Hwlo : ∀ i, ((L1377Cq i).toQ : ℝ) - ((L1377Lo i).toQ : ℝ) ≤ ((L1377Wq i).toQ : ℝ) := by
  intro i
  have h : (L1377Cq i).toQ - (L1377Lo i).toQ ≤ (L1377Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1377Hwhi : ∀ i, ((L1377Hi i).toQ : ℝ) - ((L1377Cq i).toQ : ℝ) ≤ ((L1377Wq i).toQ : ℝ) := by
  intro i
  have h : (L1377Hi i).toQ - (L1377Cq i).toQ ≤ (L1377Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1377Ctx : NLCtx L1377Cert :=
  mkCtx L1377Cert L1377Hlo L1377Hhi L1377Hwlo L1377Hwhi

/-- **The packed terminal accepts `L1377`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1377Term : pCheckTerm L1377W L1377Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1377TermPos : ∀ x ∈ L1377Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1377Ctx) L1377W_le L1377W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1377Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1377Shape pshapes_len)
    L1377Shape hpos hfoldPS L1377Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1377Bank {x : Fin 6 → ℝ} (hx : x ∈ L1377Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1377TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1378 -/

def L1378Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1378Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1378Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1378Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1378Cert : NLICert6 := mkRad2Cert L1378Lo L1378Hi L1378Cq L1378Wq

def L1378W : Fin 6 → PInt := rad2W L1378Cert

theorem L1378W_le : ∀ i, (L1378Cert.wq i).toQ ≤ (L1378W i).toQ := rad2W_le _

theorem L1378W_nonneg : ∀ i, 0 ≤ (L1378Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1378Wq i).toQ := by fin_cases i <;> norm_num [L1378Wq, QR.toQ]
  exact h

theorem L1378Shape : L1378Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1378Hlo : ∀ i, ((L1378Lo i).toQ : ℝ) ≤ ((L1378Cq i).toQ : ℝ) := by
  intro i
  have h : (L1378Lo i).toQ ≤ (L1378Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1378Hhi : ∀ i, ((L1378Cq i).toQ : ℝ) ≤ ((L1378Hi i).toQ : ℝ) := by
  intro i
  have h : (L1378Cq i).toQ ≤ (L1378Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1378Hwlo : ∀ i, ((L1378Cq i).toQ : ℝ) - ((L1378Lo i).toQ : ℝ) ≤ ((L1378Wq i).toQ : ℝ) := by
  intro i
  have h : (L1378Cq i).toQ - (L1378Lo i).toQ ≤ (L1378Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1378Hwhi : ∀ i, ((L1378Hi i).toQ : ℝ) - ((L1378Cq i).toQ : ℝ) ≤ ((L1378Wq i).toQ : ℝ) := by
  intro i
  have h : (L1378Hi i).toQ - (L1378Cq i).toQ ≤ (L1378Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1378Ctx : NLCtx L1378Cert :=
  mkCtx L1378Cert L1378Hlo L1378Hhi L1378Hwlo L1378Hwhi

/-- **The packed terminal accepts `L1378`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1378Term : pCheckTerm L1378W L1378Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1378TermPos : ∀ x ∈ L1378Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1378Ctx) L1378W_le L1378W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1378Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1378Shape pshapes_len)
    L1378Shape hpos hfoldPS L1378Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1378Bank {x : Fin 6 → ℝ} (hx : x ∈ L1378Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1378TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1379 -/

def L1379Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1379Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1379Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1379Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1379Cert : NLICert6 := mkRad2Cert L1379Lo L1379Hi L1379Cq L1379Wq

def L1379W : Fin 6 → PInt := rad2W L1379Cert

theorem L1379W_le : ∀ i, (L1379Cert.wq i).toQ ≤ (L1379W i).toQ := rad2W_le _

theorem L1379W_nonneg : ∀ i, 0 ≤ (L1379Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1379Wq i).toQ := by fin_cases i <;> norm_num [L1379Wq, QR.toQ]
  exact h

theorem L1379Shape : L1379Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1379Hlo : ∀ i, ((L1379Lo i).toQ : ℝ) ≤ ((L1379Cq i).toQ : ℝ) := by
  intro i
  have h : (L1379Lo i).toQ ≤ (L1379Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1379Hhi : ∀ i, ((L1379Cq i).toQ : ℝ) ≤ ((L1379Hi i).toQ : ℝ) := by
  intro i
  have h : (L1379Cq i).toQ ≤ (L1379Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1379Hwlo : ∀ i, ((L1379Cq i).toQ : ℝ) - ((L1379Lo i).toQ : ℝ) ≤ ((L1379Wq i).toQ : ℝ) := by
  intro i
  have h : (L1379Cq i).toQ - (L1379Lo i).toQ ≤ (L1379Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1379Hwhi : ∀ i, ((L1379Hi i).toQ : ℝ) - ((L1379Cq i).toQ : ℝ) ≤ ((L1379Wq i).toQ : ℝ) := by
  intro i
  have h : (L1379Hi i).toQ - (L1379Cq i).toQ ≤ (L1379Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1379Ctx : NLCtx L1379Cert :=
  mkCtx L1379Cert L1379Hlo L1379Hhi L1379Hwlo L1379Hwhi

/-- **The packed terminal accepts `L1379`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1379Term : pCheckTerm L1379W L1379Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1379TermPos : ∀ x ∈ L1379Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1379Ctx) L1379W_le L1379W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1379Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1379Shape pshapes_len)
    L1379Shape hpos hfoldPS L1379Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1379Bank {x : Fin 6 → ℝ} (hx : x ∈ L1379Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1379TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1380 -/

def L1380Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1380Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1380Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1380Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1380Cert : NLICert6 := mkRad2Cert L1380Lo L1380Hi L1380Cq L1380Wq

def L1380W : Fin 6 → PInt := rad2W L1380Cert

theorem L1380W_le : ∀ i, (L1380Cert.wq i).toQ ≤ (L1380W i).toQ := rad2W_le _

theorem L1380W_nonneg : ∀ i, 0 ≤ (L1380Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1380Wq i).toQ := by fin_cases i <;> norm_num [L1380Wq, QR.toQ]
  exact h

theorem L1380Shape : L1380Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1380Hlo : ∀ i, ((L1380Lo i).toQ : ℝ) ≤ ((L1380Cq i).toQ : ℝ) := by
  intro i
  have h : (L1380Lo i).toQ ≤ (L1380Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1380Hhi : ∀ i, ((L1380Cq i).toQ : ℝ) ≤ ((L1380Hi i).toQ : ℝ) := by
  intro i
  have h : (L1380Cq i).toQ ≤ (L1380Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1380Hwlo : ∀ i, ((L1380Cq i).toQ : ℝ) - ((L1380Lo i).toQ : ℝ) ≤ ((L1380Wq i).toQ : ℝ) := by
  intro i
  have h : (L1380Cq i).toQ - (L1380Lo i).toQ ≤ (L1380Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1380Hwhi : ∀ i, ((L1380Hi i).toQ : ℝ) - ((L1380Cq i).toQ : ℝ) ≤ ((L1380Wq i).toQ : ℝ) := by
  intro i
  have h : (L1380Hi i).toQ - (L1380Cq i).toQ ≤ (L1380Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1380Ctx : NLCtx L1380Cert :=
  mkCtx L1380Cert L1380Hlo L1380Hhi L1380Hwlo L1380Hwhi

/-- **The packed terminal accepts `L1380`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1380Term : pCheckTerm L1380W L1380Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1380TermPos : ∀ x ∈ L1380Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1380Ctx) L1380W_le L1380W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1380Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1380Shape pshapes_len)
    L1380Shape hpos hfoldPS L1380Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1380Bank {x : Fin 6 → ℝ} (hx : x ∈ L1380Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1380TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1381 -/

def L1381Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1381Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1381Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1381Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1381Cert : NLICert6 := mkRad2Cert L1381Lo L1381Hi L1381Cq L1381Wq

def L1381W : Fin 6 → PInt := rad2W L1381Cert

theorem L1381W_le : ∀ i, (L1381Cert.wq i).toQ ≤ (L1381W i).toQ := rad2W_le _

theorem L1381W_nonneg : ∀ i, 0 ≤ (L1381Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1381Wq i).toQ := by fin_cases i <;> norm_num [L1381Wq, QR.toQ]
  exact h

theorem L1381Shape : L1381Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1381Hlo : ∀ i, ((L1381Lo i).toQ : ℝ) ≤ ((L1381Cq i).toQ : ℝ) := by
  intro i
  have h : (L1381Lo i).toQ ≤ (L1381Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1381Hhi : ∀ i, ((L1381Cq i).toQ : ℝ) ≤ ((L1381Hi i).toQ : ℝ) := by
  intro i
  have h : (L1381Cq i).toQ ≤ (L1381Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1381Hwlo : ∀ i, ((L1381Cq i).toQ : ℝ) - ((L1381Lo i).toQ : ℝ) ≤ ((L1381Wq i).toQ : ℝ) := by
  intro i
  have h : (L1381Cq i).toQ - (L1381Lo i).toQ ≤ (L1381Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1381Hwhi : ∀ i, ((L1381Hi i).toQ : ℝ) - ((L1381Cq i).toQ : ℝ) ≤ ((L1381Wq i).toQ : ℝ) := by
  intro i
  have h : (L1381Hi i).toQ - (L1381Cq i).toQ ≤ (L1381Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1381Ctx : NLCtx L1381Cert :=
  mkCtx L1381Cert L1381Hlo L1381Hhi L1381Hwlo L1381Hwhi

/-- **The packed terminal accepts `L1381`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1381Term : pCheckTerm L1381W L1381Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1381TermPos : ∀ x ∈ L1381Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1381Ctx) L1381W_le L1381W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1381Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1381Shape pshapes_len)
    L1381Shape hpos hfoldPS L1381Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1381Bank {x : Fin 6 → ℝ} (hx : x ∈ L1381Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1381TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1382 -/

def L1382Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1382Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1382Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1382Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1382Cert : NLICert6 := mkRad2Cert L1382Lo L1382Hi L1382Cq L1382Wq

def L1382W : Fin 6 → PInt := rad2W L1382Cert

theorem L1382W_le : ∀ i, (L1382Cert.wq i).toQ ≤ (L1382W i).toQ := rad2W_le _

theorem L1382W_nonneg : ∀ i, 0 ≤ (L1382Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1382Wq i).toQ := by fin_cases i <;> norm_num [L1382Wq, QR.toQ]
  exact h

theorem L1382Shape : L1382Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1382Hlo : ∀ i, ((L1382Lo i).toQ : ℝ) ≤ ((L1382Cq i).toQ : ℝ) := by
  intro i
  have h : (L1382Lo i).toQ ≤ (L1382Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1382Hhi : ∀ i, ((L1382Cq i).toQ : ℝ) ≤ ((L1382Hi i).toQ : ℝ) := by
  intro i
  have h : (L1382Cq i).toQ ≤ (L1382Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1382Hwlo : ∀ i, ((L1382Cq i).toQ : ℝ) - ((L1382Lo i).toQ : ℝ) ≤ ((L1382Wq i).toQ : ℝ) := by
  intro i
  have h : (L1382Cq i).toQ - (L1382Lo i).toQ ≤ (L1382Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1382Hwhi : ∀ i, ((L1382Hi i).toQ : ℝ) - ((L1382Cq i).toQ : ℝ) ≤ ((L1382Wq i).toQ : ℝ) := by
  intro i
  have h : (L1382Hi i).toQ - (L1382Cq i).toQ ≤ (L1382Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1382Ctx : NLCtx L1382Cert :=
  mkCtx L1382Cert L1382Hlo L1382Hhi L1382Hwlo L1382Hwhi

/-- **The packed terminal accepts `L1382`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1382Term : pCheckTerm L1382W L1382Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1382TermPos : ∀ x ∈ L1382Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1382Ctx) L1382W_le L1382W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1382Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1382Shape pshapes_len)
    L1382Shape hpos hfoldPS L1382Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1382Bank {x : Fin 6 → ℝ} (hx : x ∈ L1382Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1382TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1383 -/

def L1383Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1383Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1383Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1383Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1383Cert : NLICert6 := mkRad2Cert L1383Lo L1383Hi L1383Cq L1383Wq

def L1383W : Fin 6 → PInt := rad2W L1383Cert

theorem L1383W_le : ∀ i, (L1383Cert.wq i).toQ ≤ (L1383W i).toQ := rad2W_le _

theorem L1383W_nonneg : ∀ i, 0 ≤ (L1383Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1383Wq i).toQ := by fin_cases i <;> norm_num [L1383Wq, QR.toQ]
  exact h

theorem L1383Shape : L1383Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1383Hlo : ∀ i, ((L1383Lo i).toQ : ℝ) ≤ ((L1383Cq i).toQ : ℝ) := by
  intro i
  have h : (L1383Lo i).toQ ≤ (L1383Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1383Hhi : ∀ i, ((L1383Cq i).toQ : ℝ) ≤ ((L1383Hi i).toQ : ℝ) := by
  intro i
  have h : (L1383Cq i).toQ ≤ (L1383Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1383Hwlo : ∀ i, ((L1383Cq i).toQ : ℝ) - ((L1383Lo i).toQ : ℝ) ≤ ((L1383Wq i).toQ : ℝ) := by
  intro i
  have h : (L1383Cq i).toQ - (L1383Lo i).toQ ≤ (L1383Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1383Hwhi : ∀ i, ((L1383Hi i).toQ : ℝ) - ((L1383Cq i).toQ : ℝ) ≤ ((L1383Wq i).toQ : ℝ) := by
  intro i
  have h : (L1383Hi i).toQ - (L1383Cq i).toQ ≤ (L1383Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1383Ctx : NLCtx L1383Cert :=
  mkCtx L1383Cert L1383Hlo L1383Hhi L1383Hwlo L1383Hwhi

/-- **The packed terminal accepts `L1383`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1383Term : pCheckTerm L1383W L1383Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1383TermPos : ∀ x ∈ L1383Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1383Ctx) L1383W_le L1383W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1383Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1383Shape pshapes_len)
    L1383Shape hpos hfoldPS L1383Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1383Bank {x : Fin 6 → ℝ} (hx : x ∈ L1383Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1383TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1384 -/

def L1384Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1384Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1384Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1384Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1384Cert : NLICert6 := mkRad2Cert L1384Lo L1384Hi L1384Cq L1384Wq

def L1384W : Fin 6 → PInt := rad2W L1384Cert

theorem L1384W_le : ∀ i, (L1384Cert.wq i).toQ ≤ (L1384W i).toQ := rad2W_le _

theorem L1384W_nonneg : ∀ i, 0 ≤ (L1384Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1384Wq i).toQ := by fin_cases i <;> norm_num [L1384Wq, QR.toQ]
  exact h

theorem L1384Shape : L1384Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1384Hlo : ∀ i, ((L1384Lo i).toQ : ℝ) ≤ ((L1384Cq i).toQ : ℝ) := by
  intro i
  have h : (L1384Lo i).toQ ≤ (L1384Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1384Hhi : ∀ i, ((L1384Cq i).toQ : ℝ) ≤ ((L1384Hi i).toQ : ℝ) := by
  intro i
  have h : (L1384Cq i).toQ ≤ (L1384Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1384Hwlo : ∀ i, ((L1384Cq i).toQ : ℝ) - ((L1384Lo i).toQ : ℝ) ≤ ((L1384Wq i).toQ : ℝ) := by
  intro i
  have h : (L1384Cq i).toQ - (L1384Lo i).toQ ≤ (L1384Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1384Hwhi : ∀ i, ((L1384Hi i).toQ : ℝ) - ((L1384Cq i).toQ : ℝ) ≤ ((L1384Wq i).toQ : ℝ) := by
  intro i
  have h : (L1384Hi i).toQ - (L1384Cq i).toQ ≤ (L1384Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1384Ctx : NLCtx L1384Cert :=
  mkCtx L1384Cert L1384Hlo L1384Hhi L1384Hwlo L1384Hwhi

/-- **The packed terminal accepts `L1384`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1384Term : pCheckTerm L1384W L1384Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1384TermPos : ∀ x ∈ L1384Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1384Ctx) L1384W_le L1384W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1384Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1384Shape pshapes_len)
    L1384Shape hpos hfoldPS L1384Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1384Bank {x : Fin 6 → ℝ} (hx : x ∈ L1384Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1384TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1385 -/

def L1385Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1385Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1385Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1385Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1385Cert : NLICert6 := mkRad2Cert L1385Lo L1385Hi L1385Cq L1385Wq

def L1385W : Fin 6 → PInt := rad2W L1385Cert

theorem L1385W_le : ∀ i, (L1385Cert.wq i).toQ ≤ (L1385W i).toQ := rad2W_le _

theorem L1385W_nonneg : ∀ i, 0 ≤ (L1385Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1385Wq i).toQ := by fin_cases i <;> norm_num [L1385Wq, QR.toQ]
  exact h

theorem L1385Shape : L1385Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1385Hlo : ∀ i, ((L1385Lo i).toQ : ℝ) ≤ ((L1385Cq i).toQ : ℝ) := by
  intro i
  have h : (L1385Lo i).toQ ≤ (L1385Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1385Hhi : ∀ i, ((L1385Cq i).toQ : ℝ) ≤ ((L1385Hi i).toQ : ℝ) := by
  intro i
  have h : (L1385Cq i).toQ ≤ (L1385Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1385Hwlo : ∀ i, ((L1385Cq i).toQ : ℝ) - ((L1385Lo i).toQ : ℝ) ≤ ((L1385Wq i).toQ : ℝ) := by
  intro i
  have h : (L1385Cq i).toQ - (L1385Lo i).toQ ≤ (L1385Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1385Hwhi : ∀ i, ((L1385Hi i).toQ : ℝ) - ((L1385Cq i).toQ : ℝ) ≤ ((L1385Wq i).toQ : ℝ) := by
  intro i
  have h : (L1385Hi i).toQ - (L1385Cq i).toQ ≤ (L1385Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1385Ctx : NLCtx L1385Cert :=
  mkCtx L1385Cert L1385Hlo L1385Hhi L1385Hwlo L1385Hwhi

/-- **The packed terminal accepts `L1385`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1385Term : pCheckTerm L1385W L1385Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1385TermPos : ∀ x ∈ L1385Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1385Ctx) L1385W_le L1385W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1385Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1385Shape pshapes_len)
    L1385Shape hpos hfoldPS L1385Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1385Bank {x : Fin 6 → ℝ} (hx : x ∈ L1385Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1385TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1386 -/

def L1386Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1386Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1386Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1386Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1386Cert : NLICert6 := mkRad2Cert L1386Lo L1386Hi L1386Cq L1386Wq

def L1386W : Fin 6 → PInt := rad2W L1386Cert

theorem L1386W_le : ∀ i, (L1386Cert.wq i).toQ ≤ (L1386W i).toQ := rad2W_le _

theorem L1386W_nonneg : ∀ i, 0 ≤ (L1386Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1386Wq i).toQ := by fin_cases i <;> norm_num [L1386Wq, QR.toQ]
  exact h

theorem L1386Shape : L1386Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1386Hlo : ∀ i, ((L1386Lo i).toQ : ℝ) ≤ ((L1386Cq i).toQ : ℝ) := by
  intro i
  have h : (L1386Lo i).toQ ≤ (L1386Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1386Hhi : ∀ i, ((L1386Cq i).toQ : ℝ) ≤ ((L1386Hi i).toQ : ℝ) := by
  intro i
  have h : (L1386Cq i).toQ ≤ (L1386Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1386Hwlo : ∀ i, ((L1386Cq i).toQ : ℝ) - ((L1386Lo i).toQ : ℝ) ≤ ((L1386Wq i).toQ : ℝ) := by
  intro i
  have h : (L1386Cq i).toQ - (L1386Lo i).toQ ≤ (L1386Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1386Hwhi : ∀ i, ((L1386Hi i).toQ : ℝ) - ((L1386Cq i).toQ : ℝ) ≤ ((L1386Wq i).toQ : ℝ) := by
  intro i
  have h : (L1386Hi i).toQ - (L1386Cq i).toQ ≤ (L1386Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1386Ctx : NLCtx L1386Cert :=
  mkCtx L1386Cert L1386Hlo L1386Hhi L1386Hwlo L1386Hwhi

/-- **The packed terminal accepts `L1386`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1386Term : pCheckTerm L1386W L1386Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1386TermPos : ∀ x ∈ L1386Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1386Ctx) L1386W_le L1386W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1386Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1386Shape pshapes_len)
    L1386Shape hpos hfoldPS L1386Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1386Bank {x : Fin 6 → ℝ} (hx : x ∈ L1386Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1386TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1387 -/

def L1387Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1387Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1387Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1387Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1387Cert : NLICert6 := mkRad2Cert L1387Lo L1387Hi L1387Cq L1387Wq

def L1387W : Fin 6 → PInt := rad2W L1387Cert

theorem L1387W_le : ∀ i, (L1387Cert.wq i).toQ ≤ (L1387W i).toQ := rad2W_le _

theorem L1387W_nonneg : ∀ i, 0 ≤ (L1387Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1387Wq i).toQ := by fin_cases i <;> norm_num [L1387Wq, QR.toQ]
  exact h

theorem L1387Shape : L1387Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1387Hlo : ∀ i, ((L1387Lo i).toQ : ℝ) ≤ ((L1387Cq i).toQ : ℝ) := by
  intro i
  have h : (L1387Lo i).toQ ≤ (L1387Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1387Hhi : ∀ i, ((L1387Cq i).toQ : ℝ) ≤ ((L1387Hi i).toQ : ℝ) := by
  intro i
  have h : (L1387Cq i).toQ ≤ (L1387Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1387Hwlo : ∀ i, ((L1387Cq i).toQ : ℝ) - ((L1387Lo i).toQ : ℝ) ≤ ((L1387Wq i).toQ : ℝ) := by
  intro i
  have h : (L1387Cq i).toQ - (L1387Lo i).toQ ≤ (L1387Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1387Hwhi : ∀ i, ((L1387Hi i).toQ : ℝ) - ((L1387Cq i).toQ : ℝ) ≤ ((L1387Wq i).toQ : ℝ) := by
  intro i
  have h : (L1387Hi i).toQ - (L1387Cq i).toQ ≤ (L1387Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1387Ctx : NLCtx L1387Cert :=
  mkCtx L1387Cert L1387Hlo L1387Hhi L1387Hwlo L1387Hwhi

/-- **The packed terminal accepts `L1387`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1387Term : pCheckTerm L1387W L1387Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1387TermPos : ∀ x ∈ L1387Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1387Ctx) L1387W_le L1387W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1387Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1387Shape pshapes_len)
    L1387Shape hpos hfoldPS L1387Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1387Bank {x : Fin 6 → ℝ} (hx : x ∈ L1387Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1387TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1388 -/

def L1388Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1388Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1388Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1388Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1388Cert : NLICert6 := mkRad2Cert L1388Lo L1388Hi L1388Cq L1388Wq

def L1388W : Fin 6 → PInt := rad2W L1388Cert

theorem L1388W_le : ∀ i, (L1388Cert.wq i).toQ ≤ (L1388W i).toQ := rad2W_le _

theorem L1388W_nonneg : ∀ i, 0 ≤ (L1388Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1388Wq i).toQ := by fin_cases i <;> norm_num [L1388Wq, QR.toQ]
  exact h

theorem L1388Shape : L1388Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1388Hlo : ∀ i, ((L1388Lo i).toQ : ℝ) ≤ ((L1388Cq i).toQ : ℝ) := by
  intro i
  have h : (L1388Lo i).toQ ≤ (L1388Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1388Hhi : ∀ i, ((L1388Cq i).toQ : ℝ) ≤ ((L1388Hi i).toQ : ℝ) := by
  intro i
  have h : (L1388Cq i).toQ ≤ (L1388Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1388Hwlo : ∀ i, ((L1388Cq i).toQ : ℝ) - ((L1388Lo i).toQ : ℝ) ≤ ((L1388Wq i).toQ : ℝ) := by
  intro i
  have h : (L1388Cq i).toQ - (L1388Lo i).toQ ≤ (L1388Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1388Hwhi : ∀ i, ((L1388Hi i).toQ : ℝ) - ((L1388Cq i).toQ : ℝ) ≤ ((L1388Wq i).toQ : ℝ) := by
  intro i
  have h : (L1388Hi i).toQ - (L1388Cq i).toQ ≤ (L1388Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1388Ctx : NLCtx L1388Cert :=
  mkCtx L1388Cert L1388Hlo L1388Hhi L1388Hwlo L1388Hwhi

/-- **The packed terminal accepts `L1388`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1388Term : pCheckTerm L1388W L1388Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1388TermPos : ∀ x ∈ L1388Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1388Ctx) L1388W_le L1388W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1388Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1388Shape pshapes_len)
    L1388Shape hpos hfoldPS L1388Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1388Bank {x : Fin 6 → ℝ} (hx : x ∈ L1388Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1388TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1389 -/

def L1389Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1389Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1389Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1389Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1389Cert : NLICert6 := mkRad2Cert L1389Lo L1389Hi L1389Cq L1389Wq

def L1389W : Fin 6 → PInt := rad2W L1389Cert

theorem L1389W_le : ∀ i, (L1389Cert.wq i).toQ ≤ (L1389W i).toQ := rad2W_le _

theorem L1389W_nonneg : ∀ i, 0 ≤ (L1389Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1389Wq i).toQ := by fin_cases i <;> norm_num [L1389Wq, QR.toQ]
  exact h

theorem L1389Shape : L1389Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1389Hlo : ∀ i, ((L1389Lo i).toQ : ℝ) ≤ ((L1389Cq i).toQ : ℝ) := by
  intro i
  have h : (L1389Lo i).toQ ≤ (L1389Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1389Hhi : ∀ i, ((L1389Cq i).toQ : ℝ) ≤ ((L1389Hi i).toQ : ℝ) := by
  intro i
  have h : (L1389Cq i).toQ ≤ (L1389Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1389Hwlo : ∀ i, ((L1389Cq i).toQ : ℝ) - ((L1389Lo i).toQ : ℝ) ≤ ((L1389Wq i).toQ : ℝ) := by
  intro i
  have h : (L1389Cq i).toQ - (L1389Lo i).toQ ≤ (L1389Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1389Hwhi : ∀ i, ((L1389Hi i).toQ : ℝ) - ((L1389Cq i).toQ : ℝ) ≤ ((L1389Wq i).toQ : ℝ) := by
  intro i
  have h : (L1389Hi i).toQ - (L1389Cq i).toQ ≤ (L1389Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1389Ctx : NLCtx L1389Cert :=
  mkCtx L1389Cert L1389Hlo L1389Hhi L1389Hwlo L1389Hwhi

/-- **The packed terminal accepts `L1389`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1389Term : pCheckTerm L1389W L1389Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1389TermPos : ∀ x ∈ L1389Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1389Ctx) L1389W_le L1389W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1389Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1389Shape pshapes_len)
    L1389Shape hpos hfoldPS L1389Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1389Bank {x : Fin 6 → ℝ} (hx : x ∈ L1389Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1389TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1390 -/

def L1390Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1390Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1390Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1390Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1390Cert : NLICert6 := mkRad2Cert L1390Lo L1390Hi L1390Cq L1390Wq

def L1390W : Fin 6 → PInt := rad2W L1390Cert

theorem L1390W_le : ∀ i, (L1390Cert.wq i).toQ ≤ (L1390W i).toQ := rad2W_le _

theorem L1390W_nonneg : ∀ i, 0 ≤ (L1390Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1390Wq i).toQ := by fin_cases i <;> norm_num [L1390Wq, QR.toQ]
  exact h

theorem L1390Shape : L1390Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1390Hlo : ∀ i, ((L1390Lo i).toQ : ℝ) ≤ ((L1390Cq i).toQ : ℝ) := by
  intro i
  have h : (L1390Lo i).toQ ≤ (L1390Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1390Hhi : ∀ i, ((L1390Cq i).toQ : ℝ) ≤ ((L1390Hi i).toQ : ℝ) := by
  intro i
  have h : (L1390Cq i).toQ ≤ (L1390Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1390Hwlo : ∀ i, ((L1390Cq i).toQ : ℝ) - ((L1390Lo i).toQ : ℝ) ≤ ((L1390Wq i).toQ : ℝ) := by
  intro i
  have h : (L1390Cq i).toQ - (L1390Lo i).toQ ≤ (L1390Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1390Hwhi : ∀ i, ((L1390Hi i).toQ : ℝ) - ((L1390Cq i).toQ : ℝ) ≤ ((L1390Wq i).toQ : ℝ) := by
  intro i
  have h : (L1390Hi i).toQ - (L1390Cq i).toQ ≤ (L1390Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1390Ctx : NLCtx L1390Cert :=
  mkCtx L1390Cert L1390Hlo L1390Hhi L1390Hwlo L1390Hwhi

/-- **The packed terminal accepts `L1390`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1390Term : pCheckTerm L1390W L1390Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1390TermPos : ∀ x ∈ L1390Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1390Ctx) L1390W_le L1390W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1390Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1390Shape pshapes_len)
    L1390Shape hpos hfoldPS L1390Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1390Bank {x : Fin 6 → ℝ} (hx : x ∈ L1390Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1390TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1391 -/

def L1391Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1391Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1391Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1391Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1391Cert : NLICert6 := mkRad2Cert L1391Lo L1391Hi L1391Cq L1391Wq

def L1391W : Fin 6 → PInt := rad2W L1391Cert

theorem L1391W_le : ∀ i, (L1391Cert.wq i).toQ ≤ (L1391W i).toQ := rad2W_le _

theorem L1391W_nonneg : ∀ i, 0 ≤ (L1391Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1391Wq i).toQ := by fin_cases i <;> norm_num [L1391Wq, QR.toQ]
  exact h

theorem L1391Shape : L1391Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1391Hlo : ∀ i, ((L1391Lo i).toQ : ℝ) ≤ ((L1391Cq i).toQ : ℝ) := by
  intro i
  have h : (L1391Lo i).toQ ≤ (L1391Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1391Hhi : ∀ i, ((L1391Cq i).toQ : ℝ) ≤ ((L1391Hi i).toQ : ℝ) := by
  intro i
  have h : (L1391Cq i).toQ ≤ (L1391Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1391Hwlo : ∀ i, ((L1391Cq i).toQ : ℝ) - ((L1391Lo i).toQ : ℝ) ≤ ((L1391Wq i).toQ : ℝ) := by
  intro i
  have h : (L1391Cq i).toQ - (L1391Lo i).toQ ≤ (L1391Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1391Hwhi : ∀ i, ((L1391Hi i).toQ : ℝ) - ((L1391Cq i).toQ : ℝ) ≤ ((L1391Wq i).toQ : ℝ) := by
  intro i
  have h : (L1391Hi i).toQ - (L1391Cq i).toQ ≤ (L1391Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1391Ctx : NLCtx L1391Cert :=
  mkCtx L1391Cert L1391Hlo L1391Hhi L1391Hwlo L1391Hwhi

/-- **The packed terminal accepts `L1391`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1391Term : pCheckTerm L1391W L1391Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1391TermPos : ∀ x ∈ L1391Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1391Ctx) L1391W_le L1391W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1391Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1391Shape pshapes_len)
    L1391Shape hpos hfoldPS L1391Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1391Bank {x : Fin 6 → ℝ} (hx : x ∈ L1391Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1391TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
