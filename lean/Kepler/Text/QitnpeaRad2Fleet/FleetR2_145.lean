/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_145 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2320 -/

def L2320Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2320Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2320Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2320Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2320Cert : NLICert6 := mkRad2Cert L2320Lo L2320Hi L2320Cq L2320Wq

def L2320W : Fin 6 → PInt := rad2W L2320Cert

theorem L2320W_le : ∀ i, (L2320Cert.wq i).toQ ≤ (L2320W i).toQ := rad2W_le _

theorem L2320W_nonneg : ∀ i, 0 ≤ (L2320Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2320Wq i).toQ := by fin_cases i <;> norm_num [L2320Wq, QR.toQ]
  exact h

theorem L2320Shape : L2320Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2320Hlo : ∀ i, ((L2320Lo i).toQ : ℝ) ≤ ((L2320Cq i).toQ : ℝ) := by
  intro i
  have h : (L2320Lo i).toQ ≤ (L2320Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2320Hhi : ∀ i, ((L2320Cq i).toQ : ℝ) ≤ ((L2320Hi i).toQ : ℝ) := by
  intro i
  have h : (L2320Cq i).toQ ≤ (L2320Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2320Hwlo : ∀ i, ((L2320Cq i).toQ : ℝ) - ((L2320Lo i).toQ : ℝ) ≤ ((L2320Wq i).toQ : ℝ) := by
  intro i
  have h : (L2320Cq i).toQ - (L2320Lo i).toQ ≤ (L2320Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2320Hwhi : ∀ i, ((L2320Hi i).toQ : ℝ) - ((L2320Cq i).toQ : ℝ) ≤ ((L2320Wq i).toQ : ℝ) := by
  intro i
  have h : (L2320Hi i).toQ - (L2320Cq i).toQ ≤ (L2320Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2320Ctx : NLCtx L2320Cert :=
  mkCtx L2320Cert L2320Hlo L2320Hhi L2320Hwlo L2320Hwhi

/-- **The packed terminal accepts `L2320`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2320Term : pCheckTerm L2320W L2320Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2320TermPos : ∀ x ∈ L2320Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2320Ctx) L2320W_le L2320W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2320Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2320Shape pshapes_len)
    L2320Shape hpos hfoldPS L2320Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2320Bank {x : Fin 6 → ℝ} (hx : x ∈ L2320Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2320TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2321 -/

def L2321Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2321Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2321Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2321Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2321Cert : NLICert6 := mkRad2Cert L2321Lo L2321Hi L2321Cq L2321Wq

def L2321W : Fin 6 → PInt := rad2W L2321Cert

theorem L2321W_le : ∀ i, (L2321Cert.wq i).toQ ≤ (L2321W i).toQ := rad2W_le _

theorem L2321W_nonneg : ∀ i, 0 ≤ (L2321Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2321Wq i).toQ := by fin_cases i <;> norm_num [L2321Wq, QR.toQ]
  exact h

theorem L2321Shape : L2321Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2321Hlo : ∀ i, ((L2321Lo i).toQ : ℝ) ≤ ((L2321Cq i).toQ : ℝ) := by
  intro i
  have h : (L2321Lo i).toQ ≤ (L2321Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2321Hhi : ∀ i, ((L2321Cq i).toQ : ℝ) ≤ ((L2321Hi i).toQ : ℝ) := by
  intro i
  have h : (L2321Cq i).toQ ≤ (L2321Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2321Hwlo : ∀ i, ((L2321Cq i).toQ : ℝ) - ((L2321Lo i).toQ : ℝ) ≤ ((L2321Wq i).toQ : ℝ) := by
  intro i
  have h : (L2321Cq i).toQ - (L2321Lo i).toQ ≤ (L2321Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2321Hwhi : ∀ i, ((L2321Hi i).toQ : ℝ) - ((L2321Cq i).toQ : ℝ) ≤ ((L2321Wq i).toQ : ℝ) := by
  intro i
  have h : (L2321Hi i).toQ - (L2321Cq i).toQ ≤ (L2321Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2321Ctx : NLCtx L2321Cert :=
  mkCtx L2321Cert L2321Hlo L2321Hhi L2321Hwlo L2321Hwhi

/-- **The packed terminal accepts `L2321`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2321Term : pCheckTerm L2321W L2321Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2321TermPos : ∀ x ∈ L2321Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2321Ctx) L2321W_le L2321W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2321Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2321Shape pshapes_len)
    L2321Shape hpos hfoldPS L2321Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2321Bank {x : Fin 6 → ℝ} (hx : x ∈ L2321Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2321TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2322 -/

def L2322Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2322Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2322Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2322Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2322Cert : NLICert6 := mkRad2Cert L2322Lo L2322Hi L2322Cq L2322Wq

def L2322W : Fin 6 → PInt := rad2W L2322Cert

theorem L2322W_le : ∀ i, (L2322Cert.wq i).toQ ≤ (L2322W i).toQ := rad2W_le _

theorem L2322W_nonneg : ∀ i, 0 ≤ (L2322Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2322Wq i).toQ := by fin_cases i <;> norm_num [L2322Wq, QR.toQ]
  exact h

theorem L2322Shape : L2322Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2322Hlo : ∀ i, ((L2322Lo i).toQ : ℝ) ≤ ((L2322Cq i).toQ : ℝ) := by
  intro i
  have h : (L2322Lo i).toQ ≤ (L2322Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2322Hhi : ∀ i, ((L2322Cq i).toQ : ℝ) ≤ ((L2322Hi i).toQ : ℝ) := by
  intro i
  have h : (L2322Cq i).toQ ≤ (L2322Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2322Hwlo : ∀ i, ((L2322Cq i).toQ : ℝ) - ((L2322Lo i).toQ : ℝ) ≤ ((L2322Wq i).toQ : ℝ) := by
  intro i
  have h : (L2322Cq i).toQ - (L2322Lo i).toQ ≤ (L2322Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2322Hwhi : ∀ i, ((L2322Hi i).toQ : ℝ) - ((L2322Cq i).toQ : ℝ) ≤ ((L2322Wq i).toQ : ℝ) := by
  intro i
  have h : (L2322Hi i).toQ - (L2322Cq i).toQ ≤ (L2322Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2322Ctx : NLCtx L2322Cert :=
  mkCtx L2322Cert L2322Hlo L2322Hhi L2322Hwlo L2322Hwhi

/-- **The packed terminal accepts `L2322`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2322Term : pCheckTerm L2322W L2322Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2322TermPos : ∀ x ∈ L2322Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2322Ctx) L2322W_le L2322W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2322Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2322Shape pshapes_len)
    L2322Shape hpos hfoldPS L2322Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2322Bank {x : Fin 6 → ℝ} (hx : x ∈ L2322Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2322TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2323 -/

def L2323Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2323Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2323Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2323Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2323Cert : NLICert6 := mkRad2Cert L2323Lo L2323Hi L2323Cq L2323Wq

def L2323W : Fin 6 → PInt := rad2W L2323Cert

theorem L2323W_le : ∀ i, (L2323Cert.wq i).toQ ≤ (L2323W i).toQ := rad2W_le _

theorem L2323W_nonneg : ∀ i, 0 ≤ (L2323Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2323Wq i).toQ := by fin_cases i <;> norm_num [L2323Wq, QR.toQ]
  exact h

theorem L2323Shape : L2323Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2323Hlo : ∀ i, ((L2323Lo i).toQ : ℝ) ≤ ((L2323Cq i).toQ : ℝ) := by
  intro i
  have h : (L2323Lo i).toQ ≤ (L2323Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2323Hhi : ∀ i, ((L2323Cq i).toQ : ℝ) ≤ ((L2323Hi i).toQ : ℝ) := by
  intro i
  have h : (L2323Cq i).toQ ≤ (L2323Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2323Hwlo : ∀ i, ((L2323Cq i).toQ : ℝ) - ((L2323Lo i).toQ : ℝ) ≤ ((L2323Wq i).toQ : ℝ) := by
  intro i
  have h : (L2323Cq i).toQ - (L2323Lo i).toQ ≤ (L2323Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2323Hwhi : ∀ i, ((L2323Hi i).toQ : ℝ) - ((L2323Cq i).toQ : ℝ) ≤ ((L2323Wq i).toQ : ℝ) := by
  intro i
  have h : (L2323Hi i).toQ - (L2323Cq i).toQ ≤ (L2323Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2323Ctx : NLCtx L2323Cert :=
  mkCtx L2323Cert L2323Hlo L2323Hhi L2323Hwlo L2323Hwhi

/-- **The packed terminal accepts `L2323`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2323Term : pCheckTerm L2323W L2323Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2323TermPos : ∀ x ∈ L2323Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2323Ctx) L2323W_le L2323W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2323Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2323Shape pshapes_len)
    L2323Shape hpos hfoldPS L2323Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2323Bank {x : Fin 6 → ℝ} (hx : x ∈ L2323Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2323TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2324 -/

def L2324Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2324Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2324Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2324Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2324Cert : NLICert6 := mkRad2Cert L2324Lo L2324Hi L2324Cq L2324Wq

def L2324W : Fin 6 → PInt := rad2W L2324Cert

theorem L2324W_le : ∀ i, (L2324Cert.wq i).toQ ≤ (L2324W i).toQ := rad2W_le _

theorem L2324W_nonneg : ∀ i, 0 ≤ (L2324Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2324Wq i).toQ := by fin_cases i <;> norm_num [L2324Wq, QR.toQ]
  exact h

theorem L2324Shape : L2324Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2324Hlo : ∀ i, ((L2324Lo i).toQ : ℝ) ≤ ((L2324Cq i).toQ : ℝ) := by
  intro i
  have h : (L2324Lo i).toQ ≤ (L2324Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2324Hhi : ∀ i, ((L2324Cq i).toQ : ℝ) ≤ ((L2324Hi i).toQ : ℝ) := by
  intro i
  have h : (L2324Cq i).toQ ≤ (L2324Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2324Hwlo : ∀ i, ((L2324Cq i).toQ : ℝ) - ((L2324Lo i).toQ : ℝ) ≤ ((L2324Wq i).toQ : ℝ) := by
  intro i
  have h : (L2324Cq i).toQ - (L2324Lo i).toQ ≤ (L2324Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2324Hwhi : ∀ i, ((L2324Hi i).toQ : ℝ) - ((L2324Cq i).toQ : ℝ) ≤ ((L2324Wq i).toQ : ℝ) := by
  intro i
  have h : (L2324Hi i).toQ - (L2324Cq i).toQ ≤ (L2324Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2324Ctx : NLCtx L2324Cert :=
  mkCtx L2324Cert L2324Hlo L2324Hhi L2324Hwlo L2324Hwhi

/-- **The packed terminal accepts `L2324`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2324Term : pCheckTerm L2324W L2324Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2324TermPos : ∀ x ∈ L2324Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2324Ctx) L2324W_le L2324W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2324Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2324Shape pshapes_len)
    L2324Shape hpos hfoldPS L2324Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2324Bank {x : Fin 6 → ℝ} (hx : x ∈ L2324Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2324TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2325 -/

def L2325Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2325Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2325Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2325Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2325Cert : NLICert6 := mkRad2Cert L2325Lo L2325Hi L2325Cq L2325Wq

def L2325W : Fin 6 → PInt := rad2W L2325Cert

theorem L2325W_le : ∀ i, (L2325Cert.wq i).toQ ≤ (L2325W i).toQ := rad2W_le _

theorem L2325W_nonneg : ∀ i, 0 ≤ (L2325Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2325Wq i).toQ := by fin_cases i <;> norm_num [L2325Wq, QR.toQ]
  exact h

theorem L2325Shape : L2325Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2325Hlo : ∀ i, ((L2325Lo i).toQ : ℝ) ≤ ((L2325Cq i).toQ : ℝ) := by
  intro i
  have h : (L2325Lo i).toQ ≤ (L2325Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2325Hhi : ∀ i, ((L2325Cq i).toQ : ℝ) ≤ ((L2325Hi i).toQ : ℝ) := by
  intro i
  have h : (L2325Cq i).toQ ≤ (L2325Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2325Hwlo : ∀ i, ((L2325Cq i).toQ : ℝ) - ((L2325Lo i).toQ : ℝ) ≤ ((L2325Wq i).toQ : ℝ) := by
  intro i
  have h : (L2325Cq i).toQ - (L2325Lo i).toQ ≤ (L2325Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2325Hwhi : ∀ i, ((L2325Hi i).toQ : ℝ) - ((L2325Cq i).toQ : ℝ) ≤ ((L2325Wq i).toQ : ℝ) := by
  intro i
  have h : (L2325Hi i).toQ - (L2325Cq i).toQ ≤ (L2325Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2325Ctx : NLCtx L2325Cert :=
  mkCtx L2325Cert L2325Hlo L2325Hhi L2325Hwlo L2325Hwhi

/-- **The packed terminal accepts `L2325`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2325Term : pCheckTerm L2325W L2325Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2325TermPos : ∀ x ∈ L2325Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2325Ctx) L2325W_le L2325W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2325Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2325Shape pshapes_len)
    L2325Shape hpos hfoldPS L2325Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2325Bank {x : Fin 6 → ℝ} (hx : x ∈ L2325Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2325TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2326 -/

def L2326Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2326Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2326Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2326Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2326Cert : NLICert6 := mkRad2Cert L2326Lo L2326Hi L2326Cq L2326Wq

def L2326W : Fin 6 → PInt := rad2W L2326Cert

theorem L2326W_le : ∀ i, (L2326Cert.wq i).toQ ≤ (L2326W i).toQ := rad2W_le _

theorem L2326W_nonneg : ∀ i, 0 ≤ (L2326Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2326Wq i).toQ := by fin_cases i <;> norm_num [L2326Wq, QR.toQ]
  exact h

theorem L2326Shape : L2326Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2326Hlo : ∀ i, ((L2326Lo i).toQ : ℝ) ≤ ((L2326Cq i).toQ : ℝ) := by
  intro i
  have h : (L2326Lo i).toQ ≤ (L2326Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2326Hhi : ∀ i, ((L2326Cq i).toQ : ℝ) ≤ ((L2326Hi i).toQ : ℝ) := by
  intro i
  have h : (L2326Cq i).toQ ≤ (L2326Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2326Hwlo : ∀ i, ((L2326Cq i).toQ : ℝ) - ((L2326Lo i).toQ : ℝ) ≤ ((L2326Wq i).toQ : ℝ) := by
  intro i
  have h : (L2326Cq i).toQ - (L2326Lo i).toQ ≤ (L2326Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2326Hwhi : ∀ i, ((L2326Hi i).toQ : ℝ) - ((L2326Cq i).toQ : ℝ) ≤ ((L2326Wq i).toQ : ℝ) := by
  intro i
  have h : (L2326Hi i).toQ - (L2326Cq i).toQ ≤ (L2326Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2326Ctx : NLCtx L2326Cert :=
  mkCtx L2326Cert L2326Hlo L2326Hhi L2326Hwlo L2326Hwhi

/-- **The packed terminal accepts `L2326`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2326Term : pCheckTerm L2326W L2326Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2326TermPos : ∀ x ∈ L2326Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2326Ctx) L2326W_le L2326W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2326Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2326Shape pshapes_len)
    L2326Shape hpos hfoldPS L2326Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2326Bank {x : Fin 6 → ℝ} (hx : x ∈ L2326Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2326TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2327 -/

def L2327Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2327Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2327Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2327Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2327Cert : NLICert6 := mkRad2Cert L2327Lo L2327Hi L2327Cq L2327Wq

def L2327W : Fin 6 → PInt := rad2W L2327Cert

theorem L2327W_le : ∀ i, (L2327Cert.wq i).toQ ≤ (L2327W i).toQ := rad2W_le _

theorem L2327W_nonneg : ∀ i, 0 ≤ (L2327Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2327Wq i).toQ := by fin_cases i <;> norm_num [L2327Wq, QR.toQ]
  exact h

theorem L2327Shape : L2327Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2327Hlo : ∀ i, ((L2327Lo i).toQ : ℝ) ≤ ((L2327Cq i).toQ : ℝ) := by
  intro i
  have h : (L2327Lo i).toQ ≤ (L2327Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2327Hhi : ∀ i, ((L2327Cq i).toQ : ℝ) ≤ ((L2327Hi i).toQ : ℝ) := by
  intro i
  have h : (L2327Cq i).toQ ≤ (L2327Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2327Hwlo : ∀ i, ((L2327Cq i).toQ : ℝ) - ((L2327Lo i).toQ : ℝ) ≤ ((L2327Wq i).toQ : ℝ) := by
  intro i
  have h : (L2327Cq i).toQ - (L2327Lo i).toQ ≤ (L2327Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2327Hwhi : ∀ i, ((L2327Hi i).toQ : ℝ) - ((L2327Cq i).toQ : ℝ) ≤ ((L2327Wq i).toQ : ℝ) := by
  intro i
  have h : (L2327Hi i).toQ - (L2327Cq i).toQ ≤ (L2327Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2327Ctx : NLCtx L2327Cert :=
  mkCtx L2327Cert L2327Hlo L2327Hhi L2327Hwlo L2327Hwhi

/-- **The packed terminal accepts `L2327`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2327Term : pCheckTerm L2327W L2327Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2327TermPos : ∀ x ∈ L2327Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2327Ctx) L2327W_le L2327W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2327Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2327Shape pshapes_len)
    L2327Shape hpos hfoldPS L2327Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2327Bank {x : Fin 6 → ℝ} (hx : x ∈ L2327Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2327TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2328 -/

def L2328Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2328Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2328Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2328Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2328Cert : NLICert6 := mkRad2Cert L2328Lo L2328Hi L2328Cq L2328Wq

def L2328W : Fin 6 → PInt := rad2W L2328Cert

theorem L2328W_le : ∀ i, (L2328Cert.wq i).toQ ≤ (L2328W i).toQ := rad2W_le _

theorem L2328W_nonneg : ∀ i, 0 ≤ (L2328Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2328Wq i).toQ := by fin_cases i <;> norm_num [L2328Wq, QR.toQ]
  exact h

theorem L2328Shape : L2328Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2328Hlo : ∀ i, ((L2328Lo i).toQ : ℝ) ≤ ((L2328Cq i).toQ : ℝ) := by
  intro i
  have h : (L2328Lo i).toQ ≤ (L2328Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2328Hhi : ∀ i, ((L2328Cq i).toQ : ℝ) ≤ ((L2328Hi i).toQ : ℝ) := by
  intro i
  have h : (L2328Cq i).toQ ≤ (L2328Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2328Hwlo : ∀ i, ((L2328Cq i).toQ : ℝ) - ((L2328Lo i).toQ : ℝ) ≤ ((L2328Wq i).toQ : ℝ) := by
  intro i
  have h : (L2328Cq i).toQ - (L2328Lo i).toQ ≤ (L2328Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2328Hwhi : ∀ i, ((L2328Hi i).toQ : ℝ) - ((L2328Cq i).toQ : ℝ) ≤ ((L2328Wq i).toQ : ℝ) := by
  intro i
  have h : (L2328Hi i).toQ - (L2328Cq i).toQ ≤ (L2328Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2328Ctx : NLCtx L2328Cert :=
  mkCtx L2328Cert L2328Hlo L2328Hhi L2328Hwlo L2328Hwhi

/-- **The packed terminal accepts `L2328`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2328Term : pCheckTerm L2328W L2328Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2328TermPos : ∀ x ∈ L2328Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2328Ctx) L2328W_le L2328W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2328Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2328Shape pshapes_len)
    L2328Shape hpos hfoldPS L2328Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2328Bank {x : Fin 6 → ℝ} (hx : x ∈ L2328Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2328TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2329 -/

def L2329Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2329Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2329Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2329Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2329Cert : NLICert6 := mkRad2Cert L2329Lo L2329Hi L2329Cq L2329Wq

def L2329W : Fin 6 → PInt := rad2W L2329Cert

theorem L2329W_le : ∀ i, (L2329Cert.wq i).toQ ≤ (L2329W i).toQ := rad2W_le _

theorem L2329W_nonneg : ∀ i, 0 ≤ (L2329Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2329Wq i).toQ := by fin_cases i <;> norm_num [L2329Wq, QR.toQ]
  exact h

theorem L2329Shape : L2329Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2329Hlo : ∀ i, ((L2329Lo i).toQ : ℝ) ≤ ((L2329Cq i).toQ : ℝ) := by
  intro i
  have h : (L2329Lo i).toQ ≤ (L2329Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2329Hhi : ∀ i, ((L2329Cq i).toQ : ℝ) ≤ ((L2329Hi i).toQ : ℝ) := by
  intro i
  have h : (L2329Cq i).toQ ≤ (L2329Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2329Hwlo : ∀ i, ((L2329Cq i).toQ : ℝ) - ((L2329Lo i).toQ : ℝ) ≤ ((L2329Wq i).toQ : ℝ) := by
  intro i
  have h : (L2329Cq i).toQ - (L2329Lo i).toQ ≤ (L2329Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2329Hwhi : ∀ i, ((L2329Hi i).toQ : ℝ) - ((L2329Cq i).toQ : ℝ) ≤ ((L2329Wq i).toQ : ℝ) := by
  intro i
  have h : (L2329Hi i).toQ - (L2329Cq i).toQ ≤ (L2329Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2329Ctx : NLCtx L2329Cert :=
  mkCtx L2329Cert L2329Hlo L2329Hhi L2329Hwlo L2329Hwhi

/-- **The packed terminal accepts `L2329`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2329Term : pCheckTerm L2329W L2329Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2329TermPos : ∀ x ∈ L2329Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2329Ctx) L2329W_le L2329W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2329Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2329Shape pshapes_len)
    L2329Shape hpos hfoldPS L2329Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2329Bank {x : Fin 6 → ℝ} (hx : x ∈ L2329Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2329TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2330 -/

def L2330Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2330Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2330Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2330Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2330Cert : NLICert6 := mkRad2Cert L2330Lo L2330Hi L2330Cq L2330Wq

def L2330W : Fin 6 → PInt := rad2W L2330Cert

theorem L2330W_le : ∀ i, (L2330Cert.wq i).toQ ≤ (L2330W i).toQ := rad2W_le _

theorem L2330W_nonneg : ∀ i, 0 ≤ (L2330Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2330Wq i).toQ := by fin_cases i <;> norm_num [L2330Wq, QR.toQ]
  exact h

theorem L2330Shape : L2330Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2330Hlo : ∀ i, ((L2330Lo i).toQ : ℝ) ≤ ((L2330Cq i).toQ : ℝ) := by
  intro i
  have h : (L2330Lo i).toQ ≤ (L2330Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2330Hhi : ∀ i, ((L2330Cq i).toQ : ℝ) ≤ ((L2330Hi i).toQ : ℝ) := by
  intro i
  have h : (L2330Cq i).toQ ≤ (L2330Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2330Hwlo : ∀ i, ((L2330Cq i).toQ : ℝ) - ((L2330Lo i).toQ : ℝ) ≤ ((L2330Wq i).toQ : ℝ) := by
  intro i
  have h : (L2330Cq i).toQ - (L2330Lo i).toQ ≤ (L2330Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2330Hwhi : ∀ i, ((L2330Hi i).toQ : ℝ) - ((L2330Cq i).toQ : ℝ) ≤ ((L2330Wq i).toQ : ℝ) := by
  intro i
  have h : (L2330Hi i).toQ - (L2330Cq i).toQ ≤ (L2330Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2330Ctx : NLCtx L2330Cert :=
  mkCtx L2330Cert L2330Hlo L2330Hhi L2330Hwlo L2330Hwhi

/-- **The packed terminal accepts `L2330`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2330Term : pCheckTerm L2330W L2330Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2330TermPos : ∀ x ∈ L2330Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2330Ctx) L2330W_le L2330W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2330Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2330Shape pshapes_len)
    L2330Shape hpos hfoldPS L2330Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2330Bank {x : Fin 6 → ℝ} (hx : x ∈ L2330Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2330TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2331 -/

def L2331Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2331Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2331Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2331Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2331Cert : NLICert6 := mkRad2Cert L2331Lo L2331Hi L2331Cq L2331Wq

def L2331W : Fin 6 → PInt := rad2W L2331Cert

theorem L2331W_le : ∀ i, (L2331Cert.wq i).toQ ≤ (L2331W i).toQ := rad2W_le _

theorem L2331W_nonneg : ∀ i, 0 ≤ (L2331Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2331Wq i).toQ := by fin_cases i <;> norm_num [L2331Wq, QR.toQ]
  exact h

theorem L2331Shape : L2331Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2331Hlo : ∀ i, ((L2331Lo i).toQ : ℝ) ≤ ((L2331Cq i).toQ : ℝ) := by
  intro i
  have h : (L2331Lo i).toQ ≤ (L2331Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2331Hhi : ∀ i, ((L2331Cq i).toQ : ℝ) ≤ ((L2331Hi i).toQ : ℝ) := by
  intro i
  have h : (L2331Cq i).toQ ≤ (L2331Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2331Hwlo : ∀ i, ((L2331Cq i).toQ : ℝ) - ((L2331Lo i).toQ : ℝ) ≤ ((L2331Wq i).toQ : ℝ) := by
  intro i
  have h : (L2331Cq i).toQ - (L2331Lo i).toQ ≤ (L2331Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2331Hwhi : ∀ i, ((L2331Hi i).toQ : ℝ) - ((L2331Cq i).toQ : ℝ) ≤ ((L2331Wq i).toQ : ℝ) := by
  intro i
  have h : (L2331Hi i).toQ - (L2331Cq i).toQ ≤ (L2331Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2331Ctx : NLCtx L2331Cert :=
  mkCtx L2331Cert L2331Hlo L2331Hhi L2331Hwlo L2331Hwhi

/-- **The packed terminal accepts `L2331`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2331Term : pCheckTerm L2331W L2331Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2331TermPos : ∀ x ∈ L2331Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2331Ctx) L2331W_le L2331W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2331Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2331Shape pshapes_len)
    L2331Shape hpos hfoldPS L2331Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2331Bank {x : Fin 6 → ℝ} (hx : x ∈ L2331Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2331TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2332 -/

def L2332Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2332Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2332Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2332Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2332Cert : NLICert6 := mkRad2Cert L2332Lo L2332Hi L2332Cq L2332Wq

def L2332W : Fin 6 → PInt := rad2W L2332Cert

theorem L2332W_le : ∀ i, (L2332Cert.wq i).toQ ≤ (L2332W i).toQ := rad2W_le _

theorem L2332W_nonneg : ∀ i, 0 ≤ (L2332Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2332Wq i).toQ := by fin_cases i <;> norm_num [L2332Wq, QR.toQ]
  exact h

theorem L2332Shape : L2332Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2332Hlo : ∀ i, ((L2332Lo i).toQ : ℝ) ≤ ((L2332Cq i).toQ : ℝ) := by
  intro i
  have h : (L2332Lo i).toQ ≤ (L2332Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2332Hhi : ∀ i, ((L2332Cq i).toQ : ℝ) ≤ ((L2332Hi i).toQ : ℝ) := by
  intro i
  have h : (L2332Cq i).toQ ≤ (L2332Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2332Hwlo : ∀ i, ((L2332Cq i).toQ : ℝ) - ((L2332Lo i).toQ : ℝ) ≤ ((L2332Wq i).toQ : ℝ) := by
  intro i
  have h : (L2332Cq i).toQ - (L2332Lo i).toQ ≤ (L2332Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2332Hwhi : ∀ i, ((L2332Hi i).toQ : ℝ) - ((L2332Cq i).toQ : ℝ) ≤ ((L2332Wq i).toQ : ℝ) := by
  intro i
  have h : (L2332Hi i).toQ - (L2332Cq i).toQ ≤ (L2332Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2332Ctx : NLCtx L2332Cert :=
  mkCtx L2332Cert L2332Hlo L2332Hhi L2332Hwlo L2332Hwhi

/-- **The packed terminal accepts `L2332`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2332Term : pCheckTerm L2332W L2332Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2332TermPos : ∀ x ∈ L2332Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2332Ctx) L2332W_le L2332W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2332Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2332Shape pshapes_len)
    L2332Shape hpos hfoldPS L2332Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2332Bank {x : Fin 6 → ℝ} (hx : x ∈ L2332Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2332TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2333 -/

def L2333Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2333Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2333Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2333Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2333Cert : NLICert6 := mkRad2Cert L2333Lo L2333Hi L2333Cq L2333Wq

def L2333W : Fin 6 → PInt := rad2W L2333Cert

theorem L2333W_le : ∀ i, (L2333Cert.wq i).toQ ≤ (L2333W i).toQ := rad2W_le _

theorem L2333W_nonneg : ∀ i, 0 ≤ (L2333Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2333Wq i).toQ := by fin_cases i <;> norm_num [L2333Wq, QR.toQ]
  exact h

theorem L2333Shape : L2333Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2333Hlo : ∀ i, ((L2333Lo i).toQ : ℝ) ≤ ((L2333Cq i).toQ : ℝ) := by
  intro i
  have h : (L2333Lo i).toQ ≤ (L2333Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2333Hhi : ∀ i, ((L2333Cq i).toQ : ℝ) ≤ ((L2333Hi i).toQ : ℝ) := by
  intro i
  have h : (L2333Cq i).toQ ≤ (L2333Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2333Hwlo : ∀ i, ((L2333Cq i).toQ : ℝ) - ((L2333Lo i).toQ : ℝ) ≤ ((L2333Wq i).toQ : ℝ) := by
  intro i
  have h : (L2333Cq i).toQ - (L2333Lo i).toQ ≤ (L2333Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2333Hwhi : ∀ i, ((L2333Hi i).toQ : ℝ) - ((L2333Cq i).toQ : ℝ) ≤ ((L2333Wq i).toQ : ℝ) := by
  intro i
  have h : (L2333Hi i).toQ - (L2333Cq i).toQ ≤ (L2333Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2333Ctx : NLCtx L2333Cert :=
  mkCtx L2333Cert L2333Hlo L2333Hhi L2333Hwlo L2333Hwhi

/-- **The packed terminal accepts `L2333`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2333Term : pCheckTerm L2333W L2333Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2333TermPos : ∀ x ∈ L2333Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2333Ctx) L2333W_le L2333W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2333Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2333Shape pshapes_len)
    L2333Shape hpos hfoldPS L2333Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2333Bank {x : Fin 6 → ℝ} (hx : x ∈ L2333Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2333TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2334 -/

def L2334Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2334Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2334Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2334Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2334Cert : NLICert6 := mkRad2Cert L2334Lo L2334Hi L2334Cq L2334Wq

def L2334W : Fin 6 → PInt := rad2W L2334Cert

theorem L2334W_le : ∀ i, (L2334Cert.wq i).toQ ≤ (L2334W i).toQ := rad2W_le _

theorem L2334W_nonneg : ∀ i, 0 ≤ (L2334Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2334Wq i).toQ := by fin_cases i <;> norm_num [L2334Wq, QR.toQ]
  exact h

theorem L2334Shape : L2334Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2334Hlo : ∀ i, ((L2334Lo i).toQ : ℝ) ≤ ((L2334Cq i).toQ : ℝ) := by
  intro i
  have h : (L2334Lo i).toQ ≤ (L2334Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2334Hhi : ∀ i, ((L2334Cq i).toQ : ℝ) ≤ ((L2334Hi i).toQ : ℝ) := by
  intro i
  have h : (L2334Cq i).toQ ≤ (L2334Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2334Hwlo : ∀ i, ((L2334Cq i).toQ : ℝ) - ((L2334Lo i).toQ : ℝ) ≤ ((L2334Wq i).toQ : ℝ) := by
  intro i
  have h : (L2334Cq i).toQ - (L2334Lo i).toQ ≤ (L2334Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2334Hwhi : ∀ i, ((L2334Hi i).toQ : ℝ) - ((L2334Cq i).toQ : ℝ) ≤ ((L2334Wq i).toQ : ℝ) := by
  intro i
  have h : (L2334Hi i).toQ - (L2334Cq i).toQ ≤ (L2334Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2334Ctx : NLCtx L2334Cert :=
  mkCtx L2334Cert L2334Hlo L2334Hhi L2334Hwlo L2334Hwhi

/-- **The packed terminal accepts `L2334`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2334Term : pCheckTerm L2334W L2334Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2334TermPos : ∀ x ∈ L2334Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2334Ctx) L2334W_le L2334W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2334Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2334Shape pshapes_len)
    L2334Shape hpos hfoldPS L2334Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2334Bank {x : Fin 6 → ℝ} (hx : x ∈ L2334Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2334TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2335 -/

def L2335Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2335Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2335Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2335Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2335Cert : NLICert6 := mkRad2Cert L2335Lo L2335Hi L2335Cq L2335Wq

def L2335W : Fin 6 → PInt := rad2W L2335Cert

theorem L2335W_le : ∀ i, (L2335Cert.wq i).toQ ≤ (L2335W i).toQ := rad2W_le _

theorem L2335W_nonneg : ∀ i, 0 ≤ (L2335Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2335Wq i).toQ := by fin_cases i <;> norm_num [L2335Wq, QR.toQ]
  exact h

theorem L2335Shape : L2335Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2335Hlo : ∀ i, ((L2335Lo i).toQ : ℝ) ≤ ((L2335Cq i).toQ : ℝ) := by
  intro i
  have h : (L2335Lo i).toQ ≤ (L2335Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2335Hhi : ∀ i, ((L2335Cq i).toQ : ℝ) ≤ ((L2335Hi i).toQ : ℝ) := by
  intro i
  have h : (L2335Cq i).toQ ≤ (L2335Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2335Hwlo : ∀ i, ((L2335Cq i).toQ : ℝ) - ((L2335Lo i).toQ : ℝ) ≤ ((L2335Wq i).toQ : ℝ) := by
  intro i
  have h : (L2335Cq i).toQ - (L2335Lo i).toQ ≤ (L2335Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2335Hwhi : ∀ i, ((L2335Hi i).toQ : ℝ) - ((L2335Cq i).toQ : ℝ) ≤ ((L2335Wq i).toQ : ℝ) := by
  intro i
  have h : (L2335Hi i).toQ - (L2335Cq i).toQ ≤ (L2335Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2335Ctx : NLCtx L2335Cert :=
  mkCtx L2335Cert L2335Hlo L2335Hhi L2335Hwlo L2335Hwhi

/-- **The packed terminal accepts `L2335`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2335Term : pCheckTerm L2335W L2335Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2335TermPos : ∀ x ∈ L2335Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2335Ctx) L2335W_le L2335W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2335Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2335Shape pshapes_len)
    L2335Shape hpos hfoldPS L2335Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2335Bank {x : Fin 6 → ℝ} (hx : x ∈ L2335Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2335TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
