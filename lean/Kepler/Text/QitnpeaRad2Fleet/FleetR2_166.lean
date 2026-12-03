/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_166 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2656 -/

def L2656Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2656Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2656Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2656Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2656Cert : NLICert6 := mkRad2Cert L2656Lo L2656Hi L2656Cq L2656Wq

def L2656W : Fin 6 → PInt := rad2W L2656Cert

theorem L2656W_le : ∀ i, (L2656Cert.wq i).toQ ≤ (L2656W i).toQ := rad2W_le _

theorem L2656W_nonneg : ∀ i, 0 ≤ (L2656Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2656Wq i).toQ := by fin_cases i <;> norm_num [L2656Wq, QR.toQ]
  exact h

theorem L2656Shape : L2656Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2656Hlo : ∀ i, ((L2656Lo i).toQ : ℝ) ≤ ((L2656Cq i).toQ : ℝ) := by
  intro i
  have h : (L2656Lo i).toQ ≤ (L2656Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2656Hhi : ∀ i, ((L2656Cq i).toQ : ℝ) ≤ ((L2656Hi i).toQ : ℝ) := by
  intro i
  have h : (L2656Cq i).toQ ≤ (L2656Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2656Hwlo : ∀ i, ((L2656Cq i).toQ : ℝ) - ((L2656Lo i).toQ : ℝ) ≤ ((L2656Wq i).toQ : ℝ) := by
  intro i
  have h : (L2656Cq i).toQ - (L2656Lo i).toQ ≤ (L2656Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2656Hwhi : ∀ i, ((L2656Hi i).toQ : ℝ) - ((L2656Cq i).toQ : ℝ) ≤ ((L2656Wq i).toQ : ℝ) := by
  intro i
  have h : (L2656Hi i).toQ - (L2656Cq i).toQ ≤ (L2656Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2656Ctx : NLCtx L2656Cert :=
  mkCtx L2656Cert L2656Hlo L2656Hhi L2656Hwlo L2656Hwhi

/-- **The packed terminal accepts `L2656`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2656Term : pCheckTerm L2656W L2656Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2656TermPos : ∀ x ∈ L2656Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2656Ctx) L2656W_le L2656W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2656Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2656Shape pshapes_len)
    L2656Shape hpos hfoldPS L2656Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2656Bank {x : Fin 6 → ℝ} (hx : x ∈ L2656Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2656TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2657 -/

def L2657Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2657Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2657Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2657Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2657Cert : NLICert6 := mkRad2Cert L2657Lo L2657Hi L2657Cq L2657Wq

def L2657W : Fin 6 → PInt := rad2W L2657Cert

theorem L2657W_le : ∀ i, (L2657Cert.wq i).toQ ≤ (L2657W i).toQ := rad2W_le _

theorem L2657W_nonneg : ∀ i, 0 ≤ (L2657Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2657Wq i).toQ := by fin_cases i <;> norm_num [L2657Wq, QR.toQ]
  exact h

theorem L2657Shape : L2657Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2657Hlo : ∀ i, ((L2657Lo i).toQ : ℝ) ≤ ((L2657Cq i).toQ : ℝ) := by
  intro i
  have h : (L2657Lo i).toQ ≤ (L2657Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2657Hhi : ∀ i, ((L2657Cq i).toQ : ℝ) ≤ ((L2657Hi i).toQ : ℝ) := by
  intro i
  have h : (L2657Cq i).toQ ≤ (L2657Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2657Hwlo : ∀ i, ((L2657Cq i).toQ : ℝ) - ((L2657Lo i).toQ : ℝ) ≤ ((L2657Wq i).toQ : ℝ) := by
  intro i
  have h : (L2657Cq i).toQ - (L2657Lo i).toQ ≤ (L2657Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2657Hwhi : ∀ i, ((L2657Hi i).toQ : ℝ) - ((L2657Cq i).toQ : ℝ) ≤ ((L2657Wq i).toQ : ℝ) := by
  intro i
  have h : (L2657Hi i).toQ - (L2657Cq i).toQ ≤ (L2657Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2657Ctx : NLCtx L2657Cert :=
  mkCtx L2657Cert L2657Hlo L2657Hhi L2657Hwlo L2657Hwhi

/-- **The packed terminal accepts `L2657`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2657Term : pCheckTerm L2657W L2657Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2657TermPos : ∀ x ∈ L2657Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2657Ctx) L2657W_le L2657W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2657Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2657Shape pshapes_len)
    L2657Shape hpos hfoldPS L2657Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2657Bank {x : Fin 6 → ℝ} (hx : x ∈ L2657Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2657TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2658 -/

def L2658Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2658Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2658Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2658Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2658Cert : NLICert6 := mkRad2Cert L2658Lo L2658Hi L2658Cq L2658Wq

def L2658W : Fin 6 → PInt := rad2W L2658Cert

theorem L2658W_le : ∀ i, (L2658Cert.wq i).toQ ≤ (L2658W i).toQ := rad2W_le _

theorem L2658W_nonneg : ∀ i, 0 ≤ (L2658Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2658Wq i).toQ := by fin_cases i <;> norm_num [L2658Wq, QR.toQ]
  exact h

theorem L2658Shape : L2658Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2658Hlo : ∀ i, ((L2658Lo i).toQ : ℝ) ≤ ((L2658Cq i).toQ : ℝ) := by
  intro i
  have h : (L2658Lo i).toQ ≤ (L2658Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2658Hhi : ∀ i, ((L2658Cq i).toQ : ℝ) ≤ ((L2658Hi i).toQ : ℝ) := by
  intro i
  have h : (L2658Cq i).toQ ≤ (L2658Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2658Hwlo : ∀ i, ((L2658Cq i).toQ : ℝ) - ((L2658Lo i).toQ : ℝ) ≤ ((L2658Wq i).toQ : ℝ) := by
  intro i
  have h : (L2658Cq i).toQ - (L2658Lo i).toQ ≤ (L2658Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2658Hwhi : ∀ i, ((L2658Hi i).toQ : ℝ) - ((L2658Cq i).toQ : ℝ) ≤ ((L2658Wq i).toQ : ℝ) := by
  intro i
  have h : (L2658Hi i).toQ - (L2658Cq i).toQ ≤ (L2658Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2658Ctx : NLCtx L2658Cert :=
  mkCtx L2658Cert L2658Hlo L2658Hhi L2658Hwlo L2658Hwhi

/-- **The packed terminal accepts `L2658`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2658Term : pCheckTerm L2658W L2658Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2658TermPos : ∀ x ∈ L2658Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2658Ctx) L2658W_le L2658W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2658Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2658Shape pshapes_len)
    L2658Shape hpos hfoldPS L2658Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2658Bank {x : Fin 6 → ℝ} (hx : x ∈ L2658Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2658TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2659 -/

def L2659Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2659Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2659Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2659Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2659Cert : NLICert6 := mkRad2Cert L2659Lo L2659Hi L2659Cq L2659Wq

def L2659W : Fin 6 → PInt := rad2W L2659Cert

theorem L2659W_le : ∀ i, (L2659Cert.wq i).toQ ≤ (L2659W i).toQ := rad2W_le _

theorem L2659W_nonneg : ∀ i, 0 ≤ (L2659Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2659Wq i).toQ := by fin_cases i <;> norm_num [L2659Wq, QR.toQ]
  exact h

theorem L2659Shape : L2659Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2659Hlo : ∀ i, ((L2659Lo i).toQ : ℝ) ≤ ((L2659Cq i).toQ : ℝ) := by
  intro i
  have h : (L2659Lo i).toQ ≤ (L2659Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2659Hhi : ∀ i, ((L2659Cq i).toQ : ℝ) ≤ ((L2659Hi i).toQ : ℝ) := by
  intro i
  have h : (L2659Cq i).toQ ≤ (L2659Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2659Hwlo : ∀ i, ((L2659Cq i).toQ : ℝ) - ((L2659Lo i).toQ : ℝ) ≤ ((L2659Wq i).toQ : ℝ) := by
  intro i
  have h : (L2659Cq i).toQ - (L2659Lo i).toQ ≤ (L2659Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2659Hwhi : ∀ i, ((L2659Hi i).toQ : ℝ) - ((L2659Cq i).toQ : ℝ) ≤ ((L2659Wq i).toQ : ℝ) := by
  intro i
  have h : (L2659Hi i).toQ - (L2659Cq i).toQ ≤ (L2659Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2659Ctx : NLCtx L2659Cert :=
  mkCtx L2659Cert L2659Hlo L2659Hhi L2659Hwlo L2659Hwhi

/-- **The packed terminal accepts `L2659`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2659Term : pCheckTerm L2659W L2659Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2659TermPos : ∀ x ∈ L2659Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2659Ctx) L2659W_le L2659W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2659Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2659Shape pshapes_len)
    L2659Shape hpos hfoldPS L2659Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2659Bank {x : Fin 6 → ℝ} (hx : x ∈ L2659Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2659TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2660 -/

def L2660Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2660Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2660Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2660Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2660Cert : NLICert6 := mkRad2Cert L2660Lo L2660Hi L2660Cq L2660Wq

def L2660W : Fin 6 → PInt := rad2W L2660Cert

theorem L2660W_le : ∀ i, (L2660Cert.wq i).toQ ≤ (L2660W i).toQ := rad2W_le _

theorem L2660W_nonneg : ∀ i, 0 ≤ (L2660Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2660Wq i).toQ := by fin_cases i <;> norm_num [L2660Wq, QR.toQ]
  exact h

theorem L2660Shape : L2660Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2660Hlo : ∀ i, ((L2660Lo i).toQ : ℝ) ≤ ((L2660Cq i).toQ : ℝ) := by
  intro i
  have h : (L2660Lo i).toQ ≤ (L2660Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2660Hhi : ∀ i, ((L2660Cq i).toQ : ℝ) ≤ ((L2660Hi i).toQ : ℝ) := by
  intro i
  have h : (L2660Cq i).toQ ≤ (L2660Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2660Hwlo : ∀ i, ((L2660Cq i).toQ : ℝ) - ((L2660Lo i).toQ : ℝ) ≤ ((L2660Wq i).toQ : ℝ) := by
  intro i
  have h : (L2660Cq i).toQ - (L2660Lo i).toQ ≤ (L2660Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2660Hwhi : ∀ i, ((L2660Hi i).toQ : ℝ) - ((L2660Cq i).toQ : ℝ) ≤ ((L2660Wq i).toQ : ℝ) := by
  intro i
  have h : (L2660Hi i).toQ - (L2660Cq i).toQ ≤ (L2660Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2660Ctx : NLCtx L2660Cert :=
  mkCtx L2660Cert L2660Hlo L2660Hhi L2660Hwlo L2660Hwhi

/-- **The packed terminal accepts `L2660`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2660Term : pCheckTerm L2660W L2660Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2660TermPos : ∀ x ∈ L2660Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2660Ctx) L2660W_le L2660W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2660Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2660Shape pshapes_len)
    L2660Shape hpos hfoldPS L2660Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2660Bank {x : Fin 6 → ℝ} (hx : x ∈ L2660Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2660TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2661 -/

def L2661Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2661Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2661Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2661Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2661Cert : NLICert6 := mkRad2Cert L2661Lo L2661Hi L2661Cq L2661Wq

def L2661W : Fin 6 → PInt := rad2W L2661Cert

theorem L2661W_le : ∀ i, (L2661Cert.wq i).toQ ≤ (L2661W i).toQ := rad2W_le _

theorem L2661W_nonneg : ∀ i, 0 ≤ (L2661Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2661Wq i).toQ := by fin_cases i <;> norm_num [L2661Wq, QR.toQ]
  exact h

theorem L2661Shape : L2661Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2661Hlo : ∀ i, ((L2661Lo i).toQ : ℝ) ≤ ((L2661Cq i).toQ : ℝ) := by
  intro i
  have h : (L2661Lo i).toQ ≤ (L2661Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2661Hhi : ∀ i, ((L2661Cq i).toQ : ℝ) ≤ ((L2661Hi i).toQ : ℝ) := by
  intro i
  have h : (L2661Cq i).toQ ≤ (L2661Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2661Hwlo : ∀ i, ((L2661Cq i).toQ : ℝ) - ((L2661Lo i).toQ : ℝ) ≤ ((L2661Wq i).toQ : ℝ) := by
  intro i
  have h : (L2661Cq i).toQ - (L2661Lo i).toQ ≤ (L2661Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2661Hwhi : ∀ i, ((L2661Hi i).toQ : ℝ) - ((L2661Cq i).toQ : ℝ) ≤ ((L2661Wq i).toQ : ℝ) := by
  intro i
  have h : (L2661Hi i).toQ - (L2661Cq i).toQ ≤ (L2661Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2661Ctx : NLCtx L2661Cert :=
  mkCtx L2661Cert L2661Hlo L2661Hhi L2661Hwlo L2661Hwhi

/-- **The packed terminal accepts `L2661`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2661Term : pCheckTerm L2661W L2661Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2661TermPos : ∀ x ∈ L2661Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2661Ctx) L2661W_le L2661W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2661Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2661Shape pshapes_len)
    L2661Shape hpos hfoldPS L2661Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2661Bank {x : Fin 6 → ℝ} (hx : x ∈ L2661Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2661TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2662 -/

def L2662Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2662Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2662Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2662Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2662Cert : NLICert6 := mkRad2Cert L2662Lo L2662Hi L2662Cq L2662Wq

def L2662W : Fin 6 → PInt := rad2W L2662Cert

theorem L2662W_le : ∀ i, (L2662Cert.wq i).toQ ≤ (L2662W i).toQ := rad2W_le _

theorem L2662W_nonneg : ∀ i, 0 ≤ (L2662Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2662Wq i).toQ := by fin_cases i <;> norm_num [L2662Wq, QR.toQ]
  exact h

theorem L2662Shape : L2662Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2662Hlo : ∀ i, ((L2662Lo i).toQ : ℝ) ≤ ((L2662Cq i).toQ : ℝ) := by
  intro i
  have h : (L2662Lo i).toQ ≤ (L2662Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2662Hhi : ∀ i, ((L2662Cq i).toQ : ℝ) ≤ ((L2662Hi i).toQ : ℝ) := by
  intro i
  have h : (L2662Cq i).toQ ≤ (L2662Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2662Hwlo : ∀ i, ((L2662Cq i).toQ : ℝ) - ((L2662Lo i).toQ : ℝ) ≤ ((L2662Wq i).toQ : ℝ) := by
  intro i
  have h : (L2662Cq i).toQ - (L2662Lo i).toQ ≤ (L2662Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2662Hwhi : ∀ i, ((L2662Hi i).toQ : ℝ) - ((L2662Cq i).toQ : ℝ) ≤ ((L2662Wq i).toQ : ℝ) := by
  intro i
  have h : (L2662Hi i).toQ - (L2662Cq i).toQ ≤ (L2662Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2662Ctx : NLCtx L2662Cert :=
  mkCtx L2662Cert L2662Hlo L2662Hhi L2662Hwlo L2662Hwhi

/-- **The packed terminal accepts `L2662`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2662Term : pCheckTerm L2662W L2662Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2662TermPos : ∀ x ∈ L2662Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2662Ctx) L2662W_le L2662W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2662Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2662Shape pshapes_len)
    L2662Shape hpos hfoldPS L2662Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2662Bank {x : Fin 6 → ℝ} (hx : x ∈ L2662Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2662TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2663 -/

def L2663Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2663Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2663Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2663Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2663Cert : NLICert6 := mkRad2Cert L2663Lo L2663Hi L2663Cq L2663Wq

def L2663W : Fin 6 → PInt := rad2W L2663Cert

theorem L2663W_le : ∀ i, (L2663Cert.wq i).toQ ≤ (L2663W i).toQ := rad2W_le _

theorem L2663W_nonneg : ∀ i, 0 ≤ (L2663Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2663Wq i).toQ := by fin_cases i <;> norm_num [L2663Wq, QR.toQ]
  exact h

theorem L2663Shape : L2663Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2663Hlo : ∀ i, ((L2663Lo i).toQ : ℝ) ≤ ((L2663Cq i).toQ : ℝ) := by
  intro i
  have h : (L2663Lo i).toQ ≤ (L2663Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2663Hhi : ∀ i, ((L2663Cq i).toQ : ℝ) ≤ ((L2663Hi i).toQ : ℝ) := by
  intro i
  have h : (L2663Cq i).toQ ≤ (L2663Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2663Hwlo : ∀ i, ((L2663Cq i).toQ : ℝ) - ((L2663Lo i).toQ : ℝ) ≤ ((L2663Wq i).toQ : ℝ) := by
  intro i
  have h : (L2663Cq i).toQ - (L2663Lo i).toQ ≤ (L2663Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2663Hwhi : ∀ i, ((L2663Hi i).toQ : ℝ) - ((L2663Cq i).toQ : ℝ) ≤ ((L2663Wq i).toQ : ℝ) := by
  intro i
  have h : (L2663Hi i).toQ - (L2663Cq i).toQ ≤ (L2663Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2663Ctx : NLCtx L2663Cert :=
  mkCtx L2663Cert L2663Hlo L2663Hhi L2663Hwlo L2663Hwhi

/-- **The packed terminal accepts `L2663`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2663Term : pCheckTerm L2663W L2663Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2663TermPos : ∀ x ∈ L2663Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2663Ctx) L2663W_le L2663W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2663Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2663Shape pshapes_len)
    L2663Shape hpos hfoldPS L2663Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2663Bank {x : Fin 6 → ℝ} (hx : x ∈ L2663Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2663TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2664 -/

def L2664Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2664Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2664Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2664Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2664Cert : NLICert6 := mkRad2Cert L2664Lo L2664Hi L2664Cq L2664Wq

def L2664W : Fin 6 → PInt := rad2W L2664Cert

theorem L2664W_le : ∀ i, (L2664Cert.wq i).toQ ≤ (L2664W i).toQ := rad2W_le _

theorem L2664W_nonneg : ∀ i, 0 ≤ (L2664Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2664Wq i).toQ := by fin_cases i <;> norm_num [L2664Wq, QR.toQ]
  exact h

theorem L2664Shape : L2664Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2664Hlo : ∀ i, ((L2664Lo i).toQ : ℝ) ≤ ((L2664Cq i).toQ : ℝ) := by
  intro i
  have h : (L2664Lo i).toQ ≤ (L2664Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2664Hhi : ∀ i, ((L2664Cq i).toQ : ℝ) ≤ ((L2664Hi i).toQ : ℝ) := by
  intro i
  have h : (L2664Cq i).toQ ≤ (L2664Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2664Hwlo : ∀ i, ((L2664Cq i).toQ : ℝ) - ((L2664Lo i).toQ : ℝ) ≤ ((L2664Wq i).toQ : ℝ) := by
  intro i
  have h : (L2664Cq i).toQ - (L2664Lo i).toQ ≤ (L2664Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2664Hwhi : ∀ i, ((L2664Hi i).toQ : ℝ) - ((L2664Cq i).toQ : ℝ) ≤ ((L2664Wq i).toQ : ℝ) := by
  intro i
  have h : (L2664Hi i).toQ - (L2664Cq i).toQ ≤ (L2664Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2664Ctx : NLCtx L2664Cert :=
  mkCtx L2664Cert L2664Hlo L2664Hhi L2664Hwlo L2664Hwhi

/-- **The packed terminal accepts `L2664`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2664Term : pCheckTerm L2664W L2664Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2664TermPos : ∀ x ∈ L2664Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2664Ctx) L2664W_le L2664W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2664Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2664Shape pshapes_len)
    L2664Shape hpos hfoldPS L2664Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2664Bank {x : Fin 6 → ℝ} (hx : x ∈ L2664Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2664TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2665 -/

def L2665Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2665Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2665Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2665Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2665Cert : NLICert6 := mkRad2Cert L2665Lo L2665Hi L2665Cq L2665Wq

def L2665W : Fin 6 → PInt := rad2W L2665Cert

theorem L2665W_le : ∀ i, (L2665Cert.wq i).toQ ≤ (L2665W i).toQ := rad2W_le _

theorem L2665W_nonneg : ∀ i, 0 ≤ (L2665Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2665Wq i).toQ := by fin_cases i <;> norm_num [L2665Wq, QR.toQ]
  exact h

theorem L2665Shape : L2665Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2665Hlo : ∀ i, ((L2665Lo i).toQ : ℝ) ≤ ((L2665Cq i).toQ : ℝ) := by
  intro i
  have h : (L2665Lo i).toQ ≤ (L2665Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2665Hhi : ∀ i, ((L2665Cq i).toQ : ℝ) ≤ ((L2665Hi i).toQ : ℝ) := by
  intro i
  have h : (L2665Cq i).toQ ≤ (L2665Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2665Hwlo : ∀ i, ((L2665Cq i).toQ : ℝ) - ((L2665Lo i).toQ : ℝ) ≤ ((L2665Wq i).toQ : ℝ) := by
  intro i
  have h : (L2665Cq i).toQ - (L2665Lo i).toQ ≤ (L2665Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2665Hwhi : ∀ i, ((L2665Hi i).toQ : ℝ) - ((L2665Cq i).toQ : ℝ) ≤ ((L2665Wq i).toQ : ℝ) := by
  intro i
  have h : (L2665Hi i).toQ - (L2665Cq i).toQ ≤ (L2665Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2665Ctx : NLCtx L2665Cert :=
  mkCtx L2665Cert L2665Hlo L2665Hhi L2665Hwlo L2665Hwhi

/-- **The packed terminal accepts `L2665`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2665Term : pCheckTerm L2665W L2665Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2665TermPos : ∀ x ∈ L2665Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2665Ctx) L2665W_le L2665W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2665Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2665Shape pshapes_len)
    L2665Shape hpos hfoldPS L2665Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2665Bank {x : Fin 6 → ℝ} (hx : x ∈ L2665Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2665TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2666 -/

def L2666Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2666Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2666Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2666Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2666Cert : NLICert6 := mkRad2Cert L2666Lo L2666Hi L2666Cq L2666Wq

def L2666W : Fin 6 → PInt := rad2W L2666Cert

theorem L2666W_le : ∀ i, (L2666Cert.wq i).toQ ≤ (L2666W i).toQ := rad2W_le _

theorem L2666W_nonneg : ∀ i, 0 ≤ (L2666Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2666Wq i).toQ := by fin_cases i <;> norm_num [L2666Wq, QR.toQ]
  exact h

theorem L2666Shape : L2666Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2666Hlo : ∀ i, ((L2666Lo i).toQ : ℝ) ≤ ((L2666Cq i).toQ : ℝ) := by
  intro i
  have h : (L2666Lo i).toQ ≤ (L2666Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2666Hhi : ∀ i, ((L2666Cq i).toQ : ℝ) ≤ ((L2666Hi i).toQ : ℝ) := by
  intro i
  have h : (L2666Cq i).toQ ≤ (L2666Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2666Hwlo : ∀ i, ((L2666Cq i).toQ : ℝ) - ((L2666Lo i).toQ : ℝ) ≤ ((L2666Wq i).toQ : ℝ) := by
  intro i
  have h : (L2666Cq i).toQ - (L2666Lo i).toQ ≤ (L2666Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2666Hwhi : ∀ i, ((L2666Hi i).toQ : ℝ) - ((L2666Cq i).toQ : ℝ) ≤ ((L2666Wq i).toQ : ℝ) := by
  intro i
  have h : (L2666Hi i).toQ - (L2666Cq i).toQ ≤ (L2666Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2666Ctx : NLCtx L2666Cert :=
  mkCtx L2666Cert L2666Hlo L2666Hhi L2666Hwlo L2666Hwhi

/-- **The packed terminal accepts `L2666`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2666Term : pCheckTerm L2666W L2666Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2666TermPos : ∀ x ∈ L2666Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2666Ctx) L2666W_le L2666W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2666Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2666Shape pshapes_len)
    L2666Shape hpos hfoldPS L2666Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2666Bank {x : Fin 6 → ℝ} (hx : x ∈ L2666Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2666TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2667 -/

def L2667Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2667Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2667Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2667Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2667Cert : NLICert6 := mkRad2Cert L2667Lo L2667Hi L2667Cq L2667Wq

def L2667W : Fin 6 → PInt := rad2W L2667Cert

theorem L2667W_le : ∀ i, (L2667Cert.wq i).toQ ≤ (L2667W i).toQ := rad2W_le _

theorem L2667W_nonneg : ∀ i, 0 ≤ (L2667Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2667Wq i).toQ := by fin_cases i <;> norm_num [L2667Wq, QR.toQ]
  exact h

theorem L2667Shape : L2667Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2667Hlo : ∀ i, ((L2667Lo i).toQ : ℝ) ≤ ((L2667Cq i).toQ : ℝ) := by
  intro i
  have h : (L2667Lo i).toQ ≤ (L2667Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2667Hhi : ∀ i, ((L2667Cq i).toQ : ℝ) ≤ ((L2667Hi i).toQ : ℝ) := by
  intro i
  have h : (L2667Cq i).toQ ≤ (L2667Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2667Hwlo : ∀ i, ((L2667Cq i).toQ : ℝ) - ((L2667Lo i).toQ : ℝ) ≤ ((L2667Wq i).toQ : ℝ) := by
  intro i
  have h : (L2667Cq i).toQ - (L2667Lo i).toQ ≤ (L2667Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2667Hwhi : ∀ i, ((L2667Hi i).toQ : ℝ) - ((L2667Cq i).toQ : ℝ) ≤ ((L2667Wq i).toQ : ℝ) := by
  intro i
  have h : (L2667Hi i).toQ - (L2667Cq i).toQ ≤ (L2667Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2667Ctx : NLCtx L2667Cert :=
  mkCtx L2667Cert L2667Hlo L2667Hhi L2667Hwlo L2667Hwhi

/-- **The packed terminal accepts `L2667`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2667Term : pCheckTerm L2667W L2667Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2667TermPos : ∀ x ∈ L2667Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2667Ctx) L2667W_le L2667W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2667Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2667Shape pshapes_len)
    L2667Shape hpos hfoldPS L2667Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2667Bank {x : Fin 6 → ℝ} (hx : x ∈ L2667Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2667TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2668 -/

def L2668Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2668Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2668Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2668Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2668Cert : NLICert6 := mkRad2Cert L2668Lo L2668Hi L2668Cq L2668Wq

def L2668W : Fin 6 → PInt := rad2W L2668Cert

theorem L2668W_le : ∀ i, (L2668Cert.wq i).toQ ≤ (L2668W i).toQ := rad2W_le _

theorem L2668W_nonneg : ∀ i, 0 ≤ (L2668Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2668Wq i).toQ := by fin_cases i <;> norm_num [L2668Wq, QR.toQ]
  exact h

theorem L2668Shape : L2668Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2668Hlo : ∀ i, ((L2668Lo i).toQ : ℝ) ≤ ((L2668Cq i).toQ : ℝ) := by
  intro i
  have h : (L2668Lo i).toQ ≤ (L2668Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2668Hhi : ∀ i, ((L2668Cq i).toQ : ℝ) ≤ ((L2668Hi i).toQ : ℝ) := by
  intro i
  have h : (L2668Cq i).toQ ≤ (L2668Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2668Hwlo : ∀ i, ((L2668Cq i).toQ : ℝ) - ((L2668Lo i).toQ : ℝ) ≤ ((L2668Wq i).toQ : ℝ) := by
  intro i
  have h : (L2668Cq i).toQ - (L2668Lo i).toQ ≤ (L2668Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2668Hwhi : ∀ i, ((L2668Hi i).toQ : ℝ) - ((L2668Cq i).toQ : ℝ) ≤ ((L2668Wq i).toQ : ℝ) := by
  intro i
  have h : (L2668Hi i).toQ - (L2668Cq i).toQ ≤ (L2668Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2668Ctx : NLCtx L2668Cert :=
  mkCtx L2668Cert L2668Hlo L2668Hhi L2668Hwlo L2668Hwhi

/-- **The packed terminal accepts `L2668`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2668Term : pCheckTerm L2668W L2668Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2668TermPos : ∀ x ∈ L2668Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2668Ctx) L2668W_le L2668W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2668Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2668Shape pshapes_len)
    L2668Shape hpos hfoldPS L2668Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2668Bank {x : Fin 6 → ℝ} (hx : x ∈ L2668Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2668TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2669 -/

def L2669Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2669Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2669Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2669Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2669Cert : NLICert6 := mkRad2Cert L2669Lo L2669Hi L2669Cq L2669Wq

def L2669W : Fin 6 → PInt := rad2W L2669Cert

theorem L2669W_le : ∀ i, (L2669Cert.wq i).toQ ≤ (L2669W i).toQ := rad2W_le _

theorem L2669W_nonneg : ∀ i, 0 ≤ (L2669Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2669Wq i).toQ := by fin_cases i <;> norm_num [L2669Wq, QR.toQ]
  exact h

theorem L2669Shape : L2669Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2669Hlo : ∀ i, ((L2669Lo i).toQ : ℝ) ≤ ((L2669Cq i).toQ : ℝ) := by
  intro i
  have h : (L2669Lo i).toQ ≤ (L2669Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2669Hhi : ∀ i, ((L2669Cq i).toQ : ℝ) ≤ ((L2669Hi i).toQ : ℝ) := by
  intro i
  have h : (L2669Cq i).toQ ≤ (L2669Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2669Hwlo : ∀ i, ((L2669Cq i).toQ : ℝ) - ((L2669Lo i).toQ : ℝ) ≤ ((L2669Wq i).toQ : ℝ) := by
  intro i
  have h : (L2669Cq i).toQ - (L2669Lo i).toQ ≤ (L2669Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2669Hwhi : ∀ i, ((L2669Hi i).toQ : ℝ) - ((L2669Cq i).toQ : ℝ) ≤ ((L2669Wq i).toQ : ℝ) := by
  intro i
  have h : (L2669Hi i).toQ - (L2669Cq i).toQ ≤ (L2669Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2669Ctx : NLCtx L2669Cert :=
  mkCtx L2669Cert L2669Hlo L2669Hhi L2669Hwlo L2669Hwhi

/-- **The packed terminal accepts `L2669`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2669Term : pCheckTerm L2669W L2669Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2669TermPos : ∀ x ∈ L2669Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2669Ctx) L2669W_le L2669W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2669Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2669Shape pshapes_len)
    L2669Shape hpos hfoldPS L2669Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2669Bank {x : Fin 6 → ℝ} (hx : x ∈ L2669Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2669TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2670 -/

def L2670Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2670Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2670Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2670Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2670Cert : NLICert6 := mkRad2Cert L2670Lo L2670Hi L2670Cq L2670Wq

def L2670W : Fin 6 → PInt := rad2W L2670Cert

theorem L2670W_le : ∀ i, (L2670Cert.wq i).toQ ≤ (L2670W i).toQ := rad2W_le _

theorem L2670W_nonneg : ∀ i, 0 ≤ (L2670Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2670Wq i).toQ := by fin_cases i <;> norm_num [L2670Wq, QR.toQ]
  exact h

theorem L2670Shape : L2670Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2670Hlo : ∀ i, ((L2670Lo i).toQ : ℝ) ≤ ((L2670Cq i).toQ : ℝ) := by
  intro i
  have h : (L2670Lo i).toQ ≤ (L2670Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2670Hhi : ∀ i, ((L2670Cq i).toQ : ℝ) ≤ ((L2670Hi i).toQ : ℝ) := by
  intro i
  have h : (L2670Cq i).toQ ≤ (L2670Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2670Hwlo : ∀ i, ((L2670Cq i).toQ : ℝ) - ((L2670Lo i).toQ : ℝ) ≤ ((L2670Wq i).toQ : ℝ) := by
  intro i
  have h : (L2670Cq i).toQ - (L2670Lo i).toQ ≤ (L2670Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2670Hwhi : ∀ i, ((L2670Hi i).toQ : ℝ) - ((L2670Cq i).toQ : ℝ) ≤ ((L2670Wq i).toQ : ℝ) := by
  intro i
  have h : (L2670Hi i).toQ - (L2670Cq i).toQ ≤ (L2670Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2670Ctx : NLCtx L2670Cert :=
  mkCtx L2670Cert L2670Hlo L2670Hhi L2670Hwlo L2670Hwhi

/-- **The packed terminal accepts `L2670`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2670Term : pCheckTerm L2670W L2670Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2670TermPos : ∀ x ∈ L2670Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2670Ctx) L2670W_le L2670W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2670Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2670Shape pshapes_len)
    L2670Shape hpos hfoldPS L2670Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2670Bank {x : Fin 6 → ℝ} (hx : x ∈ L2670Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2670TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2671 -/

def L2671Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2671Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2671Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2671Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2671Cert : NLICert6 := mkRad2Cert L2671Lo L2671Hi L2671Cq L2671Wq

def L2671W : Fin 6 → PInt := rad2W L2671Cert

theorem L2671W_le : ∀ i, (L2671Cert.wq i).toQ ≤ (L2671W i).toQ := rad2W_le _

theorem L2671W_nonneg : ∀ i, 0 ≤ (L2671Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2671Wq i).toQ := by fin_cases i <;> norm_num [L2671Wq, QR.toQ]
  exact h

theorem L2671Shape : L2671Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2671Hlo : ∀ i, ((L2671Lo i).toQ : ℝ) ≤ ((L2671Cq i).toQ : ℝ) := by
  intro i
  have h : (L2671Lo i).toQ ≤ (L2671Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2671Hhi : ∀ i, ((L2671Cq i).toQ : ℝ) ≤ ((L2671Hi i).toQ : ℝ) := by
  intro i
  have h : (L2671Cq i).toQ ≤ (L2671Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2671Hwlo : ∀ i, ((L2671Cq i).toQ : ℝ) - ((L2671Lo i).toQ : ℝ) ≤ ((L2671Wq i).toQ : ℝ) := by
  intro i
  have h : (L2671Cq i).toQ - (L2671Lo i).toQ ≤ (L2671Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2671Hwhi : ∀ i, ((L2671Hi i).toQ : ℝ) - ((L2671Cq i).toQ : ℝ) ≤ ((L2671Wq i).toQ : ℝ) := by
  intro i
  have h : (L2671Hi i).toQ - (L2671Cq i).toQ ≤ (L2671Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2671Ctx : NLCtx L2671Cert :=
  mkCtx L2671Cert L2671Hlo L2671Hhi L2671Hwlo L2671Hwhi

/-- **The packed terminal accepts `L2671`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2671Term : pCheckTerm L2671W L2671Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2671TermPos : ∀ x ∈ L2671Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2671Ctx) L2671W_le L2671W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2671Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2671Shape pshapes_len)
    L2671Shape hpos hfoldPS L2671Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2671Bank {x : Fin 6 → ℝ} (hx : x ∈ L2671Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2671TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
