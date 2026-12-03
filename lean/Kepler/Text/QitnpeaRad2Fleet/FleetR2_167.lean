/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_167 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2672 -/

def L2672Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2672Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2672Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2672Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2672Cert : NLICert6 := mkRad2Cert L2672Lo L2672Hi L2672Cq L2672Wq

def L2672W : Fin 6 → PInt := rad2W L2672Cert

theorem L2672W_le : ∀ i, (L2672Cert.wq i).toQ ≤ (L2672W i).toQ := rad2W_le _

theorem L2672W_nonneg : ∀ i, 0 ≤ (L2672Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2672Wq i).toQ := by fin_cases i <;> norm_num [L2672Wq, QR.toQ]
  exact h

theorem L2672Shape : L2672Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2672Hlo : ∀ i, ((L2672Lo i).toQ : ℝ) ≤ ((L2672Cq i).toQ : ℝ) := by
  intro i
  have h : (L2672Lo i).toQ ≤ (L2672Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2672Hhi : ∀ i, ((L2672Cq i).toQ : ℝ) ≤ ((L2672Hi i).toQ : ℝ) := by
  intro i
  have h : (L2672Cq i).toQ ≤ (L2672Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2672Hwlo : ∀ i, ((L2672Cq i).toQ : ℝ) - ((L2672Lo i).toQ : ℝ) ≤ ((L2672Wq i).toQ : ℝ) := by
  intro i
  have h : (L2672Cq i).toQ - (L2672Lo i).toQ ≤ (L2672Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2672Hwhi : ∀ i, ((L2672Hi i).toQ : ℝ) - ((L2672Cq i).toQ : ℝ) ≤ ((L2672Wq i).toQ : ℝ) := by
  intro i
  have h : (L2672Hi i).toQ - (L2672Cq i).toQ ≤ (L2672Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2672Ctx : NLCtx L2672Cert :=
  mkCtx L2672Cert L2672Hlo L2672Hhi L2672Hwlo L2672Hwhi

/-- **The packed terminal accepts `L2672`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2672Term : pCheckTerm L2672W L2672Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2672TermPos : ∀ x ∈ L2672Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2672Ctx) L2672W_le L2672W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2672Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2672Shape pshapes_len)
    L2672Shape hpos hfoldPS L2672Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2672Bank {x : Fin 6 → ℝ} (hx : x ∈ L2672Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2672TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2673 -/

def L2673Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2673Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2673Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2673Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2673Cert : NLICert6 := mkRad2Cert L2673Lo L2673Hi L2673Cq L2673Wq

def L2673W : Fin 6 → PInt := rad2W L2673Cert

theorem L2673W_le : ∀ i, (L2673Cert.wq i).toQ ≤ (L2673W i).toQ := rad2W_le _

theorem L2673W_nonneg : ∀ i, 0 ≤ (L2673Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2673Wq i).toQ := by fin_cases i <;> norm_num [L2673Wq, QR.toQ]
  exact h

theorem L2673Shape : L2673Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2673Hlo : ∀ i, ((L2673Lo i).toQ : ℝ) ≤ ((L2673Cq i).toQ : ℝ) := by
  intro i
  have h : (L2673Lo i).toQ ≤ (L2673Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2673Hhi : ∀ i, ((L2673Cq i).toQ : ℝ) ≤ ((L2673Hi i).toQ : ℝ) := by
  intro i
  have h : (L2673Cq i).toQ ≤ (L2673Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2673Hwlo : ∀ i, ((L2673Cq i).toQ : ℝ) - ((L2673Lo i).toQ : ℝ) ≤ ((L2673Wq i).toQ : ℝ) := by
  intro i
  have h : (L2673Cq i).toQ - (L2673Lo i).toQ ≤ (L2673Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2673Hwhi : ∀ i, ((L2673Hi i).toQ : ℝ) - ((L2673Cq i).toQ : ℝ) ≤ ((L2673Wq i).toQ : ℝ) := by
  intro i
  have h : (L2673Hi i).toQ - (L2673Cq i).toQ ≤ (L2673Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2673Ctx : NLCtx L2673Cert :=
  mkCtx L2673Cert L2673Hlo L2673Hhi L2673Hwlo L2673Hwhi

/-- **The packed terminal accepts `L2673`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2673Term : pCheckTerm L2673W L2673Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2673TermPos : ∀ x ∈ L2673Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2673Ctx) L2673W_le L2673W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2673Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2673Shape pshapes_len)
    L2673Shape hpos hfoldPS L2673Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2673Bank {x : Fin 6 → ℝ} (hx : x ∈ L2673Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2673TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2674 -/

def L2674Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2674Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2674Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2674Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2674Cert : NLICert6 := mkRad2Cert L2674Lo L2674Hi L2674Cq L2674Wq

def L2674W : Fin 6 → PInt := rad2W L2674Cert

theorem L2674W_le : ∀ i, (L2674Cert.wq i).toQ ≤ (L2674W i).toQ := rad2W_le _

theorem L2674W_nonneg : ∀ i, 0 ≤ (L2674Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2674Wq i).toQ := by fin_cases i <;> norm_num [L2674Wq, QR.toQ]
  exact h

theorem L2674Shape : L2674Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2674Hlo : ∀ i, ((L2674Lo i).toQ : ℝ) ≤ ((L2674Cq i).toQ : ℝ) := by
  intro i
  have h : (L2674Lo i).toQ ≤ (L2674Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2674Hhi : ∀ i, ((L2674Cq i).toQ : ℝ) ≤ ((L2674Hi i).toQ : ℝ) := by
  intro i
  have h : (L2674Cq i).toQ ≤ (L2674Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2674Hwlo : ∀ i, ((L2674Cq i).toQ : ℝ) - ((L2674Lo i).toQ : ℝ) ≤ ((L2674Wq i).toQ : ℝ) := by
  intro i
  have h : (L2674Cq i).toQ - (L2674Lo i).toQ ≤ (L2674Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2674Hwhi : ∀ i, ((L2674Hi i).toQ : ℝ) - ((L2674Cq i).toQ : ℝ) ≤ ((L2674Wq i).toQ : ℝ) := by
  intro i
  have h : (L2674Hi i).toQ - (L2674Cq i).toQ ≤ (L2674Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2674Ctx : NLCtx L2674Cert :=
  mkCtx L2674Cert L2674Hlo L2674Hhi L2674Hwlo L2674Hwhi

/-- **The packed terminal accepts `L2674`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2674Term : pCheckTerm L2674W L2674Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2674TermPos : ∀ x ∈ L2674Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2674Ctx) L2674W_le L2674W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2674Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2674Shape pshapes_len)
    L2674Shape hpos hfoldPS L2674Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2674Bank {x : Fin 6 → ℝ} (hx : x ∈ L2674Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2674TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2675 -/

def L2675Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2675Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2675Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2675Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2675Cert : NLICert6 := mkRad2Cert L2675Lo L2675Hi L2675Cq L2675Wq

def L2675W : Fin 6 → PInt := rad2W L2675Cert

theorem L2675W_le : ∀ i, (L2675Cert.wq i).toQ ≤ (L2675W i).toQ := rad2W_le _

theorem L2675W_nonneg : ∀ i, 0 ≤ (L2675Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2675Wq i).toQ := by fin_cases i <;> norm_num [L2675Wq, QR.toQ]
  exact h

theorem L2675Shape : L2675Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2675Hlo : ∀ i, ((L2675Lo i).toQ : ℝ) ≤ ((L2675Cq i).toQ : ℝ) := by
  intro i
  have h : (L2675Lo i).toQ ≤ (L2675Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2675Hhi : ∀ i, ((L2675Cq i).toQ : ℝ) ≤ ((L2675Hi i).toQ : ℝ) := by
  intro i
  have h : (L2675Cq i).toQ ≤ (L2675Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2675Hwlo : ∀ i, ((L2675Cq i).toQ : ℝ) - ((L2675Lo i).toQ : ℝ) ≤ ((L2675Wq i).toQ : ℝ) := by
  intro i
  have h : (L2675Cq i).toQ - (L2675Lo i).toQ ≤ (L2675Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2675Hwhi : ∀ i, ((L2675Hi i).toQ : ℝ) - ((L2675Cq i).toQ : ℝ) ≤ ((L2675Wq i).toQ : ℝ) := by
  intro i
  have h : (L2675Hi i).toQ - (L2675Cq i).toQ ≤ (L2675Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2675Ctx : NLCtx L2675Cert :=
  mkCtx L2675Cert L2675Hlo L2675Hhi L2675Hwlo L2675Hwhi

/-- **The packed terminal accepts `L2675`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2675Term : pCheckTerm L2675W L2675Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2675TermPos : ∀ x ∈ L2675Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2675Ctx) L2675W_le L2675W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2675Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2675Shape pshapes_len)
    L2675Shape hpos hfoldPS L2675Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2675Bank {x : Fin 6 → ℝ} (hx : x ∈ L2675Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2675TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2676 -/

def L2676Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2676Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2676Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2676Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2676Cert : NLICert6 := mkRad2Cert L2676Lo L2676Hi L2676Cq L2676Wq

def L2676W : Fin 6 → PInt := rad2W L2676Cert

theorem L2676W_le : ∀ i, (L2676Cert.wq i).toQ ≤ (L2676W i).toQ := rad2W_le _

theorem L2676W_nonneg : ∀ i, 0 ≤ (L2676Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2676Wq i).toQ := by fin_cases i <;> norm_num [L2676Wq, QR.toQ]
  exact h

theorem L2676Shape : L2676Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2676Hlo : ∀ i, ((L2676Lo i).toQ : ℝ) ≤ ((L2676Cq i).toQ : ℝ) := by
  intro i
  have h : (L2676Lo i).toQ ≤ (L2676Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2676Hhi : ∀ i, ((L2676Cq i).toQ : ℝ) ≤ ((L2676Hi i).toQ : ℝ) := by
  intro i
  have h : (L2676Cq i).toQ ≤ (L2676Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2676Hwlo : ∀ i, ((L2676Cq i).toQ : ℝ) - ((L2676Lo i).toQ : ℝ) ≤ ((L2676Wq i).toQ : ℝ) := by
  intro i
  have h : (L2676Cq i).toQ - (L2676Lo i).toQ ≤ (L2676Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2676Hwhi : ∀ i, ((L2676Hi i).toQ : ℝ) - ((L2676Cq i).toQ : ℝ) ≤ ((L2676Wq i).toQ : ℝ) := by
  intro i
  have h : (L2676Hi i).toQ - (L2676Cq i).toQ ≤ (L2676Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2676Ctx : NLCtx L2676Cert :=
  mkCtx L2676Cert L2676Hlo L2676Hhi L2676Hwlo L2676Hwhi

/-- **The packed terminal accepts `L2676`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2676Term : pCheckTerm L2676W L2676Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2676TermPos : ∀ x ∈ L2676Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2676Ctx) L2676W_le L2676W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2676Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2676Shape pshapes_len)
    L2676Shape hpos hfoldPS L2676Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2676Bank {x : Fin 6 → ℝ} (hx : x ∈ L2676Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2676TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2677 -/

def L2677Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2677Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2677Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2677Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2677Cert : NLICert6 := mkRad2Cert L2677Lo L2677Hi L2677Cq L2677Wq

def L2677W : Fin 6 → PInt := rad2W L2677Cert

theorem L2677W_le : ∀ i, (L2677Cert.wq i).toQ ≤ (L2677W i).toQ := rad2W_le _

theorem L2677W_nonneg : ∀ i, 0 ≤ (L2677Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2677Wq i).toQ := by fin_cases i <;> norm_num [L2677Wq, QR.toQ]
  exact h

theorem L2677Shape : L2677Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2677Hlo : ∀ i, ((L2677Lo i).toQ : ℝ) ≤ ((L2677Cq i).toQ : ℝ) := by
  intro i
  have h : (L2677Lo i).toQ ≤ (L2677Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2677Hhi : ∀ i, ((L2677Cq i).toQ : ℝ) ≤ ((L2677Hi i).toQ : ℝ) := by
  intro i
  have h : (L2677Cq i).toQ ≤ (L2677Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2677Hwlo : ∀ i, ((L2677Cq i).toQ : ℝ) - ((L2677Lo i).toQ : ℝ) ≤ ((L2677Wq i).toQ : ℝ) := by
  intro i
  have h : (L2677Cq i).toQ - (L2677Lo i).toQ ≤ (L2677Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2677Hwhi : ∀ i, ((L2677Hi i).toQ : ℝ) - ((L2677Cq i).toQ : ℝ) ≤ ((L2677Wq i).toQ : ℝ) := by
  intro i
  have h : (L2677Hi i).toQ - (L2677Cq i).toQ ≤ (L2677Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2677Ctx : NLCtx L2677Cert :=
  mkCtx L2677Cert L2677Hlo L2677Hhi L2677Hwlo L2677Hwhi

/-- **The packed terminal accepts `L2677`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2677Term : pCheckTerm L2677W L2677Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2677TermPos : ∀ x ∈ L2677Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2677Ctx) L2677W_le L2677W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2677Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2677Shape pshapes_len)
    L2677Shape hpos hfoldPS L2677Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2677Bank {x : Fin 6 → ℝ} (hx : x ∈ L2677Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2677TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2678 -/

def L2678Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2678Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2678Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2678Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2678Cert : NLICert6 := mkRad2Cert L2678Lo L2678Hi L2678Cq L2678Wq

def L2678W : Fin 6 → PInt := rad2W L2678Cert

theorem L2678W_le : ∀ i, (L2678Cert.wq i).toQ ≤ (L2678W i).toQ := rad2W_le _

theorem L2678W_nonneg : ∀ i, 0 ≤ (L2678Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2678Wq i).toQ := by fin_cases i <;> norm_num [L2678Wq, QR.toQ]
  exact h

theorem L2678Shape : L2678Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2678Hlo : ∀ i, ((L2678Lo i).toQ : ℝ) ≤ ((L2678Cq i).toQ : ℝ) := by
  intro i
  have h : (L2678Lo i).toQ ≤ (L2678Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2678Hhi : ∀ i, ((L2678Cq i).toQ : ℝ) ≤ ((L2678Hi i).toQ : ℝ) := by
  intro i
  have h : (L2678Cq i).toQ ≤ (L2678Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2678Hwlo : ∀ i, ((L2678Cq i).toQ : ℝ) - ((L2678Lo i).toQ : ℝ) ≤ ((L2678Wq i).toQ : ℝ) := by
  intro i
  have h : (L2678Cq i).toQ - (L2678Lo i).toQ ≤ (L2678Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2678Hwhi : ∀ i, ((L2678Hi i).toQ : ℝ) - ((L2678Cq i).toQ : ℝ) ≤ ((L2678Wq i).toQ : ℝ) := by
  intro i
  have h : (L2678Hi i).toQ - (L2678Cq i).toQ ≤ (L2678Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2678Ctx : NLCtx L2678Cert :=
  mkCtx L2678Cert L2678Hlo L2678Hhi L2678Hwlo L2678Hwhi

/-- **The packed terminal accepts `L2678`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2678Term : pCheckTerm L2678W L2678Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2678TermPos : ∀ x ∈ L2678Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2678Ctx) L2678W_le L2678W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2678Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2678Shape pshapes_len)
    L2678Shape hpos hfoldPS L2678Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2678Bank {x : Fin 6 → ℝ} (hx : x ∈ L2678Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2678TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2679 -/

def L2679Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2679Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2679Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2679Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2679Cert : NLICert6 := mkRad2Cert L2679Lo L2679Hi L2679Cq L2679Wq

def L2679W : Fin 6 → PInt := rad2W L2679Cert

theorem L2679W_le : ∀ i, (L2679Cert.wq i).toQ ≤ (L2679W i).toQ := rad2W_le _

theorem L2679W_nonneg : ∀ i, 0 ≤ (L2679Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2679Wq i).toQ := by fin_cases i <;> norm_num [L2679Wq, QR.toQ]
  exact h

theorem L2679Shape : L2679Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2679Hlo : ∀ i, ((L2679Lo i).toQ : ℝ) ≤ ((L2679Cq i).toQ : ℝ) := by
  intro i
  have h : (L2679Lo i).toQ ≤ (L2679Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2679Hhi : ∀ i, ((L2679Cq i).toQ : ℝ) ≤ ((L2679Hi i).toQ : ℝ) := by
  intro i
  have h : (L2679Cq i).toQ ≤ (L2679Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2679Hwlo : ∀ i, ((L2679Cq i).toQ : ℝ) - ((L2679Lo i).toQ : ℝ) ≤ ((L2679Wq i).toQ : ℝ) := by
  intro i
  have h : (L2679Cq i).toQ - (L2679Lo i).toQ ≤ (L2679Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2679Hwhi : ∀ i, ((L2679Hi i).toQ : ℝ) - ((L2679Cq i).toQ : ℝ) ≤ ((L2679Wq i).toQ : ℝ) := by
  intro i
  have h : (L2679Hi i).toQ - (L2679Cq i).toQ ≤ (L2679Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2679Ctx : NLCtx L2679Cert :=
  mkCtx L2679Cert L2679Hlo L2679Hhi L2679Hwlo L2679Hwhi

/-- **The packed terminal accepts `L2679`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2679Term : pCheckTerm L2679W L2679Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2679TermPos : ∀ x ∈ L2679Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2679Ctx) L2679W_le L2679W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2679Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2679Shape pshapes_len)
    L2679Shape hpos hfoldPS L2679Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2679Bank {x : Fin 6 → ℝ} (hx : x ∈ L2679Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2679TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2680 -/

def L2680Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2680Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2680Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2680Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2680Cert : NLICert6 := mkRad2Cert L2680Lo L2680Hi L2680Cq L2680Wq

def L2680W : Fin 6 → PInt := rad2W L2680Cert

theorem L2680W_le : ∀ i, (L2680Cert.wq i).toQ ≤ (L2680W i).toQ := rad2W_le _

theorem L2680W_nonneg : ∀ i, 0 ≤ (L2680Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2680Wq i).toQ := by fin_cases i <;> norm_num [L2680Wq, QR.toQ]
  exact h

theorem L2680Shape : L2680Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2680Hlo : ∀ i, ((L2680Lo i).toQ : ℝ) ≤ ((L2680Cq i).toQ : ℝ) := by
  intro i
  have h : (L2680Lo i).toQ ≤ (L2680Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2680Hhi : ∀ i, ((L2680Cq i).toQ : ℝ) ≤ ((L2680Hi i).toQ : ℝ) := by
  intro i
  have h : (L2680Cq i).toQ ≤ (L2680Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2680Hwlo : ∀ i, ((L2680Cq i).toQ : ℝ) - ((L2680Lo i).toQ : ℝ) ≤ ((L2680Wq i).toQ : ℝ) := by
  intro i
  have h : (L2680Cq i).toQ - (L2680Lo i).toQ ≤ (L2680Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2680Hwhi : ∀ i, ((L2680Hi i).toQ : ℝ) - ((L2680Cq i).toQ : ℝ) ≤ ((L2680Wq i).toQ : ℝ) := by
  intro i
  have h : (L2680Hi i).toQ - (L2680Cq i).toQ ≤ (L2680Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2680Ctx : NLCtx L2680Cert :=
  mkCtx L2680Cert L2680Hlo L2680Hhi L2680Hwlo L2680Hwhi

/-- **The packed terminal accepts `L2680`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2680Term : pCheckTerm L2680W L2680Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2680TermPos : ∀ x ∈ L2680Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2680Ctx) L2680W_le L2680W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2680Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2680Shape pshapes_len)
    L2680Shape hpos hfoldPS L2680Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2680Bank {x : Fin 6 → ℝ} (hx : x ∈ L2680Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2680TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2681 -/

def L2681Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2681Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2681Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2681Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2681Cert : NLICert6 := mkRad2Cert L2681Lo L2681Hi L2681Cq L2681Wq

def L2681W : Fin 6 → PInt := rad2W L2681Cert

theorem L2681W_le : ∀ i, (L2681Cert.wq i).toQ ≤ (L2681W i).toQ := rad2W_le _

theorem L2681W_nonneg : ∀ i, 0 ≤ (L2681Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2681Wq i).toQ := by fin_cases i <;> norm_num [L2681Wq, QR.toQ]
  exact h

theorem L2681Shape : L2681Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2681Hlo : ∀ i, ((L2681Lo i).toQ : ℝ) ≤ ((L2681Cq i).toQ : ℝ) := by
  intro i
  have h : (L2681Lo i).toQ ≤ (L2681Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2681Hhi : ∀ i, ((L2681Cq i).toQ : ℝ) ≤ ((L2681Hi i).toQ : ℝ) := by
  intro i
  have h : (L2681Cq i).toQ ≤ (L2681Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2681Hwlo : ∀ i, ((L2681Cq i).toQ : ℝ) - ((L2681Lo i).toQ : ℝ) ≤ ((L2681Wq i).toQ : ℝ) := by
  intro i
  have h : (L2681Cq i).toQ - (L2681Lo i).toQ ≤ (L2681Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2681Hwhi : ∀ i, ((L2681Hi i).toQ : ℝ) - ((L2681Cq i).toQ : ℝ) ≤ ((L2681Wq i).toQ : ℝ) := by
  intro i
  have h : (L2681Hi i).toQ - (L2681Cq i).toQ ≤ (L2681Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2681Ctx : NLCtx L2681Cert :=
  mkCtx L2681Cert L2681Hlo L2681Hhi L2681Hwlo L2681Hwhi

/-- **The packed terminal accepts `L2681`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2681Term : pCheckTerm L2681W L2681Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2681TermPos : ∀ x ∈ L2681Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2681Ctx) L2681W_le L2681W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2681Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2681Shape pshapes_len)
    L2681Shape hpos hfoldPS L2681Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2681Bank {x : Fin 6 → ℝ} (hx : x ∈ L2681Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2681TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2682 -/

def L2682Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2682Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2682Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2682Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2682Cert : NLICert6 := mkRad2Cert L2682Lo L2682Hi L2682Cq L2682Wq

def L2682W : Fin 6 → PInt := rad2W L2682Cert

theorem L2682W_le : ∀ i, (L2682Cert.wq i).toQ ≤ (L2682W i).toQ := rad2W_le _

theorem L2682W_nonneg : ∀ i, 0 ≤ (L2682Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2682Wq i).toQ := by fin_cases i <;> norm_num [L2682Wq, QR.toQ]
  exact h

theorem L2682Shape : L2682Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2682Hlo : ∀ i, ((L2682Lo i).toQ : ℝ) ≤ ((L2682Cq i).toQ : ℝ) := by
  intro i
  have h : (L2682Lo i).toQ ≤ (L2682Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2682Hhi : ∀ i, ((L2682Cq i).toQ : ℝ) ≤ ((L2682Hi i).toQ : ℝ) := by
  intro i
  have h : (L2682Cq i).toQ ≤ (L2682Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2682Hwlo : ∀ i, ((L2682Cq i).toQ : ℝ) - ((L2682Lo i).toQ : ℝ) ≤ ((L2682Wq i).toQ : ℝ) := by
  intro i
  have h : (L2682Cq i).toQ - (L2682Lo i).toQ ≤ (L2682Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2682Hwhi : ∀ i, ((L2682Hi i).toQ : ℝ) - ((L2682Cq i).toQ : ℝ) ≤ ((L2682Wq i).toQ : ℝ) := by
  intro i
  have h : (L2682Hi i).toQ - (L2682Cq i).toQ ≤ (L2682Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2682Ctx : NLCtx L2682Cert :=
  mkCtx L2682Cert L2682Hlo L2682Hhi L2682Hwlo L2682Hwhi

/-- **The packed terminal accepts `L2682`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2682Term : pCheckTerm L2682W L2682Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2682TermPos : ∀ x ∈ L2682Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2682Ctx) L2682W_le L2682W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2682Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2682Shape pshapes_len)
    L2682Shape hpos hfoldPS L2682Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2682Bank {x : Fin 6 → ℝ} (hx : x ∈ L2682Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2682TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2683 -/

def L2683Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2683Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2683Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2683Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2683Cert : NLICert6 := mkRad2Cert L2683Lo L2683Hi L2683Cq L2683Wq

def L2683W : Fin 6 → PInt := rad2W L2683Cert

theorem L2683W_le : ∀ i, (L2683Cert.wq i).toQ ≤ (L2683W i).toQ := rad2W_le _

theorem L2683W_nonneg : ∀ i, 0 ≤ (L2683Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2683Wq i).toQ := by fin_cases i <;> norm_num [L2683Wq, QR.toQ]
  exact h

theorem L2683Shape : L2683Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2683Hlo : ∀ i, ((L2683Lo i).toQ : ℝ) ≤ ((L2683Cq i).toQ : ℝ) := by
  intro i
  have h : (L2683Lo i).toQ ≤ (L2683Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2683Hhi : ∀ i, ((L2683Cq i).toQ : ℝ) ≤ ((L2683Hi i).toQ : ℝ) := by
  intro i
  have h : (L2683Cq i).toQ ≤ (L2683Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2683Hwlo : ∀ i, ((L2683Cq i).toQ : ℝ) - ((L2683Lo i).toQ : ℝ) ≤ ((L2683Wq i).toQ : ℝ) := by
  intro i
  have h : (L2683Cq i).toQ - (L2683Lo i).toQ ≤ (L2683Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2683Hwhi : ∀ i, ((L2683Hi i).toQ : ℝ) - ((L2683Cq i).toQ : ℝ) ≤ ((L2683Wq i).toQ : ℝ) := by
  intro i
  have h : (L2683Hi i).toQ - (L2683Cq i).toQ ≤ (L2683Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2683Ctx : NLCtx L2683Cert :=
  mkCtx L2683Cert L2683Hlo L2683Hhi L2683Hwlo L2683Hwhi

/-- **The packed terminal accepts `L2683`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2683Term : pCheckTerm L2683W L2683Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2683TermPos : ∀ x ∈ L2683Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2683Ctx) L2683W_le L2683W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2683Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2683Shape pshapes_len)
    L2683Shape hpos hfoldPS L2683Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2683Bank {x : Fin 6 → ℝ} (hx : x ∈ L2683Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2683TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2684 -/

def L2684Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2684Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2684Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2684Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2684Cert : NLICert6 := mkRad2Cert L2684Lo L2684Hi L2684Cq L2684Wq

def L2684W : Fin 6 → PInt := rad2W L2684Cert

theorem L2684W_le : ∀ i, (L2684Cert.wq i).toQ ≤ (L2684W i).toQ := rad2W_le _

theorem L2684W_nonneg : ∀ i, 0 ≤ (L2684Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2684Wq i).toQ := by fin_cases i <;> norm_num [L2684Wq, QR.toQ]
  exact h

theorem L2684Shape : L2684Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2684Hlo : ∀ i, ((L2684Lo i).toQ : ℝ) ≤ ((L2684Cq i).toQ : ℝ) := by
  intro i
  have h : (L2684Lo i).toQ ≤ (L2684Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2684Hhi : ∀ i, ((L2684Cq i).toQ : ℝ) ≤ ((L2684Hi i).toQ : ℝ) := by
  intro i
  have h : (L2684Cq i).toQ ≤ (L2684Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2684Hwlo : ∀ i, ((L2684Cq i).toQ : ℝ) - ((L2684Lo i).toQ : ℝ) ≤ ((L2684Wq i).toQ : ℝ) := by
  intro i
  have h : (L2684Cq i).toQ - (L2684Lo i).toQ ≤ (L2684Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2684Hwhi : ∀ i, ((L2684Hi i).toQ : ℝ) - ((L2684Cq i).toQ : ℝ) ≤ ((L2684Wq i).toQ : ℝ) := by
  intro i
  have h : (L2684Hi i).toQ - (L2684Cq i).toQ ≤ (L2684Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2684Ctx : NLCtx L2684Cert :=
  mkCtx L2684Cert L2684Hlo L2684Hhi L2684Hwlo L2684Hwhi

/-- **The packed terminal accepts `L2684`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2684Term : pCheckTerm L2684W L2684Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2684TermPos : ∀ x ∈ L2684Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2684Ctx) L2684W_le L2684W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2684Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2684Shape pshapes_len)
    L2684Shape hpos hfoldPS L2684Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2684Bank {x : Fin 6 → ℝ} (hx : x ∈ L2684Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2684TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2685 -/

def L2685Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2685Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2685Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2685Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2685Cert : NLICert6 := mkRad2Cert L2685Lo L2685Hi L2685Cq L2685Wq

def L2685W : Fin 6 → PInt := rad2W L2685Cert

theorem L2685W_le : ∀ i, (L2685Cert.wq i).toQ ≤ (L2685W i).toQ := rad2W_le _

theorem L2685W_nonneg : ∀ i, 0 ≤ (L2685Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2685Wq i).toQ := by fin_cases i <;> norm_num [L2685Wq, QR.toQ]
  exact h

theorem L2685Shape : L2685Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2685Hlo : ∀ i, ((L2685Lo i).toQ : ℝ) ≤ ((L2685Cq i).toQ : ℝ) := by
  intro i
  have h : (L2685Lo i).toQ ≤ (L2685Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2685Hhi : ∀ i, ((L2685Cq i).toQ : ℝ) ≤ ((L2685Hi i).toQ : ℝ) := by
  intro i
  have h : (L2685Cq i).toQ ≤ (L2685Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2685Hwlo : ∀ i, ((L2685Cq i).toQ : ℝ) - ((L2685Lo i).toQ : ℝ) ≤ ((L2685Wq i).toQ : ℝ) := by
  intro i
  have h : (L2685Cq i).toQ - (L2685Lo i).toQ ≤ (L2685Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2685Hwhi : ∀ i, ((L2685Hi i).toQ : ℝ) - ((L2685Cq i).toQ : ℝ) ≤ ((L2685Wq i).toQ : ℝ) := by
  intro i
  have h : (L2685Hi i).toQ - (L2685Cq i).toQ ≤ (L2685Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2685Ctx : NLCtx L2685Cert :=
  mkCtx L2685Cert L2685Hlo L2685Hhi L2685Hwlo L2685Hwhi

/-- **The packed terminal accepts `L2685`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2685Term : pCheckTerm L2685W L2685Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2685TermPos : ∀ x ∈ L2685Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2685Ctx) L2685W_le L2685W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2685Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2685Shape pshapes_len)
    L2685Shape hpos hfoldPS L2685Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2685Bank {x : Fin 6 → ℝ} (hx : x ∈ L2685Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2685TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2686 -/

def L2686Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2686Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2686Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2686Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2686Cert : NLICert6 := mkRad2Cert L2686Lo L2686Hi L2686Cq L2686Wq

def L2686W : Fin 6 → PInt := rad2W L2686Cert

theorem L2686W_le : ∀ i, (L2686Cert.wq i).toQ ≤ (L2686W i).toQ := rad2W_le _

theorem L2686W_nonneg : ∀ i, 0 ≤ (L2686Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2686Wq i).toQ := by fin_cases i <;> norm_num [L2686Wq, QR.toQ]
  exact h

theorem L2686Shape : L2686Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2686Hlo : ∀ i, ((L2686Lo i).toQ : ℝ) ≤ ((L2686Cq i).toQ : ℝ) := by
  intro i
  have h : (L2686Lo i).toQ ≤ (L2686Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2686Hhi : ∀ i, ((L2686Cq i).toQ : ℝ) ≤ ((L2686Hi i).toQ : ℝ) := by
  intro i
  have h : (L2686Cq i).toQ ≤ (L2686Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2686Hwlo : ∀ i, ((L2686Cq i).toQ : ℝ) - ((L2686Lo i).toQ : ℝ) ≤ ((L2686Wq i).toQ : ℝ) := by
  intro i
  have h : (L2686Cq i).toQ - (L2686Lo i).toQ ≤ (L2686Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2686Hwhi : ∀ i, ((L2686Hi i).toQ : ℝ) - ((L2686Cq i).toQ : ℝ) ≤ ((L2686Wq i).toQ : ℝ) := by
  intro i
  have h : (L2686Hi i).toQ - (L2686Cq i).toQ ≤ (L2686Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2686Ctx : NLCtx L2686Cert :=
  mkCtx L2686Cert L2686Hlo L2686Hhi L2686Hwlo L2686Hwhi

/-- **The packed terminal accepts `L2686`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2686Term : pCheckTerm L2686W L2686Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2686TermPos : ∀ x ∈ L2686Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2686Ctx) L2686W_le L2686W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2686Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2686Shape pshapes_len)
    L2686Shape hpos hfoldPS L2686Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2686Bank {x : Fin 6 → ℝ} (hx : x ∈ L2686Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2686TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2687 -/

def L2687Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2687Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2687Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2687Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2687Cert : NLICert6 := mkRad2Cert L2687Lo L2687Hi L2687Cq L2687Wq

def L2687W : Fin 6 → PInt := rad2W L2687Cert

theorem L2687W_le : ∀ i, (L2687Cert.wq i).toQ ≤ (L2687W i).toQ := rad2W_le _

theorem L2687W_nonneg : ∀ i, 0 ≤ (L2687Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2687Wq i).toQ := by fin_cases i <;> norm_num [L2687Wq, QR.toQ]
  exact h

theorem L2687Shape : L2687Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2687Hlo : ∀ i, ((L2687Lo i).toQ : ℝ) ≤ ((L2687Cq i).toQ : ℝ) := by
  intro i
  have h : (L2687Lo i).toQ ≤ (L2687Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2687Hhi : ∀ i, ((L2687Cq i).toQ : ℝ) ≤ ((L2687Hi i).toQ : ℝ) := by
  intro i
  have h : (L2687Cq i).toQ ≤ (L2687Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2687Hwlo : ∀ i, ((L2687Cq i).toQ : ℝ) - ((L2687Lo i).toQ : ℝ) ≤ ((L2687Wq i).toQ : ℝ) := by
  intro i
  have h : (L2687Cq i).toQ - (L2687Lo i).toQ ≤ (L2687Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2687Hwhi : ∀ i, ((L2687Hi i).toQ : ℝ) - ((L2687Cq i).toQ : ℝ) ≤ ((L2687Wq i).toQ : ℝ) := by
  intro i
  have h : (L2687Hi i).toQ - (L2687Cq i).toQ ≤ (L2687Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2687Ctx : NLCtx L2687Cert :=
  mkCtx L2687Cert L2687Hlo L2687Hhi L2687Hwlo L2687Hwhi

/-- **The packed terminal accepts `L2687`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2687Term : pCheckTerm L2687W L2687Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2687TermPos : ∀ x ∈ L2687Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2687Ctx) L2687W_le L2687W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2687Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2687Shape pshapes_len)
    L2687Shape hpos hfoldPS L2687Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2687Bank {x : Fin 6 → ℝ} (hx : x ∈ L2687Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2687TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
