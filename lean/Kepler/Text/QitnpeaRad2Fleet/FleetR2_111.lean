/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_111 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1776 -/

def L1776Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1776Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1776Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1776Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1776Cert : NLICert6 := mkRad2Cert L1776Lo L1776Hi L1776Cq L1776Wq

def L1776W : Fin 6 → PInt := rad2W L1776Cert

theorem L1776W_le : ∀ i, (L1776Cert.wq i).toQ ≤ (L1776W i).toQ := rad2W_le _

theorem L1776W_nonneg : ∀ i, 0 ≤ (L1776Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1776Wq i).toQ := by fin_cases i <;> norm_num [L1776Wq, QR.toQ]
  exact h

theorem L1776Shape : L1776Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1776Hlo : ∀ i, ((L1776Lo i).toQ : ℝ) ≤ ((L1776Cq i).toQ : ℝ) := by
  intro i
  have h : (L1776Lo i).toQ ≤ (L1776Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1776Hhi : ∀ i, ((L1776Cq i).toQ : ℝ) ≤ ((L1776Hi i).toQ : ℝ) := by
  intro i
  have h : (L1776Cq i).toQ ≤ (L1776Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1776Hwlo : ∀ i, ((L1776Cq i).toQ : ℝ) - ((L1776Lo i).toQ : ℝ) ≤ ((L1776Wq i).toQ : ℝ) := by
  intro i
  have h : (L1776Cq i).toQ - (L1776Lo i).toQ ≤ (L1776Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1776Hwhi : ∀ i, ((L1776Hi i).toQ : ℝ) - ((L1776Cq i).toQ : ℝ) ≤ ((L1776Wq i).toQ : ℝ) := by
  intro i
  have h : (L1776Hi i).toQ - (L1776Cq i).toQ ≤ (L1776Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1776Ctx : NLCtx L1776Cert :=
  mkCtx L1776Cert L1776Hlo L1776Hhi L1776Hwlo L1776Hwhi

/-- **The packed terminal accepts `L1776`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1776Term : pCheckTerm L1776W L1776Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1776TermPos : ∀ x ∈ L1776Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1776Ctx) L1776W_le L1776W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1776Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1776Shape pshapes_len)
    L1776Shape hpos hfoldPS L1776Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1776Bank {x : Fin 6 → ℝ} (hx : x ∈ L1776Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1776TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1777 -/

def L1777Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1777Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1777Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1777Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1777Cert : NLICert6 := mkRad2Cert L1777Lo L1777Hi L1777Cq L1777Wq

def L1777W : Fin 6 → PInt := rad2W L1777Cert

theorem L1777W_le : ∀ i, (L1777Cert.wq i).toQ ≤ (L1777W i).toQ := rad2W_le _

theorem L1777W_nonneg : ∀ i, 0 ≤ (L1777Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1777Wq i).toQ := by fin_cases i <;> norm_num [L1777Wq, QR.toQ]
  exact h

theorem L1777Shape : L1777Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1777Hlo : ∀ i, ((L1777Lo i).toQ : ℝ) ≤ ((L1777Cq i).toQ : ℝ) := by
  intro i
  have h : (L1777Lo i).toQ ≤ (L1777Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1777Hhi : ∀ i, ((L1777Cq i).toQ : ℝ) ≤ ((L1777Hi i).toQ : ℝ) := by
  intro i
  have h : (L1777Cq i).toQ ≤ (L1777Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1777Hwlo : ∀ i, ((L1777Cq i).toQ : ℝ) - ((L1777Lo i).toQ : ℝ) ≤ ((L1777Wq i).toQ : ℝ) := by
  intro i
  have h : (L1777Cq i).toQ - (L1777Lo i).toQ ≤ (L1777Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1777Hwhi : ∀ i, ((L1777Hi i).toQ : ℝ) - ((L1777Cq i).toQ : ℝ) ≤ ((L1777Wq i).toQ : ℝ) := by
  intro i
  have h : (L1777Hi i).toQ - (L1777Cq i).toQ ≤ (L1777Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1777Ctx : NLCtx L1777Cert :=
  mkCtx L1777Cert L1777Hlo L1777Hhi L1777Hwlo L1777Hwhi

/-- **The packed terminal accepts `L1777`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1777Term : pCheckTerm L1777W L1777Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1777TermPos : ∀ x ∈ L1777Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1777Ctx) L1777W_le L1777W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1777Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1777Shape pshapes_len)
    L1777Shape hpos hfoldPS L1777Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1777Bank {x : Fin 6 → ℝ} (hx : x ∈ L1777Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1777TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1778 -/

def L1778Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1778Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1778Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1778Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1778Cert : NLICert6 := mkRad2Cert L1778Lo L1778Hi L1778Cq L1778Wq

def L1778W : Fin 6 → PInt := rad2W L1778Cert

theorem L1778W_le : ∀ i, (L1778Cert.wq i).toQ ≤ (L1778W i).toQ := rad2W_le _

theorem L1778W_nonneg : ∀ i, 0 ≤ (L1778Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1778Wq i).toQ := by fin_cases i <;> norm_num [L1778Wq, QR.toQ]
  exact h

theorem L1778Shape : L1778Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1778Hlo : ∀ i, ((L1778Lo i).toQ : ℝ) ≤ ((L1778Cq i).toQ : ℝ) := by
  intro i
  have h : (L1778Lo i).toQ ≤ (L1778Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1778Hhi : ∀ i, ((L1778Cq i).toQ : ℝ) ≤ ((L1778Hi i).toQ : ℝ) := by
  intro i
  have h : (L1778Cq i).toQ ≤ (L1778Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1778Hwlo : ∀ i, ((L1778Cq i).toQ : ℝ) - ((L1778Lo i).toQ : ℝ) ≤ ((L1778Wq i).toQ : ℝ) := by
  intro i
  have h : (L1778Cq i).toQ - (L1778Lo i).toQ ≤ (L1778Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1778Hwhi : ∀ i, ((L1778Hi i).toQ : ℝ) - ((L1778Cq i).toQ : ℝ) ≤ ((L1778Wq i).toQ : ℝ) := by
  intro i
  have h : (L1778Hi i).toQ - (L1778Cq i).toQ ≤ (L1778Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1778Ctx : NLCtx L1778Cert :=
  mkCtx L1778Cert L1778Hlo L1778Hhi L1778Hwlo L1778Hwhi

/-- **The packed terminal accepts `L1778`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1778Term : pCheckTerm L1778W L1778Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1778TermPos : ∀ x ∈ L1778Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1778Ctx) L1778W_le L1778W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1778Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1778Shape pshapes_len)
    L1778Shape hpos hfoldPS L1778Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1778Bank {x : Fin 6 → ℝ} (hx : x ∈ L1778Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1778TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1779 -/

def L1779Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1779Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1779Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1779Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1779Cert : NLICert6 := mkRad2Cert L1779Lo L1779Hi L1779Cq L1779Wq

def L1779W : Fin 6 → PInt := rad2W L1779Cert

theorem L1779W_le : ∀ i, (L1779Cert.wq i).toQ ≤ (L1779W i).toQ := rad2W_le _

theorem L1779W_nonneg : ∀ i, 0 ≤ (L1779Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1779Wq i).toQ := by fin_cases i <;> norm_num [L1779Wq, QR.toQ]
  exact h

theorem L1779Shape : L1779Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1779Hlo : ∀ i, ((L1779Lo i).toQ : ℝ) ≤ ((L1779Cq i).toQ : ℝ) := by
  intro i
  have h : (L1779Lo i).toQ ≤ (L1779Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1779Hhi : ∀ i, ((L1779Cq i).toQ : ℝ) ≤ ((L1779Hi i).toQ : ℝ) := by
  intro i
  have h : (L1779Cq i).toQ ≤ (L1779Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1779Hwlo : ∀ i, ((L1779Cq i).toQ : ℝ) - ((L1779Lo i).toQ : ℝ) ≤ ((L1779Wq i).toQ : ℝ) := by
  intro i
  have h : (L1779Cq i).toQ - (L1779Lo i).toQ ≤ (L1779Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1779Hwhi : ∀ i, ((L1779Hi i).toQ : ℝ) - ((L1779Cq i).toQ : ℝ) ≤ ((L1779Wq i).toQ : ℝ) := by
  intro i
  have h : (L1779Hi i).toQ - (L1779Cq i).toQ ≤ (L1779Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1779Ctx : NLCtx L1779Cert :=
  mkCtx L1779Cert L1779Hlo L1779Hhi L1779Hwlo L1779Hwhi

/-- **The packed terminal accepts `L1779`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1779Term : pCheckTerm L1779W L1779Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1779TermPos : ∀ x ∈ L1779Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1779Ctx) L1779W_le L1779W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1779Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1779Shape pshapes_len)
    L1779Shape hpos hfoldPS L1779Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1779Bank {x : Fin 6 → ℝ} (hx : x ∈ L1779Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1779TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1780 -/

def L1780Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1780Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1780Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1780Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1780Cert : NLICert6 := mkRad2Cert L1780Lo L1780Hi L1780Cq L1780Wq

def L1780W : Fin 6 → PInt := rad2W L1780Cert

theorem L1780W_le : ∀ i, (L1780Cert.wq i).toQ ≤ (L1780W i).toQ := rad2W_le _

theorem L1780W_nonneg : ∀ i, 0 ≤ (L1780Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1780Wq i).toQ := by fin_cases i <;> norm_num [L1780Wq, QR.toQ]
  exact h

theorem L1780Shape : L1780Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1780Hlo : ∀ i, ((L1780Lo i).toQ : ℝ) ≤ ((L1780Cq i).toQ : ℝ) := by
  intro i
  have h : (L1780Lo i).toQ ≤ (L1780Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1780Hhi : ∀ i, ((L1780Cq i).toQ : ℝ) ≤ ((L1780Hi i).toQ : ℝ) := by
  intro i
  have h : (L1780Cq i).toQ ≤ (L1780Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1780Hwlo : ∀ i, ((L1780Cq i).toQ : ℝ) - ((L1780Lo i).toQ : ℝ) ≤ ((L1780Wq i).toQ : ℝ) := by
  intro i
  have h : (L1780Cq i).toQ - (L1780Lo i).toQ ≤ (L1780Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1780Hwhi : ∀ i, ((L1780Hi i).toQ : ℝ) - ((L1780Cq i).toQ : ℝ) ≤ ((L1780Wq i).toQ : ℝ) := by
  intro i
  have h : (L1780Hi i).toQ - (L1780Cq i).toQ ≤ (L1780Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1780Ctx : NLCtx L1780Cert :=
  mkCtx L1780Cert L1780Hlo L1780Hhi L1780Hwlo L1780Hwhi

/-- **The packed terminal accepts `L1780`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1780Term : pCheckTerm L1780W L1780Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1780TermPos : ∀ x ∈ L1780Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1780Ctx) L1780W_le L1780W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1780Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1780Shape pshapes_len)
    L1780Shape hpos hfoldPS L1780Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1780Bank {x : Fin 6 → ℝ} (hx : x ∈ L1780Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1780TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1781 -/

def L1781Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1781Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1781Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1781Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1781Cert : NLICert6 := mkRad2Cert L1781Lo L1781Hi L1781Cq L1781Wq

def L1781W : Fin 6 → PInt := rad2W L1781Cert

theorem L1781W_le : ∀ i, (L1781Cert.wq i).toQ ≤ (L1781W i).toQ := rad2W_le _

theorem L1781W_nonneg : ∀ i, 0 ≤ (L1781Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1781Wq i).toQ := by fin_cases i <;> norm_num [L1781Wq, QR.toQ]
  exact h

theorem L1781Shape : L1781Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1781Hlo : ∀ i, ((L1781Lo i).toQ : ℝ) ≤ ((L1781Cq i).toQ : ℝ) := by
  intro i
  have h : (L1781Lo i).toQ ≤ (L1781Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1781Hhi : ∀ i, ((L1781Cq i).toQ : ℝ) ≤ ((L1781Hi i).toQ : ℝ) := by
  intro i
  have h : (L1781Cq i).toQ ≤ (L1781Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1781Hwlo : ∀ i, ((L1781Cq i).toQ : ℝ) - ((L1781Lo i).toQ : ℝ) ≤ ((L1781Wq i).toQ : ℝ) := by
  intro i
  have h : (L1781Cq i).toQ - (L1781Lo i).toQ ≤ (L1781Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1781Hwhi : ∀ i, ((L1781Hi i).toQ : ℝ) - ((L1781Cq i).toQ : ℝ) ≤ ((L1781Wq i).toQ : ℝ) := by
  intro i
  have h : (L1781Hi i).toQ - (L1781Cq i).toQ ≤ (L1781Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1781Ctx : NLCtx L1781Cert :=
  mkCtx L1781Cert L1781Hlo L1781Hhi L1781Hwlo L1781Hwhi

/-- **The packed terminal accepts `L1781`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1781Term : pCheckTerm L1781W L1781Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1781TermPos : ∀ x ∈ L1781Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1781Ctx) L1781W_le L1781W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1781Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1781Shape pshapes_len)
    L1781Shape hpos hfoldPS L1781Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1781Bank {x : Fin 6 → ℝ} (hx : x ∈ L1781Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1781TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1782 -/

def L1782Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1782Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1782Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1782Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1782Cert : NLICert6 := mkRad2Cert L1782Lo L1782Hi L1782Cq L1782Wq

def L1782W : Fin 6 → PInt := rad2W L1782Cert

theorem L1782W_le : ∀ i, (L1782Cert.wq i).toQ ≤ (L1782W i).toQ := rad2W_le _

theorem L1782W_nonneg : ∀ i, 0 ≤ (L1782Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1782Wq i).toQ := by fin_cases i <;> norm_num [L1782Wq, QR.toQ]
  exact h

theorem L1782Shape : L1782Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1782Hlo : ∀ i, ((L1782Lo i).toQ : ℝ) ≤ ((L1782Cq i).toQ : ℝ) := by
  intro i
  have h : (L1782Lo i).toQ ≤ (L1782Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1782Hhi : ∀ i, ((L1782Cq i).toQ : ℝ) ≤ ((L1782Hi i).toQ : ℝ) := by
  intro i
  have h : (L1782Cq i).toQ ≤ (L1782Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1782Hwlo : ∀ i, ((L1782Cq i).toQ : ℝ) - ((L1782Lo i).toQ : ℝ) ≤ ((L1782Wq i).toQ : ℝ) := by
  intro i
  have h : (L1782Cq i).toQ - (L1782Lo i).toQ ≤ (L1782Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1782Hwhi : ∀ i, ((L1782Hi i).toQ : ℝ) - ((L1782Cq i).toQ : ℝ) ≤ ((L1782Wq i).toQ : ℝ) := by
  intro i
  have h : (L1782Hi i).toQ - (L1782Cq i).toQ ≤ (L1782Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1782Ctx : NLCtx L1782Cert :=
  mkCtx L1782Cert L1782Hlo L1782Hhi L1782Hwlo L1782Hwhi

/-- **The packed terminal accepts `L1782`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1782Term : pCheckTerm L1782W L1782Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1782TermPos : ∀ x ∈ L1782Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1782Ctx) L1782W_le L1782W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1782Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1782Shape pshapes_len)
    L1782Shape hpos hfoldPS L1782Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1782Bank {x : Fin 6 → ℝ} (hx : x ∈ L1782Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1782TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1783 -/

def L1783Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1783Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1783Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1783Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1783Cert : NLICert6 := mkRad2Cert L1783Lo L1783Hi L1783Cq L1783Wq

def L1783W : Fin 6 → PInt := rad2W L1783Cert

theorem L1783W_le : ∀ i, (L1783Cert.wq i).toQ ≤ (L1783W i).toQ := rad2W_le _

theorem L1783W_nonneg : ∀ i, 0 ≤ (L1783Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1783Wq i).toQ := by fin_cases i <;> norm_num [L1783Wq, QR.toQ]
  exact h

theorem L1783Shape : L1783Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1783Hlo : ∀ i, ((L1783Lo i).toQ : ℝ) ≤ ((L1783Cq i).toQ : ℝ) := by
  intro i
  have h : (L1783Lo i).toQ ≤ (L1783Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1783Hhi : ∀ i, ((L1783Cq i).toQ : ℝ) ≤ ((L1783Hi i).toQ : ℝ) := by
  intro i
  have h : (L1783Cq i).toQ ≤ (L1783Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1783Hwlo : ∀ i, ((L1783Cq i).toQ : ℝ) - ((L1783Lo i).toQ : ℝ) ≤ ((L1783Wq i).toQ : ℝ) := by
  intro i
  have h : (L1783Cq i).toQ - (L1783Lo i).toQ ≤ (L1783Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1783Hwhi : ∀ i, ((L1783Hi i).toQ : ℝ) - ((L1783Cq i).toQ : ℝ) ≤ ((L1783Wq i).toQ : ℝ) := by
  intro i
  have h : (L1783Hi i).toQ - (L1783Cq i).toQ ≤ (L1783Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1783Ctx : NLCtx L1783Cert :=
  mkCtx L1783Cert L1783Hlo L1783Hhi L1783Hwlo L1783Hwhi

/-- **The packed terminal accepts `L1783`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1783Term : pCheckTerm L1783W L1783Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1783TermPos : ∀ x ∈ L1783Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1783Ctx) L1783W_le L1783W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1783Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1783Shape pshapes_len)
    L1783Shape hpos hfoldPS L1783Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1783Bank {x : Fin 6 → ℝ} (hx : x ∈ L1783Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1783TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1784 -/

def L1784Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1784Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1784Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1784Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1784Cert : NLICert6 := mkRad2Cert L1784Lo L1784Hi L1784Cq L1784Wq

def L1784W : Fin 6 → PInt := rad2W L1784Cert

theorem L1784W_le : ∀ i, (L1784Cert.wq i).toQ ≤ (L1784W i).toQ := rad2W_le _

theorem L1784W_nonneg : ∀ i, 0 ≤ (L1784Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1784Wq i).toQ := by fin_cases i <;> norm_num [L1784Wq, QR.toQ]
  exact h

theorem L1784Shape : L1784Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1784Hlo : ∀ i, ((L1784Lo i).toQ : ℝ) ≤ ((L1784Cq i).toQ : ℝ) := by
  intro i
  have h : (L1784Lo i).toQ ≤ (L1784Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1784Hhi : ∀ i, ((L1784Cq i).toQ : ℝ) ≤ ((L1784Hi i).toQ : ℝ) := by
  intro i
  have h : (L1784Cq i).toQ ≤ (L1784Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1784Hwlo : ∀ i, ((L1784Cq i).toQ : ℝ) - ((L1784Lo i).toQ : ℝ) ≤ ((L1784Wq i).toQ : ℝ) := by
  intro i
  have h : (L1784Cq i).toQ - (L1784Lo i).toQ ≤ (L1784Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1784Hwhi : ∀ i, ((L1784Hi i).toQ : ℝ) - ((L1784Cq i).toQ : ℝ) ≤ ((L1784Wq i).toQ : ℝ) := by
  intro i
  have h : (L1784Hi i).toQ - (L1784Cq i).toQ ≤ (L1784Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1784Ctx : NLCtx L1784Cert :=
  mkCtx L1784Cert L1784Hlo L1784Hhi L1784Hwlo L1784Hwhi

/-- **The packed terminal accepts `L1784`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1784Term : pCheckTerm L1784W L1784Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1784TermPos : ∀ x ∈ L1784Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1784Ctx) L1784W_le L1784W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1784Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1784Shape pshapes_len)
    L1784Shape hpos hfoldPS L1784Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1784Bank {x : Fin 6 → ℝ} (hx : x ∈ L1784Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1784TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1785 -/

def L1785Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1785Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1785Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1785Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1785Cert : NLICert6 := mkRad2Cert L1785Lo L1785Hi L1785Cq L1785Wq

def L1785W : Fin 6 → PInt := rad2W L1785Cert

theorem L1785W_le : ∀ i, (L1785Cert.wq i).toQ ≤ (L1785W i).toQ := rad2W_le _

theorem L1785W_nonneg : ∀ i, 0 ≤ (L1785Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1785Wq i).toQ := by fin_cases i <;> norm_num [L1785Wq, QR.toQ]
  exact h

theorem L1785Shape : L1785Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1785Hlo : ∀ i, ((L1785Lo i).toQ : ℝ) ≤ ((L1785Cq i).toQ : ℝ) := by
  intro i
  have h : (L1785Lo i).toQ ≤ (L1785Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1785Hhi : ∀ i, ((L1785Cq i).toQ : ℝ) ≤ ((L1785Hi i).toQ : ℝ) := by
  intro i
  have h : (L1785Cq i).toQ ≤ (L1785Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1785Hwlo : ∀ i, ((L1785Cq i).toQ : ℝ) - ((L1785Lo i).toQ : ℝ) ≤ ((L1785Wq i).toQ : ℝ) := by
  intro i
  have h : (L1785Cq i).toQ - (L1785Lo i).toQ ≤ (L1785Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1785Hwhi : ∀ i, ((L1785Hi i).toQ : ℝ) - ((L1785Cq i).toQ : ℝ) ≤ ((L1785Wq i).toQ : ℝ) := by
  intro i
  have h : (L1785Hi i).toQ - (L1785Cq i).toQ ≤ (L1785Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1785Ctx : NLCtx L1785Cert :=
  mkCtx L1785Cert L1785Hlo L1785Hhi L1785Hwlo L1785Hwhi

/-- **The packed terminal accepts `L1785`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1785Term : pCheckTerm L1785W L1785Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1785TermPos : ∀ x ∈ L1785Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1785Ctx) L1785W_le L1785W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1785Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1785Shape pshapes_len)
    L1785Shape hpos hfoldPS L1785Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1785Bank {x : Fin 6 → ℝ} (hx : x ∈ L1785Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1785TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1786 -/

def L1786Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1786Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1786Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1786Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1786Cert : NLICert6 := mkRad2Cert L1786Lo L1786Hi L1786Cq L1786Wq

def L1786W : Fin 6 → PInt := rad2W L1786Cert

theorem L1786W_le : ∀ i, (L1786Cert.wq i).toQ ≤ (L1786W i).toQ := rad2W_le _

theorem L1786W_nonneg : ∀ i, 0 ≤ (L1786Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1786Wq i).toQ := by fin_cases i <;> norm_num [L1786Wq, QR.toQ]
  exact h

theorem L1786Shape : L1786Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1786Hlo : ∀ i, ((L1786Lo i).toQ : ℝ) ≤ ((L1786Cq i).toQ : ℝ) := by
  intro i
  have h : (L1786Lo i).toQ ≤ (L1786Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1786Hhi : ∀ i, ((L1786Cq i).toQ : ℝ) ≤ ((L1786Hi i).toQ : ℝ) := by
  intro i
  have h : (L1786Cq i).toQ ≤ (L1786Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1786Hwlo : ∀ i, ((L1786Cq i).toQ : ℝ) - ((L1786Lo i).toQ : ℝ) ≤ ((L1786Wq i).toQ : ℝ) := by
  intro i
  have h : (L1786Cq i).toQ - (L1786Lo i).toQ ≤ (L1786Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1786Hwhi : ∀ i, ((L1786Hi i).toQ : ℝ) - ((L1786Cq i).toQ : ℝ) ≤ ((L1786Wq i).toQ : ℝ) := by
  intro i
  have h : (L1786Hi i).toQ - (L1786Cq i).toQ ≤ (L1786Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1786Ctx : NLCtx L1786Cert :=
  mkCtx L1786Cert L1786Hlo L1786Hhi L1786Hwlo L1786Hwhi

/-- **The packed terminal accepts `L1786`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1786Term : pCheckTerm L1786W L1786Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1786TermPos : ∀ x ∈ L1786Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1786Ctx) L1786W_le L1786W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1786Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1786Shape pshapes_len)
    L1786Shape hpos hfoldPS L1786Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1786Bank {x : Fin 6 → ℝ} (hx : x ∈ L1786Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1786TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1787 -/

def L1787Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1787Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1787Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1787Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1787Cert : NLICert6 := mkRad2Cert L1787Lo L1787Hi L1787Cq L1787Wq

def L1787W : Fin 6 → PInt := rad2W L1787Cert

theorem L1787W_le : ∀ i, (L1787Cert.wq i).toQ ≤ (L1787W i).toQ := rad2W_le _

theorem L1787W_nonneg : ∀ i, 0 ≤ (L1787Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1787Wq i).toQ := by fin_cases i <;> norm_num [L1787Wq, QR.toQ]
  exact h

theorem L1787Shape : L1787Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1787Hlo : ∀ i, ((L1787Lo i).toQ : ℝ) ≤ ((L1787Cq i).toQ : ℝ) := by
  intro i
  have h : (L1787Lo i).toQ ≤ (L1787Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1787Hhi : ∀ i, ((L1787Cq i).toQ : ℝ) ≤ ((L1787Hi i).toQ : ℝ) := by
  intro i
  have h : (L1787Cq i).toQ ≤ (L1787Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1787Hwlo : ∀ i, ((L1787Cq i).toQ : ℝ) - ((L1787Lo i).toQ : ℝ) ≤ ((L1787Wq i).toQ : ℝ) := by
  intro i
  have h : (L1787Cq i).toQ - (L1787Lo i).toQ ≤ (L1787Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1787Hwhi : ∀ i, ((L1787Hi i).toQ : ℝ) - ((L1787Cq i).toQ : ℝ) ≤ ((L1787Wq i).toQ : ℝ) := by
  intro i
  have h : (L1787Hi i).toQ - (L1787Cq i).toQ ≤ (L1787Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1787Ctx : NLCtx L1787Cert :=
  mkCtx L1787Cert L1787Hlo L1787Hhi L1787Hwlo L1787Hwhi

/-- **The packed terminal accepts `L1787`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1787Term : pCheckTerm L1787W L1787Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1787TermPos : ∀ x ∈ L1787Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1787Ctx) L1787W_le L1787W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1787Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1787Shape pshapes_len)
    L1787Shape hpos hfoldPS L1787Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1787Bank {x : Fin 6 → ℝ} (hx : x ∈ L1787Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1787TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1788 -/

def L1788Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1788Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1788Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1788Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1788Cert : NLICert6 := mkRad2Cert L1788Lo L1788Hi L1788Cq L1788Wq

def L1788W : Fin 6 → PInt := rad2W L1788Cert

theorem L1788W_le : ∀ i, (L1788Cert.wq i).toQ ≤ (L1788W i).toQ := rad2W_le _

theorem L1788W_nonneg : ∀ i, 0 ≤ (L1788Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1788Wq i).toQ := by fin_cases i <;> norm_num [L1788Wq, QR.toQ]
  exact h

theorem L1788Shape : L1788Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1788Hlo : ∀ i, ((L1788Lo i).toQ : ℝ) ≤ ((L1788Cq i).toQ : ℝ) := by
  intro i
  have h : (L1788Lo i).toQ ≤ (L1788Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1788Hhi : ∀ i, ((L1788Cq i).toQ : ℝ) ≤ ((L1788Hi i).toQ : ℝ) := by
  intro i
  have h : (L1788Cq i).toQ ≤ (L1788Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1788Hwlo : ∀ i, ((L1788Cq i).toQ : ℝ) - ((L1788Lo i).toQ : ℝ) ≤ ((L1788Wq i).toQ : ℝ) := by
  intro i
  have h : (L1788Cq i).toQ - (L1788Lo i).toQ ≤ (L1788Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1788Hwhi : ∀ i, ((L1788Hi i).toQ : ℝ) - ((L1788Cq i).toQ : ℝ) ≤ ((L1788Wq i).toQ : ℝ) := by
  intro i
  have h : (L1788Hi i).toQ - (L1788Cq i).toQ ≤ (L1788Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1788Ctx : NLCtx L1788Cert :=
  mkCtx L1788Cert L1788Hlo L1788Hhi L1788Hwlo L1788Hwhi

/-- **The packed terminal accepts `L1788`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1788Term : pCheckTerm L1788W L1788Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1788TermPos : ∀ x ∈ L1788Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1788Ctx) L1788W_le L1788W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1788Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1788Shape pshapes_len)
    L1788Shape hpos hfoldPS L1788Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1788Bank {x : Fin 6 → ℝ} (hx : x ∈ L1788Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1788TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1789 -/

def L1789Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1789Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1789Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1789Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1789Cert : NLICert6 := mkRad2Cert L1789Lo L1789Hi L1789Cq L1789Wq

def L1789W : Fin 6 → PInt := rad2W L1789Cert

theorem L1789W_le : ∀ i, (L1789Cert.wq i).toQ ≤ (L1789W i).toQ := rad2W_le _

theorem L1789W_nonneg : ∀ i, 0 ≤ (L1789Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1789Wq i).toQ := by fin_cases i <;> norm_num [L1789Wq, QR.toQ]
  exact h

theorem L1789Shape : L1789Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1789Hlo : ∀ i, ((L1789Lo i).toQ : ℝ) ≤ ((L1789Cq i).toQ : ℝ) := by
  intro i
  have h : (L1789Lo i).toQ ≤ (L1789Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1789Hhi : ∀ i, ((L1789Cq i).toQ : ℝ) ≤ ((L1789Hi i).toQ : ℝ) := by
  intro i
  have h : (L1789Cq i).toQ ≤ (L1789Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1789Hwlo : ∀ i, ((L1789Cq i).toQ : ℝ) - ((L1789Lo i).toQ : ℝ) ≤ ((L1789Wq i).toQ : ℝ) := by
  intro i
  have h : (L1789Cq i).toQ - (L1789Lo i).toQ ≤ (L1789Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1789Hwhi : ∀ i, ((L1789Hi i).toQ : ℝ) - ((L1789Cq i).toQ : ℝ) ≤ ((L1789Wq i).toQ : ℝ) := by
  intro i
  have h : (L1789Hi i).toQ - (L1789Cq i).toQ ≤ (L1789Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1789Ctx : NLCtx L1789Cert :=
  mkCtx L1789Cert L1789Hlo L1789Hhi L1789Hwlo L1789Hwhi

/-- **The packed terminal accepts `L1789`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1789Term : pCheckTerm L1789W L1789Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1789TermPos : ∀ x ∈ L1789Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1789Ctx) L1789W_le L1789W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1789Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1789Shape pshapes_len)
    L1789Shape hpos hfoldPS L1789Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1789Bank {x : Fin 6 → ℝ} (hx : x ∈ L1789Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1789TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1790 -/

def L1790Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1790Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1790Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1790Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1790Cert : NLICert6 := mkRad2Cert L1790Lo L1790Hi L1790Cq L1790Wq

def L1790W : Fin 6 → PInt := rad2W L1790Cert

theorem L1790W_le : ∀ i, (L1790Cert.wq i).toQ ≤ (L1790W i).toQ := rad2W_le _

theorem L1790W_nonneg : ∀ i, 0 ≤ (L1790Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1790Wq i).toQ := by fin_cases i <;> norm_num [L1790Wq, QR.toQ]
  exact h

theorem L1790Shape : L1790Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1790Hlo : ∀ i, ((L1790Lo i).toQ : ℝ) ≤ ((L1790Cq i).toQ : ℝ) := by
  intro i
  have h : (L1790Lo i).toQ ≤ (L1790Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1790Hhi : ∀ i, ((L1790Cq i).toQ : ℝ) ≤ ((L1790Hi i).toQ : ℝ) := by
  intro i
  have h : (L1790Cq i).toQ ≤ (L1790Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1790Hwlo : ∀ i, ((L1790Cq i).toQ : ℝ) - ((L1790Lo i).toQ : ℝ) ≤ ((L1790Wq i).toQ : ℝ) := by
  intro i
  have h : (L1790Cq i).toQ - (L1790Lo i).toQ ≤ (L1790Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1790Hwhi : ∀ i, ((L1790Hi i).toQ : ℝ) - ((L1790Cq i).toQ : ℝ) ≤ ((L1790Wq i).toQ : ℝ) := by
  intro i
  have h : (L1790Hi i).toQ - (L1790Cq i).toQ ≤ (L1790Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1790Ctx : NLCtx L1790Cert :=
  mkCtx L1790Cert L1790Hlo L1790Hhi L1790Hwlo L1790Hwhi

/-- **The packed terminal accepts `L1790`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1790Term : pCheckTerm L1790W L1790Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1790TermPos : ∀ x ∈ L1790Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1790Ctx) L1790W_le L1790W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1790Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1790Shape pshapes_len)
    L1790Shape hpos hfoldPS L1790Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1790Bank {x : Fin 6 → ℝ} (hx : x ∈ L1790Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1790TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1791 -/

def L1791Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1791Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1791Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1791Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1791Cert : NLICert6 := mkRad2Cert L1791Lo L1791Hi L1791Cq L1791Wq

def L1791W : Fin 6 → PInt := rad2W L1791Cert

theorem L1791W_le : ∀ i, (L1791Cert.wq i).toQ ≤ (L1791W i).toQ := rad2W_le _

theorem L1791W_nonneg : ∀ i, 0 ≤ (L1791Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1791Wq i).toQ := by fin_cases i <;> norm_num [L1791Wq, QR.toQ]
  exact h

theorem L1791Shape : L1791Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1791Hlo : ∀ i, ((L1791Lo i).toQ : ℝ) ≤ ((L1791Cq i).toQ : ℝ) := by
  intro i
  have h : (L1791Lo i).toQ ≤ (L1791Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1791Hhi : ∀ i, ((L1791Cq i).toQ : ℝ) ≤ ((L1791Hi i).toQ : ℝ) := by
  intro i
  have h : (L1791Cq i).toQ ≤ (L1791Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1791Hwlo : ∀ i, ((L1791Cq i).toQ : ℝ) - ((L1791Lo i).toQ : ℝ) ≤ ((L1791Wq i).toQ : ℝ) := by
  intro i
  have h : (L1791Cq i).toQ - (L1791Lo i).toQ ≤ (L1791Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1791Hwhi : ∀ i, ((L1791Hi i).toQ : ℝ) - ((L1791Cq i).toQ : ℝ) ≤ ((L1791Wq i).toQ : ℝ) := by
  intro i
  have h : (L1791Hi i).toQ - (L1791Cq i).toQ ≤ (L1791Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1791Ctx : NLCtx L1791Cert :=
  mkCtx L1791Cert L1791Hlo L1791Hhi L1791Hwlo L1791Hwhi

/-- **The packed terminal accepts `L1791`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1791Term : pCheckTerm L1791W L1791Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1791TermPos : ∀ x ∈ L1791Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1791Ctx) L1791W_le L1791W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1791Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1791Shape pshapes_len)
    L1791Shape hpos hfoldPS L1791Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1791Bank {x : Fin 6 → ℝ} (hx : x ∈ L1791Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1791TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
