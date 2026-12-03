/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_039 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0624 -/

def L0624Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0624Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0624Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0624Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0624Cert : NLICert6 := mkRad2Cert L0624Lo L0624Hi L0624Cq L0624Wq

def L0624W : Fin 6 → PInt := rad2W L0624Cert

theorem L0624W_le : ∀ i, (L0624Cert.wq i).toQ ≤ (L0624W i).toQ := rad2W_le _

theorem L0624W_nonneg : ∀ i, 0 ≤ (L0624Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0624Wq i).toQ := by fin_cases i <;> norm_num [L0624Wq, QR.toQ]
  exact h

theorem L0624Shape : L0624Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0624Hlo : ∀ i, ((L0624Lo i).toQ : ℝ) ≤ ((L0624Cq i).toQ : ℝ) := by
  intro i
  have h : (L0624Lo i).toQ ≤ (L0624Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0624Hhi : ∀ i, ((L0624Cq i).toQ : ℝ) ≤ ((L0624Hi i).toQ : ℝ) := by
  intro i
  have h : (L0624Cq i).toQ ≤ (L0624Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0624Hwlo : ∀ i, ((L0624Cq i).toQ : ℝ) - ((L0624Lo i).toQ : ℝ) ≤ ((L0624Wq i).toQ : ℝ) := by
  intro i
  have h : (L0624Cq i).toQ - (L0624Lo i).toQ ≤ (L0624Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0624Hwhi : ∀ i, ((L0624Hi i).toQ : ℝ) - ((L0624Cq i).toQ : ℝ) ≤ ((L0624Wq i).toQ : ℝ) := by
  intro i
  have h : (L0624Hi i).toQ - (L0624Cq i).toQ ≤ (L0624Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0624Ctx : NLCtx L0624Cert :=
  mkCtx L0624Cert L0624Hlo L0624Hhi L0624Hwlo L0624Hwhi

/-- **The packed terminal accepts `L0624`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0624Term : pCheckTerm L0624W L0624Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0624TermPos : ∀ x ∈ L0624Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0624Ctx) L0624W_le L0624W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0624Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0624Shape pshapes_len)
    L0624Shape hpos hfoldPS L0624Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0624Bank {x : Fin 6 → ℝ} (hx : x ∈ L0624Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0624TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0625 -/

def L0625Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0625Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0625Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0625Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0625Cert : NLICert6 := mkRad2Cert L0625Lo L0625Hi L0625Cq L0625Wq

def L0625W : Fin 6 → PInt := rad2W L0625Cert

theorem L0625W_le : ∀ i, (L0625Cert.wq i).toQ ≤ (L0625W i).toQ := rad2W_le _

theorem L0625W_nonneg : ∀ i, 0 ≤ (L0625Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0625Wq i).toQ := by fin_cases i <;> norm_num [L0625Wq, QR.toQ]
  exact h

theorem L0625Shape : L0625Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0625Hlo : ∀ i, ((L0625Lo i).toQ : ℝ) ≤ ((L0625Cq i).toQ : ℝ) := by
  intro i
  have h : (L0625Lo i).toQ ≤ (L0625Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0625Hhi : ∀ i, ((L0625Cq i).toQ : ℝ) ≤ ((L0625Hi i).toQ : ℝ) := by
  intro i
  have h : (L0625Cq i).toQ ≤ (L0625Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0625Hwlo : ∀ i, ((L0625Cq i).toQ : ℝ) - ((L0625Lo i).toQ : ℝ) ≤ ((L0625Wq i).toQ : ℝ) := by
  intro i
  have h : (L0625Cq i).toQ - (L0625Lo i).toQ ≤ (L0625Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0625Hwhi : ∀ i, ((L0625Hi i).toQ : ℝ) - ((L0625Cq i).toQ : ℝ) ≤ ((L0625Wq i).toQ : ℝ) := by
  intro i
  have h : (L0625Hi i).toQ - (L0625Cq i).toQ ≤ (L0625Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0625Ctx : NLCtx L0625Cert :=
  mkCtx L0625Cert L0625Hlo L0625Hhi L0625Hwlo L0625Hwhi

/-- **The packed terminal accepts `L0625`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0625Term : pCheckTerm L0625W L0625Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0625TermPos : ∀ x ∈ L0625Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0625Ctx) L0625W_le L0625W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0625Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0625Shape pshapes_len)
    L0625Shape hpos hfoldPS L0625Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0625Bank {x : Fin 6 → ℝ} (hx : x ∈ L0625Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0625TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0626 -/

def L0626Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0626Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0626Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0626Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0626Cert : NLICert6 := mkRad2Cert L0626Lo L0626Hi L0626Cq L0626Wq

def L0626W : Fin 6 → PInt := rad2W L0626Cert

theorem L0626W_le : ∀ i, (L0626Cert.wq i).toQ ≤ (L0626W i).toQ := rad2W_le _

theorem L0626W_nonneg : ∀ i, 0 ≤ (L0626Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0626Wq i).toQ := by fin_cases i <;> norm_num [L0626Wq, QR.toQ]
  exact h

theorem L0626Shape : L0626Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0626Hlo : ∀ i, ((L0626Lo i).toQ : ℝ) ≤ ((L0626Cq i).toQ : ℝ) := by
  intro i
  have h : (L0626Lo i).toQ ≤ (L0626Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0626Hhi : ∀ i, ((L0626Cq i).toQ : ℝ) ≤ ((L0626Hi i).toQ : ℝ) := by
  intro i
  have h : (L0626Cq i).toQ ≤ (L0626Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0626Hwlo : ∀ i, ((L0626Cq i).toQ : ℝ) - ((L0626Lo i).toQ : ℝ) ≤ ((L0626Wq i).toQ : ℝ) := by
  intro i
  have h : (L0626Cq i).toQ - (L0626Lo i).toQ ≤ (L0626Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0626Hwhi : ∀ i, ((L0626Hi i).toQ : ℝ) - ((L0626Cq i).toQ : ℝ) ≤ ((L0626Wq i).toQ : ℝ) := by
  intro i
  have h : (L0626Hi i).toQ - (L0626Cq i).toQ ≤ (L0626Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0626Ctx : NLCtx L0626Cert :=
  mkCtx L0626Cert L0626Hlo L0626Hhi L0626Hwlo L0626Hwhi

/-- **The packed terminal accepts `L0626`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0626Term : pCheckTerm L0626W L0626Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0626TermPos : ∀ x ∈ L0626Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0626Ctx) L0626W_le L0626W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0626Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0626Shape pshapes_len)
    L0626Shape hpos hfoldPS L0626Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0626Bank {x : Fin 6 → ℝ} (hx : x ∈ L0626Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0626TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0627 -/

def L0627Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0627Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0627Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0627Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0627Cert : NLICert6 := mkRad2Cert L0627Lo L0627Hi L0627Cq L0627Wq

def L0627W : Fin 6 → PInt := rad2W L0627Cert

theorem L0627W_le : ∀ i, (L0627Cert.wq i).toQ ≤ (L0627W i).toQ := rad2W_le _

theorem L0627W_nonneg : ∀ i, 0 ≤ (L0627Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0627Wq i).toQ := by fin_cases i <;> norm_num [L0627Wq, QR.toQ]
  exact h

theorem L0627Shape : L0627Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0627Hlo : ∀ i, ((L0627Lo i).toQ : ℝ) ≤ ((L0627Cq i).toQ : ℝ) := by
  intro i
  have h : (L0627Lo i).toQ ≤ (L0627Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0627Hhi : ∀ i, ((L0627Cq i).toQ : ℝ) ≤ ((L0627Hi i).toQ : ℝ) := by
  intro i
  have h : (L0627Cq i).toQ ≤ (L0627Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0627Hwlo : ∀ i, ((L0627Cq i).toQ : ℝ) - ((L0627Lo i).toQ : ℝ) ≤ ((L0627Wq i).toQ : ℝ) := by
  intro i
  have h : (L0627Cq i).toQ - (L0627Lo i).toQ ≤ (L0627Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0627Hwhi : ∀ i, ((L0627Hi i).toQ : ℝ) - ((L0627Cq i).toQ : ℝ) ≤ ((L0627Wq i).toQ : ℝ) := by
  intro i
  have h : (L0627Hi i).toQ - (L0627Cq i).toQ ≤ (L0627Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0627Ctx : NLCtx L0627Cert :=
  mkCtx L0627Cert L0627Hlo L0627Hhi L0627Hwlo L0627Hwhi

/-- **The packed terminal accepts `L0627`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0627Term : pCheckTerm L0627W L0627Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0627TermPos : ∀ x ∈ L0627Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0627Ctx) L0627W_le L0627W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0627Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0627Shape pshapes_len)
    L0627Shape hpos hfoldPS L0627Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0627Bank {x : Fin 6 → ℝ} (hx : x ∈ L0627Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0627TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0628 -/

def L0628Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0628Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0628Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0628Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0628Cert : NLICert6 := mkRad2Cert L0628Lo L0628Hi L0628Cq L0628Wq

def L0628W : Fin 6 → PInt := rad2W L0628Cert

theorem L0628W_le : ∀ i, (L0628Cert.wq i).toQ ≤ (L0628W i).toQ := rad2W_le _

theorem L0628W_nonneg : ∀ i, 0 ≤ (L0628Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0628Wq i).toQ := by fin_cases i <;> norm_num [L0628Wq, QR.toQ]
  exact h

theorem L0628Shape : L0628Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0628Hlo : ∀ i, ((L0628Lo i).toQ : ℝ) ≤ ((L0628Cq i).toQ : ℝ) := by
  intro i
  have h : (L0628Lo i).toQ ≤ (L0628Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0628Hhi : ∀ i, ((L0628Cq i).toQ : ℝ) ≤ ((L0628Hi i).toQ : ℝ) := by
  intro i
  have h : (L0628Cq i).toQ ≤ (L0628Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0628Hwlo : ∀ i, ((L0628Cq i).toQ : ℝ) - ((L0628Lo i).toQ : ℝ) ≤ ((L0628Wq i).toQ : ℝ) := by
  intro i
  have h : (L0628Cq i).toQ - (L0628Lo i).toQ ≤ (L0628Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0628Hwhi : ∀ i, ((L0628Hi i).toQ : ℝ) - ((L0628Cq i).toQ : ℝ) ≤ ((L0628Wq i).toQ : ℝ) := by
  intro i
  have h : (L0628Hi i).toQ - (L0628Cq i).toQ ≤ (L0628Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0628Ctx : NLCtx L0628Cert :=
  mkCtx L0628Cert L0628Hlo L0628Hhi L0628Hwlo L0628Hwhi

/-- **The packed terminal accepts `L0628`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0628Term : pCheckTerm L0628W L0628Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0628TermPos : ∀ x ∈ L0628Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0628Ctx) L0628W_le L0628W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0628Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0628Shape pshapes_len)
    L0628Shape hpos hfoldPS L0628Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0628Bank {x : Fin 6 → ℝ} (hx : x ∈ L0628Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0628TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0629 -/

def L0629Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0629Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0629Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0629Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0629Cert : NLICert6 := mkRad2Cert L0629Lo L0629Hi L0629Cq L0629Wq

def L0629W : Fin 6 → PInt := rad2W L0629Cert

theorem L0629W_le : ∀ i, (L0629Cert.wq i).toQ ≤ (L0629W i).toQ := rad2W_le _

theorem L0629W_nonneg : ∀ i, 0 ≤ (L0629Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0629Wq i).toQ := by fin_cases i <;> norm_num [L0629Wq, QR.toQ]
  exact h

theorem L0629Shape : L0629Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0629Hlo : ∀ i, ((L0629Lo i).toQ : ℝ) ≤ ((L0629Cq i).toQ : ℝ) := by
  intro i
  have h : (L0629Lo i).toQ ≤ (L0629Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0629Hhi : ∀ i, ((L0629Cq i).toQ : ℝ) ≤ ((L0629Hi i).toQ : ℝ) := by
  intro i
  have h : (L0629Cq i).toQ ≤ (L0629Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0629Hwlo : ∀ i, ((L0629Cq i).toQ : ℝ) - ((L0629Lo i).toQ : ℝ) ≤ ((L0629Wq i).toQ : ℝ) := by
  intro i
  have h : (L0629Cq i).toQ - (L0629Lo i).toQ ≤ (L0629Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0629Hwhi : ∀ i, ((L0629Hi i).toQ : ℝ) - ((L0629Cq i).toQ : ℝ) ≤ ((L0629Wq i).toQ : ℝ) := by
  intro i
  have h : (L0629Hi i).toQ - (L0629Cq i).toQ ≤ (L0629Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0629Ctx : NLCtx L0629Cert :=
  mkCtx L0629Cert L0629Hlo L0629Hhi L0629Hwlo L0629Hwhi

/-- **The packed terminal accepts `L0629`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0629Term : pCheckTerm L0629W L0629Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0629TermPos : ∀ x ∈ L0629Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0629Ctx) L0629W_le L0629W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0629Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0629Shape pshapes_len)
    L0629Shape hpos hfoldPS L0629Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0629Bank {x : Fin 6 → ℝ} (hx : x ∈ L0629Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0629TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0630 -/

def L0630Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0630Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0630Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0630Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0630Cert : NLICert6 := mkRad2Cert L0630Lo L0630Hi L0630Cq L0630Wq

def L0630W : Fin 6 → PInt := rad2W L0630Cert

theorem L0630W_le : ∀ i, (L0630Cert.wq i).toQ ≤ (L0630W i).toQ := rad2W_le _

theorem L0630W_nonneg : ∀ i, 0 ≤ (L0630Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0630Wq i).toQ := by fin_cases i <;> norm_num [L0630Wq, QR.toQ]
  exact h

theorem L0630Shape : L0630Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0630Hlo : ∀ i, ((L0630Lo i).toQ : ℝ) ≤ ((L0630Cq i).toQ : ℝ) := by
  intro i
  have h : (L0630Lo i).toQ ≤ (L0630Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0630Hhi : ∀ i, ((L0630Cq i).toQ : ℝ) ≤ ((L0630Hi i).toQ : ℝ) := by
  intro i
  have h : (L0630Cq i).toQ ≤ (L0630Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0630Hwlo : ∀ i, ((L0630Cq i).toQ : ℝ) - ((L0630Lo i).toQ : ℝ) ≤ ((L0630Wq i).toQ : ℝ) := by
  intro i
  have h : (L0630Cq i).toQ - (L0630Lo i).toQ ≤ (L0630Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0630Hwhi : ∀ i, ((L0630Hi i).toQ : ℝ) - ((L0630Cq i).toQ : ℝ) ≤ ((L0630Wq i).toQ : ℝ) := by
  intro i
  have h : (L0630Hi i).toQ - (L0630Cq i).toQ ≤ (L0630Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0630Ctx : NLCtx L0630Cert :=
  mkCtx L0630Cert L0630Hlo L0630Hhi L0630Hwlo L0630Hwhi

/-- **The packed terminal accepts `L0630`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0630Term : pCheckTerm L0630W L0630Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0630TermPos : ∀ x ∈ L0630Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0630Ctx) L0630W_le L0630W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0630Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0630Shape pshapes_len)
    L0630Shape hpos hfoldPS L0630Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0630Bank {x : Fin 6 → ℝ} (hx : x ∈ L0630Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0630TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0631 -/

def L0631Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0631Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0631Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0631Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0631Cert : NLICert6 := mkRad2Cert L0631Lo L0631Hi L0631Cq L0631Wq

def L0631W : Fin 6 → PInt := rad2W L0631Cert

theorem L0631W_le : ∀ i, (L0631Cert.wq i).toQ ≤ (L0631W i).toQ := rad2W_le _

theorem L0631W_nonneg : ∀ i, 0 ≤ (L0631Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0631Wq i).toQ := by fin_cases i <;> norm_num [L0631Wq, QR.toQ]
  exact h

theorem L0631Shape : L0631Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0631Hlo : ∀ i, ((L0631Lo i).toQ : ℝ) ≤ ((L0631Cq i).toQ : ℝ) := by
  intro i
  have h : (L0631Lo i).toQ ≤ (L0631Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0631Hhi : ∀ i, ((L0631Cq i).toQ : ℝ) ≤ ((L0631Hi i).toQ : ℝ) := by
  intro i
  have h : (L0631Cq i).toQ ≤ (L0631Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0631Hwlo : ∀ i, ((L0631Cq i).toQ : ℝ) - ((L0631Lo i).toQ : ℝ) ≤ ((L0631Wq i).toQ : ℝ) := by
  intro i
  have h : (L0631Cq i).toQ - (L0631Lo i).toQ ≤ (L0631Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0631Hwhi : ∀ i, ((L0631Hi i).toQ : ℝ) - ((L0631Cq i).toQ : ℝ) ≤ ((L0631Wq i).toQ : ℝ) := by
  intro i
  have h : (L0631Hi i).toQ - (L0631Cq i).toQ ≤ (L0631Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0631Ctx : NLCtx L0631Cert :=
  mkCtx L0631Cert L0631Hlo L0631Hhi L0631Hwlo L0631Hwhi

/-- **The packed terminal accepts `L0631`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0631Term : pCheckTerm L0631W L0631Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0631TermPos : ∀ x ∈ L0631Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0631Ctx) L0631W_le L0631W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0631Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0631Shape pshapes_len)
    L0631Shape hpos hfoldPS L0631Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0631Bank {x : Fin 6 → ℝ} (hx : x ∈ L0631Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0631TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0632 -/

def L0632Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0632Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0632Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0632Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0632Cert : NLICert6 := mkRad2Cert L0632Lo L0632Hi L0632Cq L0632Wq

def L0632W : Fin 6 → PInt := rad2W L0632Cert

theorem L0632W_le : ∀ i, (L0632Cert.wq i).toQ ≤ (L0632W i).toQ := rad2W_le _

theorem L0632W_nonneg : ∀ i, 0 ≤ (L0632Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0632Wq i).toQ := by fin_cases i <;> norm_num [L0632Wq, QR.toQ]
  exact h

theorem L0632Shape : L0632Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0632Hlo : ∀ i, ((L0632Lo i).toQ : ℝ) ≤ ((L0632Cq i).toQ : ℝ) := by
  intro i
  have h : (L0632Lo i).toQ ≤ (L0632Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0632Hhi : ∀ i, ((L0632Cq i).toQ : ℝ) ≤ ((L0632Hi i).toQ : ℝ) := by
  intro i
  have h : (L0632Cq i).toQ ≤ (L0632Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0632Hwlo : ∀ i, ((L0632Cq i).toQ : ℝ) - ((L0632Lo i).toQ : ℝ) ≤ ((L0632Wq i).toQ : ℝ) := by
  intro i
  have h : (L0632Cq i).toQ - (L0632Lo i).toQ ≤ (L0632Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0632Hwhi : ∀ i, ((L0632Hi i).toQ : ℝ) - ((L0632Cq i).toQ : ℝ) ≤ ((L0632Wq i).toQ : ℝ) := by
  intro i
  have h : (L0632Hi i).toQ - (L0632Cq i).toQ ≤ (L0632Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0632Ctx : NLCtx L0632Cert :=
  mkCtx L0632Cert L0632Hlo L0632Hhi L0632Hwlo L0632Hwhi

/-- **The packed terminal accepts `L0632`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0632Term : pCheckTerm L0632W L0632Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0632TermPos : ∀ x ∈ L0632Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0632Ctx) L0632W_le L0632W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0632Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0632Shape pshapes_len)
    L0632Shape hpos hfoldPS L0632Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0632Bank {x : Fin 6 → ℝ} (hx : x ∈ L0632Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0632TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0633 -/

def L0633Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0633Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0633Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0633Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0633Cert : NLICert6 := mkRad2Cert L0633Lo L0633Hi L0633Cq L0633Wq

def L0633W : Fin 6 → PInt := rad2W L0633Cert

theorem L0633W_le : ∀ i, (L0633Cert.wq i).toQ ≤ (L0633W i).toQ := rad2W_le _

theorem L0633W_nonneg : ∀ i, 0 ≤ (L0633Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0633Wq i).toQ := by fin_cases i <;> norm_num [L0633Wq, QR.toQ]
  exact h

theorem L0633Shape : L0633Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0633Hlo : ∀ i, ((L0633Lo i).toQ : ℝ) ≤ ((L0633Cq i).toQ : ℝ) := by
  intro i
  have h : (L0633Lo i).toQ ≤ (L0633Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0633Hhi : ∀ i, ((L0633Cq i).toQ : ℝ) ≤ ((L0633Hi i).toQ : ℝ) := by
  intro i
  have h : (L0633Cq i).toQ ≤ (L0633Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0633Hwlo : ∀ i, ((L0633Cq i).toQ : ℝ) - ((L0633Lo i).toQ : ℝ) ≤ ((L0633Wq i).toQ : ℝ) := by
  intro i
  have h : (L0633Cq i).toQ - (L0633Lo i).toQ ≤ (L0633Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0633Hwhi : ∀ i, ((L0633Hi i).toQ : ℝ) - ((L0633Cq i).toQ : ℝ) ≤ ((L0633Wq i).toQ : ℝ) := by
  intro i
  have h : (L0633Hi i).toQ - (L0633Cq i).toQ ≤ (L0633Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0633Ctx : NLCtx L0633Cert :=
  mkCtx L0633Cert L0633Hlo L0633Hhi L0633Hwlo L0633Hwhi

/-- **The packed terminal accepts `L0633`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0633Term : pCheckTerm L0633W L0633Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0633TermPos : ∀ x ∈ L0633Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0633Ctx) L0633W_le L0633W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0633Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0633Shape pshapes_len)
    L0633Shape hpos hfoldPS L0633Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0633Bank {x : Fin 6 → ℝ} (hx : x ∈ L0633Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0633TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0634 -/

def L0634Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0634Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0634Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0634Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0634Cert : NLICert6 := mkRad2Cert L0634Lo L0634Hi L0634Cq L0634Wq

def L0634W : Fin 6 → PInt := rad2W L0634Cert

theorem L0634W_le : ∀ i, (L0634Cert.wq i).toQ ≤ (L0634W i).toQ := rad2W_le _

theorem L0634W_nonneg : ∀ i, 0 ≤ (L0634Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0634Wq i).toQ := by fin_cases i <;> norm_num [L0634Wq, QR.toQ]
  exact h

theorem L0634Shape : L0634Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0634Hlo : ∀ i, ((L0634Lo i).toQ : ℝ) ≤ ((L0634Cq i).toQ : ℝ) := by
  intro i
  have h : (L0634Lo i).toQ ≤ (L0634Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0634Hhi : ∀ i, ((L0634Cq i).toQ : ℝ) ≤ ((L0634Hi i).toQ : ℝ) := by
  intro i
  have h : (L0634Cq i).toQ ≤ (L0634Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0634Hwlo : ∀ i, ((L0634Cq i).toQ : ℝ) - ((L0634Lo i).toQ : ℝ) ≤ ((L0634Wq i).toQ : ℝ) := by
  intro i
  have h : (L0634Cq i).toQ - (L0634Lo i).toQ ≤ (L0634Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0634Hwhi : ∀ i, ((L0634Hi i).toQ : ℝ) - ((L0634Cq i).toQ : ℝ) ≤ ((L0634Wq i).toQ : ℝ) := by
  intro i
  have h : (L0634Hi i).toQ - (L0634Cq i).toQ ≤ (L0634Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0634Ctx : NLCtx L0634Cert :=
  mkCtx L0634Cert L0634Hlo L0634Hhi L0634Hwlo L0634Hwhi

/-- **The packed terminal accepts `L0634`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0634Term : pCheckTerm L0634W L0634Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0634TermPos : ∀ x ∈ L0634Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0634Ctx) L0634W_le L0634W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0634Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0634Shape pshapes_len)
    L0634Shape hpos hfoldPS L0634Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0634Bank {x : Fin 6 → ℝ} (hx : x ∈ L0634Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0634TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0635 -/

def L0635Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0635Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0635Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0635Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0635Cert : NLICert6 := mkRad2Cert L0635Lo L0635Hi L0635Cq L0635Wq

def L0635W : Fin 6 → PInt := rad2W L0635Cert

theorem L0635W_le : ∀ i, (L0635Cert.wq i).toQ ≤ (L0635W i).toQ := rad2W_le _

theorem L0635W_nonneg : ∀ i, 0 ≤ (L0635Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0635Wq i).toQ := by fin_cases i <;> norm_num [L0635Wq, QR.toQ]
  exact h

theorem L0635Shape : L0635Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0635Hlo : ∀ i, ((L0635Lo i).toQ : ℝ) ≤ ((L0635Cq i).toQ : ℝ) := by
  intro i
  have h : (L0635Lo i).toQ ≤ (L0635Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0635Hhi : ∀ i, ((L0635Cq i).toQ : ℝ) ≤ ((L0635Hi i).toQ : ℝ) := by
  intro i
  have h : (L0635Cq i).toQ ≤ (L0635Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0635Hwlo : ∀ i, ((L0635Cq i).toQ : ℝ) - ((L0635Lo i).toQ : ℝ) ≤ ((L0635Wq i).toQ : ℝ) := by
  intro i
  have h : (L0635Cq i).toQ - (L0635Lo i).toQ ≤ (L0635Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0635Hwhi : ∀ i, ((L0635Hi i).toQ : ℝ) - ((L0635Cq i).toQ : ℝ) ≤ ((L0635Wq i).toQ : ℝ) := by
  intro i
  have h : (L0635Hi i).toQ - (L0635Cq i).toQ ≤ (L0635Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0635Ctx : NLCtx L0635Cert :=
  mkCtx L0635Cert L0635Hlo L0635Hhi L0635Hwlo L0635Hwhi

/-- **The packed terminal accepts `L0635`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0635Term : pCheckTerm L0635W L0635Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0635TermPos : ∀ x ∈ L0635Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0635Ctx) L0635W_le L0635W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0635Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0635Shape pshapes_len)
    L0635Shape hpos hfoldPS L0635Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0635Bank {x : Fin 6 → ℝ} (hx : x ∈ L0635Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0635TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0636 -/

def L0636Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0636Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0636Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0636Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0636Cert : NLICert6 := mkRad2Cert L0636Lo L0636Hi L0636Cq L0636Wq

def L0636W : Fin 6 → PInt := rad2W L0636Cert

theorem L0636W_le : ∀ i, (L0636Cert.wq i).toQ ≤ (L0636W i).toQ := rad2W_le _

theorem L0636W_nonneg : ∀ i, 0 ≤ (L0636Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0636Wq i).toQ := by fin_cases i <;> norm_num [L0636Wq, QR.toQ]
  exact h

theorem L0636Shape : L0636Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0636Hlo : ∀ i, ((L0636Lo i).toQ : ℝ) ≤ ((L0636Cq i).toQ : ℝ) := by
  intro i
  have h : (L0636Lo i).toQ ≤ (L0636Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0636Hhi : ∀ i, ((L0636Cq i).toQ : ℝ) ≤ ((L0636Hi i).toQ : ℝ) := by
  intro i
  have h : (L0636Cq i).toQ ≤ (L0636Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0636Hwlo : ∀ i, ((L0636Cq i).toQ : ℝ) - ((L0636Lo i).toQ : ℝ) ≤ ((L0636Wq i).toQ : ℝ) := by
  intro i
  have h : (L0636Cq i).toQ - (L0636Lo i).toQ ≤ (L0636Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0636Hwhi : ∀ i, ((L0636Hi i).toQ : ℝ) - ((L0636Cq i).toQ : ℝ) ≤ ((L0636Wq i).toQ : ℝ) := by
  intro i
  have h : (L0636Hi i).toQ - (L0636Cq i).toQ ≤ (L0636Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0636Ctx : NLCtx L0636Cert :=
  mkCtx L0636Cert L0636Hlo L0636Hhi L0636Hwlo L0636Hwhi

/-- **The packed terminal accepts `L0636`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0636Term : pCheckTerm L0636W L0636Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0636TermPos : ∀ x ∈ L0636Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0636Ctx) L0636W_le L0636W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0636Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0636Shape pshapes_len)
    L0636Shape hpos hfoldPS L0636Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0636Bank {x : Fin 6 → ℝ} (hx : x ∈ L0636Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0636TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0637 -/

def L0637Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0637Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0637Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0637Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0637Cert : NLICert6 := mkRad2Cert L0637Lo L0637Hi L0637Cq L0637Wq

def L0637W : Fin 6 → PInt := rad2W L0637Cert

theorem L0637W_le : ∀ i, (L0637Cert.wq i).toQ ≤ (L0637W i).toQ := rad2W_le _

theorem L0637W_nonneg : ∀ i, 0 ≤ (L0637Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0637Wq i).toQ := by fin_cases i <;> norm_num [L0637Wq, QR.toQ]
  exact h

theorem L0637Shape : L0637Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0637Hlo : ∀ i, ((L0637Lo i).toQ : ℝ) ≤ ((L0637Cq i).toQ : ℝ) := by
  intro i
  have h : (L0637Lo i).toQ ≤ (L0637Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0637Hhi : ∀ i, ((L0637Cq i).toQ : ℝ) ≤ ((L0637Hi i).toQ : ℝ) := by
  intro i
  have h : (L0637Cq i).toQ ≤ (L0637Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0637Hwlo : ∀ i, ((L0637Cq i).toQ : ℝ) - ((L0637Lo i).toQ : ℝ) ≤ ((L0637Wq i).toQ : ℝ) := by
  intro i
  have h : (L0637Cq i).toQ - (L0637Lo i).toQ ≤ (L0637Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0637Hwhi : ∀ i, ((L0637Hi i).toQ : ℝ) - ((L0637Cq i).toQ : ℝ) ≤ ((L0637Wq i).toQ : ℝ) := by
  intro i
  have h : (L0637Hi i).toQ - (L0637Cq i).toQ ≤ (L0637Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0637Ctx : NLCtx L0637Cert :=
  mkCtx L0637Cert L0637Hlo L0637Hhi L0637Hwlo L0637Hwhi

/-- **The packed terminal accepts `L0637`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0637Term : pCheckTerm L0637W L0637Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0637TermPos : ∀ x ∈ L0637Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0637Ctx) L0637W_le L0637W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0637Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0637Shape pshapes_len)
    L0637Shape hpos hfoldPS L0637Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0637Bank {x : Fin 6 → ℝ} (hx : x ∈ L0637Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0637TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0638 -/

def L0638Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0638Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0638Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0638Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0638Cert : NLICert6 := mkRad2Cert L0638Lo L0638Hi L0638Cq L0638Wq

def L0638W : Fin 6 → PInt := rad2W L0638Cert

theorem L0638W_le : ∀ i, (L0638Cert.wq i).toQ ≤ (L0638W i).toQ := rad2W_le _

theorem L0638W_nonneg : ∀ i, 0 ≤ (L0638Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0638Wq i).toQ := by fin_cases i <;> norm_num [L0638Wq, QR.toQ]
  exact h

theorem L0638Shape : L0638Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0638Hlo : ∀ i, ((L0638Lo i).toQ : ℝ) ≤ ((L0638Cq i).toQ : ℝ) := by
  intro i
  have h : (L0638Lo i).toQ ≤ (L0638Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0638Hhi : ∀ i, ((L0638Cq i).toQ : ℝ) ≤ ((L0638Hi i).toQ : ℝ) := by
  intro i
  have h : (L0638Cq i).toQ ≤ (L0638Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0638Hwlo : ∀ i, ((L0638Cq i).toQ : ℝ) - ((L0638Lo i).toQ : ℝ) ≤ ((L0638Wq i).toQ : ℝ) := by
  intro i
  have h : (L0638Cq i).toQ - (L0638Lo i).toQ ≤ (L0638Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0638Hwhi : ∀ i, ((L0638Hi i).toQ : ℝ) - ((L0638Cq i).toQ : ℝ) ≤ ((L0638Wq i).toQ : ℝ) := by
  intro i
  have h : (L0638Hi i).toQ - (L0638Cq i).toQ ≤ (L0638Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0638Ctx : NLCtx L0638Cert :=
  mkCtx L0638Cert L0638Hlo L0638Hhi L0638Hwlo L0638Hwhi

/-- **The packed terminal accepts `L0638`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0638Term : pCheckTerm L0638W L0638Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0638TermPos : ∀ x ∈ L0638Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0638Ctx) L0638W_le L0638W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0638Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0638Shape pshapes_len)
    L0638Shape hpos hfoldPS L0638Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0638Bank {x : Fin 6 → ℝ} (hx : x ∈ L0638Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0638TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0639 -/

def L0639Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0639Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0639Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0639Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0639Cert : NLICert6 := mkRad2Cert L0639Lo L0639Hi L0639Cq L0639Wq

def L0639W : Fin 6 → PInt := rad2W L0639Cert

theorem L0639W_le : ∀ i, (L0639Cert.wq i).toQ ≤ (L0639W i).toQ := rad2W_le _

theorem L0639W_nonneg : ∀ i, 0 ≤ (L0639Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0639Wq i).toQ := by fin_cases i <;> norm_num [L0639Wq, QR.toQ]
  exact h

theorem L0639Shape : L0639Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0639Hlo : ∀ i, ((L0639Lo i).toQ : ℝ) ≤ ((L0639Cq i).toQ : ℝ) := by
  intro i
  have h : (L0639Lo i).toQ ≤ (L0639Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0639Hhi : ∀ i, ((L0639Cq i).toQ : ℝ) ≤ ((L0639Hi i).toQ : ℝ) := by
  intro i
  have h : (L0639Cq i).toQ ≤ (L0639Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0639Hwlo : ∀ i, ((L0639Cq i).toQ : ℝ) - ((L0639Lo i).toQ : ℝ) ≤ ((L0639Wq i).toQ : ℝ) := by
  intro i
  have h : (L0639Cq i).toQ - (L0639Lo i).toQ ≤ (L0639Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0639Hwhi : ∀ i, ((L0639Hi i).toQ : ℝ) - ((L0639Cq i).toQ : ℝ) ≤ ((L0639Wq i).toQ : ℝ) := by
  intro i
  have h : (L0639Hi i).toQ - (L0639Cq i).toQ ≤ (L0639Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0639Ctx : NLCtx L0639Cert :=
  mkCtx L0639Cert L0639Hlo L0639Hhi L0639Hwlo L0639Hwhi

/-- **The packed terminal accepts `L0639`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0639Term : pCheckTerm L0639W L0639Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0639TermPos : ∀ x ∈ L0639Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0639Ctx) L0639W_le L0639W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0639Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0639Shape pshapes_len)
    L0639Shape hpos hfoldPS L0639Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0639Bank {x : Fin 6 → ℝ} (hx : x ∈ L0639Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0639TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
