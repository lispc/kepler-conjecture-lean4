/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_042 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0672 -/

def L0672Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0672Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0672Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0672Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0672Cert : NLICert6 := mkRad2Cert L0672Lo L0672Hi L0672Cq L0672Wq

def L0672W : Fin 6 → PInt := rad2W L0672Cert

theorem L0672W_le : ∀ i, (L0672Cert.wq i).toQ ≤ (L0672W i).toQ := rad2W_le _

theorem L0672W_nonneg : ∀ i, 0 ≤ (L0672Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0672Wq i).toQ := by fin_cases i <;> norm_num [L0672Wq, QR.toQ]
  exact h

theorem L0672Shape : L0672Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0672Hlo : ∀ i, ((L0672Lo i).toQ : ℝ) ≤ ((L0672Cq i).toQ : ℝ) := by
  intro i
  have h : (L0672Lo i).toQ ≤ (L0672Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0672Hhi : ∀ i, ((L0672Cq i).toQ : ℝ) ≤ ((L0672Hi i).toQ : ℝ) := by
  intro i
  have h : (L0672Cq i).toQ ≤ (L0672Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0672Hwlo : ∀ i, ((L0672Cq i).toQ : ℝ) - ((L0672Lo i).toQ : ℝ) ≤ ((L0672Wq i).toQ : ℝ) := by
  intro i
  have h : (L0672Cq i).toQ - (L0672Lo i).toQ ≤ (L0672Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0672Hwhi : ∀ i, ((L0672Hi i).toQ : ℝ) - ((L0672Cq i).toQ : ℝ) ≤ ((L0672Wq i).toQ : ℝ) := by
  intro i
  have h : (L0672Hi i).toQ - (L0672Cq i).toQ ≤ (L0672Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0672Ctx : NLCtx L0672Cert :=
  mkCtx L0672Cert L0672Hlo L0672Hhi L0672Hwlo L0672Hwhi

/-- **The packed terminal accepts `L0672`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0672Term : pCheckTerm L0672W L0672Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0672TermPos : ∀ x ∈ L0672Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0672Ctx) L0672W_le L0672W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0672Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0672Shape pshapes_len)
    L0672Shape hpos hfoldPS L0672Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0672Bank {x : Fin 6 → ℝ} (hx : x ∈ L0672Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0672TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0673 -/

def L0673Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0673Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0673Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0673Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0673Cert : NLICert6 := mkRad2Cert L0673Lo L0673Hi L0673Cq L0673Wq

def L0673W : Fin 6 → PInt := rad2W L0673Cert

theorem L0673W_le : ∀ i, (L0673Cert.wq i).toQ ≤ (L0673W i).toQ := rad2W_le _

theorem L0673W_nonneg : ∀ i, 0 ≤ (L0673Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0673Wq i).toQ := by fin_cases i <;> norm_num [L0673Wq, QR.toQ]
  exact h

theorem L0673Shape : L0673Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0673Hlo : ∀ i, ((L0673Lo i).toQ : ℝ) ≤ ((L0673Cq i).toQ : ℝ) := by
  intro i
  have h : (L0673Lo i).toQ ≤ (L0673Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0673Hhi : ∀ i, ((L0673Cq i).toQ : ℝ) ≤ ((L0673Hi i).toQ : ℝ) := by
  intro i
  have h : (L0673Cq i).toQ ≤ (L0673Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0673Hwlo : ∀ i, ((L0673Cq i).toQ : ℝ) - ((L0673Lo i).toQ : ℝ) ≤ ((L0673Wq i).toQ : ℝ) := by
  intro i
  have h : (L0673Cq i).toQ - (L0673Lo i).toQ ≤ (L0673Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0673Hwhi : ∀ i, ((L0673Hi i).toQ : ℝ) - ((L0673Cq i).toQ : ℝ) ≤ ((L0673Wq i).toQ : ℝ) := by
  intro i
  have h : (L0673Hi i).toQ - (L0673Cq i).toQ ≤ (L0673Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0673Ctx : NLCtx L0673Cert :=
  mkCtx L0673Cert L0673Hlo L0673Hhi L0673Hwlo L0673Hwhi

/-- **The packed terminal accepts `L0673`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0673Term : pCheckTerm L0673W L0673Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0673TermPos : ∀ x ∈ L0673Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0673Ctx) L0673W_le L0673W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0673Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0673Shape pshapes_len)
    L0673Shape hpos hfoldPS L0673Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0673Bank {x : Fin 6 → ℝ} (hx : x ∈ L0673Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0673TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0674 -/

def L0674Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0674Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0674Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0674Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0674Cert : NLICert6 := mkRad2Cert L0674Lo L0674Hi L0674Cq L0674Wq

def L0674W : Fin 6 → PInt := rad2W L0674Cert

theorem L0674W_le : ∀ i, (L0674Cert.wq i).toQ ≤ (L0674W i).toQ := rad2W_le _

theorem L0674W_nonneg : ∀ i, 0 ≤ (L0674Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0674Wq i).toQ := by fin_cases i <;> norm_num [L0674Wq, QR.toQ]
  exact h

theorem L0674Shape : L0674Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0674Hlo : ∀ i, ((L0674Lo i).toQ : ℝ) ≤ ((L0674Cq i).toQ : ℝ) := by
  intro i
  have h : (L0674Lo i).toQ ≤ (L0674Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0674Hhi : ∀ i, ((L0674Cq i).toQ : ℝ) ≤ ((L0674Hi i).toQ : ℝ) := by
  intro i
  have h : (L0674Cq i).toQ ≤ (L0674Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0674Hwlo : ∀ i, ((L0674Cq i).toQ : ℝ) - ((L0674Lo i).toQ : ℝ) ≤ ((L0674Wq i).toQ : ℝ) := by
  intro i
  have h : (L0674Cq i).toQ - (L0674Lo i).toQ ≤ (L0674Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0674Hwhi : ∀ i, ((L0674Hi i).toQ : ℝ) - ((L0674Cq i).toQ : ℝ) ≤ ((L0674Wq i).toQ : ℝ) := by
  intro i
  have h : (L0674Hi i).toQ - (L0674Cq i).toQ ≤ (L0674Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0674Ctx : NLCtx L0674Cert :=
  mkCtx L0674Cert L0674Hlo L0674Hhi L0674Hwlo L0674Hwhi

/-- **The packed terminal accepts `L0674`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0674Term : pCheckTerm L0674W L0674Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0674TermPos : ∀ x ∈ L0674Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0674Ctx) L0674W_le L0674W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0674Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0674Shape pshapes_len)
    L0674Shape hpos hfoldPS L0674Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0674Bank {x : Fin 6 → ℝ} (hx : x ∈ L0674Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0674TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0675 -/

def L0675Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0675Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0675Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0675Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0675Cert : NLICert6 := mkRad2Cert L0675Lo L0675Hi L0675Cq L0675Wq

def L0675W : Fin 6 → PInt := rad2W L0675Cert

theorem L0675W_le : ∀ i, (L0675Cert.wq i).toQ ≤ (L0675W i).toQ := rad2W_le _

theorem L0675W_nonneg : ∀ i, 0 ≤ (L0675Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0675Wq i).toQ := by fin_cases i <;> norm_num [L0675Wq, QR.toQ]
  exact h

theorem L0675Shape : L0675Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0675Hlo : ∀ i, ((L0675Lo i).toQ : ℝ) ≤ ((L0675Cq i).toQ : ℝ) := by
  intro i
  have h : (L0675Lo i).toQ ≤ (L0675Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0675Hhi : ∀ i, ((L0675Cq i).toQ : ℝ) ≤ ((L0675Hi i).toQ : ℝ) := by
  intro i
  have h : (L0675Cq i).toQ ≤ (L0675Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0675Hwlo : ∀ i, ((L0675Cq i).toQ : ℝ) - ((L0675Lo i).toQ : ℝ) ≤ ((L0675Wq i).toQ : ℝ) := by
  intro i
  have h : (L0675Cq i).toQ - (L0675Lo i).toQ ≤ (L0675Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0675Hwhi : ∀ i, ((L0675Hi i).toQ : ℝ) - ((L0675Cq i).toQ : ℝ) ≤ ((L0675Wq i).toQ : ℝ) := by
  intro i
  have h : (L0675Hi i).toQ - (L0675Cq i).toQ ≤ (L0675Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0675Ctx : NLCtx L0675Cert :=
  mkCtx L0675Cert L0675Hlo L0675Hhi L0675Hwlo L0675Hwhi

/-- **The packed terminal accepts `L0675`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0675Term : pCheckTerm L0675W L0675Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0675TermPos : ∀ x ∈ L0675Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0675Ctx) L0675W_le L0675W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0675Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0675Shape pshapes_len)
    L0675Shape hpos hfoldPS L0675Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0675Bank {x : Fin 6 → ℝ} (hx : x ∈ L0675Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0675TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0676 -/

def L0676Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0676Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0676Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0676Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0676Cert : NLICert6 := mkRad2Cert L0676Lo L0676Hi L0676Cq L0676Wq

def L0676W : Fin 6 → PInt := rad2W L0676Cert

theorem L0676W_le : ∀ i, (L0676Cert.wq i).toQ ≤ (L0676W i).toQ := rad2W_le _

theorem L0676W_nonneg : ∀ i, 0 ≤ (L0676Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0676Wq i).toQ := by fin_cases i <;> norm_num [L0676Wq, QR.toQ]
  exact h

theorem L0676Shape : L0676Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0676Hlo : ∀ i, ((L0676Lo i).toQ : ℝ) ≤ ((L0676Cq i).toQ : ℝ) := by
  intro i
  have h : (L0676Lo i).toQ ≤ (L0676Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0676Hhi : ∀ i, ((L0676Cq i).toQ : ℝ) ≤ ((L0676Hi i).toQ : ℝ) := by
  intro i
  have h : (L0676Cq i).toQ ≤ (L0676Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0676Hwlo : ∀ i, ((L0676Cq i).toQ : ℝ) - ((L0676Lo i).toQ : ℝ) ≤ ((L0676Wq i).toQ : ℝ) := by
  intro i
  have h : (L0676Cq i).toQ - (L0676Lo i).toQ ≤ (L0676Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0676Hwhi : ∀ i, ((L0676Hi i).toQ : ℝ) - ((L0676Cq i).toQ : ℝ) ≤ ((L0676Wq i).toQ : ℝ) := by
  intro i
  have h : (L0676Hi i).toQ - (L0676Cq i).toQ ≤ (L0676Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0676Ctx : NLCtx L0676Cert :=
  mkCtx L0676Cert L0676Hlo L0676Hhi L0676Hwlo L0676Hwhi

/-- **The packed terminal accepts `L0676`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0676Term : pCheckTerm L0676W L0676Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0676TermPos : ∀ x ∈ L0676Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0676Ctx) L0676W_le L0676W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0676Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0676Shape pshapes_len)
    L0676Shape hpos hfoldPS L0676Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0676Bank {x : Fin 6 → ℝ} (hx : x ∈ L0676Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0676TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0677 -/

def L0677Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0677Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0677Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0677Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0677Cert : NLICert6 := mkRad2Cert L0677Lo L0677Hi L0677Cq L0677Wq

def L0677W : Fin 6 → PInt := rad2W L0677Cert

theorem L0677W_le : ∀ i, (L0677Cert.wq i).toQ ≤ (L0677W i).toQ := rad2W_le _

theorem L0677W_nonneg : ∀ i, 0 ≤ (L0677Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0677Wq i).toQ := by fin_cases i <;> norm_num [L0677Wq, QR.toQ]
  exact h

theorem L0677Shape : L0677Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0677Hlo : ∀ i, ((L0677Lo i).toQ : ℝ) ≤ ((L0677Cq i).toQ : ℝ) := by
  intro i
  have h : (L0677Lo i).toQ ≤ (L0677Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0677Hhi : ∀ i, ((L0677Cq i).toQ : ℝ) ≤ ((L0677Hi i).toQ : ℝ) := by
  intro i
  have h : (L0677Cq i).toQ ≤ (L0677Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0677Hwlo : ∀ i, ((L0677Cq i).toQ : ℝ) - ((L0677Lo i).toQ : ℝ) ≤ ((L0677Wq i).toQ : ℝ) := by
  intro i
  have h : (L0677Cq i).toQ - (L0677Lo i).toQ ≤ (L0677Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0677Hwhi : ∀ i, ((L0677Hi i).toQ : ℝ) - ((L0677Cq i).toQ : ℝ) ≤ ((L0677Wq i).toQ : ℝ) := by
  intro i
  have h : (L0677Hi i).toQ - (L0677Cq i).toQ ≤ (L0677Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0677Ctx : NLCtx L0677Cert :=
  mkCtx L0677Cert L0677Hlo L0677Hhi L0677Hwlo L0677Hwhi

/-- **The packed terminal accepts `L0677`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0677Term : pCheckTerm L0677W L0677Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0677TermPos : ∀ x ∈ L0677Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0677Ctx) L0677W_le L0677W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0677Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0677Shape pshapes_len)
    L0677Shape hpos hfoldPS L0677Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0677Bank {x : Fin 6 → ℝ} (hx : x ∈ L0677Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0677TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0678 -/

def L0678Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0678Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0678Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0678Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0678Cert : NLICert6 := mkRad2Cert L0678Lo L0678Hi L0678Cq L0678Wq

def L0678W : Fin 6 → PInt := rad2W L0678Cert

theorem L0678W_le : ∀ i, (L0678Cert.wq i).toQ ≤ (L0678W i).toQ := rad2W_le _

theorem L0678W_nonneg : ∀ i, 0 ≤ (L0678Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0678Wq i).toQ := by fin_cases i <;> norm_num [L0678Wq, QR.toQ]
  exact h

theorem L0678Shape : L0678Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0678Hlo : ∀ i, ((L0678Lo i).toQ : ℝ) ≤ ((L0678Cq i).toQ : ℝ) := by
  intro i
  have h : (L0678Lo i).toQ ≤ (L0678Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0678Hhi : ∀ i, ((L0678Cq i).toQ : ℝ) ≤ ((L0678Hi i).toQ : ℝ) := by
  intro i
  have h : (L0678Cq i).toQ ≤ (L0678Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0678Hwlo : ∀ i, ((L0678Cq i).toQ : ℝ) - ((L0678Lo i).toQ : ℝ) ≤ ((L0678Wq i).toQ : ℝ) := by
  intro i
  have h : (L0678Cq i).toQ - (L0678Lo i).toQ ≤ (L0678Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0678Hwhi : ∀ i, ((L0678Hi i).toQ : ℝ) - ((L0678Cq i).toQ : ℝ) ≤ ((L0678Wq i).toQ : ℝ) := by
  intro i
  have h : (L0678Hi i).toQ - (L0678Cq i).toQ ≤ (L0678Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0678Ctx : NLCtx L0678Cert :=
  mkCtx L0678Cert L0678Hlo L0678Hhi L0678Hwlo L0678Hwhi

/-- **The packed terminal accepts `L0678`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0678Term : pCheckTerm L0678W L0678Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0678TermPos : ∀ x ∈ L0678Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0678Ctx) L0678W_le L0678W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0678Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0678Shape pshapes_len)
    L0678Shape hpos hfoldPS L0678Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0678Bank {x : Fin 6 → ℝ} (hx : x ∈ L0678Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0678TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0679 -/

def L0679Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0679Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0679Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0679Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0679Cert : NLICert6 := mkRad2Cert L0679Lo L0679Hi L0679Cq L0679Wq

def L0679W : Fin 6 → PInt := rad2W L0679Cert

theorem L0679W_le : ∀ i, (L0679Cert.wq i).toQ ≤ (L0679W i).toQ := rad2W_le _

theorem L0679W_nonneg : ∀ i, 0 ≤ (L0679Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0679Wq i).toQ := by fin_cases i <;> norm_num [L0679Wq, QR.toQ]
  exact h

theorem L0679Shape : L0679Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0679Hlo : ∀ i, ((L0679Lo i).toQ : ℝ) ≤ ((L0679Cq i).toQ : ℝ) := by
  intro i
  have h : (L0679Lo i).toQ ≤ (L0679Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0679Hhi : ∀ i, ((L0679Cq i).toQ : ℝ) ≤ ((L0679Hi i).toQ : ℝ) := by
  intro i
  have h : (L0679Cq i).toQ ≤ (L0679Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0679Hwlo : ∀ i, ((L0679Cq i).toQ : ℝ) - ((L0679Lo i).toQ : ℝ) ≤ ((L0679Wq i).toQ : ℝ) := by
  intro i
  have h : (L0679Cq i).toQ - (L0679Lo i).toQ ≤ (L0679Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0679Hwhi : ∀ i, ((L0679Hi i).toQ : ℝ) - ((L0679Cq i).toQ : ℝ) ≤ ((L0679Wq i).toQ : ℝ) := by
  intro i
  have h : (L0679Hi i).toQ - (L0679Cq i).toQ ≤ (L0679Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0679Ctx : NLCtx L0679Cert :=
  mkCtx L0679Cert L0679Hlo L0679Hhi L0679Hwlo L0679Hwhi

/-- **The packed terminal accepts `L0679`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0679Term : pCheckTerm L0679W L0679Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0679TermPos : ∀ x ∈ L0679Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0679Ctx) L0679W_le L0679W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0679Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0679Shape pshapes_len)
    L0679Shape hpos hfoldPS L0679Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0679Bank {x : Fin 6 → ℝ} (hx : x ∈ L0679Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0679TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0680 -/

def L0680Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0680Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0680Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0680Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0680Cert : NLICert6 := mkRad2Cert L0680Lo L0680Hi L0680Cq L0680Wq

def L0680W : Fin 6 → PInt := rad2W L0680Cert

theorem L0680W_le : ∀ i, (L0680Cert.wq i).toQ ≤ (L0680W i).toQ := rad2W_le _

theorem L0680W_nonneg : ∀ i, 0 ≤ (L0680Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0680Wq i).toQ := by fin_cases i <;> norm_num [L0680Wq, QR.toQ]
  exact h

theorem L0680Shape : L0680Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0680Hlo : ∀ i, ((L0680Lo i).toQ : ℝ) ≤ ((L0680Cq i).toQ : ℝ) := by
  intro i
  have h : (L0680Lo i).toQ ≤ (L0680Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0680Hhi : ∀ i, ((L0680Cq i).toQ : ℝ) ≤ ((L0680Hi i).toQ : ℝ) := by
  intro i
  have h : (L0680Cq i).toQ ≤ (L0680Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0680Hwlo : ∀ i, ((L0680Cq i).toQ : ℝ) - ((L0680Lo i).toQ : ℝ) ≤ ((L0680Wq i).toQ : ℝ) := by
  intro i
  have h : (L0680Cq i).toQ - (L0680Lo i).toQ ≤ (L0680Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0680Hwhi : ∀ i, ((L0680Hi i).toQ : ℝ) - ((L0680Cq i).toQ : ℝ) ≤ ((L0680Wq i).toQ : ℝ) := by
  intro i
  have h : (L0680Hi i).toQ - (L0680Cq i).toQ ≤ (L0680Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0680Ctx : NLCtx L0680Cert :=
  mkCtx L0680Cert L0680Hlo L0680Hhi L0680Hwlo L0680Hwhi

/-- **The packed terminal accepts `L0680`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0680Term : pCheckTerm L0680W L0680Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0680TermPos : ∀ x ∈ L0680Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0680Ctx) L0680W_le L0680W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0680Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0680Shape pshapes_len)
    L0680Shape hpos hfoldPS L0680Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0680Bank {x : Fin 6 → ℝ} (hx : x ∈ L0680Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0680TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0681 -/

def L0681Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0681Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0681Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0681Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0681Cert : NLICert6 := mkRad2Cert L0681Lo L0681Hi L0681Cq L0681Wq

def L0681W : Fin 6 → PInt := rad2W L0681Cert

theorem L0681W_le : ∀ i, (L0681Cert.wq i).toQ ≤ (L0681W i).toQ := rad2W_le _

theorem L0681W_nonneg : ∀ i, 0 ≤ (L0681Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0681Wq i).toQ := by fin_cases i <;> norm_num [L0681Wq, QR.toQ]
  exact h

theorem L0681Shape : L0681Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0681Hlo : ∀ i, ((L0681Lo i).toQ : ℝ) ≤ ((L0681Cq i).toQ : ℝ) := by
  intro i
  have h : (L0681Lo i).toQ ≤ (L0681Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0681Hhi : ∀ i, ((L0681Cq i).toQ : ℝ) ≤ ((L0681Hi i).toQ : ℝ) := by
  intro i
  have h : (L0681Cq i).toQ ≤ (L0681Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0681Hwlo : ∀ i, ((L0681Cq i).toQ : ℝ) - ((L0681Lo i).toQ : ℝ) ≤ ((L0681Wq i).toQ : ℝ) := by
  intro i
  have h : (L0681Cq i).toQ - (L0681Lo i).toQ ≤ (L0681Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0681Hwhi : ∀ i, ((L0681Hi i).toQ : ℝ) - ((L0681Cq i).toQ : ℝ) ≤ ((L0681Wq i).toQ : ℝ) := by
  intro i
  have h : (L0681Hi i).toQ - (L0681Cq i).toQ ≤ (L0681Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0681Ctx : NLCtx L0681Cert :=
  mkCtx L0681Cert L0681Hlo L0681Hhi L0681Hwlo L0681Hwhi

/-- **The packed terminal accepts `L0681`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0681Term : pCheckTerm L0681W L0681Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0681TermPos : ∀ x ∈ L0681Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0681Ctx) L0681W_le L0681W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0681Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0681Shape pshapes_len)
    L0681Shape hpos hfoldPS L0681Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0681Bank {x : Fin 6 → ℝ} (hx : x ∈ L0681Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0681TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0682 -/

def L0682Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0682Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0682Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0682Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0682Cert : NLICert6 := mkRad2Cert L0682Lo L0682Hi L0682Cq L0682Wq

def L0682W : Fin 6 → PInt := rad2W L0682Cert

theorem L0682W_le : ∀ i, (L0682Cert.wq i).toQ ≤ (L0682W i).toQ := rad2W_le _

theorem L0682W_nonneg : ∀ i, 0 ≤ (L0682Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0682Wq i).toQ := by fin_cases i <;> norm_num [L0682Wq, QR.toQ]
  exact h

theorem L0682Shape : L0682Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0682Hlo : ∀ i, ((L0682Lo i).toQ : ℝ) ≤ ((L0682Cq i).toQ : ℝ) := by
  intro i
  have h : (L0682Lo i).toQ ≤ (L0682Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0682Hhi : ∀ i, ((L0682Cq i).toQ : ℝ) ≤ ((L0682Hi i).toQ : ℝ) := by
  intro i
  have h : (L0682Cq i).toQ ≤ (L0682Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0682Hwlo : ∀ i, ((L0682Cq i).toQ : ℝ) - ((L0682Lo i).toQ : ℝ) ≤ ((L0682Wq i).toQ : ℝ) := by
  intro i
  have h : (L0682Cq i).toQ - (L0682Lo i).toQ ≤ (L0682Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0682Hwhi : ∀ i, ((L0682Hi i).toQ : ℝ) - ((L0682Cq i).toQ : ℝ) ≤ ((L0682Wq i).toQ : ℝ) := by
  intro i
  have h : (L0682Hi i).toQ - (L0682Cq i).toQ ≤ (L0682Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0682Ctx : NLCtx L0682Cert :=
  mkCtx L0682Cert L0682Hlo L0682Hhi L0682Hwlo L0682Hwhi

/-- **The packed terminal accepts `L0682`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0682Term : pCheckTerm L0682W L0682Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0682TermPos : ∀ x ∈ L0682Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0682Ctx) L0682W_le L0682W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0682Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0682Shape pshapes_len)
    L0682Shape hpos hfoldPS L0682Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0682Bank {x : Fin 6 → ℝ} (hx : x ∈ L0682Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0682TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0683 -/

def L0683Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0683Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0683Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0683Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0683Cert : NLICert6 := mkRad2Cert L0683Lo L0683Hi L0683Cq L0683Wq

def L0683W : Fin 6 → PInt := rad2W L0683Cert

theorem L0683W_le : ∀ i, (L0683Cert.wq i).toQ ≤ (L0683W i).toQ := rad2W_le _

theorem L0683W_nonneg : ∀ i, 0 ≤ (L0683Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0683Wq i).toQ := by fin_cases i <;> norm_num [L0683Wq, QR.toQ]
  exact h

theorem L0683Shape : L0683Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0683Hlo : ∀ i, ((L0683Lo i).toQ : ℝ) ≤ ((L0683Cq i).toQ : ℝ) := by
  intro i
  have h : (L0683Lo i).toQ ≤ (L0683Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0683Hhi : ∀ i, ((L0683Cq i).toQ : ℝ) ≤ ((L0683Hi i).toQ : ℝ) := by
  intro i
  have h : (L0683Cq i).toQ ≤ (L0683Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0683Hwlo : ∀ i, ((L0683Cq i).toQ : ℝ) - ((L0683Lo i).toQ : ℝ) ≤ ((L0683Wq i).toQ : ℝ) := by
  intro i
  have h : (L0683Cq i).toQ - (L0683Lo i).toQ ≤ (L0683Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0683Hwhi : ∀ i, ((L0683Hi i).toQ : ℝ) - ((L0683Cq i).toQ : ℝ) ≤ ((L0683Wq i).toQ : ℝ) := by
  intro i
  have h : (L0683Hi i).toQ - (L0683Cq i).toQ ≤ (L0683Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0683Ctx : NLCtx L0683Cert :=
  mkCtx L0683Cert L0683Hlo L0683Hhi L0683Hwlo L0683Hwhi

/-- **The packed terminal accepts `L0683`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0683Term : pCheckTerm L0683W L0683Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0683TermPos : ∀ x ∈ L0683Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0683Ctx) L0683W_le L0683W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0683Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0683Shape pshapes_len)
    L0683Shape hpos hfoldPS L0683Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0683Bank {x : Fin 6 → ℝ} (hx : x ∈ L0683Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0683TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0684 -/

def L0684Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0684Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0684Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0684Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0684Cert : NLICert6 := mkRad2Cert L0684Lo L0684Hi L0684Cq L0684Wq

def L0684W : Fin 6 → PInt := rad2W L0684Cert

theorem L0684W_le : ∀ i, (L0684Cert.wq i).toQ ≤ (L0684W i).toQ := rad2W_le _

theorem L0684W_nonneg : ∀ i, 0 ≤ (L0684Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0684Wq i).toQ := by fin_cases i <;> norm_num [L0684Wq, QR.toQ]
  exact h

theorem L0684Shape : L0684Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0684Hlo : ∀ i, ((L0684Lo i).toQ : ℝ) ≤ ((L0684Cq i).toQ : ℝ) := by
  intro i
  have h : (L0684Lo i).toQ ≤ (L0684Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0684Hhi : ∀ i, ((L0684Cq i).toQ : ℝ) ≤ ((L0684Hi i).toQ : ℝ) := by
  intro i
  have h : (L0684Cq i).toQ ≤ (L0684Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0684Hwlo : ∀ i, ((L0684Cq i).toQ : ℝ) - ((L0684Lo i).toQ : ℝ) ≤ ((L0684Wq i).toQ : ℝ) := by
  intro i
  have h : (L0684Cq i).toQ - (L0684Lo i).toQ ≤ (L0684Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0684Hwhi : ∀ i, ((L0684Hi i).toQ : ℝ) - ((L0684Cq i).toQ : ℝ) ≤ ((L0684Wq i).toQ : ℝ) := by
  intro i
  have h : (L0684Hi i).toQ - (L0684Cq i).toQ ≤ (L0684Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0684Ctx : NLCtx L0684Cert :=
  mkCtx L0684Cert L0684Hlo L0684Hhi L0684Hwlo L0684Hwhi

/-- **The packed terminal accepts `L0684`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0684Term : pCheckTerm L0684W L0684Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0684TermPos : ∀ x ∈ L0684Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0684Ctx) L0684W_le L0684W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0684Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0684Shape pshapes_len)
    L0684Shape hpos hfoldPS L0684Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0684Bank {x : Fin 6 → ℝ} (hx : x ∈ L0684Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0684TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0685 -/

def L0685Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0685Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0685Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0685Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0685Cert : NLICert6 := mkRad2Cert L0685Lo L0685Hi L0685Cq L0685Wq

def L0685W : Fin 6 → PInt := rad2W L0685Cert

theorem L0685W_le : ∀ i, (L0685Cert.wq i).toQ ≤ (L0685W i).toQ := rad2W_le _

theorem L0685W_nonneg : ∀ i, 0 ≤ (L0685Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0685Wq i).toQ := by fin_cases i <;> norm_num [L0685Wq, QR.toQ]
  exact h

theorem L0685Shape : L0685Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0685Hlo : ∀ i, ((L0685Lo i).toQ : ℝ) ≤ ((L0685Cq i).toQ : ℝ) := by
  intro i
  have h : (L0685Lo i).toQ ≤ (L0685Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0685Hhi : ∀ i, ((L0685Cq i).toQ : ℝ) ≤ ((L0685Hi i).toQ : ℝ) := by
  intro i
  have h : (L0685Cq i).toQ ≤ (L0685Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0685Hwlo : ∀ i, ((L0685Cq i).toQ : ℝ) - ((L0685Lo i).toQ : ℝ) ≤ ((L0685Wq i).toQ : ℝ) := by
  intro i
  have h : (L0685Cq i).toQ - (L0685Lo i).toQ ≤ (L0685Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0685Hwhi : ∀ i, ((L0685Hi i).toQ : ℝ) - ((L0685Cq i).toQ : ℝ) ≤ ((L0685Wq i).toQ : ℝ) := by
  intro i
  have h : (L0685Hi i).toQ - (L0685Cq i).toQ ≤ (L0685Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0685Ctx : NLCtx L0685Cert :=
  mkCtx L0685Cert L0685Hlo L0685Hhi L0685Hwlo L0685Hwhi

/-- **The packed terminal accepts `L0685`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0685Term : pCheckTerm L0685W L0685Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0685TermPos : ∀ x ∈ L0685Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0685Ctx) L0685W_le L0685W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0685Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0685Shape pshapes_len)
    L0685Shape hpos hfoldPS L0685Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0685Bank {x : Fin 6 → ℝ} (hx : x ∈ L0685Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0685TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0686 -/

def L0686Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0686Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0686Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0686Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0686Cert : NLICert6 := mkRad2Cert L0686Lo L0686Hi L0686Cq L0686Wq

def L0686W : Fin 6 → PInt := rad2W L0686Cert

theorem L0686W_le : ∀ i, (L0686Cert.wq i).toQ ≤ (L0686W i).toQ := rad2W_le _

theorem L0686W_nonneg : ∀ i, 0 ≤ (L0686Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0686Wq i).toQ := by fin_cases i <;> norm_num [L0686Wq, QR.toQ]
  exact h

theorem L0686Shape : L0686Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0686Hlo : ∀ i, ((L0686Lo i).toQ : ℝ) ≤ ((L0686Cq i).toQ : ℝ) := by
  intro i
  have h : (L0686Lo i).toQ ≤ (L0686Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0686Hhi : ∀ i, ((L0686Cq i).toQ : ℝ) ≤ ((L0686Hi i).toQ : ℝ) := by
  intro i
  have h : (L0686Cq i).toQ ≤ (L0686Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0686Hwlo : ∀ i, ((L0686Cq i).toQ : ℝ) - ((L0686Lo i).toQ : ℝ) ≤ ((L0686Wq i).toQ : ℝ) := by
  intro i
  have h : (L0686Cq i).toQ - (L0686Lo i).toQ ≤ (L0686Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0686Hwhi : ∀ i, ((L0686Hi i).toQ : ℝ) - ((L0686Cq i).toQ : ℝ) ≤ ((L0686Wq i).toQ : ℝ) := by
  intro i
  have h : (L0686Hi i).toQ - (L0686Cq i).toQ ≤ (L0686Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0686Ctx : NLCtx L0686Cert :=
  mkCtx L0686Cert L0686Hlo L0686Hhi L0686Hwlo L0686Hwhi

/-- **The packed terminal accepts `L0686`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0686Term : pCheckTerm L0686W L0686Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0686TermPos : ∀ x ∈ L0686Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0686Ctx) L0686W_le L0686W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0686Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0686Shape pshapes_len)
    L0686Shape hpos hfoldPS L0686Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0686Bank {x : Fin 6 → ℝ} (hx : x ∈ L0686Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0686TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0687 -/

def L0687Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0687Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0687Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0687Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0687Cert : NLICert6 := mkRad2Cert L0687Lo L0687Hi L0687Cq L0687Wq

def L0687W : Fin 6 → PInt := rad2W L0687Cert

theorem L0687W_le : ∀ i, (L0687Cert.wq i).toQ ≤ (L0687W i).toQ := rad2W_le _

theorem L0687W_nonneg : ∀ i, 0 ≤ (L0687Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0687Wq i).toQ := by fin_cases i <;> norm_num [L0687Wq, QR.toQ]
  exact h

theorem L0687Shape : L0687Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0687Hlo : ∀ i, ((L0687Lo i).toQ : ℝ) ≤ ((L0687Cq i).toQ : ℝ) := by
  intro i
  have h : (L0687Lo i).toQ ≤ (L0687Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0687Hhi : ∀ i, ((L0687Cq i).toQ : ℝ) ≤ ((L0687Hi i).toQ : ℝ) := by
  intro i
  have h : (L0687Cq i).toQ ≤ (L0687Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0687Hwlo : ∀ i, ((L0687Cq i).toQ : ℝ) - ((L0687Lo i).toQ : ℝ) ≤ ((L0687Wq i).toQ : ℝ) := by
  intro i
  have h : (L0687Cq i).toQ - (L0687Lo i).toQ ≤ (L0687Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0687Hwhi : ∀ i, ((L0687Hi i).toQ : ℝ) - ((L0687Cq i).toQ : ℝ) ≤ ((L0687Wq i).toQ : ℝ) := by
  intro i
  have h : (L0687Hi i).toQ - (L0687Cq i).toQ ≤ (L0687Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0687Ctx : NLCtx L0687Cert :=
  mkCtx L0687Cert L0687Hlo L0687Hhi L0687Hwlo L0687Hwhi

/-- **The packed terminal accepts `L0687`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0687Term : pCheckTerm L0687W L0687Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0687TermPos : ∀ x ∈ L0687Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0687Ctx) L0687W_le L0687W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0687Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0687Shape pshapes_len)
    L0687Shape hpos hfoldPS L0687Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0687Bank {x : Fin 6 → ℝ} (hx : x ∈ L0687Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0687TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
