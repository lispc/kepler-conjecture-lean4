/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_165 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2640 -/

def L2640Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2640Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2640Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2640Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2640Cert : NLICert6 := mkRad2Cert L2640Lo L2640Hi L2640Cq L2640Wq

def L2640W : Fin 6 → PInt := rad2W L2640Cert

theorem L2640W_le : ∀ i, (L2640Cert.wq i).toQ ≤ (L2640W i).toQ := rad2W_le _

theorem L2640W_nonneg : ∀ i, 0 ≤ (L2640Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2640Wq i).toQ := by fin_cases i <;> norm_num [L2640Wq, QR.toQ]
  exact h

theorem L2640Shape : L2640Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2640Hlo : ∀ i, ((L2640Lo i).toQ : ℝ) ≤ ((L2640Cq i).toQ : ℝ) := by
  intro i
  have h : (L2640Lo i).toQ ≤ (L2640Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2640Hhi : ∀ i, ((L2640Cq i).toQ : ℝ) ≤ ((L2640Hi i).toQ : ℝ) := by
  intro i
  have h : (L2640Cq i).toQ ≤ (L2640Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2640Hwlo : ∀ i, ((L2640Cq i).toQ : ℝ) - ((L2640Lo i).toQ : ℝ) ≤ ((L2640Wq i).toQ : ℝ) := by
  intro i
  have h : (L2640Cq i).toQ - (L2640Lo i).toQ ≤ (L2640Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2640Hwhi : ∀ i, ((L2640Hi i).toQ : ℝ) - ((L2640Cq i).toQ : ℝ) ≤ ((L2640Wq i).toQ : ℝ) := by
  intro i
  have h : (L2640Hi i).toQ - (L2640Cq i).toQ ≤ (L2640Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2640Ctx : NLCtx L2640Cert :=
  mkCtx L2640Cert L2640Hlo L2640Hhi L2640Hwlo L2640Hwhi

/-- **The packed terminal accepts `L2640`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2640Term : pCheckTerm L2640W L2640Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2640TermPos : ∀ x ∈ L2640Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2640Ctx) L2640W_le L2640W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2640Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2640Shape pshapes_len)
    L2640Shape hpos hfoldPS L2640Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2640Bank {x : Fin 6 → ℝ} (hx : x ∈ L2640Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2640TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2641 -/

def L2641Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2641Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2641Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2641Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2641Cert : NLICert6 := mkRad2Cert L2641Lo L2641Hi L2641Cq L2641Wq

def L2641W : Fin 6 → PInt := rad2W L2641Cert

theorem L2641W_le : ∀ i, (L2641Cert.wq i).toQ ≤ (L2641W i).toQ := rad2W_le _

theorem L2641W_nonneg : ∀ i, 0 ≤ (L2641Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2641Wq i).toQ := by fin_cases i <;> norm_num [L2641Wq, QR.toQ]
  exact h

theorem L2641Shape : L2641Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2641Hlo : ∀ i, ((L2641Lo i).toQ : ℝ) ≤ ((L2641Cq i).toQ : ℝ) := by
  intro i
  have h : (L2641Lo i).toQ ≤ (L2641Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2641Hhi : ∀ i, ((L2641Cq i).toQ : ℝ) ≤ ((L2641Hi i).toQ : ℝ) := by
  intro i
  have h : (L2641Cq i).toQ ≤ (L2641Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2641Hwlo : ∀ i, ((L2641Cq i).toQ : ℝ) - ((L2641Lo i).toQ : ℝ) ≤ ((L2641Wq i).toQ : ℝ) := by
  intro i
  have h : (L2641Cq i).toQ - (L2641Lo i).toQ ≤ (L2641Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2641Hwhi : ∀ i, ((L2641Hi i).toQ : ℝ) - ((L2641Cq i).toQ : ℝ) ≤ ((L2641Wq i).toQ : ℝ) := by
  intro i
  have h : (L2641Hi i).toQ - (L2641Cq i).toQ ≤ (L2641Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2641Ctx : NLCtx L2641Cert :=
  mkCtx L2641Cert L2641Hlo L2641Hhi L2641Hwlo L2641Hwhi

/-- **The packed terminal accepts `L2641`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2641Term : pCheckTerm L2641W L2641Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2641TermPos : ∀ x ∈ L2641Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2641Ctx) L2641W_le L2641W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2641Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2641Shape pshapes_len)
    L2641Shape hpos hfoldPS L2641Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2641Bank {x : Fin 6 → ℝ} (hx : x ∈ L2641Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2641TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2642 -/

def L2642Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2642Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2642Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2642Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2642Cert : NLICert6 := mkRad2Cert L2642Lo L2642Hi L2642Cq L2642Wq

def L2642W : Fin 6 → PInt := rad2W L2642Cert

theorem L2642W_le : ∀ i, (L2642Cert.wq i).toQ ≤ (L2642W i).toQ := rad2W_le _

theorem L2642W_nonneg : ∀ i, 0 ≤ (L2642Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2642Wq i).toQ := by fin_cases i <;> norm_num [L2642Wq, QR.toQ]
  exact h

theorem L2642Shape : L2642Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2642Hlo : ∀ i, ((L2642Lo i).toQ : ℝ) ≤ ((L2642Cq i).toQ : ℝ) := by
  intro i
  have h : (L2642Lo i).toQ ≤ (L2642Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2642Hhi : ∀ i, ((L2642Cq i).toQ : ℝ) ≤ ((L2642Hi i).toQ : ℝ) := by
  intro i
  have h : (L2642Cq i).toQ ≤ (L2642Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2642Hwlo : ∀ i, ((L2642Cq i).toQ : ℝ) - ((L2642Lo i).toQ : ℝ) ≤ ((L2642Wq i).toQ : ℝ) := by
  intro i
  have h : (L2642Cq i).toQ - (L2642Lo i).toQ ≤ (L2642Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2642Hwhi : ∀ i, ((L2642Hi i).toQ : ℝ) - ((L2642Cq i).toQ : ℝ) ≤ ((L2642Wq i).toQ : ℝ) := by
  intro i
  have h : (L2642Hi i).toQ - (L2642Cq i).toQ ≤ (L2642Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2642Ctx : NLCtx L2642Cert :=
  mkCtx L2642Cert L2642Hlo L2642Hhi L2642Hwlo L2642Hwhi

/-- **The packed terminal accepts `L2642`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2642Term : pCheckTerm L2642W L2642Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2642TermPos : ∀ x ∈ L2642Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2642Ctx) L2642W_le L2642W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2642Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2642Shape pshapes_len)
    L2642Shape hpos hfoldPS L2642Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2642Bank {x : Fin 6 → ℝ} (hx : x ∈ L2642Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2642TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2643 -/

def L2643Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2643Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2643Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2643Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2643Cert : NLICert6 := mkRad2Cert L2643Lo L2643Hi L2643Cq L2643Wq

def L2643W : Fin 6 → PInt := rad2W L2643Cert

theorem L2643W_le : ∀ i, (L2643Cert.wq i).toQ ≤ (L2643W i).toQ := rad2W_le _

theorem L2643W_nonneg : ∀ i, 0 ≤ (L2643Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2643Wq i).toQ := by fin_cases i <;> norm_num [L2643Wq, QR.toQ]
  exact h

theorem L2643Shape : L2643Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2643Hlo : ∀ i, ((L2643Lo i).toQ : ℝ) ≤ ((L2643Cq i).toQ : ℝ) := by
  intro i
  have h : (L2643Lo i).toQ ≤ (L2643Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2643Hhi : ∀ i, ((L2643Cq i).toQ : ℝ) ≤ ((L2643Hi i).toQ : ℝ) := by
  intro i
  have h : (L2643Cq i).toQ ≤ (L2643Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2643Hwlo : ∀ i, ((L2643Cq i).toQ : ℝ) - ((L2643Lo i).toQ : ℝ) ≤ ((L2643Wq i).toQ : ℝ) := by
  intro i
  have h : (L2643Cq i).toQ - (L2643Lo i).toQ ≤ (L2643Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2643Hwhi : ∀ i, ((L2643Hi i).toQ : ℝ) - ((L2643Cq i).toQ : ℝ) ≤ ((L2643Wq i).toQ : ℝ) := by
  intro i
  have h : (L2643Hi i).toQ - (L2643Cq i).toQ ≤ (L2643Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2643Ctx : NLCtx L2643Cert :=
  mkCtx L2643Cert L2643Hlo L2643Hhi L2643Hwlo L2643Hwhi

/-- **The packed terminal accepts `L2643`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2643Term : pCheckTerm L2643W L2643Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2643TermPos : ∀ x ∈ L2643Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2643Ctx) L2643W_le L2643W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2643Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2643Shape pshapes_len)
    L2643Shape hpos hfoldPS L2643Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2643Bank {x : Fin 6 → ℝ} (hx : x ∈ L2643Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2643TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2644 -/

def L2644Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2644Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2644Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(48691 : Int), 19999⟩]
def L2644Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2644Cert : NLICert6 := mkRad2Cert L2644Lo L2644Hi L2644Cq L2644Wq

def L2644W : Fin 6 → PInt := rad2W L2644Cert

theorem L2644W_le : ∀ i, (L2644Cert.wq i).toQ ≤ (L2644W i).toQ := rad2W_le _

theorem L2644W_nonneg : ∀ i, 0 ≤ (L2644Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2644Wq i).toQ := by fin_cases i <;> norm_num [L2644Wq, QR.toQ]
  exact h

theorem L2644Shape : L2644Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2644Hlo : ∀ i, ((L2644Lo i).toQ : ℝ) ≤ ((L2644Cq i).toQ : ℝ) := by
  intro i
  have h : (L2644Lo i).toQ ≤ (L2644Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2644Hhi : ∀ i, ((L2644Cq i).toQ : ℝ) ≤ ((L2644Hi i).toQ : ℝ) := by
  intro i
  have h : (L2644Cq i).toQ ≤ (L2644Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2644Hwlo : ∀ i, ((L2644Cq i).toQ : ℝ) - ((L2644Lo i).toQ : ℝ) ≤ ((L2644Wq i).toQ : ℝ) := by
  intro i
  have h : (L2644Cq i).toQ - (L2644Lo i).toQ ≤ (L2644Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2644Hwhi : ∀ i, ((L2644Hi i).toQ : ℝ) - ((L2644Cq i).toQ : ℝ) ≤ ((L2644Wq i).toQ : ℝ) := by
  intro i
  have h : (L2644Hi i).toQ - (L2644Cq i).toQ ≤ (L2644Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2644Ctx : NLCtx L2644Cert :=
  mkCtx L2644Cert L2644Hlo L2644Hhi L2644Hwlo L2644Hwhi

/-- **The packed terminal accepts `L2644`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2644Term : pCheckTerm L2644W L2644Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2644TermPos : ∀ x ∈ L2644Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2644Ctx) L2644W_le L2644W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2644Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2644Shape pshapes_len)
    L2644Shape hpos hfoldPS L2644Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2644Bank {x : Fin 6 → ℝ} (hx : x ∈ L2644Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2644TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2645 -/

def L2645Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2645Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2645Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2645Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2645Cert : NLICert6 := mkRad2Cert L2645Lo L2645Hi L2645Cq L2645Wq

def L2645W : Fin 6 → PInt := rad2W L2645Cert

theorem L2645W_le : ∀ i, (L2645Cert.wq i).toQ ≤ (L2645W i).toQ := rad2W_le _

theorem L2645W_nonneg : ∀ i, 0 ≤ (L2645Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2645Wq i).toQ := by fin_cases i <;> norm_num [L2645Wq, QR.toQ]
  exact h

theorem L2645Shape : L2645Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2645Hlo : ∀ i, ((L2645Lo i).toQ : ℝ) ≤ ((L2645Cq i).toQ : ℝ) := by
  intro i
  have h : (L2645Lo i).toQ ≤ (L2645Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2645Hhi : ∀ i, ((L2645Cq i).toQ : ℝ) ≤ ((L2645Hi i).toQ : ℝ) := by
  intro i
  have h : (L2645Cq i).toQ ≤ (L2645Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2645Hwlo : ∀ i, ((L2645Cq i).toQ : ℝ) - ((L2645Lo i).toQ : ℝ) ≤ ((L2645Wq i).toQ : ℝ) := by
  intro i
  have h : (L2645Cq i).toQ - (L2645Lo i).toQ ≤ (L2645Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2645Hwhi : ∀ i, ((L2645Hi i).toQ : ℝ) - ((L2645Cq i).toQ : ℝ) ≤ ((L2645Wq i).toQ : ℝ) := by
  intro i
  have h : (L2645Hi i).toQ - (L2645Cq i).toQ ≤ (L2645Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2645Ctx : NLCtx L2645Cert :=
  mkCtx L2645Cert L2645Hlo L2645Hhi L2645Hwlo L2645Hwhi

/-- **The packed terminal accepts `L2645`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2645Term : pCheckTerm L2645W L2645Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2645TermPos : ∀ x ∈ L2645Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2645Ctx) L2645W_le L2645W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2645Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2645Shape pshapes_len)
    L2645Shape hpos hfoldPS L2645Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2645Bank {x : Fin 6 → ℝ} (hx : x ∈ L2645Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2645TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2646 -/

def L2646Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2646Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2646Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2646Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2646Cert : NLICert6 := mkRad2Cert L2646Lo L2646Hi L2646Cq L2646Wq

def L2646W : Fin 6 → PInt := rad2W L2646Cert

theorem L2646W_le : ∀ i, (L2646Cert.wq i).toQ ≤ (L2646W i).toQ := rad2W_le _

theorem L2646W_nonneg : ∀ i, 0 ≤ (L2646Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2646Wq i).toQ := by fin_cases i <;> norm_num [L2646Wq, QR.toQ]
  exact h

theorem L2646Shape : L2646Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2646Hlo : ∀ i, ((L2646Lo i).toQ : ℝ) ≤ ((L2646Cq i).toQ : ℝ) := by
  intro i
  have h : (L2646Lo i).toQ ≤ (L2646Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2646Hhi : ∀ i, ((L2646Cq i).toQ : ℝ) ≤ ((L2646Hi i).toQ : ℝ) := by
  intro i
  have h : (L2646Cq i).toQ ≤ (L2646Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2646Hwlo : ∀ i, ((L2646Cq i).toQ : ℝ) - ((L2646Lo i).toQ : ℝ) ≤ ((L2646Wq i).toQ : ℝ) := by
  intro i
  have h : (L2646Cq i).toQ - (L2646Lo i).toQ ≤ (L2646Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2646Hwhi : ∀ i, ((L2646Hi i).toQ : ℝ) - ((L2646Cq i).toQ : ℝ) ≤ ((L2646Wq i).toQ : ℝ) := by
  intro i
  have h : (L2646Hi i).toQ - (L2646Cq i).toQ ≤ (L2646Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2646Ctx : NLCtx L2646Cert :=
  mkCtx L2646Cert L2646Hlo L2646Hhi L2646Hwlo L2646Hwhi

/-- **The packed terminal accepts `L2646`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2646Term : pCheckTerm L2646W L2646Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2646TermPos : ∀ x ∈ L2646Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2646Ctx) L2646W_le L2646W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2646Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2646Shape pshapes_len)
    L2646Shape hpos hfoldPS L2646Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2646Bank {x : Fin 6 → ℝ} (hx : x ∈ L2646Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2646TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2647 -/

def L2647Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2647Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2647Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2647Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2647Cert : NLICert6 := mkRad2Cert L2647Lo L2647Hi L2647Cq L2647Wq

def L2647W : Fin 6 → PInt := rad2W L2647Cert

theorem L2647W_le : ∀ i, (L2647Cert.wq i).toQ ≤ (L2647W i).toQ := rad2W_le _

theorem L2647W_nonneg : ∀ i, 0 ≤ (L2647Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2647Wq i).toQ := by fin_cases i <;> norm_num [L2647Wq, QR.toQ]
  exact h

theorem L2647Shape : L2647Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2647Hlo : ∀ i, ((L2647Lo i).toQ : ℝ) ≤ ((L2647Cq i).toQ : ℝ) := by
  intro i
  have h : (L2647Lo i).toQ ≤ (L2647Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2647Hhi : ∀ i, ((L2647Cq i).toQ : ℝ) ≤ ((L2647Hi i).toQ : ℝ) := by
  intro i
  have h : (L2647Cq i).toQ ≤ (L2647Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2647Hwlo : ∀ i, ((L2647Cq i).toQ : ℝ) - ((L2647Lo i).toQ : ℝ) ≤ ((L2647Wq i).toQ : ℝ) := by
  intro i
  have h : (L2647Cq i).toQ - (L2647Lo i).toQ ≤ (L2647Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2647Hwhi : ∀ i, ((L2647Hi i).toQ : ℝ) - ((L2647Cq i).toQ : ℝ) ≤ ((L2647Wq i).toQ : ℝ) := by
  intro i
  have h : (L2647Hi i).toQ - (L2647Cq i).toQ ≤ (L2647Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2647Ctx : NLCtx L2647Cert :=
  mkCtx L2647Cert L2647Hlo L2647Hhi L2647Hwlo L2647Hwhi

/-- **The packed terminal accepts `L2647`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2647Term : pCheckTerm L2647W L2647Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2647TermPos : ∀ x ∈ L2647Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2647Ctx) L2647W_le L2647W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2647Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2647Shape pshapes_len)
    L2647Shape hpos hfoldPS L2647Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2647Bank {x : Fin 6 → ℝ} (hx : x ∈ L2647Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2647TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2648 -/

def L2648Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2648Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2648Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2648Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2648Cert : NLICert6 := mkRad2Cert L2648Lo L2648Hi L2648Cq L2648Wq

def L2648W : Fin 6 → PInt := rad2W L2648Cert

theorem L2648W_le : ∀ i, (L2648Cert.wq i).toQ ≤ (L2648W i).toQ := rad2W_le _

theorem L2648W_nonneg : ∀ i, 0 ≤ (L2648Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2648Wq i).toQ := by fin_cases i <;> norm_num [L2648Wq, QR.toQ]
  exact h

theorem L2648Shape : L2648Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2648Hlo : ∀ i, ((L2648Lo i).toQ : ℝ) ≤ ((L2648Cq i).toQ : ℝ) := by
  intro i
  have h : (L2648Lo i).toQ ≤ (L2648Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2648Hhi : ∀ i, ((L2648Cq i).toQ : ℝ) ≤ ((L2648Hi i).toQ : ℝ) := by
  intro i
  have h : (L2648Cq i).toQ ≤ (L2648Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2648Hwlo : ∀ i, ((L2648Cq i).toQ : ℝ) - ((L2648Lo i).toQ : ℝ) ≤ ((L2648Wq i).toQ : ℝ) := by
  intro i
  have h : (L2648Cq i).toQ - (L2648Lo i).toQ ≤ (L2648Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2648Hwhi : ∀ i, ((L2648Hi i).toQ : ℝ) - ((L2648Cq i).toQ : ℝ) ≤ ((L2648Wq i).toQ : ℝ) := by
  intro i
  have h : (L2648Hi i).toQ - (L2648Cq i).toQ ≤ (L2648Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2648Ctx : NLCtx L2648Cert :=
  mkCtx L2648Cert L2648Hlo L2648Hhi L2648Hwlo L2648Hwhi

/-- **The packed terminal accepts `L2648`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2648Term : pCheckTerm L2648W L2648Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2648TermPos : ∀ x ∈ L2648Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2648Ctx) L2648W_le L2648W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2648Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2648Shape pshapes_len)
    L2648Shape hpos hfoldPS L2648Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2648Bank {x : Fin 6 → ℝ} (hx : x ∈ L2648Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2648TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2649 -/

def L2649Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2649Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2649Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(237661 : Int), 99999⟩]
def L2649Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2649Cert : NLICert6 := mkRad2Cert L2649Lo L2649Hi L2649Cq L2649Wq

def L2649W : Fin 6 → PInt := rad2W L2649Cert

theorem L2649W_le : ∀ i, (L2649Cert.wq i).toQ ≤ (L2649W i).toQ := rad2W_le _

theorem L2649W_nonneg : ∀ i, 0 ≤ (L2649Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2649Wq i).toQ := by fin_cases i <;> norm_num [L2649Wq, QR.toQ]
  exact h

theorem L2649Shape : L2649Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2649Hlo : ∀ i, ((L2649Lo i).toQ : ℝ) ≤ ((L2649Cq i).toQ : ℝ) := by
  intro i
  have h : (L2649Lo i).toQ ≤ (L2649Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2649Hhi : ∀ i, ((L2649Cq i).toQ : ℝ) ≤ ((L2649Hi i).toQ : ℝ) := by
  intro i
  have h : (L2649Cq i).toQ ≤ (L2649Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2649Hwlo : ∀ i, ((L2649Cq i).toQ : ℝ) - ((L2649Lo i).toQ : ℝ) ≤ ((L2649Wq i).toQ : ℝ) := by
  intro i
  have h : (L2649Cq i).toQ - (L2649Lo i).toQ ≤ (L2649Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2649Hwhi : ∀ i, ((L2649Hi i).toQ : ℝ) - ((L2649Cq i).toQ : ℝ) ≤ ((L2649Wq i).toQ : ℝ) := by
  intro i
  have h : (L2649Hi i).toQ - (L2649Cq i).toQ ≤ (L2649Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2649Ctx : NLCtx L2649Cert :=
  mkCtx L2649Cert L2649Hlo L2649Hhi L2649Hwlo L2649Hwhi

/-- **The packed terminal accepts `L2649`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2649Term : pCheckTerm L2649W L2649Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2649TermPos : ∀ x ∈ L2649Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2649Ctx) L2649W_le L2649W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2649Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2649Shape pshapes_len)
    L2649Shape hpos hfoldPS L2649Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2649Bank {x : Fin 6 → ℝ} (hx : x ∈ L2649Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2649TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2650 -/

def L2650Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2650Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2650Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(237661 : Int), 99999⟩]
def L2650Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2650Cert : NLICert6 := mkRad2Cert L2650Lo L2650Hi L2650Cq L2650Wq

def L2650W : Fin 6 → PInt := rad2W L2650Cert

theorem L2650W_le : ∀ i, (L2650Cert.wq i).toQ ≤ (L2650W i).toQ := rad2W_le _

theorem L2650W_nonneg : ∀ i, 0 ≤ (L2650Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2650Wq i).toQ := by fin_cases i <;> norm_num [L2650Wq, QR.toQ]
  exact h

theorem L2650Shape : L2650Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2650Hlo : ∀ i, ((L2650Lo i).toQ : ℝ) ≤ ((L2650Cq i).toQ : ℝ) := by
  intro i
  have h : (L2650Lo i).toQ ≤ (L2650Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2650Hhi : ∀ i, ((L2650Cq i).toQ : ℝ) ≤ ((L2650Hi i).toQ : ℝ) := by
  intro i
  have h : (L2650Cq i).toQ ≤ (L2650Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2650Hwlo : ∀ i, ((L2650Cq i).toQ : ℝ) - ((L2650Lo i).toQ : ℝ) ≤ ((L2650Wq i).toQ : ℝ) := by
  intro i
  have h : (L2650Cq i).toQ - (L2650Lo i).toQ ≤ (L2650Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2650Hwhi : ∀ i, ((L2650Hi i).toQ : ℝ) - ((L2650Cq i).toQ : ℝ) ≤ ((L2650Wq i).toQ : ℝ) := by
  intro i
  have h : (L2650Hi i).toQ - (L2650Cq i).toQ ≤ (L2650Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2650Ctx : NLCtx L2650Cert :=
  mkCtx L2650Cert L2650Hlo L2650Hhi L2650Hwlo L2650Hwhi

/-- **The packed terminal accepts `L2650`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2650Term : pCheckTerm L2650W L2650Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2650TermPos : ∀ x ∈ L2650Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2650Ctx) L2650W_le L2650W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2650Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2650Shape pshapes_len)
    L2650Shape hpos hfoldPS L2650Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2650Bank {x : Fin 6 → ℝ} (hx : x ∈ L2650Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2650TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2651 -/

def L2651Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2651Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2651Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2651Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2651Cert : NLICert6 := mkRad2Cert L2651Lo L2651Hi L2651Cq L2651Wq

def L2651W : Fin 6 → PInt := rad2W L2651Cert

theorem L2651W_le : ∀ i, (L2651Cert.wq i).toQ ≤ (L2651W i).toQ := rad2W_le _

theorem L2651W_nonneg : ∀ i, 0 ≤ (L2651Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2651Wq i).toQ := by fin_cases i <;> norm_num [L2651Wq, QR.toQ]
  exact h

theorem L2651Shape : L2651Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2651Hlo : ∀ i, ((L2651Lo i).toQ : ℝ) ≤ ((L2651Cq i).toQ : ℝ) := by
  intro i
  have h : (L2651Lo i).toQ ≤ (L2651Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2651Hhi : ∀ i, ((L2651Cq i).toQ : ℝ) ≤ ((L2651Hi i).toQ : ℝ) := by
  intro i
  have h : (L2651Cq i).toQ ≤ (L2651Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2651Hwlo : ∀ i, ((L2651Cq i).toQ : ℝ) - ((L2651Lo i).toQ : ℝ) ≤ ((L2651Wq i).toQ : ℝ) := by
  intro i
  have h : (L2651Cq i).toQ - (L2651Lo i).toQ ≤ (L2651Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2651Hwhi : ∀ i, ((L2651Hi i).toQ : ℝ) - ((L2651Cq i).toQ : ℝ) ≤ ((L2651Wq i).toQ : ℝ) := by
  intro i
  have h : (L2651Hi i).toQ - (L2651Cq i).toQ ≤ (L2651Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2651Ctx : NLCtx L2651Cert :=
  mkCtx L2651Cert L2651Hlo L2651Hhi L2651Hwlo L2651Hwhi

/-- **The packed terminal accepts `L2651`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2651Term : pCheckTerm L2651W L2651Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2651TermPos : ∀ x ∈ L2651Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2651Ctx) L2651W_le L2651W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2651Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2651Shape pshapes_len)
    L2651Shape hpos hfoldPS L2651Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2651Bank {x : Fin 6 → ℝ} (hx : x ∈ L2651Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2651TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2652 -/

def L2652Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2652Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2652Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2652Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2652Cert : NLICert6 := mkRad2Cert L2652Lo L2652Hi L2652Cq L2652Wq

def L2652W : Fin 6 → PInt := rad2W L2652Cert

theorem L2652W_le : ∀ i, (L2652Cert.wq i).toQ ≤ (L2652W i).toQ := rad2W_le _

theorem L2652W_nonneg : ∀ i, 0 ≤ (L2652Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2652Wq i).toQ := by fin_cases i <;> norm_num [L2652Wq, QR.toQ]
  exact h

theorem L2652Shape : L2652Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2652Hlo : ∀ i, ((L2652Lo i).toQ : ℝ) ≤ ((L2652Cq i).toQ : ℝ) := by
  intro i
  have h : (L2652Lo i).toQ ≤ (L2652Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2652Hhi : ∀ i, ((L2652Cq i).toQ : ℝ) ≤ ((L2652Hi i).toQ : ℝ) := by
  intro i
  have h : (L2652Cq i).toQ ≤ (L2652Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2652Hwlo : ∀ i, ((L2652Cq i).toQ : ℝ) - ((L2652Lo i).toQ : ℝ) ≤ ((L2652Wq i).toQ : ℝ) := by
  intro i
  have h : (L2652Cq i).toQ - (L2652Lo i).toQ ≤ (L2652Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2652Hwhi : ∀ i, ((L2652Hi i).toQ : ℝ) - ((L2652Cq i).toQ : ℝ) ≤ ((L2652Wq i).toQ : ℝ) := by
  intro i
  have h : (L2652Hi i).toQ - (L2652Cq i).toQ ≤ (L2652Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2652Ctx : NLCtx L2652Cert :=
  mkCtx L2652Cert L2652Hlo L2652Hhi L2652Hwlo L2652Hwhi

/-- **The packed terminal accepts `L2652`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2652Term : pCheckTerm L2652W L2652Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2652TermPos : ∀ x ∈ L2652Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2652Ctx) L2652W_le L2652W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2652Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2652Shape pshapes_len)
    L2652Shape hpos hfoldPS L2652Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2652Bank {x : Fin 6 → ℝ} (hx : x ∈ L2652Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2652TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2653 -/

def L2653Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2653Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2653Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(237661 : Int), 99999⟩]
def L2653Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2653Cert : NLICert6 := mkRad2Cert L2653Lo L2653Hi L2653Cq L2653Wq

def L2653W : Fin 6 → PInt := rad2W L2653Cert

theorem L2653W_le : ∀ i, (L2653Cert.wq i).toQ ≤ (L2653W i).toQ := rad2W_le _

theorem L2653W_nonneg : ∀ i, 0 ≤ (L2653Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2653Wq i).toQ := by fin_cases i <;> norm_num [L2653Wq, QR.toQ]
  exact h

theorem L2653Shape : L2653Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2653Hlo : ∀ i, ((L2653Lo i).toQ : ℝ) ≤ ((L2653Cq i).toQ : ℝ) := by
  intro i
  have h : (L2653Lo i).toQ ≤ (L2653Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2653Hhi : ∀ i, ((L2653Cq i).toQ : ℝ) ≤ ((L2653Hi i).toQ : ℝ) := by
  intro i
  have h : (L2653Cq i).toQ ≤ (L2653Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2653Hwlo : ∀ i, ((L2653Cq i).toQ : ℝ) - ((L2653Lo i).toQ : ℝ) ≤ ((L2653Wq i).toQ : ℝ) := by
  intro i
  have h : (L2653Cq i).toQ - (L2653Lo i).toQ ≤ (L2653Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2653Hwhi : ∀ i, ((L2653Hi i).toQ : ℝ) - ((L2653Cq i).toQ : ℝ) ≤ ((L2653Wq i).toQ : ℝ) := by
  intro i
  have h : (L2653Hi i).toQ - (L2653Cq i).toQ ≤ (L2653Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2653Ctx : NLCtx L2653Cert :=
  mkCtx L2653Cert L2653Hlo L2653Hhi L2653Hwlo L2653Hwhi

/-- **The packed terminal accepts `L2653`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2653Term : pCheckTerm L2653W L2653Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2653TermPos : ∀ x ∈ L2653Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2653Ctx) L2653W_le L2653W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2653Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2653Shape pshapes_len)
    L2653Shape hpos hfoldPS L2653Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2653Bank {x : Fin 6 → ℝ} (hx : x ∈ L2653Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2653TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2654 -/

def L2654Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2654Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2654Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(237661 : Int), 99999⟩]
def L2654Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2654Cert : NLICert6 := mkRad2Cert L2654Lo L2654Hi L2654Cq L2654Wq

def L2654W : Fin 6 → PInt := rad2W L2654Cert

theorem L2654W_le : ∀ i, (L2654Cert.wq i).toQ ≤ (L2654W i).toQ := rad2W_le _

theorem L2654W_nonneg : ∀ i, 0 ≤ (L2654Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2654Wq i).toQ := by fin_cases i <;> norm_num [L2654Wq, QR.toQ]
  exact h

theorem L2654Shape : L2654Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2654Hlo : ∀ i, ((L2654Lo i).toQ : ℝ) ≤ ((L2654Cq i).toQ : ℝ) := by
  intro i
  have h : (L2654Lo i).toQ ≤ (L2654Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2654Hhi : ∀ i, ((L2654Cq i).toQ : ℝ) ≤ ((L2654Hi i).toQ : ℝ) := by
  intro i
  have h : (L2654Cq i).toQ ≤ (L2654Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2654Hwlo : ∀ i, ((L2654Cq i).toQ : ℝ) - ((L2654Lo i).toQ : ℝ) ≤ ((L2654Wq i).toQ : ℝ) := by
  intro i
  have h : (L2654Cq i).toQ - (L2654Lo i).toQ ≤ (L2654Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2654Hwhi : ∀ i, ((L2654Hi i).toQ : ℝ) - ((L2654Cq i).toQ : ℝ) ≤ ((L2654Wq i).toQ : ℝ) := by
  intro i
  have h : (L2654Hi i).toQ - (L2654Cq i).toQ ≤ (L2654Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2654Ctx : NLCtx L2654Cert :=
  mkCtx L2654Cert L2654Hlo L2654Hhi L2654Hwlo L2654Hwhi

/-- **The packed terminal accepts `L2654`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2654Term : pCheckTerm L2654W L2654Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2654TermPos : ∀ x ∈ L2654Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2654Ctx) L2654W_le L2654W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2654Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2654Shape pshapes_len)
    L2654Shape hpos hfoldPS L2654Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2654Bank {x : Fin 6 → ℝ} (hx : x ∈ L2654Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2654TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2655 -/

def L2655Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2655Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2655Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2655Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2655Cert : NLICert6 := mkRad2Cert L2655Lo L2655Hi L2655Cq L2655Wq

def L2655W : Fin 6 → PInt := rad2W L2655Cert

theorem L2655W_le : ∀ i, (L2655Cert.wq i).toQ ≤ (L2655W i).toQ := rad2W_le _

theorem L2655W_nonneg : ∀ i, 0 ≤ (L2655Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2655Wq i).toQ := by fin_cases i <;> norm_num [L2655Wq, QR.toQ]
  exact h

theorem L2655Shape : L2655Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2655Hlo : ∀ i, ((L2655Lo i).toQ : ℝ) ≤ ((L2655Cq i).toQ : ℝ) := by
  intro i
  have h : (L2655Lo i).toQ ≤ (L2655Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2655Hhi : ∀ i, ((L2655Cq i).toQ : ℝ) ≤ ((L2655Hi i).toQ : ℝ) := by
  intro i
  have h : (L2655Cq i).toQ ≤ (L2655Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2655Hwlo : ∀ i, ((L2655Cq i).toQ : ℝ) - ((L2655Lo i).toQ : ℝ) ≤ ((L2655Wq i).toQ : ℝ) := by
  intro i
  have h : (L2655Cq i).toQ - (L2655Lo i).toQ ≤ (L2655Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2655Hwhi : ∀ i, ((L2655Hi i).toQ : ℝ) - ((L2655Cq i).toQ : ℝ) ≤ ((L2655Wq i).toQ : ℝ) := by
  intro i
  have h : (L2655Hi i).toQ - (L2655Cq i).toQ ≤ (L2655Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2655Ctx : NLCtx L2655Cert :=
  mkCtx L2655Cert L2655Hlo L2655Hhi L2655Hwlo L2655Hwhi

/-- **The packed terminal accepts `L2655`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2655Term : pCheckTerm L2655W L2655Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2655TermPos : ∀ x ∈ L2655Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2655Ctx) L2655W_le L2655W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2655Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2655Shape pshapes_len)
    L2655Shape hpos hfoldPS L2655Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2655Bank {x : Fin 6 → ℝ} (hx : x ∈ L2655Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2655TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
