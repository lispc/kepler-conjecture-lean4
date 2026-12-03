/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_040 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0640 -/

def L0640Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0640Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0640Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0640Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0640Cert : NLICert6 := mkRad2Cert L0640Lo L0640Hi L0640Cq L0640Wq

def L0640W : Fin 6 → PInt := rad2W L0640Cert

theorem L0640W_le : ∀ i, (L0640Cert.wq i).toQ ≤ (L0640W i).toQ := rad2W_le _

theorem L0640W_nonneg : ∀ i, 0 ≤ (L0640Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0640Wq i).toQ := by fin_cases i <;> norm_num [L0640Wq, QR.toQ]
  exact h

theorem L0640Shape : L0640Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0640Hlo : ∀ i, ((L0640Lo i).toQ : ℝ) ≤ ((L0640Cq i).toQ : ℝ) := by
  intro i
  have h : (L0640Lo i).toQ ≤ (L0640Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0640Hhi : ∀ i, ((L0640Cq i).toQ : ℝ) ≤ ((L0640Hi i).toQ : ℝ) := by
  intro i
  have h : (L0640Cq i).toQ ≤ (L0640Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0640Hwlo : ∀ i, ((L0640Cq i).toQ : ℝ) - ((L0640Lo i).toQ : ℝ) ≤ ((L0640Wq i).toQ : ℝ) := by
  intro i
  have h : (L0640Cq i).toQ - (L0640Lo i).toQ ≤ (L0640Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0640Hwhi : ∀ i, ((L0640Hi i).toQ : ℝ) - ((L0640Cq i).toQ : ℝ) ≤ ((L0640Wq i).toQ : ℝ) := by
  intro i
  have h : (L0640Hi i).toQ - (L0640Cq i).toQ ≤ (L0640Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0640Ctx : NLCtx L0640Cert :=
  mkCtx L0640Cert L0640Hlo L0640Hhi L0640Hwlo L0640Hwhi

/-- **The packed terminal accepts `L0640`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0640Term : pCheckTerm L0640W L0640Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0640TermPos : ∀ x ∈ L0640Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0640Ctx) L0640W_le L0640W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0640Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0640Shape pshapes_len)
    L0640Shape hpos hfoldPS L0640Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0640Bank {x : Fin 6 → ℝ} (hx : x ∈ L0640Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0640TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0641 -/

def L0641Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0641Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0641Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0641Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0641Cert : NLICert6 := mkRad2Cert L0641Lo L0641Hi L0641Cq L0641Wq

def L0641W : Fin 6 → PInt := rad2W L0641Cert

theorem L0641W_le : ∀ i, (L0641Cert.wq i).toQ ≤ (L0641W i).toQ := rad2W_le _

theorem L0641W_nonneg : ∀ i, 0 ≤ (L0641Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0641Wq i).toQ := by fin_cases i <;> norm_num [L0641Wq, QR.toQ]
  exact h

theorem L0641Shape : L0641Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0641Hlo : ∀ i, ((L0641Lo i).toQ : ℝ) ≤ ((L0641Cq i).toQ : ℝ) := by
  intro i
  have h : (L0641Lo i).toQ ≤ (L0641Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0641Hhi : ∀ i, ((L0641Cq i).toQ : ℝ) ≤ ((L0641Hi i).toQ : ℝ) := by
  intro i
  have h : (L0641Cq i).toQ ≤ (L0641Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0641Hwlo : ∀ i, ((L0641Cq i).toQ : ℝ) - ((L0641Lo i).toQ : ℝ) ≤ ((L0641Wq i).toQ : ℝ) := by
  intro i
  have h : (L0641Cq i).toQ - (L0641Lo i).toQ ≤ (L0641Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0641Hwhi : ∀ i, ((L0641Hi i).toQ : ℝ) - ((L0641Cq i).toQ : ℝ) ≤ ((L0641Wq i).toQ : ℝ) := by
  intro i
  have h : (L0641Hi i).toQ - (L0641Cq i).toQ ≤ (L0641Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0641Ctx : NLCtx L0641Cert :=
  mkCtx L0641Cert L0641Hlo L0641Hhi L0641Hwlo L0641Hwhi

/-- **The packed terminal accepts `L0641`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0641Term : pCheckTerm L0641W L0641Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0641TermPos : ∀ x ∈ L0641Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0641Ctx) L0641W_le L0641W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0641Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0641Shape pshapes_len)
    L0641Shape hpos hfoldPS L0641Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0641Bank {x : Fin 6 → ℝ} (hx : x ∈ L0641Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0641TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0642 -/

def L0642Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0642Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0642Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0642Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0642Cert : NLICert6 := mkRad2Cert L0642Lo L0642Hi L0642Cq L0642Wq

def L0642W : Fin 6 → PInt := rad2W L0642Cert

theorem L0642W_le : ∀ i, (L0642Cert.wq i).toQ ≤ (L0642W i).toQ := rad2W_le _

theorem L0642W_nonneg : ∀ i, 0 ≤ (L0642Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0642Wq i).toQ := by fin_cases i <;> norm_num [L0642Wq, QR.toQ]
  exact h

theorem L0642Shape : L0642Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0642Hlo : ∀ i, ((L0642Lo i).toQ : ℝ) ≤ ((L0642Cq i).toQ : ℝ) := by
  intro i
  have h : (L0642Lo i).toQ ≤ (L0642Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0642Hhi : ∀ i, ((L0642Cq i).toQ : ℝ) ≤ ((L0642Hi i).toQ : ℝ) := by
  intro i
  have h : (L0642Cq i).toQ ≤ (L0642Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0642Hwlo : ∀ i, ((L0642Cq i).toQ : ℝ) - ((L0642Lo i).toQ : ℝ) ≤ ((L0642Wq i).toQ : ℝ) := by
  intro i
  have h : (L0642Cq i).toQ - (L0642Lo i).toQ ≤ (L0642Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0642Hwhi : ∀ i, ((L0642Hi i).toQ : ℝ) - ((L0642Cq i).toQ : ℝ) ≤ ((L0642Wq i).toQ : ℝ) := by
  intro i
  have h : (L0642Hi i).toQ - (L0642Cq i).toQ ≤ (L0642Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0642Ctx : NLCtx L0642Cert :=
  mkCtx L0642Cert L0642Hlo L0642Hhi L0642Hwlo L0642Hwhi

/-- **The packed terminal accepts `L0642`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0642Term : pCheckTerm L0642W L0642Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0642TermPos : ∀ x ∈ L0642Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0642Ctx) L0642W_le L0642W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0642Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0642Shape pshapes_len)
    L0642Shape hpos hfoldPS L0642Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0642Bank {x : Fin 6 → ℝ} (hx : x ∈ L0642Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0642TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0643 -/

def L0643Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0643Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0643Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0643Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0643Cert : NLICert6 := mkRad2Cert L0643Lo L0643Hi L0643Cq L0643Wq

def L0643W : Fin 6 → PInt := rad2W L0643Cert

theorem L0643W_le : ∀ i, (L0643Cert.wq i).toQ ≤ (L0643W i).toQ := rad2W_le _

theorem L0643W_nonneg : ∀ i, 0 ≤ (L0643Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0643Wq i).toQ := by fin_cases i <;> norm_num [L0643Wq, QR.toQ]
  exact h

theorem L0643Shape : L0643Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0643Hlo : ∀ i, ((L0643Lo i).toQ : ℝ) ≤ ((L0643Cq i).toQ : ℝ) := by
  intro i
  have h : (L0643Lo i).toQ ≤ (L0643Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0643Hhi : ∀ i, ((L0643Cq i).toQ : ℝ) ≤ ((L0643Hi i).toQ : ℝ) := by
  intro i
  have h : (L0643Cq i).toQ ≤ (L0643Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0643Hwlo : ∀ i, ((L0643Cq i).toQ : ℝ) - ((L0643Lo i).toQ : ℝ) ≤ ((L0643Wq i).toQ : ℝ) := by
  intro i
  have h : (L0643Cq i).toQ - (L0643Lo i).toQ ≤ (L0643Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0643Hwhi : ∀ i, ((L0643Hi i).toQ : ℝ) - ((L0643Cq i).toQ : ℝ) ≤ ((L0643Wq i).toQ : ℝ) := by
  intro i
  have h : (L0643Hi i).toQ - (L0643Cq i).toQ ≤ (L0643Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0643Ctx : NLCtx L0643Cert :=
  mkCtx L0643Cert L0643Hlo L0643Hhi L0643Hwlo L0643Hwhi

/-- **The packed terminal accepts `L0643`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0643Term : pCheckTerm L0643W L0643Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0643TermPos : ∀ x ∈ L0643Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0643Ctx) L0643W_le L0643W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0643Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0643Shape pshapes_len)
    L0643Shape hpos hfoldPS L0643Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0643Bank {x : Fin 6 → ℝ} (hx : x ∈ L0643Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0643TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0644 -/

def L0644Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0644Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0644Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0644Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0644Cert : NLICert6 := mkRad2Cert L0644Lo L0644Hi L0644Cq L0644Wq

def L0644W : Fin 6 → PInt := rad2W L0644Cert

theorem L0644W_le : ∀ i, (L0644Cert.wq i).toQ ≤ (L0644W i).toQ := rad2W_le _

theorem L0644W_nonneg : ∀ i, 0 ≤ (L0644Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0644Wq i).toQ := by fin_cases i <;> norm_num [L0644Wq, QR.toQ]
  exact h

theorem L0644Shape : L0644Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0644Hlo : ∀ i, ((L0644Lo i).toQ : ℝ) ≤ ((L0644Cq i).toQ : ℝ) := by
  intro i
  have h : (L0644Lo i).toQ ≤ (L0644Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0644Hhi : ∀ i, ((L0644Cq i).toQ : ℝ) ≤ ((L0644Hi i).toQ : ℝ) := by
  intro i
  have h : (L0644Cq i).toQ ≤ (L0644Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0644Hwlo : ∀ i, ((L0644Cq i).toQ : ℝ) - ((L0644Lo i).toQ : ℝ) ≤ ((L0644Wq i).toQ : ℝ) := by
  intro i
  have h : (L0644Cq i).toQ - (L0644Lo i).toQ ≤ (L0644Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0644Hwhi : ∀ i, ((L0644Hi i).toQ : ℝ) - ((L0644Cq i).toQ : ℝ) ≤ ((L0644Wq i).toQ : ℝ) := by
  intro i
  have h : (L0644Hi i).toQ - (L0644Cq i).toQ ≤ (L0644Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0644Ctx : NLCtx L0644Cert :=
  mkCtx L0644Cert L0644Hlo L0644Hhi L0644Hwlo L0644Hwhi

/-- **The packed terminal accepts `L0644`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0644Term : pCheckTerm L0644W L0644Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0644TermPos : ∀ x ∈ L0644Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0644Ctx) L0644W_le L0644W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0644Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0644Shape pshapes_len)
    L0644Shape hpos hfoldPS L0644Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0644Bank {x : Fin 6 → ℝ} (hx : x ∈ L0644Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0644TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0645 -/

def L0645Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0645Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0645Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0645Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0645Cert : NLICert6 := mkRad2Cert L0645Lo L0645Hi L0645Cq L0645Wq

def L0645W : Fin 6 → PInt := rad2W L0645Cert

theorem L0645W_le : ∀ i, (L0645Cert.wq i).toQ ≤ (L0645W i).toQ := rad2W_le _

theorem L0645W_nonneg : ∀ i, 0 ≤ (L0645Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0645Wq i).toQ := by fin_cases i <;> norm_num [L0645Wq, QR.toQ]
  exact h

theorem L0645Shape : L0645Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0645Hlo : ∀ i, ((L0645Lo i).toQ : ℝ) ≤ ((L0645Cq i).toQ : ℝ) := by
  intro i
  have h : (L0645Lo i).toQ ≤ (L0645Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0645Hhi : ∀ i, ((L0645Cq i).toQ : ℝ) ≤ ((L0645Hi i).toQ : ℝ) := by
  intro i
  have h : (L0645Cq i).toQ ≤ (L0645Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0645Hwlo : ∀ i, ((L0645Cq i).toQ : ℝ) - ((L0645Lo i).toQ : ℝ) ≤ ((L0645Wq i).toQ : ℝ) := by
  intro i
  have h : (L0645Cq i).toQ - (L0645Lo i).toQ ≤ (L0645Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0645Hwhi : ∀ i, ((L0645Hi i).toQ : ℝ) - ((L0645Cq i).toQ : ℝ) ≤ ((L0645Wq i).toQ : ℝ) := by
  intro i
  have h : (L0645Hi i).toQ - (L0645Cq i).toQ ≤ (L0645Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0645Ctx : NLCtx L0645Cert :=
  mkCtx L0645Cert L0645Hlo L0645Hhi L0645Hwlo L0645Hwhi

/-- **The packed terminal accepts `L0645`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0645Term : pCheckTerm L0645W L0645Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0645TermPos : ∀ x ∈ L0645Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0645Ctx) L0645W_le L0645W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0645Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0645Shape pshapes_len)
    L0645Shape hpos hfoldPS L0645Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0645Bank {x : Fin 6 → ℝ} (hx : x ∈ L0645Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0645TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0646 -/

def L0646Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0646Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0646Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0646Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0646Cert : NLICert6 := mkRad2Cert L0646Lo L0646Hi L0646Cq L0646Wq

def L0646W : Fin 6 → PInt := rad2W L0646Cert

theorem L0646W_le : ∀ i, (L0646Cert.wq i).toQ ≤ (L0646W i).toQ := rad2W_le _

theorem L0646W_nonneg : ∀ i, 0 ≤ (L0646Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0646Wq i).toQ := by fin_cases i <;> norm_num [L0646Wq, QR.toQ]
  exact h

theorem L0646Shape : L0646Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0646Hlo : ∀ i, ((L0646Lo i).toQ : ℝ) ≤ ((L0646Cq i).toQ : ℝ) := by
  intro i
  have h : (L0646Lo i).toQ ≤ (L0646Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0646Hhi : ∀ i, ((L0646Cq i).toQ : ℝ) ≤ ((L0646Hi i).toQ : ℝ) := by
  intro i
  have h : (L0646Cq i).toQ ≤ (L0646Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0646Hwlo : ∀ i, ((L0646Cq i).toQ : ℝ) - ((L0646Lo i).toQ : ℝ) ≤ ((L0646Wq i).toQ : ℝ) := by
  intro i
  have h : (L0646Cq i).toQ - (L0646Lo i).toQ ≤ (L0646Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0646Hwhi : ∀ i, ((L0646Hi i).toQ : ℝ) - ((L0646Cq i).toQ : ℝ) ≤ ((L0646Wq i).toQ : ℝ) := by
  intro i
  have h : (L0646Hi i).toQ - (L0646Cq i).toQ ≤ (L0646Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0646Ctx : NLCtx L0646Cert :=
  mkCtx L0646Cert L0646Hlo L0646Hhi L0646Hwlo L0646Hwhi

/-- **The packed terminal accepts `L0646`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0646Term : pCheckTerm L0646W L0646Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0646TermPos : ∀ x ∈ L0646Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0646Ctx) L0646W_le L0646W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0646Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0646Shape pshapes_len)
    L0646Shape hpos hfoldPS L0646Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0646Bank {x : Fin 6 → ℝ} (hx : x ∈ L0646Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0646TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0647 -/

def L0647Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0647Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0647Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0647Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0647Cert : NLICert6 := mkRad2Cert L0647Lo L0647Hi L0647Cq L0647Wq

def L0647W : Fin 6 → PInt := rad2W L0647Cert

theorem L0647W_le : ∀ i, (L0647Cert.wq i).toQ ≤ (L0647W i).toQ := rad2W_le _

theorem L0647W_nonneg : ∀ i, 0 ≤ (L0647Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0647Wq i).toQ := by fin_cases i <;> norm_num [L0647Wq, QR.toQ]
  exact h

theorem L0647Shape : L0647Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0647Hlo : ∀ i, ((L0647Lo i).toQ : ℝ) ≤ ((L0647Cq i).toQ : ℝ) := by
  intro i
  have h : (L0647Lo i).toQ ≤ (L0647Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0647Hhi : ∀ i, ((L0647Cq i).toQ : ℝ) ≤ ((L0647Hi i).toQ : ℝ) := by
  intro i
  have h : (L0647Cq i).toQ ≤ (L0647Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0647Hwlo : ∀ i, ((L0647Cq i).toQ : ℝ) - ((L0647Lo i).toQ : ℝ) ≤ ((L0647Wq i).toQ : ℝ) := by
  intro i
  have h : (L0647Cq i).toQ - (L0647Lo i).toQ ≤ (L0647Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0647Hwhi : ∀ i, ((L0647Hi i).toQ : ℝ) - ((L0647Cq i).toQ : ℝ) ≤ ((L0647Wq i).toQ : ℝ) := by
  intro i
  have h : (L0647Hi i).toQ - (L0647Cq i).toQ ≤ (L0647Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0647Ctx : NLCtx L0647Cert :=
  mkCtx L0647Cert L0647Hlo L0647Hhi L0647Hwlo L0647Hwhi

/-- **The packed terminal accepts `L0647`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0647Term : pCheckTerm L0647W L0647Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0647TermPos : ∀ x ∈ L0647Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0647Ctx) L0647W_le L0647W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0647Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0647Shape pshapes_len)
    L0647Shape hpos hfoldPS L0647Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0647Bank {x : Fin 6 → ℝ} (hx : x ∈ L0647Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0647TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0648 -/

def L0648Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0648Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0648Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0648Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0648Cert : NLICert6 := mkRad2Cert L0648Lo L0648Hi L0648Cq L0648Wq

def L0648W : Fin 6 → PInt := rad2W L0648Cert

theorem L0648W_le : ∀ i, (L0648Cert.wq i).toQ ≤ (L0648W i).toQ := rad2W_le _

theorem L0648W_nonneg : ∀ i, 0 ≤ (L0648Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0648Wq i).toQ := by fin_cases i <;> norm_num [L0648Wq, QR.toQ]
  exact h

theorem L0648Shape : L0648Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0648Hlo : ∀ i, ((L0648Lo i).toQ : ℝ) ≤ ((L0648Cq i).toQ : ℝ) := by
  intro i
  have h : (L0648Lo i).toQ ≤ (L0648Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0648Hhi : ∀ i, ((L0648Cq i).toQ : ℝ) ≤ ((L0648Hi i).toQ : ℝ) := by
  intro i
  have h : (L0648Cq i).toQ ≤ (L0648Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0648Hwlo : ∀ i, ((L0648Cq i).toQ : ℝ) - ((L0648Lo i).toQ : ℝ) ≤ ((L0648Wq i).toQ : ℝ) := by
  intro i
  have h : (L0648Cq i).toQ - (L0648Lo i).toQ ≤ (L0648Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0648Hwhi : ∀ i, ((L0648Hi i).toQ : ℝ) - ((L0648Cq i).toQ : ℝ) ≤ ((L0648Wq i).toQ : ℝ) := by
  intro i
  have h : (L0648Hi i).toQ - (L0648Cq i).toQ ≤ (L0648Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0648Ctx : NLCtx L0648Cert :=
  mkCtx L0648Cert L0648Hlo L0648Hhi L0648Hwlo L0648Hwhi

/-- **The packed terminal accepts `L0648`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0648Term : pCheckTerm L0648W L0648Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0648TermPos : ∀ x ∈ L0648Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0648Ctx) L0648W_le L0648W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0648Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0648Shape pshapes_len)
    L0648Shape hpos hfoldPS L0648Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0648Bank {x : Fin 6 → ℝ} (hx : x ∈ L0648Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0648TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0649 -/

def L0649Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0649Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0649Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0649Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0649Cert : NLICert6 := mkRad2Cert L0649Lo L0649Hi L0649Cq L0649Wq

def L0649W : Fin 6 → PInt := rad2W L0649Cert

theorem L0649W_le : ∀ i, (L0649Cert.wq i).toQ ≤ (L0649W i).toQ := rad2W_le _

theorem L0649W_nonneg : ∀ i, 0 ≤ (L0649Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0649Wq i).toQ := by fin_cases i <;> norm_num [L0649Wq, QR.toQ]
  exact h

theorem L0649Shape : L0649Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0649Hlo : ∀ i, ((L0649Lo i).toQ : ℝ) ≤ ((L0649Cq i).toQ : ℝ) := by
  intro i
  have h : (L0649Lo i).toQ ≤ (L0649Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0649Hhi : ∀ i, ((L0649Cq i).toQ : ℝ) ≤ ((L0649Hi i).toQ : ℝ) := by
  intro i
  have h : (L0649Cq i).toQ ≤ (L0649Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0649Hwlo : ∀ i, ((L0649Cq i).toQ : ℝ) - ((L0649Lo i).toQ : ℝ) ≤ ((L0649Wq i).toQ : ℝ) := by
  intro i
  have h : (L0649Cq i).toQ - (L0649Lo i).toQ ≤ (L0649Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0649Hwhi : ∀ i, ((L0649Hi i).toQ : ℝ) - ((L0649Cq i).toQ : ℝ) ≤ ((L0649Wq i).toQ : ℝ) := by
  intro i
  have h : (L0649Hi i).toQ - (L0649Cq i).toQ ≤ (L0649Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0649Ctx : NLCtx L0649Cert :=
  mkCtx L0649Cert L0649Hlo L0649Hhi L0649Hwlo L0649Hwhi

/-- **The packed terminal accepts `L0649`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0649Term : pCheckTerm L0649W L0649Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0649TermPos : ∀ x ∈ L0649Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0649Ctx) L0649W_le L0649W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0649Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0649Shape pshapes_len)
    L0649Shape hpos hfoldPS L0649Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0649Bank {x : Fin 6 → ℝ} (hx : x ∈ L0649Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0649TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0650 -/

def L0650Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0650Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0650Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0650Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0650Cert : NLICert6 := mkRad2Cert L0650Lo L0650Hi L0650Cq L0650Wq

def L0650W : Fin 6 → PInt := rad2W L0650Cert

theorem L0650W_le : ∀ i, (L0650Cert.wq i).toQ ≤ (L0650W i).toQ := rad2W_le _

theorem L0650W_nonneg : ∀ i, 0 ≤ (L0650Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0650Wq i).toQ := by fin_cases i <;> norm_num [L0650Wq, QR.toQ]
  exact h

theorem L0650Shape : L0650Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0650Hlo : ∀ i, ((L0650Lo i).toQ : ℝ) ≤ ((L0650Cq i).toQ : ℝ) := by
  intro i
  have h : (L0650Lo i).toQ ≤ (L0650Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0650Hhi : ∀ i, ((L0650Cq i).toQ : ℝ) ≤ ((L0650Hi i).toQ : ℝ) := by
  intro i
  have h : (L0650Cq i).toQ ≤ (L0650Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0650Hwlo : ∀ i, ((L0650Cq i).toQ : ℝ) - ((L0650Lo i).toQ : ℝ) ≤ ((L0650Wq i).toQ : ℝ) := by
  intro i
  have h : (L0650Cq i).toQ - (L0650Lo i).toQ ≤ (L0650Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0650Hwhi : ∀ i, ((L0650Hi i).toQ : ℝ) - ((L0650Cq i).toQ : ℝ) ≤ ((L0650Wq i).toQ : ℝ) := by
  intro i
  have h : (L0650Hi i).toQ - (L0650Cq i).toQ ≤ (L0650Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0650Ctx : NLCtx L0650Cert :=
  mkCtx L0650Cert L0650Hlo L0650Hhi L0650Hwlo L0650Hwhi

/-- **The packed terminal accepts `L0650`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0650Term : pCheckTerm L0650W L0650Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0650TermPos : ∀ x ∈ L0650Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0650Ctx) L0650W_le L0650W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0650Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0650Shape pshapes_len)
    L0650Shape hpos hfoldPS L0650Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0650Bank {x : Fin 6 → ℝ} (hx : x ∈ L0650Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0650TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0651 -/

def L0651Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0651Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0651Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0651Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0651Cert : NLICert6 := mkRad2Cert L0651Lo L0651Hi L0651Cq L0651Wq

def L0651W : Fin 6 → PInt := rad2W L0651Cert

theorem L0651W_le : ∀ i, (L0651Cert.wq i).toQ ≤ (L0651W i).toQ := rad2W_le _

theorem L0651W_nonneg : ∀ i, 0 ≤ (L0651Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0651Wq i).toQ := by fin_cases i <;> norm_num [L0651Wq, QR.toQ]
  exact h

theorem L0651Shape : L0651Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0651Hlo : ∀ i, ((L0651Lo i).toQ : ℝ) ≤ ((L0651Cq i).toQ : ℝ) := by
  intro i
  have h : (L0651Lo i).toQ ≤ (L0651Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0651Hhi : ∀ i, ((L0651Cq i).toQ : ℝ) ≤ ((L0651Hi i).toQ : ℝ) := by
  intro i
  have h : (L0651Cq i).toQ ≤ (L0651Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0651Hwlo : ∀ i, ((L0651Cq i).toQ : ℝ) - ((L0651Lo i).toQ : ℝ) ≤ ((L0651Wq i).toQ : ℝ) := by
  intro i
  have h : (L0651Cq i).toQ - (L0651Lo i).toQ ≤ (L0651Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0651Hwhi : ∀ i, ((L0651Hi i).toQ : ℝ) - ((L0651Cq i).toQ : ℝ) ≤ ((L0651Wq i).toQ : ℝ) := by
  intro i
  have h : (L0651Hi i).toQ - (L0651Cq i).toQ ≤ (L0651Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0651Ctx : NLCtx L0651Cert :=
  mkCtx L0651Cert L0651Hlo L0651Hhi L0651Hwlo L0651Hwhi

/-- **The packed terminal accepts `L0651`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0651Term : pCheckTerm L0651W L0651Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0651TermPos : ∀ x ∈ L0651Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0651Ctx) L0651W_le L0651W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0651Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0651Shape pshapes_len)
    L0651Shape hpos hfoldPS L0651Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0651Bank {x : Fin 6 → ℝ} (hx : x ∈ L0651Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0651TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0652 -/

def L0652Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0652Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0652Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0652Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0652Cert : NLICert6 := mkRad2Cert L0652Lo L0652Hi L0652Cq L0652Wq

def L0652W : Fin 6 → PInt := rad2W L0652Cert

theorem L0652W_le : ∀ i, (L0652Cert.wq i).toQ ≤ (L0652W i).toQ := rad2W_le _

theorem L0652W_nonneg : ∀ i, 0 ≤ (L0652Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0652Wq i).toQ := by fin_cases i <;> norm_num [L0652Wq, QR.toQ]
  exact h

theorem L0652Shape : L0652Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0652Hlo : ∀ i, ((L0652Lo i).toQ : ℝ) ≤ ((L0652Cq i).toQ : ℝ) := by
  intro i
  have h : (L0652Lo i).toQ ≤ (L0652Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0652Hhi : ∀ i, ((L0652Cq i).toQ : ℝ) ≤ ((L0652Hi i).toQ : ℝ) := by
  intro i
  have h : (L0652Cq i).toQ ≤ (L0652Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0652Hwlo : ∀ i, ((L0652Cq i).toQ : ℝ) - ((L0652Lo i).toQ : ℝ) ≤ ((L0652Wq i).toQ : ℝ) := by
  intro i
  have h : (L0652Cq i).toQ - (L0652Lo i).toQ ≤ (L0652Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0652Hwhi : ∀ i, ((L0652Hi i).toQ : ℝ) - ((L0652Cq i).toQ : ℝ) ≤ ((L0652Wq i).toQ : ℝ) := by
  intro i
  have h : (L0652Hi i).toQ - (L0652Cq i).toQ ≤ (L0652Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0652Ctx : NLCtx L0652Cert :=
  mkCtx L0652Cert L0652Hlo L0652Hhi L0652Hwlo L0652Hwhi

/-- **The packed terminal accepts `L0652`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0652Term : pCheckTerm L0652W L0652Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0652TermPos : ∀ x ∈ L0652Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0652Ctx) L0652W_le L0652W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0652Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0652Shape pshapes_len)
    L0652Shape hpos hfoldPS L0652Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0652Bank {x : Fin 6 → ℝ} (hx : x ∈ L0652Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0652TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0653 -/

def L0653Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0653Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0653Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0653Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0653Cert : NLICert6 := mkRad2Cert L0653Lo L0653Hi L0653Cq L0653Wq

def L0653W : Fin 6 → PInt := rad2W L0653Cert

theorem L0653W_le : ∀ i, (L0653Cert.wq i).toQ ≤ (L0653W i).toQ := rad2W_le _

theorem L0653W_nonneg : ∀ i, 0 ≤ (L0653Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0653Wq i).toQ := by fin_cases i <;> norm_num [L0653Wq, QR.toQ]
  exact h

theorem L0653Shape : L0653Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0653Hlo : ∀ i, ((L0653Lo i).toQ : ℝ) ≤ ((L0653Cq i).toQ : ℝ) := by
  intro i
  have h : (L0653Lo i).toQ ≤ (L0653Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0653Hhi : ∀ i, ((L0653Cq i).toQ : ℝ) ≤ ((L0653Hi i).toQ : ℝ) := by
  intro i
  have h : (L0653Cq i).toQ ≤ (L0653Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0653Hwlo : ∀ i, ((L0653Cq i).toQ : ℝ) - ((L0653Lo i).toQ : ℝ) ≤ ((L0653Wq i).toQ : ℝ) := by
  intro i
  have h : (L0653Cq i).toQ - (L0653Lo i).toQ ≤ (L0653Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0653Hwhi : ∀ i, ((L0653Hi i).toQ : ℝ) - ((L0653Cq i).toQ : ℝ) ≤ ((L0653Wq i).toQ : ℝ) := by
  intro i
  have h : (L0653Hi i).toQ - (L0653Cq i).toQ ≤ (L0653Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0653Ctx : NLCtx L0653Cert :=
  mkCtx L0653Cert L0653Hlo L0653Hhi L0653Hwlo L0653Hwhi

/-- **The packed terminal accepts `L0653`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0653Term : pCheckTerm L0653W L0653Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0653TermPos : ∀ x ∈ L0653Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0653Ctx) L0653W_le L0653W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0653Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0653Shape pshapes_len)
    L0653Shape hpos hfoldPS L0653Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0653Bank {x : Fin 6 → ℝ} (hx : x ∈ L0653Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0653TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0654 -/

def L0654Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0654Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0654Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0654Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0654Cert : NLICert6 := mkRad2Cert L0654Lo L0654Hi L0654Cq L0654Wq

def L0654W : Fin 6 → PInt := rad2W L0654Cert

theorem L0654W_le : ∀ i, (L0654Cert.wq i).toQ ≤ (L0654W i).toQ := rad2W_le _

theorem L0654W_nonneg : ∀ i, 0 ≤ (L0654Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0654Wq i).toQ := by fin_cases i <;> norm_num [L0654Wq, QR.toQ]
  exact h

theorem L0654Shape : L0654Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0654Hlo : ∀ i, ((L0654Lo i).toQ : ℝ) ≤ ((L0654Cq i).toQ : ℝ) := by
  intro i
  have h : (L0654Lo i).toQ ≤ (L0654Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0654Hhi : ∀ i, ((L0654Cq i).toQ : ℝ) ≤ ((L0654Hi i).toQ : ℝ) := by
  intro i
  have h : (L0654Cq i).toQ ≤ (L0654Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0654Hwlo : ∀ i, ((L0654Cq i).toQ : ℝ) - ((L0654Lo i).toQ : ℝ) ≤ ((L0654Wq i).toQ : ℝ) := by
  intro i
  have h : (L0654Cq i).toQ - (L0654Lo i).toQ ≤ (L0654Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0654Hwhi : ∀ i, ((L0654Hi i).toQ : ℝ) - ((L0654Cq i).toQ : ℝ) ≤ ((L0654Wq i).toQ : ℝ) := by
  intro i
  have h : (L0654Hi i).toQ - (L0654Cq i).toQ ≤ (L0654Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0654Ctx : NLCtx L0654Cert :=
  mkCtx L0654Cert L0654Hlo L0654Hhi L0654Hwlo L0654Hwhi

/-- **The packed terminal accepts `L0654`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0654Term : pCheckTerm L0654W L0654Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0654TermPos : ∀ x ∈ L0654Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0654Ctx) L0654W_le L0654W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0654Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0654Shape pshapes_len)
    L0654Shape hpos hfoldPS L0654Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0654Bank {x : Fin 6 → ℝ} (hx : x ∈ L0654Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0654TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0655 -/

def L0655Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0655Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0655Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0655Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0655Cert : NLICert6 := mkRad2Cert L0655Lo L0655Hi L0655Cq L0655Wq

def L0655W : Fin 6 → PInt := rad2W L0655Cert

theorem L0655W_le : ∀ i, (L0655Cert.wq i).toQ ≤ (L0655W i).toQ := rad2W_le _

theorem L0655W_nonneg : ∀ i, 0 ≤ (L0655Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0655Wq i).toQ := by fin_cases i <;> norm_num [L0655Wq, QR.toQ]
  exact h

theorem L0655Shape : L0655Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0655Hlo : ∀ i, ((L0655Lo i).toQ : ℝ) ≤ ((L0655Cq i).toQ : ℝ) := by
  intro i
  have h : (L0655Lo i).toQ ≤ (L0655Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0655Hhi : ∀ i, ((L0655Cq i).toQ : ℝ) ≤ ((L0655Hi i).toQ : ℝ) := by
  intro i
  have h : (L0655Cq i).toQ ≤ (L0655Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0655Hwlo : ∀ i, ((L0655Cq i).toQ : ℝ) - ((L0655Lo i).toQ : ℝ) ≤ ((L0655Wq i).toQ : ℝ) := by
  intro i
  have h : (L0655Cq i).toQ - (L0655Lo i).toQ ≤ (L0655Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0655Hwhi : ∀ i, ((L0655Hi i).toQ : ℝ) - ((L0655Cq i).toQ : ℝ) ≤ ((L0655Wq i).toQ : ℝ) := by
  intro i
  have h : (L0655Hi i).toQ - (L0655Cq i).toQ ≤ (L0655Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0655Ctx : NLCtx L0655Cert :=
  mkCtx L0655Cert L0655Hlo L0655Hhi L0655Hwlo L0655Hwhi

/-- **The packed terminal accepts `L0655`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0655Term : pCheckTerm L0655W L0655Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0655TermPos : ∀ x ∈ L0655Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0655Ctx) L0655W_le L0655W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0655Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0655Shape pshapes_len)
    L0655Shape hpos hfoldPS L0655Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0655Bank {x : Fin 6 → ℝ} (hx : x ∈ L0655Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0655TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
