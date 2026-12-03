/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_099 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1584 -/

def L1584Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1584Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1584Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1584Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1584Cert : NLICert6 := mkRad2Cert L1584Lo L1584Hi L1584Cq L1584Wq

def L1584W : Fin 6 → PInt := rad2W L1584Cert

theorem L1584W_le : ∀ i, (L1584Cert.wq i).toQ ≤ (L1584W i).toQ := rad2W_le _

theorem L1584W_nonneg : ∀ i, 0 ≤ (L1584Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1584Wq i).toQ := by fin_cases i <;> norm_num [L1584Wq, QR.toQ]
  exact h

theorem L1584Shape : L1584Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1584Hlo : ∀ i, ((L1584Lo i).toQ : ℝ) ≤ ((L1584Cq i).toQ : ℝ) := by
  intro i
  have h : (L1584Lo i).toQ ≤ (L1584Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1584Hhi : ∀ i, ((L1584Cq i).toQ : ℝ) ≤ ((L1584Hi i).toQ : ℝ) := by
  intro i
  have h : (L1584Cq i).toQ ≤ (L1584Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1584Hwlo : ∀ i, ((L1584Cq i).toQ : ℝ) - ((L1584Lo i).toQ : ℝ) ≤ ((L1584Wq i).toQ : ℝ) := by
  intro i
  have h : (L1584Cq i).toQ - (L1584Lo i).toQ ≤ (L1584Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1584Hwhi : ∀ i, ((L1584Hi i).toQ : ℝ) - ((L1584Cq i).toQ : ℝ) ≤ ((L1584Wq i).toQ : ℝ) := by
  intro i
  have h : (L1584Hi i).toQ - (L1584Cq i).toQ ≤ (L1584Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1584Ctx : NLCtx L1584Cert :=
  mkCtx L1584Cert L1584Hlo L1584Hhi L1584Hwlo L1584Hwhi

/-- **The packed terminal accepts `L1584`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1584Term : pCheckTerm L1584W L1584Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1584TermPos : ∀ x ∈ L1584Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1584Ctx) L1584W_le L1584W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1584Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1584Shape pshapes_len)
    L1584Shape hpos hfoldPS L1584Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1584Bank {x : Fin 6 → ℝ} (hx : x ∈ L1584Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1584TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1585 -/

def L1585Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1585Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1585Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1585Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1585Cert : NLICert6 := mkRad2Cert L1585Lo L1585Hi L1585Cq L1585Wq

def L1585W : Fin 6 → PInt := rad2W L1585Cert

theorem L1585W_le : ∀ i, (L1585Cert.wq i).toQ ≤ (L1585W i).toQ := rad2W_le _

theorem L1585W_nonneg : ∀ i, 0 ≤ (L1585Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1585Wq i).toQ := by fin_cases i <;> norm_num [L1585Wq, QR.toQ]
  exact h

theorem L1585Shape : L1585Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1585Hlo : ∀ i, ((L1585Lo i).toQ : ℝ) ≤ ((L1585Cq i).toQ : ℝ) := by
  intro i
  have h : (L1585Lo i).toQ ≤ (L1585Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1585Hhi : ∀ i, ((L1585Cq i).toQ : ℝ) ≤ ((L1585Hi i).toQ : ℝ) := by
  intro i
  have h : (L1585Cq i).toQ ≤ (L1585Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1585Hwlo : ∀ i, ((L1585Cq i).toQ : ℝ) - ((L1585Lo i).toQ : ℝ) ≤ ((L1585Wq i).toQ : ℝ) := by
  intro i
  have h : (L1585Cq i).toQ - (L1585Lo i).toQ ≤ (L1585Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1585Hwhi : ∀ i, ((L1585Hi i).toQ : ℝ) - ((L1585Cq i).toQ : ℝ) ≤ ((L1585Wq i).toQ : ℝ) := by
  intro i
  have h : (L1585Hi i).toQ - (L1585Cq i).toQ ≤ (L1585Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1585Ctx : NLCtx L1585Cert :=
  mkCtx L1585Cert L1585Hlo L1585Hhi L1585Hwlo L1585Hwhi

/-- **The packed terminal accepts `L1585`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1585Term : pCheckTerm L1585W L1585Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1585TermPos : ∀ x ∈ L1585Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1585Ctx) L1585W_le L1585W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1585Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1585Shape pshapes_len)
    L1585Shape hpos hfoldPS L1585Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1585Bank {x : Fin 6 → ℝ} (hx : x ∈ L1585Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1585TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1586 -/

def L1586Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1586Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1586Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1586Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1586Cert : NLICert6 := mkRad2Cert L1586Lo L1586Hi L1586Cq L1586Wq

def L1586W : Fin 6 → PInt := rad2W L1586Cert

theorem L1586W_le : ∀ i, (L1586Cert.wq i).toQ ≤ (L1586W i).toQ := rad2W_le _

theorem L1586W_nonneg : ∀ i, 0 ≤ (L1586Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1586Wq i).toQ := by fin_cases i <;> norm_num [L1586Wq, QR.toQ]
  exact h

theorem L1586Shape : L1586Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1586Hlo : ∀ i, ((L1586Lo i).toQ : ℝ) ≤ ((L1586Cq i).toQ : ℝ) := by
  intro i
  have h : (L1586Lo i).toQ ≤ (L1586Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1586Hhi : ∀ i, ((L1586Cq i).toQ : ℝ) ≤ ((L1586Hi i).toQ : ℝ) := by
  intro i
  have h : (L1586Cq i).toQ ≤ (L1586Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1586Hwlo : ∀ i, ((L1586Cq i).toQ : ℝ) - ((L1586Lo i).toQ : ℝ) ≤ ((L1586Wq i).toQ : ℝ) := by
  intro i
  have h : (L1586Cq i).toQ - (L1586Lo i).toQ ≤ (L1586Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1586Hwhi : ∀ i, ((L1586Hi i).toQ : ℝ) - ((L1586Cq i).toQ : ℝ) ≤ ((L1586Wq i).toQ : ℝ) := by
  intro i
  have h : (L1586Hi i).toQ - (L1586Cq i).toQ ≤ (L1586Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1586Ctx : NLCtx L1586Cert :=
  mkCtx L1586Cert L1586Hlo L1586Hhi L1586Hwlo L1586Hwhi

/-- **The packed terminal accepts `L1586`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1586Term : pCheckTerm L1586W L1586Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1586TermPos : ∀ x ∈ L1586Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1586Ctx) L1586W_le L1586W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1586Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1586Shape pshapes_len)
    L1586Shape hpos hfoldPS L1586Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1586Bank {x : Fin 6 → ℝ} (hx : x ∈ L1586Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1586TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1587 -/

def L1587Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1587Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1587Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1587Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1587Cert : NLICert6 := mkRad2Cert L1587Lo L1587Hi L1587Cq L1587Wq

def L1587W : Fin 6 → PInt := rad2W L1587Cert

theorem L1587W_le : ∀ i, (L1587Cert.wq i).toQ ≤ (L1587W i).toQ := rad2W_le _

theorem L1587W_nonneg : ∀ i, 0 ≤ (L1587Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1587Wq i).toQ := by fin_cases i <;> norm_num [L1587Wq, QR.toQ]
  exact h

theorem L1587Shape : L1587Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1587Hlo : ∀ i, ((L1587Lo i).toQ : ℝ) ≤ ((L1587Cq i).toQ : ℝ) := by
  intro i
  have h : (L1587Lo i).toQ ≤ (L1587Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1587Hhi : ∀ i, ((L1587Cq i).toQ : ℝ) ≤ ((L1587Hi i).toQ : ℝ) := by
  intro i
  have h : (L1587Cq i).toQ ≤ (L1587Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1587Hwlo : ∀ i, ((L1587Cq i).toQ : ℝ) - ((L1587Lo i).toQ : ℝ) ≤ ((L1587Wq i).toQ : ℝ) := by
  intro i
  have h : (L1587Cq i).toQ - (L1587Lo i).toQ ≤ (L1587Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1587Hwhi : ∀ i, ((L1587Hi i).toQ : ℝ) - ((L1587Cq i).toQ : ℝ) ≤ ((L1587Wq i).toQ : ℝ) := by
  intro i
  have h : (L1587Hi i).toQ - (L1587Cq i).toQ ≤ (L1587Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1587Ctx : NLCtx L1587Cert :=
  mkCtx L1587Cert L1587Hlo L1587Hhi L1587Hwlo L1587Hwhi

/-- **The packed terminal accepts `L1587`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1587Term : pCheckTerm L1587W L1587Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1587TermPos : ∀ x ∈ L1587Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1587Ctx) L1587W_le L1587W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1587Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1587Shape pshapes_len)
    L1587Shape hpos hfoldPS L1587Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1587Bank {x : Fin 6 → ℝ} (hx : x ∈ L1587Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1587TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1588 -/

def L1588Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1588Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1588Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1588Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1588Cert : NLICert6 := mkRad2Cert L1588Lo L1588Hi L1588Cq L1588Wq

def L1588W : Fin 6 → PInt := rad2W L1588Cert

theorem L1588W_le : ∀ i, (L1588Cert.wq i).toQ ≤ (L1588W i).toQ := rad2W_le _

theorem L1588W_nonneg : ∀ i, 0 ≤ (L1588Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1588Wq i).toQ := by fin_cases i <;> norm_num [L1588Wq, QR.toQ]
  exact h

theorem L1588Shape : L1588Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1588Hlo : ∀ i, ((L1588Lo i).toQ : ℝ) ≤ ((L1588Cq i).toQ : ℝ) := by
  intro i
  have h : (L1588Lo i).toQ ≤ (L1588Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1588Hhi : ∀ i, ((L1588Cq i).toQ : ℝ) ≤ ((L1588Hi i).toQ : ℝ) := by
  intro i
  have h : (L1588Cq i).toQ ≤ (L1588Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1588Hwlo : ∀ i, ((L1588Cq i).toQ : ℝ) - ((L1588Lo i).toQ : ℝ) ≤ ((L1588Wq i).toQ : ℝ) := by
  intro i
  have h : (L1588Cq i).toQ - (L1588Lo i).toQ ≤ (L1588Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1588Hwhi : ∀ i, ((L1588Hi i).toQ : ℝ) - ((L1588Cq i).toQ : ℝ) ≤ ((L1588Wq i).toQ : ℝ) := by
  intro i
  have h : (L1588Hi i).toQ - (L1588Cq i).toQ ≤ (L1588Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1588Ctx : NLCtx L1588Cert :=
  mkCtx L1588Cert L1588Hlo L1588Hhi L1588Hwlo L1588Hwhi

/-- **The packed terminal accepts `L1588`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1588Term : pCheckTerm L1588W L1588Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1588TermPos : ∀ x ∈ L1588Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1588Ctx) L1588W_le L1588W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1588Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1588Shape pshapes_len)
    L1588Shape hpos hfoldPS L1588Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1588Bank {x : Fin 6 → ℝ} (hx : x ∈ L1588Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1588TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1589 -/

def L1589Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1589Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1589Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1589Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1589Cert : NLICert6 := mkRad2Cert L1589Lo L1589Hi L1589Cq L1589Wq

def L1589W : Fin 6 → PInt := rad2W L1589Cert

theorem L1589W_le : ∀ i, (L1589Cert.wq i).toQ ≤ (L1589W i).toQ := rad2W_le _

theorem L1589W_nonneg : ∀ i, 0 ≤ (L1589Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1589Wq i).toQ := by fin_cases i <;> norm_num [L1589Wq, QR.toQ]
  exact h

theorem L1589Shape : L1589Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1589Hlo : ∀ i, ((L1589Lo i).toQ : ℝ) ≤ ((L1589Cq i).toQ : ℝ) := by
  intro i
  have h : (L1589Lo i).toQ ≤ (L1589Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1589Hhi : ∀ i, ((L1589Cq i).toQ : ℝ) ≤ ((L1589Hi i).toQ : ℝ) := by
  intro i
  have h : (L1589Cq i).toQ ≤ (L1589Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1589Hwlo : ∀ i, ((L1589Cq i).toQ : ℝ) - ((L1589Lo i).toQ : ℝ) ≤ ((L1589Wq i).toQ : ℝ) := by
  intro i
  have h : (L1589Cq i).toQ - (L1589Lo i).toQ ≤ (L1589Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1589Hwhi : ∀ i, ((L1589Hi i).toQ : ℝ) - ((L1589Cq i).toQ : ℝ) ≤ ((L1589Wq i).toQ : ℝ) := by
  intro i
  have h : (L1589Hi i).toQ - (L1589Cq i).toQ ≤ (L1589Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1589Ctx : NLCtx L1589Cert :=
  mkCtx L1589Cert L1589Hlo L1589Hhi L1589Hwlo L1589Hwhi

/-- **The packed terminal accepts `L1589`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1589Term : pCheckTerm L1589W L1589Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1589TermPos : ∀ x ∈ L1589Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1589Ctx) L1589W_le L1589W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1589Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1589Shape pshapes_len)
    L1589Shape hpos hfoldPS L1589Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1589Bank {x : Fin 6 → ℝ} (hx : x ∈ L1589Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1589TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1590 -/

def L1590Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1590Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1590Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1590Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1590Cert : NLICert6 := mkRad2Cert L1590Lo L1590Hi L1590Cq L1590Wq

def L1590W : Fin 6 → PInt := rad2W L1590Cert

theorem L1590W_le : ∀ i, (L1590Cert.wq i).toQ ≤ (L1590W i).toQ := rad2W_le _

theorem L1590W_nonneg : ∀ i, 0 ≤ (L1590Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1590Wq i).toQ := by fin_cases i <;> norm_num [L1590Wq, QR.toQ]
  exact h

theorem L1590Shape : L1590Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1590Hlo : ∀ i, ((L1590Lo i).toQ : ℝ) ≤ ((L1590Cq i).toQ : ℝ) := by
  intro i
  have h : (L1590Lo i).toQ ≤ (L1590Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1590Hhi : ∀ i, ((L1590Cq i).toQ : ℝ) ≤ ((L1590Hi i).toQ : ℝ) := by
  intro i
  have h : (L1590Cq i).toQ ≤ (L1590Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1590Hwlo : ∀ i, ((L1590Cq i).toQ : ℝ) - ((L1590Lo i).toQ : ℝ) ≤ ((L1590Wq i).toQ : ℝ) := by
  intro i
  have h : (L1590Cq i).toQ - (L1590Lo i).toQ ≤ (L1590Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1590Hwhi : ∀ i, ((L1590Hi i).toQ : ℝ) - ((L1590Cq i).toQ : ℝ) ≤ ((L1590Wq i).toQ : ℝ) := by
  intro i
  have h : (L1590Hi i).toQ - (L1590Cq i).toQ ≤ (L1590Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1590Ctx : NLCtx L1590Cert :=
  mkCtx L1590Cert L1590Hlo L1590Hhi L1590Hwlo L1590Hwhi

/-- **The packed terminal accepts `L1590`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1590Term : pCheckTerm L1590W L1590Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1590TermPos : ∀ x ∈ L1590Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1590Ctx) L1590W_le L1590W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1590Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1590Shape pshapes_len)
    L1590Shape hpos hfoldPS L1590Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1590Bank {x : Fin 6 → ℝ} (hx : x ∈ L1590Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1590TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1591 -/

def L1591Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1591Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1591Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1591Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1591Cert : NLICert6 := mkRad2Cert L1591Lo L1591Hi L1591Cq L1591Wq

def L1591W : Fin 6 → PInt := rad2W L1591Cert

theorem L1591W_le : ∀ i, (L1591Cert.wq i).toQ ≤ (L1591W i).toQ := rad2W_le _

theorem L1591W_nonneg : ∀ i, 0 ≤ (L1591Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1591Wq i).toQ := by fin_cases i <;> norm_num [L1591Wq, QR.toQ]
  exact h

theorem L1591Shape : L1591Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1591Hlo : ∀ i, ((L1591Lo i).toQ : ℝ) ≤ ((L1591Cq i).toQ : ℝ) := by
  intro i
  have h : (L1591Lo i).toQ ≤ (L1591Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1591Hhi : ∀ i, ((L1591Cq i).toQ : ℝ) ≤ ((L1591Hi i).toQ : ℝ) := by
  intro i
  have h : (L1591Cq i).toQ ≤ (L1591Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1591Hwlo : ∀ i, ((L1591Cq i).toQ : ℝ) - ((L1591Lo i).toQ : ℝ) ≤ ((L1591Wq i).toQ : ℝ) := by
  intro i
  have h : (L1591Cq i).toQ - (L1591Lo i).toQ ≤ (L1591Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1591Hwhi : ∀ i, ((L1591Hi i).toQ : ℝ) - ((L1591Cq i).toQ : ℝ) ≤ ((L1591Wq i).toQ : ℝ) := by
  intro i
  have h : (L1591Hi i).toQ - (L1591Cq i).toQ ≤ (L1591Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1591Ctx : NLCtx L1591Cert :=
  mkCtx L1591Cert L1591Hlo L1591Hhi L1591Hwlo L1591Hwhi

/-- **The packed terminal accepts `L1591`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1591Term : pCheckTerm L1591W L1591Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1591TermPos : ∀ x ∈ L1591Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1591Ctx) L1591W_le L1591W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1591Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1591Shape pshapes_len)
    L1591Shape hpos hfoldPS L1591Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1591Bank {x : Fin 6 → ℝ} (hx : x ∈ L1591Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1591TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1592 -/

def L1592Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1592Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1592Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1592Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1592Cert : NLICert6 := mkRad2Cert L1592Lo L1592Hi L1592Cq L1592Wq

def L1592W : Fin 6 → PInt := rad2W L1592Cert

theorem L1592W_le : ∀ i, (L1592Cert.wq i).toQ ≤ (L1592W i).toQ := rad2W_le _

theorem L1592W_nonneg : ∀ i, 0 ≤ (L1592Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1592Wq i).toQ := by fin_cases i <;> norm_num [L1592Wq, QR.toQ]
  exact h

theorem L1592Shape : L1592Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1592Hlo : ∀ i, ((L1592Lo i).toQ : ℝ) ≤ ((L1592Cq i).toQ : ℝ) := by
  intro i
  have h : (L1592Lo i).toQ ≤ (L1592Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1592Hhi : ∀ i, ((L1592Cq i).toQ : ℝ) ≤ ((L1592Hi i).toQ : ℝ) := by
  intro i
  have h : (L1592Cq i).toQ ≤ (L1592Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1592Hwlo : ∀ i, ((L1592Cq i).toQ : ℝ) - ((L1592Lo i).toQ : ℝ) ≤ ((L1592Wq i).toQ : ℝ) := by
  intro i
  have h : (L1592Cq i).toQ - (L1592Lo i).toQ ≤ (L1592Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1592Hwhi : ∀ i, ((L1592Hi i).toQ : ℝ) - ((L1592Cq i).toQ : ℝ) ≤ ((L1592Wq i).toQ : ℝ) := by
  intro i
  have h : (L1592Hi i).toQ - (L1592Cq i).toQ ≤ (L1592Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1592Ctx : NLCtx L1592Cert :=
  mkCtx L1592Cert L1592Hlo L1592Hhi L1592Hwlo L1592Hwhi

/-- **The packed terminal accepts `L1592`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1592Term : pCheckTerm L1592W L1592Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1592TermPos : ∀ x ∈ L1592Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1592Ctx) L1592W_le L1592W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1592Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1592Shape pshapes_len)
    L1592Shape hpos hfoldPS L1592Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1592Bank {x : Fin 6 → ℝ} (hx : x ∈ L1592Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1592TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1593 -/

def L1593Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1593Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1593Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1593Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1593Cert : NLICert6 := mkRad2Cert L1593Lo L1593Hi L1593Cq L1593Wq

def L1593W : Fin 6 → PInt := rad2W L1593Cert

theorem L1593W_le : ∀ i, (L1593Cert.wq i).toQ ≤ (L1593W i).toQ := rad2W_le _

theorem L1593W_nonneg : ∀ i, 0 ≤ (L1593Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1593Wq i).toQ := by fin_cases i <;> norm_num [L1593Wq, QR.toQ]
  exact h

theorem L1593Shape : L1593Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1593Hlo : ∀ i, ((L1593Lo i).toQ : ℝ) ≤ ((L1593Cq i).toQ : ℝ) := by
  intro i
  have h : (L1593Lo i).toQ ≤ (L1593Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1593Hhi : ∀ i, ((L1593Cq i).toQ : ℝ) ≤ ((L1593Hi i).toQ : ℝ) := by
  intro i
  have h : (L1593Cq i).toQ ≤ (L1593Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1593Hwlo : ∀ i, ((L1593Cq i).toQ : ℝ) - ((L1593Lo i).toQ : ℝ) ≤ ((L1593Wq i).toQ : ℝ) := by
  intro i
  have h : (L1593Cq i).toQ - (L1593Lo i).toQ ≤ (L1593Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1593Hwhi : ∀ i, ((L1593Hi i).toQ : ℝ) - ((L1593Cq i).toQ : ℝ) ≤ ((L1593Wq i).toQ : ℝ) := by
  intro i
  have h : (L1593Hi i).toQ - (L1593Cq i).toQ ≤ (L1593Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1593Ctx : NLCtx L1593Cert :=
  mkCtx L1593Cert L1593Hlo L1593Hhi L1593Hwlo L1593Hwhi

/-- **The packed terminal accepts `L1593`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1593Term : pCheckTerm L1593W L1593Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1593TermPos : ∀ x ∈ L1593Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1593Ctx) L1593W_le L1593W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1593Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1593Shape pshapes_len)
    L1593Shape hpos hfoldPS L1593Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1593Bank {x : Fin 6 → ℝ} (hx : x ∈ L1593Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1593TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1594 -/

def L1594Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1594Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1594Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1594Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1594Cert : NLICert6 := mkRad2Cert L1594Lo L1594Hi L1594Cq L1594Wq

def L1594W : Fin 6 → PInt := rad2W L1594Cert

theorem L1594W_le : ∀ i, (L1594Cert.wq i).toQ ≤ (L1594W i).toQ := rad2W_le _

theorem L1594W_nonneg : ∀ i, 0 ≤ (L1594Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1594Wq i).toQ := by fin_cases i <;> norm_num [L1594Wq, QR.toQ]
  exact h

theorem L1594Shape : L1594Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1594Hlo : ∀ i, ((L1594Lo i).toQ : ℝ) ≤ ((L1594Cq i).toQ : ℝ) := by
  intro i
  have h : (L1594Lo i).toQ ≤ (L1594Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1594Hhi : ∀ i, ((L1594Cq i).toQ : ℝ) ≤ ((L1594Hi i).toQ : ℝ) := by
  intro i
  have h : (L1594Cq i).toQ ≤ (L1594Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1594Hwlo : ∀ i, ((L1594Cq i).toQ : ℝ) - ((L1594Lo i).toQ : ℝ) ≤ ((L1594Wq i).toQ : ℝ) := by
  intro i
  have h : (L1594Cq i).toQ - (L1594Lo i).toQ ≤ (L1594Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1594Hwhi : ∀ i, ((L1594Hi i).toQ : ℝ) - ((L1594Cq i).toQ : ℝ) ≤ ((L1594Wq i).toQ : ℝ) := by
  intro i
  have h : (L1594Hi i).toQ - (L1594Cq i).toQ ≤ (L1594Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1594Ctx : NLCtx L1594Cert :=
  mkCtx L1594Cert L1594Hlo L1594Hhi L1594Hwlo L1594Hwhi

/-- **The packed terminal accepts `L1594`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1594Term : pCheckTerm L1594W L1594Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1594TermPos : ∀ x ∈ L1594Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1594Ctx) L1594W_le L1594W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1594Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1594Shape pshapes_len)
    L1594Shape hpos hfoldPS L1594Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1594Bank {x : Fin 6 → ℝ} (hx : x ∈ L1594Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1594TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1595 -/

def L1595Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1595Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1595Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1595Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1595Cert : NLICert6 := mkRad2Cert L1595Lo L1595Hi L1595Cq L1595Wq

def L1595W : Fin 6 → PInt := rad2W L1595Cert

theorem L1595W_le : ∀ i, (L1595Cert.wq i).toQ ≤ (L1595W i).toQ := rad2W_le _

theorem L1595W_nonneg : ∀ i, 0 ≤ (L1595Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1595Wq i).toQ := by fin_cases i <;> norm_num [L1595Wq, QR.toQ]
  exact h

theorem L1595Shape : L1595Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1595Hlo : ∀ i, ((L1595Lo i).toQ : ℝ) ≤ ((L1595Cq i).toQ : ℝ) := by
  intro i
  have h : (L1595Lo i).toQ ≤ (L1595Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1595Hhi : ∀ i, ((L1595Cq i).toQ : ℝ) ≤ ((L1595Hi i).toQ : ℝ) := by
  intro i
  have h : (L1595Cq i).toQ ≤ (L1595Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1595Hwlo : ∀ i, ((L1595Cq i).toQ : ℝ) - ((L1595Lo i).toQ : ℝ) ≤ ((L1595Wq i).toQ : ℝ) := by
  intro i
  have h : (L1595Cq i).toQ - (L1595Lo i).toQ ≤ (L1595Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1595Hwhi : ∀ i, ((L1595Hi i).toQ : ℝ) - ((L1595Cq i).toQ : ℝ) ≤ ((L1595Wq i).toQ : ℝ) := by
  intro i
  have h : (L1595Hi i).toQ - (L1595Cq i).toQ ≤ (L1595Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1595Ctx : NLCtx L1595Cert :=
  mkCtx L1595Cert L1595Hlo L1595Hhi L1595Hwlo L1595Hwhi

/-- **The packed terminal accepts `L1595`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1595Term : pCheckTerm L1595W L1595Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1595TermPos : ∀ x ∈ L1595Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1595Ctx) L1595W_le L1595W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1595Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1595Shape pshapes_len)
    L1595Shape hpos hfoldPS L1595Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1595Bank {x : Fin 6 → ℝ} (hx : x ∈ L1595Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1595TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1596 -/

def L1596Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1596Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1596Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1596Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1596Cert : NLICert6 := mkRad2Cert L1596Lo L1596Hi L1596Cq L1596Wq

def L1596W : Fin 6 → PInt := rad2W L1596Cert

theorem L1596W_le : ∀ i, (L1596Cert.wq i).toQ ≤ (L1596W i).toQ := rad2W_le _

theorem L1596W_nonneg : ∀ i, 0 ≤ (L1596Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1596Wq i).toQ := by fin_cases i <;> norm_num [L1596Wq, QR.toQ]
  exact h

theorem L1596Shape : L1596Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1596Hlo : ∀ i, ((L1596Lo i).toQ : ℝ) ≤ ((L1596Cq i).toQ : ℝ) := by
  intro i
  have h : (L1596Lo i).toQ ≤ (L1596Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1596Hhi : ∀ i, ((L1596Cq i).toQ : ℝ) ≤ ((L1596Hi i).toQ : ℝ) := by
  intro i
  have h : (L1596Cq i).toQ ≤ (L1596Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1596Hwlo : ∀ i, ((L1596Cq i).toQ : ℝ) - ((L1596Lo i).toQ : ℝ) ≤ ((L1596Wq i).toQ : ℝ) := by
  intro i
  have h : (L1596Cq i).toQ - (L1596Lo i).toQ ≤ (L1596Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1596Hwhi : ∀ i, ((L1596Hi i).toQ : ℝ) - ((L1596Cq i).toQ : ℝ) ≤ ((L1596Wq i).toQ : ℝ) := by
  intro i
  have h : (L1596Hi i).toQ - (L1596Cq i).toQ ≤ (L1596Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1596Ctx : NLCtx L1596Cert :=
  mkCtx L1596Cert L1596Hlo L1596Hhi L1596Hwlo L1596Hwhi

/-- **The packed terminal accepts `L1596`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1596Term : pCheckTerm L1596W L1596Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1596TermPos : ∀ x ∈ L1596Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1596Ctx) L1596W_le L1596W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1596Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1596Shape pshapes_len)
    L1596Shape hpos hfoldPS L1596Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1596Bank {x : Fin 6 → ℝ} (hx : x ∈ L1596Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1596TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1597 -/

def L1597Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1597Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1597Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1597Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1597Cert : NLICert6 := mkRad2Cert L1597Lo L1597Hi L1597Cq L1597Wq

def L1597W : Fin 6 → PInt := rad2W L1597Cert

theorem L1597W_le : ∀ i, (L1597Cert.wq i).toQ ≤ (L1597W i).toQ := rad2W_le _

theorem L1597W_nonneg : ∀ i, 0 ≤ (L1597Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1597Wq i).toQ := by fin_cases i <;> norm_num [L1597Wq, QR.toQ]
  exact h

theorem L1597Shape : L1597Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1597Hlo : ∀ i, ((L1597Lo i).toQ : ℝ) ≤ ((L1597Cq i).toQ : ℝ) := by
  intro i
  have h : (L1597Lo i).toQ ≤ (L1597Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1597Hhi : ∀ i, ((L1597Cq i).toQ : ℝ) ≤ ((L1597Hi i).toQ : ℝ) := by
  intro i
  have h : (L1597Cq i).toQ ≤ (L1597Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1597Hwlo : ∀ i, ((L1597Cq i).toQ : ℝ) - ((L1597Lo i).toQ : ℝ) ≤ ((L1597Wq i).toQ : ℝ) := by
  intro i
  have h : (L1597Cq i).toQ - (L1597Lo i).toQ ≤ (L1597Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1597Hwhi : ∀ i, ((L1597Hi i).toQ : ℝ) - ((L1597Cq i).toQ : ℝ) ≤ ((L1597Wq i).toQ : ℝ) := by
  intro i
  have h : (L1597Hi i).toQ - (L1597Cq i).toQ ≤ (L1597Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1597Ctx : NLCtx L1597Cert :=
  mkCtx L1597Cert L1597Hlo L1597Hhi L1597Hwlo L1597Hwhi

/-- **The packed terminal accepts `L1597`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1597Term : pCheckTerm L1597W L1597Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1597TermPos : ∀ x ∈ L1597Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1597Ctx) L1597W_le L1597W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1597Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1597Shape pshapes_len)
    L1597Shape hpos hfoldPS L1597Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1597Bank {x : Fin 6 → ℝ} (hx : x ∈ L1597Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1597TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1598 -/

def L1598Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1598Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1598Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1598Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1598Cert : NLICert6 := mkRad2Cert L1598Lo L1598Hi L1598Cq L1598Wq

def L1598W : Fin 6 → PInt := rad2W L1598Cert

theorem L1598W_le : ∀ i, (L1598Cert.wq i).toQ ≤ (L1598W i).toQ := rad2W_le _

theorem L1598W_nonneg : ∀ i, 0 ≤ (L1598Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1598Wq i).toQ := by fin_cases i <;> norm_num [L1598Wq, QR.toQ]
  exact h

theorem L1598Shape : L1598Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1598Hlo : ∀ i, ((L1598Lo i).toQ : ℝ) ≤ ((L1598Cq i).toQ : ℝ) := by
  intro i
  have h : (L1598Lo i).toQ ≤ (L1598Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1598Hhi : ∀ i, ((L1598Cq i).toQ : ℝ) ≤ ((L1598Hi i).toQ : ℝ) := by
  intro i
  have h : (L1598Cq i).toQ ≤ (L1598Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1598Hwlo : ∀ i, ((L1598Cq i).toQ : ℝ) - ((L1598Lo i).toQ : ℝ) ≤ ((L1598Wq i).toQ : ℝ) := by
  intro i
  have h : (L1598Cq i).toQ - (L1598Lo i).toQ ≤ (L1598Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1598Hwhi : ∀ i, ((L1598Hi i).toQ : ℝ) - ((L1598Cq i).toQ : ℝ) ≤ ((L1598Wq i).toQ : ℝ) := by
  intro i
  have h : (L1598Hi i).toQ - (L1598Cq i).toQ ≤ (L1598Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1598Ctx : NLCtx L1598Cert :=
  mkCtx L1598Cert L1598Hlo L1598Hhi L1598Hwlo L1598Hwhi

/-- **The packed terminal accepts `L1598`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1598Term : pCheckTerm L1598W L1598Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1598TermPos : ∀ x ∈ L1598Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1598Ctx) L1598W_le L1598W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1598Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1598Shape pshapes_len)
    L1598Shape hpos hfoldPS L1598Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1598Bank {x : Fin 6 → ℝ} (hx : x ∈ L1598Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1598TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1599 -/

def L1599Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1599Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1599Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1599Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1599Cert : NLICert6 := mkRad2Cert L1599Lo L1599Hi L1599Cq L1599Wq

def L1599W : Fin 6 → PInt := rad2W L1599Cert

theorem L1599W_le : ∀ i, (L1599Cert.wq i).toQ ≤ (L1599W i).toQ := rad2W_le _

theorem L1599W_nonneg : ∀ i, 0 ≤ (L1599Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1599Wq i).toQ := by fin_cases i <;> norm_num [L1599Wq, QR.toQ]
  exact h

theorem L1599Shape : L1599Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1599Hlo : ∀ i, ((L1599Lo i).toQ : ℝ) ≤ ((L1599Cq i).toQ : ℝ) := by
  intro i
  have h : (L1599Lo i).toQ ≤ (L1599Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1599Hhi : ∀ i, ((L1599Cq i).toQ : ℝ) ≤ ((L1599Hi i).toQ : ℝ) := by
  intro i
  have h : (L1599Cq i).toQ ≤ (L1599Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1599Hwlo : ∀ i, ((L1599Cq i).toQ : ℝ) - ((L1599Lo i).toQ : ℝ) ≤ ((L1599Wq i).toQ : ℝ) := by
  intro i
  have h : (L1599Cq i).toQ - (L1599Lo i).toQ ≤ (L1599Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1599Hwhi : ∀ i, ((L1599Hi i).toQ : ℝ) - ((L1599Cq i).toQ : ℝ) ≤ ((L1599Wq i).toQ : ℝ) := by
  intro i
  have h : (L1599Hi i).toQ - (L1599Cq i).toQ ≤ (L1599Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1599Ctx : NLCtx L1599Cert :=
  mkCtx L1599Cert L1599Hlo L1599Hhi L1599Hwlo L1599Hwhi

/-- **The packed terminal accepts `L1599`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1599Term : pCheckTerm L1599W L1599Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1599TermPos : ∀ x ∈ L1599Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1599Ctx) L1599W_le L1599W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1599Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1599Shape pshapes_len)
    L1599Shape hpos hfoldPS L1599Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1599Bank {x : Fin 6 → ℝ} (hx : x ∈ L1599Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1599TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
