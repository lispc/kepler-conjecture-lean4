/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_197 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3152 -/

def L3152Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3152Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3152Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3152Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3152Cert : NLICert6 := mkRad2Cert L3152Lo L3152Hi L3152Cq L3152Wq

def L3152W : Fin 6 → PInt := rad2W L3152Cert

theorem L3152W_le : ∀ i, (L3152Cert.wq i).toQ ≤ (L3152W i).toQ := rad2W_le _

theorem L3152W_nonneg : ∀ i, 0 ≤ (L3152Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3152Wq i).toQ := by fin_cases i <;> norm_num [L3152Wq, QR.toQ]
  exact h

theorem L3152Shape : L3152Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3152Hlo : ∀ i, ((L3152Lo i).toQ : ℝ) ≤ ((L3152Cq i).toQ : ℝ) := by
  intro i
  have h : (L3152Lo i).toQ ≤ (L3152Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3152Hhi : ∀ i, ((L3152Cq i).toQ : ℝ) ≤ ((L3152Hi i).toQ : ℝ) := by
  intro i
  have h : (L3152Cq i).toQ ≤ (L3152Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3152Hwlo : ∀ i, ((L3152Cq i).toQ : ℝ) - ((L3152Lo i).toQ : ℝ) ≤ ((L3152Wq i).toQ : ℝ) := by
  intro i
  have h : (L3152Cq i).toQ - (L3152Lo i).toQ ≤ (L3152Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3152Hwhi : ∀ i, ((L3152Hi i).toQ : ℝ) - ((L3152Cq i).toQ : ℝ) ≤ ((L3152Wq i).toQ : ℝ) := by
  intro i
  have h : (L3152Hi i).toQ - (L3152Cq i).toQ ≤ (L3152Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3152Ctx : NLCtx L3152Cert :=
  mkCtx L3152Cert L3152Hlo L3152Hhi L3152Hwlo L3152Hwhi

/-- **The packed terminal accepts `L3152`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3152Term : pCheckTerm L3152W L3152Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3152TermPos : ∀ x ∈ L3152Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3152Ctx) L3152W_le L3152W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3152Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3152Shape pshapes_len)
    L3152Shape hpos hfoldPS L3152Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3152Bank {x : Fin 6 → ℝ} (hx : x ∈ L3152Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3152TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3153 -/

def L3153Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3153Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3153Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3153Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3153Cert : NLICert6 := mkRad2Cert L3153Lo L3153Hi L3153Cq L3153Wq

def L3153W : Fin 6 → PInt := rad2W L3153Cert

theorem L3153W_le : ∀ i, (L3153Cert.wq i).toQ ≤ (L3153W i).toQ := rad2W_le _

theorem L3153W_nonneg : ∀ i, 0 ≤ (L3153Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3153Wq i).toQ := by fin_cases i <;> norm_num [L3153Wq, QR.toQ]
  exact h

theorem L3153Shape : L3153Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3153Hlo : ∀ i, ((L3153Lo i).toQ : ℝ) ≤ ((L3153Cq i).toQ : ℝ) := by
  intro i
  have h : (L3153Lo i).toQ ≤ (L3153Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3153Hhi : ∀ i, ((L3153Cq i).toQ : ℝ) ≤ ((L3153Hi i).toQ : ℝ) := by
  intro i
  have h : (L3153Cq i).toQ ≤ (L3153Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3153Hwlo : ∀ i, ((L3153Cq i).toQ : ℝ) - ((L3153Lo i).toQ : ℝ) ≤ ((L3153Wq i).toQ : ℝ) := by
  intro i
  have h : (L3153Cq i).toQ - (L3153Lo i).toQ ≤ (L3153Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3153Hwhi : ∀ i, ((L3153Hi i).toQ : ℝ) - ((L3153Cq i).toQ : ℝ) ≤ ((L3153Wq i).toQ : ℝ) := by
  intro i
  have h : (L3153Hi i).toQ - (L3153Cq i).toQ ≤ (L3153Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3153Ctx : NLCtx L3153Cert :=
  mkCtx L3153Cert L3153Hlo L3153Hhi L3153Hwlo L3153Hwhi

/-- **The packed terminal accepts `L3153`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3153Term : pCheckTerm L3153W L3153Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3153TermPos : ∀ x ∈ L3153Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3153Ctx) L3153W_le L3153W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3153Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3153Shape pshapes_len)
    L3153Shape hpos hfoldPS L3153Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3153Bank {x : Fin 6 → ℝ} (hx : x ∈ L3153Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3153TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3154 -/

def L3154Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3154Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3154Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3154Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3154Cert : NLICert6 := mkRad2Cert L3154Lo L3154Hi L3154Cq L3154Wq

def L3154W : Fin 6 → PInt := rad2W L3154Cert

theorem L3154W_le : ∀ i, (L3154Cert.wq i).toQ ≤ (L3154W i).toQ := rad2W_le _

theorem L3154W_nonneg : ∀ i, 0 ≤ (L3154Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3154Wq i).toQ := by fin_cases i <;> norm_num [L3154Wq, QR.toQ]
  exact h

theorem L3154Shape : L3154Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3154Hlo : ∀ i, ((L3154Lo i).toQ : ℝ) ≤ ((L3154Cq i).toQ : ℝ) := by
  intro i
  have h : (L3154Lo i).toQ ≤ (L3154Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3154Hhi : ∀ i, ((L3154Cq i).toQ : ℝ) ≤ ((L3154Hi i).toQ : ℝ) := by
  intro i
  have h : (L3154Cq i).toQ ≤ (L3154Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3154Hwlo : ∀ i, ((L3154Cq i).toQ : ℝ) - ((L3154Lo i).toQ : ℝ) ≤ ((L3154Wq i).toQ : ℝ) := by
  intro i
  have h : (L3154Cq i).toQ - (L3154Lo i).toQ ≤ (L3154Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3154Hwhi : ∀ i, ((L3154Hi i).toQ : ℝ) - ((L3154Cq i).toQ : ℝ) ≤ ((L3154Wq i).toQ : ℝ) := by
  intro i
  have h : (L3154Hi i).toQ - (L3154Cq i).toQ ≤ (L3154Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3154Ctx : NLCtx L3154Cert :=
  mkCtx L3154Cert L3154Hlo L3154Hhi L3154Hwlo L3154Hwhi

/-- **The packed terminal accepts `L3154`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3154Term : pCheckTerm L3154W L3154Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3154TermPos : ∀ x ∈ L3154Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3154Ctx) L3154W_le L3154W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3154Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3154Shape pshapes_len)
    L3154Shape hpos hfoldPS L3154Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3154Bank {x : Fin 6 → ℝ} (hx : x ∈ L3154Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3154TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3155 -/

def L3155Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3155Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3155Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3155Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3155Cert : NLICert6 := mkRad2Cert L3155Lo L3155Hi L3155Cq L3155Wq

def L3155W : Fin 6 → PInt := rad2W L3155Cert

theorem L3155W_le : ∀ i, (L3155Cert.wq i).toQ ≤ (L3155W i).toQ := rad2W_le _

theorem L3155W_nonneg : ∀ i, 0 ≤ (L3155Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3155Wq i).toQ := by fin_cases i <;> norm_num [L3155Wq, QR.toQ]
  exact h

theorem L3155Shape : L3155Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3155Hlo : ∀ i, ((L3155Lo i).toQ : ℝ) ≤ ((L3155Cq i).toQ : ℝ) := by
  intro i
  have h : (L3155Lo i).toQ ≤ (L3155Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3155Hhi : ∀ i, ((L3155Cq i).toQ : ℝ) ≤ ((L3155Hi i).toQ : ℝ) := by
  intro i
  have h : (L3155Cq i).toQ ≤ (L3155Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3155Hwlo : ∀ i, ((L3155Cq i).toQ : ℝ) - ((L3155Lo i).toQ : ℝ) ≤ ((L3155Wq i).toQ : ℝ) := by
  intro i
  have h : (L3155Cq i).toQ - (L3155Lo i).toQ ≤ (L3155Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3155Hwhi : ∀ i, ((L3155Hi i).toQ : ℝ) - ((L3155Cq i).toQ : ℝ) ≤ ((L3155Wq i).toQ : ℝ) := by
  intro i
  have h : (L3155Hi i).toQ - (L3155Cq i).toQ ≤ (L3155Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3155Ctx : NLCtx L3155Cert :=
  mkCtx L3155Cert L3155Hlo L3155Hhi L3155Hwlo L3155Hwhi

/-- **The packed terminal accepts `L3155`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3155Term : pCheckTerm L3155W L3155Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3155TermPos : ∀ x ∈ L3155Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3155Ctx) L3155W_le L3155W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3155Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3155Shape pshapes_len)
    L3155Shape hpos hfoldPS L3155Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3155Bank {x : Fin 6 → ℝ} (hx : x ∈ L3155Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3155TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3156 -/

def L3156Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3156Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3156Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3156Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3156Cert : NLICert6 := mkRad2Cert L3156Lo L3156Hi L3156Cq L3156Wq

def L3156W : Fin 6 → PInt := rad2W L3156Cert

theorem L3156W_le : ∀ i, (L3156Cert.wq i).toQ ≤ (L3156W i).toQ := rad2W_le _

theorem L3156W_nonneg : ∀ i, 0 ≤ (L3156Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3156Wq i).toQ := by fin_cases i <;> norm_num [L3156Wq, QR.toQ]
  exact h

theorem L3156Shape : L3156Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3156Hlo : ∀ i, ((L3156Lo i).toQ : ℝ) ≤ ((L3156Cq i).toQ : ℝ) := by
  intro i
  have h : (L3156Lo i).toQ ≤ (L3156Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3156Hhi : ∀ i, ((L3156Cq i).toQ : ℝ) ≤ ((L3156Hi i).toQ : ℝ) := by
  intro i
  have h : (L3156Cq i).toQ ≤ (L3156Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3156Hwlo : ∀ i, ((L3156Cq i).toQ : ℝ) - ((L3156Lo i).toQ : ℝ) ≤ ((L3156Wq i).toQ : ℝ) := by
  intro i
  have h : (L3156Cq i).toQ - (L3156Lo i).toQ ≤ (L3156Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3156Hwhi : ∀ i, ((L3156Hi i).toQ : ℝ) - ((L3156Cq i).toQ : ℝ) ≤ ((L3156Wq i).toQ : ℝ) := by
  intro i
  have h : (L3156Hi i).toQ - (L3156Cq i).toQ ≤ (L3156Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3156Ctx : NLCtx L3156Cert :=
  mkCtx L3156Cert L3156Hlo L3156Hhi L3156Hwlo L3156Hwhi

/-- **The packed terminal accepts `L3156`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3156Term : pCheckTerm L3156W L3156Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3156TermPos : ∀ x ∈ L3156Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3156Ctx) L3156W_le L3156W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3156Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3156Shape pshapes_len)
    L3156Shape hpos hfoldPS L3156Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3156Bank {x : Fin 6 → ℝ} (hx : x ∈ L3156Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3156TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3157 -/

def L3157Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3157Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L3157Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3157Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3157Cert : NLICert6 := mkRad2Cert L3157Lo L3157Hi L3157Cq L3157Wq

def L3157W : Fin 6 → PInt := rad2W L3157Cert

theorem L3157W_le : ∀ i, (L3157Cert.wq i).toQ ≤ (L3157W i).toQ := rad2W_le _

theorem L3157W_nonneg : ∀ i, 0 ≤ (L3157Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3157Wq i).toQ := by fin_cases i <;> norm_num [L3157Wq, QR.toQ]
  exact h

theorem L3157Shape : L3157Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3157Hlo : ∀ i, ((L3157Lo i).toQ : ℝ) ≤ ((L3157Cq i).toQ : ℝ) := by
  intro i
  have h : (L3157Lo i).toQ ≤ (L3157Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3157Hhi : ∀ i, ((L3157Cq i).toQ : ℝ) ≤ ((L3157Hi i).toQ : ℝ) := by
  intro i
  have h : (L3157Cq i).toQ ≤ (L3157Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3157Hwlo : ∀ i, ((L3157Cq i).toQ : ℝ) - ((L3157Lo i).toQ : ℝ) ≤ ((L3157Wq i).toQ : ℝ) := by
  intro i
  have h : (L3157Cq i).toQ - (L3157Lo i).toQ ≤ (L3157Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3157Hwhi : ∀ i, ((L3157Hi i).toQ : ℝ) - ((L3157Cq i).toQ : ℝ) ≤ ((L3157Wq i).toQ : ℝ) := by
  intro i
  have h : (L3157Hi i).toQ - (L3157Cq i).toQ ≤ (L3157Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3157Ctx : NLCtx L3157Cert :=
  mkCtx L3157Cert L3157Hlo L3157Hhi L3157Hwlo L3157Hwhi

/-- **The packed terminal accepts `L3157`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3157Term : pCheckTerm L3157W L3157Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3157TermPos : ∀ x ∈ L3157Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3157Ctx) L3157W_le L3157W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3157Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3157Shape pshapes_len)
    L3157Shape hpos hfoldPS L3157Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3157Bank {x : Fin 6 → ℝ} (hx : x ∈ L3157Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3157TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3158 -/

def L3158Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3158Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3158Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L3158Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3158Cert : NLICert6 := mkRad2Cert L3158Lo L3158Hi L3158Cq L3158Wq

def L3158W : Fin 6 → PInt := rad2W L3158Cert

theorem L3158W_le : ∀ i, (L3158Cert.wq i).toQ ≤ (L3158W i).toQ := rad2W_le _

theorem L3158W_nonneg : ∀ i, 0 ≤ (L3158Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3158Wq i).toQ := by fin_cases i <;> norm_num [L3158Wq, QR.toQ]
  exact h

theorem L3158Shape : L3158Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3158Hlo : ∀ i, ((L3158Lo i).toQ : ℝ) ≤ ((L3158Cq i).toQ : ℝ) := by
  intro i
  have h : (L3158Lo i).toQ ≤ (L3158Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3158Hhi : ∀ i, ((L3158Cq i).toQ : ℝ) ≤ ((L3158Hi i).toQ : ℝ) := by
  intro i
  have h : (L3158Cq i).toQ ≤ (L3158Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3158Hwlo : ∀ i, ((L3158Cq i).toQ : ℝ) - ((L3158Lo i).toQ : ℝ) ≤ ((L3158Wq i).toQ : ℝ) := by
  intro i
  have h : (L3158Cq i).toQ - (L3158Lo i).toQ ≤ (L3158Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3158Hwhi : ∀ i, ((L3158Hi i).toQ : ℝ) - ((L3158Cq i).toQ : ℝ) ≤ ((L3158Wq i).toQ : ℝ) := by
  intro i
  have h : (L3158Hi i).toQ - (L3158Cq i).toQ ≤ (L3158Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3158Ctx : NLCtx L3158Cert :=
  mkCtx L3158Cert L3158Hlo L3158Hhi L3158Hwlo L3158Hwhi

/-- **The packed terminal accepts `L3158`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3158Term : pCheckTerm L3158W L3158Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3158TermPos : ∀ x ∈ L3158Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3158Ctx) L3158W_le L3158W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3158Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3158Shape pshapes_len)
    L3158Shape hpos hfoldPS L3158Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3158Bank {x : Fin 6 → ℝ} (hx : x ∈ L3158Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3158TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3159 -/

def L3159Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3159Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L3159Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3159Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3159Cert : NLICert6 := mkRad2Cert L3159Lo L3159Hi L3159Cq L3159Wq

def L3159W : Fin 6 → PInt := rad2W L3159Cert

theorem L3159W_le : ∀ i, (L3159Cert.wq i).toQ ≤ (L3159W i).toQ := rad2W_le _

theorem L3159W_nonneg : ∀ i, 0 ≤ (L3159Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3159Wq i).toQ := by fin_cases i <;> norm_num [L3159Wq, QR.toQ]
  exact h

theorem L3159Shape : L3159Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3159Hlo : ∀ i, ((L3159Lo i).toQ : ℝ) ≤ ((L3159Cq i).toQ : ℝ) := by
  intro i
  have h : (L3159Lo i).toQ ≤ (L3159Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3159Hhi : ∀ i, ((L3159Cq i).toQ : ℝ) ≤ ((L3159Hi i).toQ : ℝ) := by
  intro i
  have h : (L3159Cq i).toQ ≤ (L3159Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3159Hwlo : ∀ i, ((L3159Cq i).toQ : ℝ) - ((L3159Lo i).toQ : ℝ) ≤ ((L3159Wq i).toQ : ℝ) := by
  intro i
  have h : (L3159Cq i).toQ - (L3159Lo i).toQ ≤ (L3159Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3159Hwhi : ∀ i, ((L3159Hi i).toQ : ℝ) - ((L3159Cq i).toQ : ℝ) ≤ ((L3159Wq i).toQ : ℝ) := by
  intro i
  have h : (L3159Hi i).toQ - (L3159Cq i).toQ ≤ (L3159Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3159Ctx : NLCtx L3159Cert :=
  mkCtx L3159Cert L3159Hlo L3159Hhi L3159Hwlo L3159Hwhi

/-- **The packed terminal accepts `L3159`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3159Term : pCheckTerm L3159W L3159Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3159TermPos : ∀ x ∈ L3159Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3159Ctx) L3159W_le L3159W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3159Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3159Shape pshapes_len)
    L3159Shape hpos hfoldPS L3159Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3159Bank {x : Fin 6 → ℝ} (hx : x ∈ L3159Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3159TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3160 -/

def L3160Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L3160Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3160Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L3160Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3160Cert : NLICert6 := mkRad2Cert L3160Lo L3160Hi L3160Cq L3160Wq

def L3160W : Fin 6 → PInt := rad2W L3160Cert

theorem L3160W_le : ∀ i, (L3160Cert.wq i).toQ ≤ (L3160W i).toQ := rad2W_le _

theorem L3160W_nonneg : ∀ i, 0 ≤ (L3160Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3160Wq i).toQ := by fin_cases i <;> norm_num [L3160Wq, QR.toQ]
  exact h

theorem L3160Shape : L3160Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3160Hlo : ∀ i, ((L3160Lo i).toQ : ℝ) ≤ ((L3160Cq i).toQ : ℝ) := by
  intro i
  have h : (L3160Lo i).toQ ≤ (L3160Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3160Hhi : ∀ i, ((L3160Cq i).toQ : ℝ) ≤ ((L3160Hi i).toQ : ℝ) := by
  intro i
  have h : (L3160Cq i).toQ ≤ (L3160Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3160Hwlo : ∀ i, ((L3160Cq i).toQ : ℝ) - ((L3160Lo i).toQ : ℝ) ≤ ((L3160Wq i).toQ : ℝ) := by
  intro i
  have h : (L3160Cq i).toQ - (L3160Lo i).toQ ≤ (L3160Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3160Hwhi : ∀ i, ((L3160Hi i).toQ : ℝ) - ((L3160Cq i).toQ : ℝ) ≤ ((L3160Wq i).toQ : ℝ) := by
  intro i
  have h : (L3160Hi i).toQ - (L3160Cq i).toQ ≤ (L3160Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3160Ctx : NLCtx L3160Cert :=
  mkCtx L3160Cert L3160Hlo L3160Hhi L3160Hwlo L3160Hwhi

/-- **The packed terminal accepts `L3160`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3160Term : pCheckTerm L3160W L3160Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3160TermPos : ∀ x ∈ L3160Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3160Ctx) L3160W_le L3160W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3160Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3160Shape pshapes_len)
    L3160Shape hpos hfoldPS L3160Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3160Bank {x : Fin 6 → ℝ} (hx : x ∈ L3160Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3160TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3161 -/

def L3161Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3161Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L3161Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3161Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3161Cert : NLICert6 := mkRad2Cert L3161Lo L3161Hi L3161Cq L3161Wq

def L3161W : Fin 6 → PInt := rad2W L3161Cert

theorem L3161W_le : ∀ i, (L3161Cert.wq i).toQ ≤ (L3161W i).toQ := rad2W_le _

theorem L3161W_nonneg : ∀ i, 0 ≤ (L3161Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3161Wq i).toQ := by fin_cases i <;> norm_num [L3161Wq, QR.toQ]
  exact h

theorem L3161Shape : L3161Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3161Hlo : ∀ i, ((L3161Lo i).toQ : ℝ) ≤ ((L3161Cq i).toQ : ℝ) := by
  intro i
  have h : (L3161Lo i).toQ ≤ (L3161Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3161Hhi : ∀ i, ((L3161Cq i).toQ : ℝ) ≤ ((L3161Hi i).toQ : ℝ) := by
  intro i
  have h : (L3161Cq i).toQ ≤ (L3161Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3161Hwlo : ∀ i, ((L3161Cq i).toQ : ℝ) - ((L3161Lo i).toQ : ℝ) ≤ ((L3161Wq i).toQ : ℝ) := by
  intro i
  have h : (L3161Cq i).toQ - (L3161Lo i).toQ ≤ (L3161Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3161Hwhi : ∀ i, ((L3161Hi i).toQ : ℝ) - ((L3161Cq i).toQ : ℝ) ≤ ((L3161Wq i).toQ : ℝ) := by
  intro i
  have h : (L3161Hi i).toQ - (L3161Cq i).toQ ≤ (L3161Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3161Ctx : NLCtx L3161Cert :=
  mkCtx L3161Cert L3161Hlo L3161Hhi L3161Hwlo L3161Hwhi

/-- **The packed terminal accepts `L3161`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3161Term : pCheckTerm L3161W L3161Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3161TermPos : ∀ x ∈ L3161Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3161Ctx) L3161W_le L3161W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3161Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3161Shape pshapes_len)
    L3161Shape hpos hfoldPS L3161Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3161Bank {x : Fin 6 → ℝ} (hx : x ∈ L3161Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3161TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3162 -/

def L3162Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3162Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3162Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L3162Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3162Cert : NLICert6 := mkRad2Cert L3162Lo L3162Hi L3162Cq L3162Wq

def L3162W : Fin 6 → PInt := rad2W L3162Cert

theorem L3162W_le : ∀ i, (L3162Cert.wq i).toQ ≤ (L3162W i).toQ := rad2W_le _

theorem L3162W_nonneg : ∀ i, 0 ≤ (L3162Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3162Wq i).toQ := by fin_cases i <;> norm_num [L3162Wq, QR.toQ]
  exact h

theorem L3162Shape : L3162Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3162Hlo : ∀ i, ((L3162Lo i).toQ : ℝ) ≤ ((L3162Cq i).toQ : ℝ) := by
  intro i
  have h : (L3162Lo i).toQ ≤ (L3162Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3162Hhi : ∀ i, ((L3162Cq i).toQ : ℝ) ≤ ((L3162Hi i).toQ : ℝ) := by
  intro i
  have h : (L3162Cq i).toQ ≤ (L3162Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3162Hwlo : ∀ i, ((L3162Cq i).toQ : ℝ) - ((L3162Lo i).toQ : ℝ) ≤ ((L3162Wq i).toQ : ℝ) := by
  intro i
  have h : (L3162Cq i).toQ - (L3162Lo i).toQ ≤ (L3162Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3162Hwhi : ∀ i, ((L3162Hi i).toQ : ℝ) - ((L3162Cq i).toQ : ℝ) ≤ ((L3162Wq i).toQ : ℝ) := by
  intro i
  have h : (L3162Hi i).toQ - (L3162Cq i).toQ ≤ (L3162Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3162Ctx : NLCtx L3162Cert :=
  mkCtx L3162Cert L3162Hlo L3162Hhi L3162Hwlo L3162Hwhi

/-- **The packed terminal accepts `L3162`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3162Term : pCheckTerm L3162W L3162Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3162TermPos : ∀ x ∈ L3162Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3162Ctx) L3162W_le L3162W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3162Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3162Shape pshapes_len)
    L3162Shape hpos hfoldPS L3162Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3162Bank {x : Fin 6 → ℝ} (hx : x ∈ L3162Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3162TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3163 -/

def L3163Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3163Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3163Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3163Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3163Cert : NLICert6 := mkRad2Cert L3163Lo L3163Hi L3163Cq L3163Wq

def L3163W : Fin 6 → PInt := rad2W L3163Cert

theorem L3163W_le : ∀ i, (L3163Cert.wq i).toQ ≤ (L3163W i).toQ := rad2W_le _

theorem L3163W_nonneg : ∀ i, 0 ≤ (L3163Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3163Wq i).toQ := by fin_cases i <;> norm_num [L3163Wq, QR.toQ]
  exact h

theorem L3163Shape : L3163Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3163Hlo : ∀ i, ((L3163Lo i).toQ : ℝ) ≤ ((L3163Cq i).toQ : ℝ) := by
  intro i
  have h : (L3163Lo i).toQ ≤ (L3163Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3163Hhi : ∀ i, ((L3163Cq i).toQ : ℝ) ≤ ((L3163Hi i).toQ : ℝ) := by
  intro i
  have h : (L3163Cq i).toQ ≤ (L3163Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3163Hwlo : ∀ i, ((L3163Cq i).toQ : ℝ) - ((L3163Lo i).toQ : ℝ) ≤ ((L3163Wq i).toQ : ℝ) := by
  intro i
  have h : (L3163Cq i).toQ - (L3163Lo i).toQ ≤ (L3163Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3163Hwhi : ∀ i, ((L3163Hi i).toQ : ℝ) - ((L3163Cq i).toQ : ℝ) ≤ ((L3163Wq i).toQ : ℝ) := by
  intro i
  have h : (L3163Hi i).toQ - (L3163Cq i).toQ ≤ (L3163Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3163Ctx : NLCtx L3163Cert :=
  mkCtx L3163Cert L3163Hlo L3163Hhi L3163Hwlo L3163Hwhi

/-- **The packed terminal accepts `L3163`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3163Term : pCheckTerm L3163W L3163Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3163TermPos : ∀ x ∈ L3163Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3163Ctx) L3163W_le L3163W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3163Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3163Shape pshapes_len)
    L3163Shape hpos hfoldPS L3163Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3163Bank {x : Fin 6 → ℝ} (hx : x ∈ L3163Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3163TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3164 -/

def L3164Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3164Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L3164Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3164Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3164Cert : NLICert6 := mkRad2Cert L3164Lo L3164Hi L3164Cq L3164Wq

def L3164W : Fin 6 → PInt := rad2W L3164Cert

theorem L3164W_le : ∀ i, (L3164Cert.wq i).toQ ≤ (L3164W i).toQ := rad2W_le _

theorem L3164W_nonneg : ∀ i, 0 ≤ (L3164Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3164Wq i).toQ := by fin_cases i <;> norm_num [L3164Wq, QR.toQ]
  exact h

theorem L3164Shape : L3164Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3164Hlo : ∀ i, ((L3164Lo i).toQ : ℝ) ≤ ((L3164Cq i).toQ : ℝ) := by
  intro i
  have h : (L3164Lo i).toQ ≤ (L3164Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3164Hhi : ∀ i, ((L3164Cq i).toQ : ℝ) ≤ ((L3164Hi i).toQ : ℝ) := by
  intro i
  have h : (L3164Cq i).toQ ≤ (L3164Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3164Hwlo : ∀ i, ((L3164Cq i).toQ : ℝ) - ((L3164Lo i).toQ : ℝ) ≤ ((L3164Wq i).toQ : ℝ) := by
  intro i
  have h : (L3164Cq i).toQ - (L3164Lo i).toQ ≤ (L3164Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3164Hwhi : ∀ i, ((L3164Hi i).toQ : ℝ) - ((L3164Cq i).toQ : ℝ) ≤ ((L3164Wq i).toQ : ℝ) := by
  intro i
  have h : (L3164Hi i).toQ - (L3164Cq i).toQ ≤ (L3164Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3164Ctx : NLCtx L3164Cert :=
  mkCtx L3164Cert L3164Hlo L3164Hhi L3164Hwlo L3164Hwhi

/-- **The packed terminal accepts `L3164`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3164Term : pCheckTerm L3164W L3164Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3164TermPos : ∀ x ∈ L3164Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3164Ctx) L3164W_le L3164W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3164Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3164Shape pshapes_len)
    L3164Shape hpos hfoldPS L3164Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3164Bank {x : Fin 6 → ℝ} (hx : x ∈ L3164Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3164TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3165 -/

def L3165Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3165Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3165Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L3165Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3165Cert : NLICert6 := mkRad2Cert L3165Lo L3165Hi L3165Cq L3165Wq

def L3165W : Fin 6 → PInt := rad2W L3165Cert

theorem L3165W_le : ∀ i, (L3165Cert.wq i).toQ ≤ (L3165W i).toQ := rad2W_le _

theorem L3165W_nonneg : ∀ i, 0 ≤ (L3165Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3165Wq i).toQ := by fin_cases i <;> norm_num [L3165Wq, QR.toQ]
  exact h

theorem L3165Shape : L3165Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3165Hlo : ∀ i, ((L3165Lo i).toQ : ℝ) ≤ ((L3165Cq i).toQ : ℝ) := by
  intro i
  have h : (L3165Lo i).toQ ≤ (L3165Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3165Hhi : ∀ i, ((L3165Cq i).toQ : ℝ) ≤ ((L3165Hi i).toQ : ℝ) := by
  intro i
  have h : (L3165Cq i).toQ ≤ (L3165Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3165Hwlo : ∀ i, ((L3165Cq i).toQ : ℝ) - ((L3165Lo i).toQ : ℝ) ≤ ((L3165Wq i).toQ : ℝ) := by
  intro i
  have h : (L3165Cq i).toQ - (L3165Lo i).toQ ≤ (L3165Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3165Hwhi : ∀ i, ((L3165Hi i).toQ : ℝ) - ((L3165Cq i).toQ : ℝ) ≤ ((L3165Wq i).toQ : ℝ) := by
  intro i
  have h : (L3165Hi i).toQ - (L3165Cq i).toQ ≤ (L3165Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3165Ctx : NLCtx L3165Cert :=
  mkCtx L3165Cert L3165Hlo L3165Hhi L3165Hwlo L3165Hwhi

/-- **The packed terminal accepts `L3165`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3165Term : pCheckTerm L3165W L3165Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3165TermPos : ∀ x ∈ L3165Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3165Ctx) L3165W_le L3165W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3165Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3165Shape pshapes_len)
    L3165Shape hpos hfoldPS L3165Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3165Bank {x : Fin 6 → ℝ} (hx : x ∈ L3165Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3165TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3166 -/

def L3166Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3166Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L3166Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3166Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3166Cert : NLICert6 := mkRad2Cert L3166Lo L3166Hi L3166Cq L3166Wq

def L3166W : Fin 6 → PInt := rad2W L3166Cert

theorem L3166W_le : ∀ i, (L3166Cert.wq i).toQ ≤ (L3166W i).toQ := rad2W_le _

theorem L3166W_nonneg : ∀ i, 0 ≤ (L3166Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3166Wq i).toQ := by fin_cases i <;> norm_num [L3166Wq, QR.toQ]
  exact h

theorem L3166Shape : L3166Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3166Hlo : ∀ i, ((L3166Lo i).toQ : ℝ) ≤ ((L3166Cq i).toQ : ℝ) := by
  intro i
  have h : (L3166Lo i).toQ ≤ (L3166Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3166Hhi : ∀ i, ((L3166Cq i).toQ : ℝ) ≤ ((L3166Hi i).toQ : ℝ) := by
  intro i
  have h : (L3166Cq i).toQ ≤ (L3166Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3166Hwlo : ∀ i, ((L3166Cq i).toQ : ℝ) - ((L3166Lo i).toQ : ℝ) ≤ ((L3166Wq i).toQ : ℝ) := by
  intro i
  have h : (L3166Cq i).toQ - (L3166Lo i).toQ ≤ (L3166Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3166Hwhi : ∀ i, ((L3166Hi i).toQ : ℝ) - ((L3166Cq i).toQ : ℝ) ≤ ((L3166Wq i).toQ : ℝ) := by
  intro i
  have h : (L3166Hi i).toQ - (L3166Cq i).toQ ≤ (L3166Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3166Ctx : NLCtx L3166Cert :=
  mkCtx L3166Cert L3166Hlo L3166Hhi L3166Hwlo L3166Hwhi

/-- **The packed terminal accepts `L3166`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3166Term : pCheckTerm L3166W L3166Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3166TermPos : ∀ x ∈ L3166Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3166Ctx) L3166W_le L3166W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3166Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3166Shape pshapes_len)
    L3166Shape hpos hfoldPS L3166Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3166Bank {x : Fin 6 → ℝ} (hx : x ∈ L3166Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3166TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3167 -/

def L3167Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L3167Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3167Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L3167Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3167Cert : NLICert6 := mkRad2Cert L3167Lo L3167Hi L3167Cq L3167Wq

def L3167W : Fin 6 → PInt := rad2W L3167Cert

theorem L3167W_le : ∀ i, (L3167Cert.wq i).toQ ≤ (L3167W i).toQ := rad2W_le _

theorem L3167W_nonneg : ∀ i, 0 ≤ (L3167Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3167Wq i).toQ := by fin_cases i <;> norm_num [L3167Wq, QR.toQ]
  exact h

theorem L3167Shape : L3167Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3167Hlo : ∀ i, ((L3167Lo i).toQ : ℝ) ≤ ((L3167Cq i).toQ : ℝ) := by
  intro i
  have h : (L3167Lo i).toQ ≤ (L3167Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3167Hhi : ∀ i, ((L3167Cq i).toQ : ℝ) ≤ ((L3167Hi i).toQ : ℝ) := by
  intro i
  have h : (L3167Cq i).toQ ≤ (L3167Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3167Hwlo : ∀ i, ((L3167Cq i).toQ : ℝ) - ((L3167Lo i).toQ : ℝ) ≤ ((L3167Wq i).toQ : ℝ) := by
  intro i
  have h : (L3167Cq i).toQ - (L3167Lo i).toQ ≤ (L3167Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3167Hwhi : ∀ i, ((L3167Hi i).toQ : ℝ) - ((L3167Cq i).toQ : ℝ) ≤ ((L3167Wq i).toQ : ℝ) := by
  intro i
  have h : (L3167Hi i).toQ - (L3167Cq i).toQ ≤ (L3167Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3167Ctx : NLCtx L3167Cert :=
  mkCtx L3167Cert L3167Hlo L3167Hhi L3167Hwlo L3167Hwhi

/-- **The packed terminal accepts `L3167`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3167Term : pCheckTerm L3167W L3167Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3167TermPos : ∀ x ∈ L3167Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3167Ctx) L3167W_le L3167W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3167Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3167Shape pshapes_len)
    L3167Shape hpos hfoldPS L3167Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3167Bank {x : Fin 6 → ℝ} (hx : x ∈ L3167Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3167TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
