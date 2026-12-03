/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_010 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0160 -/

def L0160Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0160Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0160Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0160Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0160Cert : NLICert6 := mkRad2Cert L0160Lo L0160Hi L0160Cq L0160Wq

def L0160W : Fin 6 → PInt := rad2W L0160Cert

theorem L0160W_le : ∀ i, (L0160Cert.wq i).toQ ≤ (L0160W i).toQ := rad2W_le _

theorem L0160W_nonneg : ∀ i, 0 ≤ (L0160Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0160Wq i).toQ := by fin_cases i <;> norm_num [L0160Wq, QR.toQ]
  exact h

theorem L0160Shape : L0160Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0160Hlo : ∀ i, ((L0160Lo i).toQ : ℝ) ≤ ((L0160Cq i).toQ : ℝ) := by
  intro i
  have h : (L0160Lo i).toQ ≤ (L0160Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0160Hhi : ∀ i, ((L0160Cq i).toQ : ℝ) ≤ ((L0160Hi i).toQ : ℝ) := by
  intro i
  have h : (L0160Cq i).toQ ≤ (L0160Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0160Hwlo : ∀ i, ((L0160Cq i).toQ : ℝ) - ((L0160Lo i).toQ : ℝ) ≤ ((L0160Wq i).toQ : ℝ) := by
  intro i
  have h : (L0160Cq i).toQ - (L0160Lo i).toQ ≤ (L0160Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0160Hwhi : ∀ i, ((L0160Hi i).toQ : ℝ) - ((L0160Cq i).toQ : ℝ) ≤ ((L0160Wq i).toQ : ℝ) := by
  intro i
  have h : (L0160Hi i).toQ - (L0160Cq i).toQ ≤ (L0160Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0160Ctx : NLCtx L0160Cert :=
  mkCtx L0160Cert L0160Hlo L0160Hhi L0160Hwlo L0160Hwhi

/-- **The packed terminal accepts `L0160`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0160Term : pCheckTerm L0160W L0160Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0160TermPos : ∀ x ∈ L0160Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0160Ctx) L0160W_le L0160W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0160Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0160Shape pshapes_len)
    L0160Shape hpos hfoldPS L0160Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0160Bank {x : Fin 6 → ℝ} (hx : x ∈ L0160Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0160TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0161 -/

def L0161Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0161Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0161Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0161Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0161Cert : NLICert6 := mkRad2Cert L0161Lo L0161Hi L0161Cq L0161Wq

def L0161W : Fin 6 → PInt := rad2W L0161Cert

theorem L0161W_le : ∀ i, (L0161Cert.wq i).toQ ≤ (L0161W i).toQ := rad2W_le _

theorem L0161W_nonneg : ∀ i, 0 ≤ (L0161Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0161Wq i).toQ := by fin_cases i <;> norm_num [L0161Wq, QR.toQ]
  exact h

theorem L0161Shape : L0161Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0161Hlo : ∀ i, ((L0161Lo i).toQ : ℝ) ≤ ((L0161Cq i).toQ : ℝ) := by
  intro i
  have h : (L0161Lo i).toQ ≤ (L0161Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0161Hhi : ∀ i, ((L0161Cq i).toQ : ℝ) ≤ ((L0161Hi i).toQ : ℝ) := by
  intro i
  have h : (L0161Cq i).toQ ≤ (L0161Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0161Hwlo : ∀ i, ((L0161Cq i).toQ : ℝ) - ((L0161Lo i).toQ : ℝ) ≤ ((L0161Wq i).toQ : ℝ) := by
  intro i
  have h : (L0161Cq i).toQ - (L0161Lo i).toQ ≤ (L0161Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0161Hwhi : ∀ i, ((L0161Hi i).toQ : ℝ) - ((L0161Cq i).toQ : ℝ) ≤ ((L0161Wq i).toQ : ℝ) := by
  intro i
  have h : (L0161Hi i).toQ - (L0161Cq i).toQ ≤ (L0161Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0161Ctx : NLCtx L0161Cert :=
  mkCtx L0161Cert L0161Hlo L0161Hhi L0161Hwlo L0161Hwhi

/-- **The packed terminal accepts `L0161`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0161Term : pCheckTerm L0161W L0161Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0161TermPos : ∀ x ∈ L0161Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0161Ctx) L0161W_le L0161W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0161Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0161Shape pshapes_len)
    L0161Shape hpos hfoldPS L0161Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0161Bank {x : Fin 6 → ℝ} (hx : x ∈ L0161Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0161TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0162 -/

def L0162Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0162Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0162Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0162Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0162Cert : NLICert6 := mkRad2Cert L0162Lo L0162Hi L0162Cq L0162Wq

def L0162W : Fin 6 → PInt := rad2W L0162Cert

theorem L0162W_le : ∀ i, (L0162Cert.wq i).toQ ≤ (L0162W i).toQ := rad2W_le _

theorem L0162W_nonneg : ∀ i, 0 ≤ (L0162Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0162Wq i).toQ := by fin_cases i <;> norm_num [L0162Wq, QR.toQ]
  exact h

theorem L0162Shape : L0162Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0162Hlo : ∀ i, ((L0162Lo i).toQ : ℝ) ≤ ((L0162Cq i).toQ : ℝ) := by
  intro i
  have h : (L0162Lo i).toQ ≤ (L0162Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0162Hhi : ∀ i, ((L0162Cq i).toQ : ℝ) ≤ ((L0162Hi i).toQ : ℝ) := by
  intro i
  have h : (L0162Cq i).toQ ≤ (L0162Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0162Hwlo : ∀ i, ((L0162Cq i).toQ : ℝ) - ((L0162Lo i).toQ : ℝ) ≤ ((L0162Wq i).toQ : ℝ) := by
  intro i
  have h : (L0162Cq i).toQ - (L0162Lo i).toQ ≤ (L0162Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0162Hwhi : ∀ i, ((L0162Hi i).toQ : ℝ) - ((L0162Cq i).toQ : ℝ) ≤ ((L0162Wq i).toQ : ℝ) := by
  intro i
  have h : (L0162Hi i).toQ - (L0162Cq i).toQ ≤ (L0162Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0162Ctx : NLCtx L0162Cert :=
  mkCtx L0162Cert L0162Hlo L0162Hhi L0162Hwlo L0162Hwhi

/-- **The packed terminal accepts `L0162`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0162Term : pCheckTerm L0162W L0162Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0162TermPos : ∀ x ∈ L0162Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0162Ctx) L0162W_le L0162W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0162Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0162Shape pshapes_len)
    L0162Shape hpos hfoldPS L0162Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0162Bank {x : Fin 6 → ℝ} (hx : x ∈ L0162Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0162TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0163 -/

def L0163Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0163Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0163Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0163Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0163Cert : NLICert6 := mkRad2Cert L0163Lo L0163Hi L0163Cq L0163Wq

def L0163W : Fin 6 → PInt := rad2W L0163Cert

theorem L0163W_le : ∀ i, (L0163Cert.wq i).toQ ≤ (L0163W i).toQ := rad2W_le _

theorem L0163W_nonneg : ∀ i, 0 ≤ (L0163Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0163Wq i).toQ := by fin_cases i <;> norm_num [L0163Wq, QR.toQ]
  exact h

theorem L0163Shape : L0163Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0163Hlo : ∀ i, ((L0163Lo i).toQ : ℝ) ≤ ((L0163Cq i).toQ : ℝ) := by
  intro i
  have h : (L0163Lo i).toQ ≤ (L0163Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0163Hhi : ∀ i, ((L0163Cq i).toQ : ℝ) ≤ ((L0163Hi i).toQ : ℝ) := by
  intro i
  have h : (L0163Cq i).toQ ≤ (L0163Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0163Hwlo : ∀ i, ((L0163Cq i).toQ : ℝ) - ((L0163Lo i).toQ : ℝ) ≤ ((L0163Wq i).toQ : ℝ) := by
  intro i
  have h : (L0163Cq i).toQ - (L0163Lo i).toQ ≤ (L0163Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0163Hwhi : ∀ i, ((L0163Hi i).toQ : ℝ) - ((L0163Cq i).toQ : ℝ) ≤ ((L0163Wq i).toQ : ℝ) := by
  intro i
  have h : (L0163Hi i).toQ - (L0163Cq i).toQ ≤ (L0163Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0163Ctx : NLCtx L0163Cert :=
  mkCtx L0163Cert L0163Hlo L0163Hhi L0163Hwlo L0163Hwhi

/-- **The packed terminal accepts `L0163`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0163Term : pCheckTerm L0163W L0163Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0163TermPos : ∀ x ∈ L0163Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0163Ctx) L0163W_le L0163W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0163Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0163Shape pshapes_len)
    L0163Shape hpos hfoldPS L0163Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0163Bank {x : Fin 6 → ℝ} (hx : x ∈ L0163Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0163TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0164 -/

def L0164Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0164Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0164Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0164Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0164Cert : NLICert6 := mkRad2Cert L0164Lo L0164Hi L0164Cq L0164Wq

def L0164W : Fin 6 → PInt := rad2W L0164Cert

theorem L0164W_le : ∀ i, (L0164Cert.wq i).toQ ≤ (L0164W i).toQ := rad2W_le _

theorem L0164W_nonneg : ∀ i, 0 ≤ (L0164Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0164Wq i).toQ := by fin_cases i <;> norm_num [L0164Wq, QR.toQ]
  exact h

theorem L0164Shape : L0164Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0164Hlo : ∀ i, ((L0164Lo i).toQ : ℝ) ≤ ((L0164Cq i).toQ : ℝ) := by
  intro i
  have h : (L0164Lo i).toQ ≤ (L0164Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0164Hhi : ∀ i, ((L0164Cq i).toQ : ℝ) ≤ ((L0164Hi i).toQ : ℝ) := by
  intro i
  have h : (L0164Cq i).toQ ≤ (L0164Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0164Hwlo : ∀ i, ((L0164Cq i).toQ : ℝ) - ((L0164Lo i).toQ : ℝ) ≤ ((L0164Wq i).toQ : ℝ) := by
  intro i
  have h : (L0164Cq i).toQ - (L0164Lo i).toQ ≤ (L0164Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0164Hwhi : ∀ i, ((L0164Hi i).toQ : ℝ) - ((L0164Cq i).toQ : ℝ) ≤ ((L0164Wq i).toQ : ℝ) := by
  intro i
  have h : (L0164Hi i).toQ - (L0164Cq i).toQ ≤ (L0164Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0164Ctx : NLCtx L0164Cert :=
  mkCtx L0164Cert L0164Hlo L0164Hhi L0164Hwlo L0164Hwhi

/-- **The packed terminal accepts `L0164`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0164Term : pCheckTerm L0164W L0164Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0164TermPos : ∀ x ∈ L0164Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0164Ctx) L0164W_le L0164W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0164Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0164Shape pshapes_len)
    L0164Shape hpos hfoldPS L0164Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0164Bank {x : Fin 6 → ℝ} (hx : x ∈ L0164Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0164TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0165 -/

def L0165Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0165Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0165Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0165Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0165Cert : NLICert6 := mkRad2Cert L0165Lo L0165Hi L0165Cq L0165Wq

def L0165W : Fin 6 → PInt := rad2W L0165Cert

theorem L0165W_le : ∀ i, (L0165Cert.wq i).toQ ≤ (L0165W i).toQ := rad2W_le _

theorem L0165W_nonneg : ∀ i, 0 ≤ (L0165Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0165Wq i).toQ := by fin_cases i <;> norm_num [L0165Wq, QR.toQ]
  exact h

theorem L0165Shape : L0165Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0165Hlo : ∀ i, ((L0165Lo i).toQ : ℝ) ≤ ((L0165Cq i).toQ : ℝ) := by
  intro i
  have h : (L0165Lo i).toQ ≤ (L0165Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0165Hhi : ∀ i, ((L0165Cq i).toQ : ℝ) ≤ ((L0165Hi i).toQ : ℝ) := by
  intro i
  have h : (L0165Cq i).toQ ≤ (L0165Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0165Hwlo : ∀ i, ((L0165Cq i).toQ : ℝ) - ((L0165Lo i).toQ : ℝ) ≤ ((L0165Wq i).toQ : ℝ) := by
  intro i
  have h : (L0165Cq i).toQ - (L0165Lo i).toQ ≤ (L0165Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0165Hwhi : ∀ i, ((L0165Hi i).toQ : ℝ) - ((L0165Cq i).toQ : ℝ) ≤ ((L0165Wq i).toQ : ℝ) := by
  intro i
  have h : (L0165Hi i).toQ - (L0165Cq i).toQ ≤ (L0165Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0165Ctx : NLCtx L0165Cert :=
  mkCtx L0165Cert L0165Hlo L0165Hhi L0165Hwlo L0165Hwhi

/-- **The packed terminal accepts `L0165`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0165Term : pCheckTerm L0165W L0165Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0165TermPos : ∀ x ∈ L0165Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0165Ctx) L0165W_le L0165W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0165Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0165Shape pshapes_len)
    L0165Shape hpos hfoldPS L0165Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0165Bank {x : Fin 6 → ℝ} (hx : x ∈ L0165Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0165TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0166 -/

def L0166Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0166Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0166Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0166Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0166Cert : NLICert6 := mkRad2Cert L0166Lo L0166Hi L0166Cq L0166Wq

def L0166W : Fin 6 → PInt := rad2W L0166Cert

theorem L0166W_le : ∀ i, (L0166Cert.wq i).toQ ≤ (L0166W i).toQ := rad2W_le _

theorem L0166W_nonneg : ∀ i, 0 ≤ (L0166Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0166Wq i).toQ := by fin_cases i <;> norm_num [L0166Wq, QR.toQ]
  exact h

theorem L0166Shape : L0166Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0166Hlo : ∀ i, ((L0166Lo i).toQ : ℝ) ≤ ((L0166Cq i).toQ : ℝ) := by
  intro i
  have h : (L0166Lo i).toQ ≤ (L0166Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0166Hhi : ∀ i, ((L0166Cq i).toQ : ℝ) ≤ ((L0166Hi i).toQ : ℝ) := by
  intro i
  have h : (L0166Cq i).toQ ≤ (L0166Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0166Hwlo : ∀ i, ((L0166Cq i).toQ : ℝ) - ((L0166Lo i).toQ : ℝ) ≤ ((L0166Wq i).toQ : ℝ) := by
  intro i
  have h : (L0166Cq i).toQ - (L0166Lo i).toQ ≤ (L0166Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0166Hwhi : ∀ i, ((L0166Hi i).toQ : ℝ) - ((L0166Cq i).toQ : ℝ) ≤ ((L0166Wq i).toQ : ℝ) := by
  intro i
  have h : (L0166Hi i).toQ - (L0166Cq i).toQ ≤ (L0166Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0166Ctx : NLCtx L0166Cert :=
  mkCtx L0166Cert L0166Hlo L0166Hhi L0166Hwlo L0166Hwhi

/-- **The packed terminal accepts `L0166`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0166Term : pCheckTerm L0166W L0166Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0166TermPos : ∀ x ∈ L0166Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0166Ctx) L0166W_le L0166W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0166Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0166Shape pshapes_len)
    L0166Shape hpos hfoldPS L0166Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0166Bank {x : Fin 6 → ℝ} (hx : x ∈ L0166Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0166TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0167 -/

def L0167Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0167Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0167Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0167Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0167Cert : NLICert6 := mkRad2Cert L0167Lo L0167Hi L0167Cq L0167Wq

def L0167W : Fin 6 → PInt := rad2W L0167Cert

theorem L0167W_le : ∀ i, (L0167Cert.wq i).toQ ≤ (L0167W i).toQ := rad2W_le _

theorem L0167W_nonneg : ∀ i, 0 ≤ (L0167Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0167Wq i).toQ := by fin_cases i <;> norm_num [L0167Wq, QR.toQ]
  exact h

theorem L0167Shape : L0167Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0167Hlo : ∀ i, ((L0167Lo i).toQ : ℝ) ≤ ((L0167Cq i).toQ : ℝ) := by
  intro i
  have h : (L0167Lo i).toQ ≤ (L0167Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0167Hhi : ∀ i, ((L0167Cq i).toQ : ℝ) ≤ ((L0167Hi i).toQ : ℝ) := by
  intro i
  have h : (L0167Cq i).toQ ≤ (L0167Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0167Hwlo : ∀ i, ((L0167Cq i).toQ : ℝ) - ((L0167Lo i).toQ : ℝ) ≤ ((L0167Wq i).toQ : ℝ) := by
  intro i
  have h : (L0167Cq i).toQ - (L0167Lo i).toQ ≤ (L0167Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0167Hwhi : ∀ i, ((L0167Hi i).toQ : ℝ) - ((L0167Cq i).toQ : ℝ) ≤ ((L0167Wq i).toQ : ℝ) := by
  intro i
  have h : (L0167Hi i).toQ - (L0167Cq i).toQ ≤ (L0167Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0167Ctx : NLCtx L0167Cert :=
  mkCtx L0167Cert L0167Hlo L0167Hhi L0167Hwlo L0167Hwhi

/-- **The packed terminal accepts `L0167`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0167Term : pCheckTerm L0167W L0167Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0167TermPos : ∀ x ∈ L0167Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0167Ctx) L0167W_le L0167W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0167Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0167Shape pshapes_len)
    L0167Shape hpos hfoldPS L0167Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0167Bank {x : Fin 6 → ℝ} (hx : x ∈ L0167Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0167TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0168 -/

def L0168Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0168Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0168Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0168Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0168Cert : NLICert6 := mkRad2Cert L0168Lo L0168Hi L0168Cq L0168Wq

def L0168W : Fin 6 → PInt := rad2W L0168Cert

theorem L0168W_le : ∀ i, (L0168Cert.wq i).toQ ≤ (L0168W i).toQ := rad2W_le _

theorem L0168W_nonneg : ∀ i, 0 ≤ (L0168Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0168Wq i).toQ := by fin_cases i <;> norm_num [L0168Wq, QR.toQ]
  exact h

theorem L0168Shape : L0168Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0168Hlo : ∀ i, ((L0168Lo i).toQ : ℝ) ≤ ((L0168Cq i).toQ : ℝ) := by
  intro i
  have h : (L0168Lo i).toQ ≤ (L0168Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0168Hhi : ∀ i, ((L0168Cq i).toQ : ℝ) ≤ ((L0168Hi i).toQ : ℝ) := by
  intro i
  have h : (L0168Cq i).toQ ≤ (L0168Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0168Hwlo : ∀ i, ((L0168Cq i).toQ : ℝ) - ((L0168Lo i).toQ : ℝ) ≤ ((L0168Wq i).toQ : ℝ) := by
  intro i
  have h : (L0168Cq i).toQ - (L0168Lo i).toQ ≤ (L0168Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0168Hwhi : ∀ i, ((L0168Hi i).toQ : ℝ) - ((L0168Cq i).toQ : ℝ) ≤ ((L0168Wq i).toQ : ℝ) := by
  intro i
  have h : (L0168Hi i).toQ - (L0168Cq i).toQ ≤ (L0168Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0168Ctx : NLCtx L0168Cert :=
  mkCtx L0168Cert L0168Hlo L0168Hhi L0168Hwlo L0168Hwhi

/-- **The packed terminal accepts `L0168`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0168Term : pCheckTerm L0168W L0168Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0168TermPos : ∀ x ∈ L0168Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0168Ctx) L0168W_le L0168W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0168Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0168Shape pshapes_len)
    L0168Shape hpos hfoldPS L0168Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0168Bank {x : Fin 6 → ℝ} (hx : x ∈ L0168Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0168TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0169 -/

def L0169Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0169Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0169Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0169Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0169Cert : NLICert6 := mkRad2Cert L0169Lo L0169Hi L0169Cq L0169Wq

def L0169W : Fin 6 → PInt := rad2W L0169Cert

theorem L0169W_le : ∀ i, (L0169Cert.wq i).toQ ≤ (L0169W i).toQ := rad2W_le _

theorem L0169W_nonneg : ∀ i, 0 ≤ (L0169Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0169Wq i).toQ := by fin_cases i <;> norm_num [L0169Wq, QR.toQ]
  exact h

theorem L0169Shape : L0169Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0169Hlo : ∀ i, ((L0169Lo i).toQ : ℝ) ≤ ((L0169Cq i).toQ : ℝ) := by
  intro i
  have h : (L0169Lo i).toQ ≤ (L0169Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0169Hhi : ∀ i, ((L0169Cq i).toQ : ℝ) ≤ ((L0169Hi i).toQ : ℝ) := by
  intro i
  have h : (L0169Cq i).toQ ≤ (L0169Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0169Hwlo : ∀ i, ((L0169Cq i).toQ : ℝ) - ((L0169Lo i).toQ : ℝ) ≤ ((L0169Wq i).toQ : ℝ) := by
  intro i
  have h : (L0169Cq i).toQ - (L0169Lo i).toQ ≤ (L0169Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0169Hwhi : ∀ i, ((L0169Hi i).toQ : ℝ) - ((L0169Cq i).toQ : ℝ) ≤ ((L0169Wq i).toQ : ℝ) := by
  intro i
  have h : (L0169Hi i).toQ - (L0169Cq i).toQ ≤ (L0169Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0169Ctx : NLCtx L0169Cert :=
  mkCtx L0169Cert L0169Hlo L0169Hhi L0169Hwlo L0169Hwhi

/-- **The packed terminal accepts `L0169`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0169Term : pCheckTerm L0169W L0169Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0169TermPos : ∀ x ∈ L0169Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0169Ctx) L0169W_le L0169W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0169Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0169Shape pshapes_len)
    L0169Shape hpos hfoldPS L0169Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0169Bank {x : Fin 6 → ℝ} (hx : x ∈ L0169Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0169TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0170 -/

def L0170Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0170Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0170Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0170Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0170Cert : NLICert6 := mkRad2Cert L0170Lo L0170Hi L0170Cq L0170Wq

def L0170W : Fin 6 → PInt := rad2W L0170Cert

theorem L0170W_le : ∀ i, (L0170Cert.wq i).toQ ≤ (L0170W i).toQ := rad2W_le _

theorem L0170W_nonneg : ∀ i, 0 ≤ (L0170Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0170Wq i).toQ := by fin_cases i <;> norm_num [L0170Wq, QR.toQ]
  exact h

theorem L0170Shape : L0170Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0170Hlo : ∀ i, ((L0170Lo i).toQ : ℝ) ≤ ((L0170Cq i).toQ : ℝ) := by
  intro i
  have h : (L0170Lo i).toQ ≤ (L0170Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0170Hhi : ∀ i, ((L0170Cq i).toQ : ℝ) ≤ ((L0170Hi i).toQ : ℝ) := by
  intro i
  have h : (L0170Cq i).toQ ≤ (L0170Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0170Hwlo : ∀ i, ((L0170Cq i).toQ : ℝ) - ((L0170Lo i).toQ : ℝ) ≤ ((L0170Wq i).toQ : ℝ) := by
  intro i
  have h : (L0170Cq i).toQ - (L0170Lo i).toQ ≤ (L0170Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0170Hwhi : ∀ i, ((L0170Hi i).toQ : ℝ) - ((L0170Cq i).toQ : ℝ) ≤ ((L0170Wq i).toQ : ℝ) := by
  intro i
  have h : (L0170Hi i).toQ - (L0170Cq i).toQ ≤ (L0170Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0170Ctx : NLCtx L0170Cert :=
  mkCtx L0170Cert L0170Hlo L0170Hhi L0170Hwlo L0170Hwhi

/-- **The packed terminal accepts `L0170`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0170Term : pCheckTerm L0170W L0170Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0170TermPos : ∀ x ∈ L0170Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0170Ctx) L0170W_le L0170W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0170Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0170Shape pshapes_len)
    L0170Shape hpos hfoldPS L0170Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0170Bank {x : Fin 6 → ℝ} (hx : x ∈ L0170Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0170TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0171 -/

def L0171Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0171Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0171Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0171Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0171Cert : NLICert6 := mkRad2Cert L0171Lo L0171Hi L0171Cq L0171Wq

def L0171W : Fin 6 → PInt := rad2W L0171Cert

theorem L0171W_le : ∀ i, (L0171Cert.wq i).toQ ≤ (L0171W i).toQ := rad2W_le _

theorem L0171W_nonneg : ∀ i, 0 ≤ (L0171Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0171Wq i).toQ := by fin_cases i <;> norm_num [L0171Wq, QR.toQ]
  exact h

theorem L0171Shape : L0171Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0171Hlo : ∀ i, ((L0171Lo i).toQ : ℝ) ≤ ((L0171Cq i).toQ : ℝ) := by
  intro i
  have h : (L0171Lo i).toQ ≤ (L0171Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0171Hhi : ∀ i, ((L0171Cq i).toQ : ℝ) ≤ ((L0171Hi i).toQ : ℝ) := by
  intro i
  have h : (L0171Cq i).toQ ≤ (L0171Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0171Hwlo : ∀ i, ((L0171Cq i).toQ : ℝ) - ((L0171Lo i).toQ : ℝ) ≤ ((L0171Wq i).toQ : ℝ) := by
  intro i
  have h : (L0171Cq i).toQ - (L0171Lo i).toQ ≤ (L0171Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0171Hwhi : ∀ i, ((L0171Hi i).toQ : ℝ) - ((L0171Cq i).toQ : ℝ) ≤ ((L0171Wq i).toQ : ℝ) := by
  intro i
  have h : (L0171Hi i).toQ - (L0171Cq i).toQ ≤ (L0171Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0171Ctx : NLCtx L0171Cert :=
  mkCtx L0171Cert L0171Hlo L0171Hhi L0171Hwlo L0171Hwhi

/-- **The packed terminal accepts `L0171`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0171Term : pCheckTerm L0171W L0171Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0171TermPos : ∀ x ∈ L0171Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0171Ctx) L0171W_le L0171W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0171Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0171Shape pshapes_len)
    L0171Shape hpos hfoldPS L0171Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0171Bank {x : Fin 6 → ℝ} (hx : x ∈ L0171Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0171TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0172 -/

def L0172Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0172Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0172Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0172Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0172Cert : NLICert6 := mkRad2Cert L0172Lo L0172Hi L0172Cq L0172Wq

def L0172W : Fin 6 → PInt := rad2W L0172Cert

theorem L0172W_le : ∀ i, (L0172Cert.wq i).toQ ≤ (L0172W i).toQ := rad2W_le _

theorem L0172W_nonneg : ∀ i, 0 ≤ (L0172Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0172Wq i).toQ := by fin_cases i <;> norm_num [L0172Wq, QR.toQ]
  exact h

theorem L0172Shape : L0172Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0172Hlo : ∀ i, ((L0172Lo i).toQ : ℝ) ≤ ((L0172Cq i).toQ : ℝ) := by
  intro i
  have h : (L0172Lo i).toQ ≤ (L0172Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0172Hhi : ∀ i, ((L0172Cq i).toQ : ℝ) ≤ ((L0172Hi i).toQ : ℝ) := by
  intro i
  have h : (L0172Cq i).toQ ≤ (L0172Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0172Hwlo : ∀ i, ((L0172Cq i).toQ : ℝ) - ((L0172Lo i).toQ : ℝ) ≤ ((L0172Wq i).toQ : ℝ) := by
  intro i
  have h : (L0172Cq i).toQ - (L0172Lo i).toQ ≤ (L0172Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0172Hwhi : ∀ i, ((L0172Hi i).toQ : ℝ) - ((L0172Cq i).toQ : ℝ) ≤ ((L0172Wq i).toQ : ℝ) := by
  intro i
  have h : (L0172Hi i).toQ - (L0172Cq i).toQ ≤ (L0172Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0172Ctx : NLCtx L0172Cert :=
  mkCtx L0172Cert L0172Hlo L0172Hhi L0172Hwlo L0172Hwhi

/-- **The packed terminal accepts `L0172`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0172Term : pCheckTerm L0172W L0172Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0172TermPos : ∀ x ∈ L0172Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0172Ctx) L0172W_le L0172W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0172Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0172Shape pshapes_len)
    L0172Shape hpos hfoldPS L0172Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0172Bank {x : Fin 6 → ℝ} (hx : x ∈ L0172Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0172TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0173 -/

def L0173Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0173Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0173Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0173Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0173Cert : NLICert6 := mkRad2Cert L0173Lo L0173Hi L0173Cq L0173Wq

def L0173W : Fin 6 → PInt := rad2W L0173Cert

theorem L0173W_le : ∀ i, (L0173Cert.wq i).toQ ≤ (L0173W i).toQ := rad2W_le _

theorem L0173W_nonneg : ∀ i, 0 ≤ (L0173Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0173Wq i).toQ := by fin_cases i <;> norm_num [L0173Wq, QR.toQ]
  exact h

theorem L0173Shape : L0173Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0173Hlo : ∀ i, ((L0173Lo i).toQ : ℝ) ≤ ((L0173Cq i).toQ : ℝ) := by
  intro i
  have h : (L0173Lo i).toQ ≤ (L0173Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0173Hhi : ∀ i, ((L0173Cq i).toQ : ℝ) ≤ ((L0173Hi i).toQ : ℝ) := by
  intro i
  have h : (L0173Cq i).toQ ≤ (L0173Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0173Hwlo : ∀ i, ((L0173Cq i).toQ : ℝ) - ((L0173Lo i).toQ : ℝ) ≤ ((L0173Wq i).toQ : ℝ) := by
  intro i
  have h : (L0173Cq i).toQ - (L0173Lo i).toQ ≤ (L0173Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0173Hwhi : ∀ i, ((L0173Hi i).toQ : ℝ) - ((L0173Cq i).toQ : ℝ) ≤ ((L0173Wq i).toQ : ℝ) := by
  intro i
  have h : (L0173Hi i).toQ - (L0173Cq i).toQ ≤ (L0173Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0173Ctx : NLCtx L0173Cert :=
  mkCtx L0173Cert L0173Hlo L0173Hhi L0173Hwlo L0173Hwhi

/-- **The packed terminal accepts `L0173`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0173Term : pCheckTerm L0173W L0173Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0173TermPos : ∀ x ∈ L0173Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0173Ctx) L0173W_le L0173W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0173Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0173Shape pshapes_len)
    L0173Shape hpos hfoldPS L0173Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0173Bank {x : Fin 6 → ℝ} (hx : x ∈ L0173Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0173TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0174 -/

def L0174Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0174Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0174Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0174Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0174Cert : NLICert6 := mkRad2Cert L0174Lo L0174Hi L0174Cq L0174Wq

def L0174W : Fin 6 → PInt := rad2W L0174Cert

theorem L0174W_le : ∀ i, (L0174Cert.wq i).toQ ≤ (L0174W i).toQ := rad2W_le _

theorem L0174W_nonneg : ∀ i, 0 ≤ (L0174Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0174Wq i).toQ := by fin_cases i <;> norm_num [L0174Wq, QR.toQ]
  exact h

theorem L0174Shape : L0174Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0174Hlo : ∀ i, ((L0174Lo i).toQ : ℝ) ≤ ((L0174Cq i).toQ : ℝ) := by
  intro i
  have h : (L0174Lo i).toQ ≤ (L0174Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0174Hhi : ∀ i, ((L0174Cq i).toQ : ℝ) ≤ ((L0174Hi i).toQ : ℝ) := by
  intro i
  have h : (L0174Cq i).toQ ≤ (L0174Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0174Hwlo : ∀ i, ((L0174Cq i).toQ : ℝ) - ((L0174Lo i).toQ : ℝ) ≤ ((L0174Wq i).toQ : ℝ) := by
  intro i
  have h : (L0174Cq i).toQ - (L0174Lo i).toQ ≤ (L0174Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0174Hwhi : ∀ i, ((L0174Hi i).toQ : ℝ) - ((L0174Cq i).toQ : ℝ) ≤ ((L0174Wq i).toQ : ℝ) := by
  intro i
  have h : (L0174Hi i).toQ - (L0174Cq i).toQ ≤ (L0174Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0174Ctx : NLCtx L0174Cert :=
  mkCtx L0174Cert L0174Hlo L0174Hhi L0174Hwlo L0174Hwhi

/-- **The packed terminal accepts `L0174`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0174Term : pCheckTerm L0174W L0174Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0174TermPos : ∀ x ∈ L0174Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0174Ctx) L0174W_le L0174W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0174Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0174Shape pshapes_len)
    L0174Shape hpos hfoldPS L0174Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0174Bank {x : Fin 6 → ℝ} (hx : x ∈ L0174Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0174TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0175 -/

def L0175Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0175Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0175Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0175Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0175Cert : NLICert6 := mkRad2Cert L0175Lo L0175Hi L0175Cq L0175Wq

def L0175W : Fin 6 → PInt := rad2W L0175Cert

theorem L0175W_le : ∀ i, (L0175Cert.wq i).toQ ≤ (L0175W i).toQ := rad2W_le _

theorem L0175W_nonneg : ∀ i, 0 ≤ (L0175Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0175Wq i).toQ := by fin_cases i <;> norm_num [L0175Wq, QR.toQ]
  exact h

theorem L0175Shape : L0175Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0175Hlo : ∀ i, ((L0175Lo i).toQ : ℝ) ≤ ((L0175Cq i).toQ : ℝ) := by
  intro i
  have h : (L0175Lo i).toQ ≤ (L0175Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0175Hhi : ∀ i, ((L0175Cq i).toQ : ℝ) ≤ ((L0175Hi i).toQ : ℝ) := by
  intro i
  have h : (L0175Cq i).toQ ≤ (L0175Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0175Hwlo : ∀ i, ((L0175Cq i).toQ : ℝ) - ((L0175Lo i).toQ : ℝ) ≤ ((L0175Wq i).toQ : ℝ) := by
  intro i
  have h : (L0175Cq i).toQ - (L0175Lo i).toQ ≤ (L0175Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0175Hwhi : ∀ i, ((L0175Hi i).toQ : ℝ) - ((L0175Cq i).toQ : ℝ) ≤ ((L0175Wq i).toQ : ℝ) := by
  intro i
  have h : (L0175Hi i).toQ - (L0175Cq i).toQ ≤ (L0175Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0175Ctx : NLCtx L0175Cert :=
  mkCtx L0175Cert L0175Hlo L0175Hhi L0175Hwlo L0175Hwhi

/-- **The packed terminal accepts `L0175`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0175Term : pCheckTerm L0175W L0175Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0175TermPos : ∀ x ∈ L0175Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0175Ctx) L0175W_le L0175W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0175Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0175Shape pshapes_len)
    L0175Shape hpos hfoldPS L0175Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0175Bank {x : Fin 6 → ℝ} (hx : x ∈ L0175Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0175TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
