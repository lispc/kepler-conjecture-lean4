/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_126 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2016 -/

def L2016Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2016Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2016Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2016Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2016Cert : NLICert6 := mkRad2Cert L2016Lo L2016Hi L2016Cq L2016Wq

def L2016W : Fin 6 → PInt := rad2W L2016Cert

theorem L2016W_le : ∀ i, (L2016Cert.wq i).toQ ≤ (L2016W i).toQ := rad2W_le _

theorem L2016W_nonneg : ∀ i, 0 ≤ (L2016Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2016Wq i).toQ := by fin_cases i <;> norm_num [L2016Wq, QR.toQ]
  exact h

theorem L2016Shape : L2016Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2016Hlo : ∀ i, ((L2016Lo i).toQ : ℝ) ≤ ((L2016Cq i).toQ : ℝ) := by
  intro i
  have h : (L2016Lo i).toQ ≤ (L2016Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2016Hhi : ∀ i, ((L2016Cq i).toQ : ℝ) ≤ ((L2016Hi i).toQ : ℝ) := by
  intro i
  have h : (L2016Cq i).toQ ≤ (L2016Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2016Hwlo : ∀ i, ((L2016Cq i).toQ : ℝ) - ((L2016Lo i).toQ : ℝ) ≤ ((L2016Wq i).toQ : ℝ) := by
  intro i
  have h : (L2016Cq i).toQ - (L2016Lo i).toQ ≤ (L2016Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2016Hwhi : ∀ i, ((L2016Hi i).toQ : ℝ) - ((L2016Cq i).toQ : ℝ) ≤ ((L2016Wq i).toQ : ℝ) := by
  intro i
  have h : (L2016Hi i).toQ - (L2016Cq i).toQ ≤ (L2016Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2016Ctx : NLCtx L2016Cert :=
  mkCtx L2016Cert L2016Hlo L2016Hhi L2016Hwlo L2016Hwhi

/-- **The packed terminal accepts `L2016`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2016Term : pCheckTerm L2016W L2016Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2016TermPos : ∀ x ∈ L2016Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2016Ctx) L2016W_le L2016W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2016Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2016Shape pshapes_len)
    L2016Shape hpos hfoldPS L2016Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2016Bank {x : Fin 6 → ℝ} (hx : x ∈ L2016Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2016TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2017 -/

def L2017Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2017Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2017Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2017Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2017Cert : NLICert6 := mkRad2Cert L2017Lo L2017Hi L2017Cq L2017Wq

def L2017W : Fin 6 → PInt := rad2W L2017Cert

theorem L2017W_le : ∀ i, (L2017Cert.wq i).toQ ≤ (L2017W i).toQ := rad2W_le _

theorem L2017W_nonneg : ∀ i, 0 ≤ (L2017Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2017Wq i).toQ := by fin_cases i <;> norm_num [L2017Wq, QR.toQ]
  exact h

theorem L2017Shape : L2017Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2017Hlo : ∀ i, ((L2017Lo i).toQ : ℝ) ≤ ((L2017Cq i).toQ : ℝ) := by
  intro i
  have h : (L2017Lo i).toQ ≤ (L2017Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2017Hhi : ∀ i, ((L2017Cq i).toQ : ℝ) ≤ ((L2017Hi i).toQ : ℝ) := by
  intro i
  have h : (L2017Cq i).toQ ≤ (L2017Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2017Hwlo : ∀ i, ((L2017Cq i).toQ : ℝ) - ((L2017Lo i).toQ : ℝ) ≤ ((L2017Wq i).toQ : ℝ) := by
  intro i
  have h : (L2017Cq i).toQ - (L2017Lo i).toQ ≤ (L2017Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2017Hwhi : ∀ i, ((L2017Hi i).toQ : ℝ) - ((L2017Cq i).toQ : ℝ) ≤ ((L2017Wq i).toQ : ℝ) := by
  intro i
  have h : (L2017Hi i).toQ - (L2017Cq i).toQ ≤ (L2017Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2017Ctx : NLCtx L2017Cert :=
  mkCtx L2017Cert L2017Hlo L2017Hhi L2017Hwlo L2017Hwhi

/-- **The packed terminal accepts `L2017`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2017Term : pCheckTerm L2017W L2017Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2017TermPos : ∀ x ∈ L2017Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2017Ctx) L2017W_le L2017W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2017Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2017Shape pshapes_len)
    L2017Shape hpos hfoldPS L2017Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2017Bank {x : Fin 6 → ℝ} (hx : x ∈ L2017Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2017TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2018 -/

def L2018Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2018Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2018Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2018Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2018Cert : NLICert6 := mkRad2Cert L2018Lo L2018Hi L2018Cq L2018Wq

def L2018W : Fin 6 → PInt := rad2W L2018Cert

theorem L2018W_le : ∀ i, (L2018Cert.wq i).toQ ≤ (L2018W i).toQ := rad2W_le _

theorem L2018W_nonneg : ∀ i, 0 ≤ (L2018Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2018Wq i).toQ := by fin_cases i <;> norm_num [L2018Wq, QR.toQ]
  exact h

theorem L2018Shape : L2018Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2018Hlo : ∀ i, ((L2018Lo i).toQ : ℝ) ≤ ((L2018Cq i).toQ : ℝ) := by
  intro i
  have h : (L2018Lo i).toQ ≤ (L2018Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2018Hhi : ∀ i, ((L2018Cq i).toQ : ℝ) ≤ ((L2018Hi i).toQ : ℝ) := by
  intro i
  have h : (L2018Cq i).toQ ≤ (L2018Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2018Hwlo : ∀ i, ((L2018Cq i).toQ : ℝ) - ((L2018Lo i).toQ : ℝ) ≤ ((L2018Wq i).toQ : ℝ) := by
  intro i
  have h : (L2018Cq i).toQ - (L2018Lo i).toQ ≤ (L2018Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2018Hwhi : ∀ i, ((L2018Hi i).toQ : ℝ) - ((L2018Cq i).toQ : ℝ) ≤ ((L2018Wq i).toQ : ℝ) := by
  intro i
  have h : (L2018Hi i).toQ - (L2018Cq i).toQ ≤ (L2018Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2018Ctx : NLCtx L2018Cert :=
  mkCtx L2018Cert L2018Hlo L2018Hhi L2018Hwlo L2018Hwhi

/-- **The packed terminal accepts `L2018`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2018Term : pCheckTerm L2018W L2018Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2018TermPos : ∀ x ∈ L2018Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2018Ctx) L2018W_le L2018W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2018Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2018Shape pshapes_len)
    L2018Shape hpos hfoldPS L2018Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2018Bank {x : Fin 6 → ℝ} (hx : x ∈ L2018Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2018TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2019 -/

def L2019Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2019Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2019Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2019Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2019Cert : NLICert6 := mkRad2Cert L2019Lo L2019Hi L2019Cq L2019Wq

def L2019W : Fin 6 → PInt := rad2W L2019Cert

theorem L2019W_le : ∀ i, (L2019Cert.wq i).toQ ≤ (L2019W i).toQ := rad2W_le _

theorem L2019W_nonneg : ∀ i, 0 ≤ (L2019Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2019Wq i).toQ := by fin_cases i <;> norm_num [L2019Wq, QR.toQ]
  exact h

theorem L2019Shape : L2019Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2019Hlo : ∀ i, ((L2019Lo i).toQ : ℝ) ≤ ((L2019Cq i).toQ : ℝ) := by
  intro i
  have h : (L2019Lo i).toQ ≤ (L2019Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2019Hhi : ∀ i, ((L2019Cq i).toQ : ℝ) ≤ ((L2019Hi i).toQ : ℝ) := by
  intro i
  have h : (L2019Cq i).toQ ≤ (L2019Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2019Hwlo : ∀ i, ((L2019Cq i).toQ : ℝ) - ((L2019Lo i).toQ : ℝ) ≤ ((L2019Wq i).toQ : ℝ) := by
  intro i
  have h : (L2019Cq i).toQ - (L2019Lo i).toQ ≤ (L2019Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2019Hwhi : ∀ i, ((L2019Hi i).toQ : ℝ) - ((L2019Cq i).toQ : ℝ) ≤ ((L2019Wq i).toQ : ℝ) := by
  intro i
  have h : (L2019Hi i).toQ - (L2019Cq i).toQ ≤ (L2019Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2019Ctx : NLCtx L2019Cert :=
  mkCtx L2019Cert L2019Hlo L2019Hhi L2019Hwlo L2019Hwhi

/-- **The packed terminal accepts `L2019`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2019Term : pCheckTerm L2019W L2019Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2019TermPos : ∀ x ∈ L2019Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2019Ctx) L2019W_le L2019W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2019Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2019Shape pshapes_len)
    L2019Shape hpos hfoldPS L2019Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2019Bank {x : Fin 6 → ℝ} (hx : x ∈ L2019Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2019TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2020 -/

def L2020Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2020Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2020Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2020Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2020Cert : NLICert6 := mkRad2Cert L2020Lo L2020Hi L2020Cq L2020Wq

def L2020W : Fin 6 → PInt := rad2W L2020Cert

theorem L2020W_le : ∀ i, (L2020Cert.wq i).toQ ≤ (L2020W i).toQ := rad2W_le _

theorem L2020W_nonneg : ∀ i, 0 ≤ (L2020Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2020Wq i).toQ := by fin_cases i <;> norm_num [L2020Wq, QR.toQ]
  exact h

theorem L2020Shape : L2020Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2020Hlo : ∀ i, ((L2020Lo i).toQ : ℝ) ≤ ((L2020Cq i).toQ : ℝ) := by
  intro i
  have h : (L2020Lo i).toQ ≤ (L2020Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2020Hhi : ∀ i, ((L2020Cq i).toQ : ℝ) ≤ ((L2020Hi i).toQ : ℝ) := by
  intro i
  have h : (L2020Cq i).toQ ≤ (L2020Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2020Hwlo : ∀ i, ((L2020Cq i).toQ : ℝ) - ((L2020Lo i).toQ : ℝ) ≤ ((L2020Wq i).toQ : ℝ) := by
  intro i
  have h : (L2020Cq i).toQ - (L2020Lo i).toQ ≤ (L2020Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2020Hwhi : ∀ i, ((L2020Hi i).toQ : ℝ) - ((L2020Cq i).toQ : ℝ) ≤ ((L2020Wq i).toQ : ℝ) := by
  intro i
  have h : (L2020Hi i).toQ - (L2020Cq i).toQ ≤ (L2020Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2020Ctx : NLCtx L2020Cert :=
  mkCtx L2020Cert L2020Hlo L2020Hhi L2020Hwlo L2020Hwhi

/-- **The packed terminal accepts `L2020`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2020Term : pCheckTerm L2020W L2020Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2020TermPos : ∀ x ∈ L2020Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2020Ctx) L2020W_le L2020W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2020Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2020Shape pshapes_len)
    L2020Shape hpos hfoldPS L2020Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2020Bank {x : Fin 6 → ℝ} (hx : x ∈ L2020Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2020TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2021 -/

def L2021Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2021Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2021Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2021Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2021Cert : NLICert6 := mkRad2Cert L2021Lo L2021Hi L2021Cq L2021Wq

def L2021W : Fin 6 → PInt := rad2W L2021Cert

theorem L2021W_le : ∀ i, (L2021Cert.wq i).toQ ≤ (L2021W i).toQ := rad2W_le _

theorem L2021W_nonneg : ∀ i, 0 ≤ (L2021Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2021Wq i).toQ := by fin_cases i <;> norm_num [L2021Wq, QR.toQ]
  exact h

theorem L2021Shape : L2021Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2021Hlo : ∀ i, ((L2021Lo i).toQ : ℝ) ≤ ((L2021Cq i).toQ : ℝ) := by
  intro i
  have h : (L2021Lo i).toQ ≤ (L2021Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2021Hhi : ∀ i, ((L2021Cq i).toQ : ℝ) ≤ ((L2021Hi i).toQ : ℝ) := by
  intro i
  have h : (L2021Cq i).toQ ≤ (L2021Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2021Hwlo : ∀ i, ((L2021Cq i).toQ : ℝ) - ((L2021Lo i).toQ : ℝ) ≤ ((L2021Wq i).toQ : ℝ) := by
  intro i
  have h : (L2021Cq i).toQ - (L2021Lo i).toQ ≤ (L2021Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2021Hwhi : ∀ i, ((L2021Hi i).toQ : ℝ) - ((L2021Cq i).toQ : ℝ) ≤ ((L2021Wq i).toQ : ℝ) := by
  intro i
  have h : (L2021Hi i).toQ - (L2021Cq i).toQ ≤ (L2021Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2021Ctx : NLCtx L2021Cert :=
  mkCtx L2021Cert L2021Hlo L2021Hhi L2021Hwlo L2021Hwhi

/-- **The packed terminal accepts `L2021`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2021Term : pCheckTerm L2021W L2021Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2021TermPos : ∀ x ∈ L2021Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2021Ctx) L2021W_le L2021W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2021Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2021Shape pshapes_len)
    L2021Shape hpos hfoldPS L2021Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2021Bank {x : Fin 6 → ℝ} (hx : x ∈ L2021Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2021TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2022 -/

def L2022Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2022Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2022Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2022Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2022Cert : NLICert6 := mkRad2Cert L2022Lo L2022Hi L2022Cq L2022Wq

def L2022W : Fin 6 → PInt := rad2W L2022Cert

theorem L2022W_le : ∀ i, (L2022Cert.wq i).toQ ≤ (L2022W i).toQ := rad2W_le _

theorem L2022W_nonneg : ∀ i, 0 ≤ (L2022Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2022Wq i).toQ := by fin_cases i <;> norm_num [L2022Wq, QR.toQ]
  exact h

theorem L2022Shape : L2022Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2022Hlo : ∀ i, ((L2022Lo i).toQ : ℝ) ≤ ((L2022Cq i).toQ : ℝ) := by
  intro i
  have h : (L2022Lo i).toQ ≤ (L2022Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2022Hhi : ∀ i, ((L2022Cq i).toQ : ℝ) ≤ ((L2022Hi i).toQ : ℝ) := by
  intro i
  have h : (L2022Cq i).toQ ≤ (L2022Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2022Hwlo : ∀ i, ((L2022Cq i).toQ : ℝ) - ((L2022Lo i).toQ : ℝ) ≤ ((L2022Wq i).toQ : ℝ) := by
  intro i
  have h : (L2022Cq i).toQ - (L2022Lo i).toQ ≤ (L2022Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2022Hwhi : ∀ i, ((L2022Hi i).toQ : ℝ) - ((L2022Cq i).toQ : ℝ) ≤ ((L2022Wq i).toQ : ℝ) := by
  intro i
  have h : (L2022Hi i).toQ - (L2022Cq i).toQ ≤ (L2022Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2022Ctx : NLCtx L2022Cert :=
  mkCtx L2022Cert L2022Hlo L2022Hhi L2022Hwlo L2022Hwhi

/-- **The packed terminal accepts `L2022`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2022Term : pCheckTerm L2022W L2022Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2022TermPos : ∀ x ∈ L2022Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2022Ctx) L2022W_le L2022W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2022Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2022Shape pshapes_len)
    L2022Shape hpos hfoldPS L2022Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2022Bank {x : Fin 6 → ℝ} (hx : x ∈ L2022Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2022TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2023 -/

def L2023Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L2023Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2023Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2023Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2023Cert : NLICert6 := mkRad2Cert L2023Lo L2023Hi L2023Cq L2023Wq

def L2023W : Fin 6 → PInt := rad2W L2023Cert

theorem L2023W_le : ∀ i, (L2023Cert.wq i).toQ ≤ (L2023W i).toQ := rad2W_le _

theorem L2023W_nonneg : ∀ i, 0 ≤ (L2023Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2023Wq i).toQ := by fin_cases i <;> norm_num [L2023Wq, QR.toQ]
  exact h

theorem L2023Shape : L2023Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2023Hlo : ∀ i, ((L2023Lo i).toQ : ℝ) ≤ ((L2023Cq i).toQ : ℝ) := by
  intro i
  have h : (L2023Lo i).toQ ≤ (L2023Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2023Hhi : ∀ i, ((L2023Cq i).toQ : ℝ) ≤ ((L2023Hi i).toQ : ℝ) := by
  intro i
  have h : (L2023Cq i).toQ ≤ (L2023Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2023Hwlo : ∀ i, ((L2023Cq i).toQ : ℝ) - ((L2023Lo i).toQ : ℝ) ≤ ((L2023Wq i).toQ : ℝ) := by
  intro i
  have h : (L2023Cq i).toQ - (L2023Lo i).toQ ≤ (L2023Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2023Hwhi : ∀ i, ((L2023Hi i).toQ : ℝ) - ((L2023Cq i).toQ : ℝ) ≤ ((L2023Wq i).toQ : ℝ) := by
  intro i
  have h : (L2023Hi i).toQ - (L2023Cq i).toQ ≤ (L2023Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2023Ctx : NLCtx L2023Cert :=
  mkCtx L2023Cert L2023Hlo L2023Hhi L2023Hwlo L2023Hwhi

/-- **The packed terminal accepts `L2023`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2023Term : pCheckTerm L2023W L2023Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2023TermPos : ∀ x ∈ L2023Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2023Ctx) L2023W_le L2023W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2023Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2023Shape pshapes_len)
    L2023Shape hpos hfoldPS L2023Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2023Bank {x : Fin 6 → ℝ} (hx : x ∈ L2023Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2023TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2024 -/

def L2024Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2024Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2024Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2024Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2024Cert : NLICert6 := mkRad2Cert L2024Lo L2024Hi L2024Cq L2024Wq

def L2024W : Fin 6 → PInt := rad2W L2024Cert

theorem L2024W_le : ∀ i, (L2024Cert.wq i).toQ ≤ (L2024W i).toQ := rad2W_le _

theorem L2024W_nonneg : ∀ i, 0 ≤ (L2024Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2024Wq i).toQ := by fin_cases i <;> norm_num [L2024Wq, QR.toQ]
  exact h

theorem L2024Shape : L2024Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2024Hlo : ∀ i, ((L2024Lo i).toQ : ℝ) ≤ ((L2024Cq i).toQ : ℝ) := by
  intro i
  have h : (L2024Lo i).toQ ≤ (L2024Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2024Hhi : ∀ i, ((L2024Cq i).toQ : ℝ) ≤ ((L2024Hi i).toQ : ℝ) := by
  intro i
  have h : (L2024Cq i).toQ ≤ (L2024Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2024Hwlo : ∀ i, ((L2024Cq i).toQ : ℝ) - ((L2024Lo i).toQ : ℝ) ≤ ((L2024Wq i).toQ : ℝ) := by
  intro i
  have h : (L2024Cq i).toQ - (L2024Lo i).toQ ≤ (L2024Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2024Hwhi : ∀ i, ((L2024Hi i).toQ : ℝ) - ((L2024Cq i).toQ : ℝ) ≤ ((L2024Wq i).toQ : ℝ) := by
  intro i
  have h : (L2024Hi i).toQ - (L2024Cq i).toQ ≤ (L2024Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2024Ctx : NLCtx L2024Cert :=
  mkCtx L2024Cert L2024Hlo L2024Hhi L2024Hwlo L2024Hwhi

/-- **The packed terminal accepts `L2024`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2024Term : pCheckTerm L2024W L2024Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2024TermPos : ∀ x ∈ L2024Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2024Ctx) L2024W_le L2024W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2024Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2024Shape pshapes_len)
    L2024Shape hpos hfoldPS L2024Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2024Bank {x : Fin 6 → ℝ} (hx : x ∈ L2024Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2024TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2025 -/

def L2025Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2025Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2025Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2025Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2025Cert : NLICert6 := mkRad2Cert L2025Lo L2025Hi L2025Cq L2025Wq

def L2025W : Fin 6 → PInt := rad2W L2025Cert

theorem L2025W_le : ∀ i, (L2025Cert.wq i).toQ ≤ (L2025W i).toQ := rad2W_le _

theorem L2025W_nonneg : ∀ i, 0 ≤ (L2025Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2025Wq i).toQ := by fin_cases i <;> norm_num [L2025Wq, QR.toQ]
  exact h

theorem L2025Shape : L2025Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2025Hlo : ∀ i, ((L2025Lo i).toQ : ℝ) ≤ ((L2025Cq i).toQ : ℝ) := by
  intro i
  have h : (L2025Lo i).toQ ≤ (L2025Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2025Hhi : ∀ i, ((L2025Cq i).toQ : ℝ) ≤ ((L2025Hi i).toQ : ℝ) := by
  intro i
  have h : (L2025Cq i).toQ ≤ (L2025Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2025Hwlo : ∀ i, ((L2025Cq i).toQ : ℝ) - ((L2025Lo i).toQ : ℝ) ≤ ((L2025Wq i).toQ : ℝ) := by
  intro i
  have h : (L2025Cq i).toQ - (L2025Lo i).toQ ≤ (L2025Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2025Hwhi : ∀ i, ((L2025Hi i).toQ : ℝ) - ((L2025Cq i).toQ : ℝ) ≤ ((L2025Wq i).toQ : ℝ) := by
  intro i
  have h : (L2025Hi i).toQ - (L2025Cq i).toQ ≤ (L2025Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2025Ctx : NLCtx L2025Cert :=
  mkCtx L2025Cert L2025Hlo L2025Hhi L2025Hwlo L2025Hwhi

/-- **The packed terminal accepts `L2025`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2025Term : pCheckTerm L2025W L2025Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2025TermPos : ∀ x ∈ L2025Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2025Ctx) L2025W_le L2025W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2025Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2025Shape pshapes_len)
    L2025Shape hpos hfoldPS L2025Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2025Bank {x : Fin 6 → ℝ} (hx : x ∈ L2025Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2025TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2026 -/

def L2026Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2026Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2026Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2026Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2026Cert : NLICert6 := mkRad2Cert L2026Lo L2026Hi L2026Cq L2026Wq

def L2026W : Fin 6 → PInt := rad2W L2026Cert

theorem L2026W_le : ∀ i, (L2026Cert.wq i).toQ ≤ (L2026W i).toQ := rad2W_le _

theorem L2026W_nonneg : ∀ i, 0 ≤ (L2026Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2026Wq i).toQ := by fin_cases i <;> norm_num [L2026Wq, QR.toQ]
  exact h

theorem L2026Shape : L2026Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2026Hlo : ∀ i, ((L2026Lo i).toQ : ℝ) ≤ ((L2026Cq i).toQ : ℝ) := by
  intro i
  have h : (L2026Lo i).toQ ≤ (L2026Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2026Hhi : ∀ i, ((L2026Cq i).toQ : ℝ) ≤ ((L2026Hi i).toQ : ℝ) := by
  intro i
  have h : (L2026Cq i).toQ ≤ (L2026Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2026Hwlo : ∀ i, ((L2026Cq i).toQ : ℝ) - ((L2026Lo i).toQ : ℝ) ≤ ((L2026Wq i).toQ : ℝ) := by
  intro i
  have h : (L2026Cq i).toQ - (L2026Lo i).toQ ≤ (L2026Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2026Hwhi : ∀ i, ((L2026Hi i).toQ : ℝ) - ((L2026Cq i).toQ : ℝ) ≤ ((L2026Wq i).toQ : ℝ) := by
  intro i
  have h : (L2026Hi i).toQ - (L2026Cq i).toQ ≤ (L2026Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2026Ctx : NLCtx L2026Cert :=
  mkCtx L2026Cert L2026Hlo L2026Hhi L2026Hwlo L2026Hwhi

/-- **The packed terminal accepts `L2026`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2026Term : pCheckTerm L2026W L2026Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2026TermPos : ∀ x ∈ L2026Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2026Ctx) L2026W_le L2026W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2026Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2026Shape pshapes_len)
    L2026Shape hpos hfoldPS L2026Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2026Bank {x : Fin 6 → ℝ} (hx : x ∈ L2026Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2026TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2027 -/

def L2027Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L2027Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2027Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2027Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2027Cert : NLICert6 := mkRad2Cert L2027Lo L2027Hi L2027Cq L2027Wq

def L2027W : Fin 6 → PInt := rad2W L2027Cert

theorem L2027W_le : ∀ i, (L2027Cert.wq i).toQ ≤ (L2027W i).toQ := rad2W_le _

theorem L2027W_nonneg : ∀ i, 0 ≤ (L2027Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2027Wq i).toQ := by fin_cases i <;> norm_num [L2027Wq, QR.toQ]
  exact h

theorem L2027Shape : L2027Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2027Hlo : ∀ i, ((L2027Lo i).toQ : ℝ) ≤ ((L2027Cq i).toQ : ℝ) := by
  intro i
  have h : (L2027Lo i).toQ ≤ (L2027Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2027Hhi : ∀ i, ((L2027Cq i).toQ : ℝ) ≤ ((L2027Hi i).toQ : ℝ) := by
  intro i
  have h : (L2027Cq i).toQ ≤ (L2027Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2027Hwlo : ∀ i, ((L2027Cq i).toQ : ℝ) - ((L2027Lo i).toQ : ℝ) ≤ ((L2027Wq i).toQ : ℝ) := by
  intro i
  have h : (L2027Cq i).toQ - (L2027Lo i).toQ ≤ (L2027Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2027Hwhi : ∀ i, ((L2027Hi i).toQ : ℝ) - ((L2027Cq i).toQ : ℝ) ≤ ((L2027Wq i).toQ : ℝ) := by
  intro i
  have h : (L2027Hi i).toQ - (L2027Cq i).toQ ≤ (L2027Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2027Ctx : NLCtx L2027Cert :=
  mkCtx L2027Cert L2027Hlo L2027Hhi L2027Hwlo L2027Hwhi

/-- **The packed terminal accepts `L2027`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2027Term : pCheckTerm L2027W L2027Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2027TermPos : ∀ x ∈ L2027Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2027Ctx) L2027W_le L2027W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2027Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2027Shape pshapes_len)
    L2027Shape hpos hfoldPS L2027Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2027Bank {x : Fin 6 → ℝ} (hx : x ∈ L2027Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2027TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2028 -/

def L2028Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2028Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2028Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2028Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2028Cert : NLICert6 := mkRad2Cert L2028Lo L2028Hi L2028Cq L2028Wq

def L2028W : Fin 6 → PInt := rad2W L2028Cert

theorem L2028W_le : ∀ i, (L2028Cert.wq i).toQ ≤ (L2028W i).toQ := rad2W_le _

theorem L2028W_nonneg : ∀ i, 0 ≤ (L2028Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2028Wq i).toQ := by fin_cases i <;> norm_num [L2028Wq, QR.toQ]
  exact h

theorem L2028Shape : L2028Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2028Hlo : ∀ i, ((L2028Lo i).toQ : ℝ) ≤ ((L2028Cq i).toQ : ℝ) := by
  intro i
  have h : (L2028Lo i).toQ ≤ (L2028Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2028Hhi : ∀ i, ((L2028Cq i).toQ : ℝ) ≤ ((L2028Hi i).toQ : ℝ) := by
  intro i
  have h : (L2028Cq i).toQ ≤ (L2028Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2028Hwlo : ∀ i, ((L2028Cq i).toQ : ℝ) - ((L2028Lo i).toQ : ℝ) ≤ ((L2028Wq i).toQ : ℝ) := by
  intro i
  have h : (L2028Cq i).toQ - (L2028Lo i).toQ ≤ (L2028Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2028Hwhi : ∀ i, ((L2028Hi i).toQ : ℝ) - ((L2028Cq i).toQ : ℝ) ≤ ((L2028Wq i).toQ : ℝ) := by
  intro i
  have h : (L2028Hi i).toQ - (L2028Cq i).toQ ≤ (L2028Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2028Ctx : NLCtx L2028Cert :=
  mkCtx L2028Cert L2028Hlo L2028Hhi L2028Hwlo L2028Hwhi

/-- **The packed terminal accepts `L2028`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2028Term : pCheckTerm L2028W L2028Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2028TermPos : ∀ x ∈ L2028Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2028Ctx) L2028W_le L2028W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2028Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2028Shape pshapes_len)
    L2028Shape hpos hfoldPS L2028Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2028Bank {x : Fin 6 → ℝ} (hx : x ∈ L2028Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2028TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2029 -/

def L2029Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2029Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2029Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2029Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2029Cert : NLICert6 := mkRad2Cert L2029Lo L2029Hi L2029Cq L2029Wq

def L2029W : Fin 6 → PInt := rad2W L2029Cert

theorem L2029W_le : ∀ i, (L2029Cert.wq i).toQ ≤ (L2029W i).toQ := rad2W_le _

theorem L2029W_nonneg : ∀ i, 0 ≤ (L2029Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2029Wq i).toQ := by fin_cases i <;> norm_num [L2029Wq, QR.toQ]
  exact h

theorem L2029Shape : L2029Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2029Hlo : ∀ i, ((L2029Lo i).toQ : ℝ) ≤ ((L2029Cq i).toQ : ℝ) := by
  intro i
  have h : (L2029Lo i).toQ ≤ (L2029Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2029Hhi : ∀ i, ((L2029Cq i).toQ : ℝ) ≤ ((L2029Hi i).toQ : ℝ) := by
  intro i
  have h : (L2029Cq i).toQ ≤ (L2029Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2029Hwlo : ∀ i, ((L2029Cq i).toQ : ℝ) - ((L2029Lo i).toQ : ℝ) ≤ ((L2029Wq i).toQ : ℝ) := by
  intro i
  have h : (L2029Cq i).toQ - (L2029Lo i).toQ ≤ (L2029Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2029Hwhi : ∀ i, ((L2029Hi i).toQ : ℝ) - ((L2029Cq i).toQ : ℝ) ≤ ((L2029Wq i).toQ : ℝ) := by
  intro i
  have h : (L2029Hi i).toQ - (L2029Cq i).toQ ≤ (L2029Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2029Ctx : NLCtx L2029Cert :=
  mkCtx L2029Cert L2029Hlo L2029Hhi L2029Hwlo L2029Hwhi

/-- **The packed terminal accepts `L2029`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2029Term : pCheckTerm L2029W L2029Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2029TermPos : ∀ x ∈ L2029Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2029Ctx) L2029W_le L2029W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2029Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2029Shape pshapes_len)
    L2029Shape hpos hfoldPS L2029Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2029Bank {x : Fin 6 → ℝ} (hx : x ∈ L2029Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2029TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2030 -/

def L2030Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2030Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2030Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2030Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2030Cert : NLICert6 := mkRad2Cert L2030Lo L2030Hi L2030Cq L2030Wq

def L2030W : Fin 6 → PInt := rad2W L2030Cert

theorem L2030W_le : ∀ i, (L2030Cert.wq i).toQ ≤ (L2030W i).toQ := rad2W_le _

theorem L2030W_nonneg : ∀ i, 0 ≤ (L2030Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2030Wq i).toQ := by fin_cases i <;> norm_num [L2030Wq, QR.toQ]
  exact h

theorem L2030Shape : L2030Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2030Hlo : ∀ i, ((L2030Lo i).toQ : ℝ) ≤ ((L2030Cq i).toQ : ℝ) := by
  intro i
  have h : (L2030Lo i).toQ ≤ (L2030Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2030Hhi : ∀ i, ((L2030Cq i).toQ : ℝ) ≤ ((L2030Hi i).toQ : ℝ) := by
  intro i
  have h : (L2030Cq i).toQ ≤ (L2030Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2030Hwlo : ∀ i, ((L2030Cq i).toQ : ℝ) - ((L2030Lo i).toQ : ℝ) ≤ ((L2030Wq i).toQ : ℝ) := by
  intro i
  have h : (L2030Cq i).toQ - (L2030Lo i).toQ ≤ (L2030Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2030Hwhi : ∀ i, ((L2030Hi i).toQ : ℝ) - ((L2030Cq i).toQ : ℝ) ≤ ((L2030Wq i).toQ : ℝ) := by
  intro i
  have h : (L2030Hi i).toQ - (L2030Cq i).toQ ≤ (L2030Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2030Ctx : NLCtx L2030Cert :=
  mkCtx L2030Cert L2030Hlo L2030Hhi L2030Hwlo L2030Hwhi

/-- **The packed terminal accepts `L2030`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2030Term : pCheckTerm L2030W L2030Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2030TermPos : ∀ x ∈ L2030Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2030Ctx) L2030W_le L2030W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2030Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2030Shape pshapes_len)
    L2030Shape hpos hfoldPS L2030Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2030Bank {x : Fin 6 → ℝ} (hx : x ∈ L2030Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2030TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2031 -/

def L2031Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2031Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2031Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2031Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2031Cert : NLICert6 := mkRad2Cert L2031Lo L2031Hi L2031Cq L2031Wq

def L2031W : Fin 6 → PInt := rad2W L2031Cert

theorem L2031W_le : ∀ i, (L2031Cert.wq i).toQ ≤ (L2031W i).toQ := rad2W_le _

theorem L2031W_nonneg : ∀ i, 0 ≤ (L2031Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2031Wq i).toQ := by fin_cases i <;> norm_num [L2031Wq, QR.toQ]
  exact h

theorem L2031Shape : L2031Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2031Hlo : ∀ i, ((L2031Lo i).toQ : ℝ) ≤ ((L2031Cq i).toQ : ℝ) := by
  intro i
  have h : (L2031Lo i).toQ ≤ (L2031Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2031Hhi : ∀ i, ((L2031Cq i).toQ : ℝ) ≤ ((L2031Hi i).toQ : ℝ) := by
  intro i
  have h : (L2031Cq i).toQ ≤ (L2031Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2031Hwlo : ∀ i, ((L2031Cq i).toQ : ℝ) - ((L2031Lo i).toQ : ℝ) ≤ ((L2031Wq i).toQ : ℝ) := by
  intro i
  have h : (L2031Cq i).toQ - (L2031Lo i).toQ ≤ (L2031Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2031Hwhi : ∀ i, ((L2031Hi i).toQ : ℝ) - ((L2031Cq i).toQ : ℝ) ≤ ((L2031Wq i).toQ : ℝ) := by
  intro i
  have h : (L2031Hi i).toQ - (L2031Cq i).toQ ≤ (L2031Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2031Ctx : NLCtx L2031Cert :=
  mkCtx L2031Cert L2031Hlo L2031Hhi L2031Hwlo L2031Hwhi

/-- **The packed terminal accepts `L2031`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2031Term : pCheckTerm L2031W L2031Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2031TermPos : ∀ x ∈ L2031Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2031Ctx) L2031W_le L2031W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2031Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2031Shape pshapes_len)
    L2031Shape hpos hfoldPS L2031Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2031Bank {x : Fin 6 → ℝ} (hx : x ∈ L2031Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2031TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
