/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_208 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3328 -/

def L3328Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3328Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3328Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3328Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3328Cert : NLICert6 := mkRad2Cert L3328Lo L3328Hi L3328Cq L3328Wq

def L3328W : Fin 6 → PInt := rad2W L3328Cert

theorem L3328W_le : ∀ i, (L3328Cert.wq i).toQ ≤ (L3328W i).toQ := rad2W_le _

theorem L3328W_nonneg : ∀ i, 0 ≤ (L3328Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3328Wq i).toQ := by fin_cases i <;> norm_num [L3328Wq, QR.toQ]
  exact h

theorem L3328Shape : L3328Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3328Hlo : ∀ i, ((L3328Lo i).toQ : ℝ) ≤ ((L3328Cq i).toQ : ℝ) := by
  intro i
  have h : (L3328Lo i).toQ ≤ (L3328Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3328Hhi : ∀ i, ((L3328Cq i).toQ : ℝ) ≤ ((L3328Hi i).toQ : ℝ) := by
  intro i
  have h : (L3328Cq i).toQ ≤ (L3328Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3328Hwlo : ∀ i, ((L3328Cq i).toQ : ℝ) - ((L3328Lo i).toQ : ℝ) ≤ ((L3328Wq i).toQ : ℝ) := by
  intro i
  have h : (L3328Cq i).toQ - (L3328Lo i).toQ ≤ (L3328Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3328Hwhi : ∀ i, ((L3328Hi i).toQ : ℝ) - ((L3328Cq i).toQ : ℝ) ≤ ((L3328Wq i).toQ : ℝ) := by
  intro i
  have h : (L3328Hi i).toQ - (L3328Cq i).toQ ≤ (L3328Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3328Ctx : NLCtx L3328Cert :=
  mkCtx L3328Cert L3328Hlo L3328Hhi L3328Hwlo L3328Hwhi

/-- **The packed terminal accepts `L3328`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3328Term : pCheckTerm L3328W L3328Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3328TermPos : ∀ x ∈ L3328Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3328Ctx) L3328W_le L3328W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3328Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3328Shape pshapes_len)
    L3328Shape hpos hfoldPS L3328Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3328Bank {x : Fin 6 → ℝ} (hx : x ∈ L3328Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3328TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3329 -/

def L3329Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3329Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3329Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3329Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3329Cert : NLICert6 := mkRad2Cert L3329Lo L3329Hi L3329Cq L3329Wq

def L3329W : Fin 6 → PInt := rad2W L3329Cert

theorem L3329W_le : ∀ i, (L3329Cert.wq i).toQ ≤ (L3329W i).toQ := rad2W_le _

theorem L3329W_nonneg : ∀ i, 0 ≤ (L3329Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3329Wq i).toQ := by fin_cases i <;> norm_num [L3329Wq, QR.toQ]
  exact h

theorem L3329Shape : L3329Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3329Hlo : ∀ i, ((L3329Lo i).toQ : ℝ) ≤ ((L3329Cq i).toQ : ℝ) := by
  intro i
  have h : (L3329Lo i).toQ ≤ (L3329Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3329Hhi : ∀ i, ((L3329Cq i).toQ : ℝ) ≤ ((L3329Hi i).toQ : ℝ) := by
  intro i
  have h : (L3329Cq i).toQ ≤ (L3329Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3329Hwlo : ∀ i, ((L3329Cq i).toQ : ℝ) - ((L3329Lo i).toQ : ℝ) ≤ ((L3329Wq i).toQ : ℝ) := by
  intro i
  have h : (L3329Cq i).toQ - (L3329Lo i).toQ ≤ (L3329Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3329Hwhi : ∀ i, ((L3329Hi i).toQ : ℝ) - ((L3329Cq i).toQ : ℝ) ≤ ((L3329Wq i).toQ : ℝ) := by
  intro i
  have h : (L3329Hi i).toQ - (L3329Cq i).toQ ≤ (L3329Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3329Ctx : NLCtx L3329Cert :=
  mkCtx L3329Cert L3329Hlo L3329Hhi L3329Hwlo L3329Hwhi

/-- **The packed terminal accepts `L3329`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3329Term : pCheckTerm L3329W L3329Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3329TermPos : ∀ x ∈ L3329Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3329Ctx) L3329W_le L3329W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3329Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3329Shape pshapes_len)
    L3329Shape hpos hfoldPS L3329Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3329Bank {x : Fin 6 → ℝ} (hx : x ∈ L3329Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3329TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3330 -/

def L3330Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3330Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3330Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3330Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3330Cert : NLICert6 := mkRad2Cert L3330Lo L3330Hi L3330Cq L3330Wq

def L3330W : Fin 6 → PInt := rad2W L3330Cert

theorem L3330W_le : ∀ i, (L3330Cert.wq i).toQ ≤ (L3330W i).toQ := rad2W_le _

theorem L3330W_nonneg : ∀ i, 0 ≤ (L3330Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3330Wq i).toQ := by fin_cases i <;> norm_num [L3330Wq, QR.toQ]
  exact h

theorem L3330Shape : L3330Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3330Hlo : ∀ i, ((L3330Lo i).toQ : ℝ) ≤ ((L3330Cq i).toQ : ℝ) := by
  intro i
  have h : (L3330Lo i).toQ ≤ (L3330Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3330Hhi : ∀ i, ((L3330Cq i).toQ : ℝ) ≤ ((L3330Hi i).toQ : ℝ) := by
  intro i
  have h : (L3330Cq i).toQ ≤ (L3330Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3330Hwlo : ∀ i, ((L3330Cq i).toQ : ℝ) - ((L3330Lo i).toQ : ℝ) ≤ ((L3330Wq i).toQ : ℝ) := by
  intro i
  have h : (L3330Cq i).toQ - (L3330Lo i).toQ ≤ (L3330Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3330Hwhi : ∀ i, ((L3330Hi i).toQ : ℝ) - ((L3330Cq i).toQ : ℝ) ≤ ((L3330Wq i).toQ : ℝ) := by
  intro i
  have h : (L3330Hi i).toQ - (L3330Cq i).toQ ≤ (L3330Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3330Ctx : NLCtx L3330Cert :=
  mkCtx L3330Cert L3330Hlo L3330Hhi L3330Hwlo L3330Hwhi

/-- **The packed terminal accepts `L3330`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3330Term : pCheckTerm L3330W L3330Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3330TermPos : ∀ x ∈ L3330Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3330Ctx) L3330W_le L3330W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3330Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3330Shape pshapes_len)
    L3330Shape hpos hfoldPS L3330Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3330Bank {x : Fin 6 → ℝ} (hx : x ∈ L3330Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3330TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3331 -/

def L3331Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3331Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3331Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3331Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3331Cert : NLICert6 := mkRad2Cert L3331Lo L3331Hi L3331Cq L3331Wq

def L3331W : Fin 6 → PInt := rad2W L3331Cert

theorem L3331W_le : ∀ i, (L3331Cert.wq i).toQ ≤ (L3331W i).toQ := rad2W_le _

theorem L3331W_nonneg : ∀ i, 0 ≤ (L3331Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3331Wq i).toQ := by fin_cases i <;> norm_num [L3331Wq, QR.toQ]
  exact h

theorem L3331Shape : L3331Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3331Hlo : ∀ i, ((L3331Lo i).toQ : ℝ) ≤ ((L3331Cq i).toQ : ℝ) := by
  intro i
  have h : (L3331Lo i).toQ ≤ (L3331Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3331Hhi : ∀ i, ((L3331Cq i).toQ : ℝ) ≤ ((L3331Hi i).toQ : ℝ) := by
  intro i
  have h : (L3331Cq i).toQ ≤ (L3331Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3331Hwlo : ∀ i, ((L3331Cq i).toQ : ℝ) - ((L3331Lo i).toQ : ℝ) ≤ ((L3331Wq i).toQ : ℝ) := by
  intro i
  have h : (L3331Cq i).toQ - (L3331Lo i).toQ ≤ (L3331Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3331Hwhi : ∀ i, ((L3331Hi i).toQ : ℝ) - ((L3331Cq i).toQ : ℝ) ≤ ((L3331Wq i).toQ : ℝ) := by
  intro i
  have h : (L3331Hi i).toQ - (L3331Cq i).toQ ≤ (L3331Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3331Ctx : NLCtx L3331Cert :=
  mkCtx L3331Cert L3331Hlo L3331Hhi L3331Hwlo L3331Hwhi

/-- **The packed terminal accepts `L3331`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3331Term : pCheckTerm L3331W L3331Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3331TermPos : ∀ x ∈ L3331Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3331Ctx) L3331W_le L3331W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3331Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3331Shape pshapes_len)
    L3331Shape hpos hfoldPS L3331Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3331Bank {x : Fin 6 → ℝ} (hx : x ∈ L3331Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3331TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3332 -/

def L3332Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3332Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3332Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3332Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3332Cert : NLICert6 := mkRad2Cert L3332Lo L3332Hi L3332Cq L3332Wq

def L3332W : Fin 6 → PInt := rad2W L3332Cert

theorem L3332W_le : ∀ i, (L3332Cert.wq i).toQ ≤ (L3332W i).toQ := rad2W_le _

theorem L3332W_nonneg : ∀ i, 0 ≤ (L3332Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3332Wq i).toQ := by fin_cases i <;> norm_num [L3332Wq, QR.toQ]
  exact h

theorem L3332Shape : L3332Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3332Hlo : ∀ i, ((L3332Lo i).toQ : ℝ) ≤ ((L3332Cq i).toQ : ℝ) := by
  intro i
  have h : (L3332Lo i).toQ ≤ (L3332Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3332Hhi : ∀ i, ((L3332Cq i).toQ : ℝ) ≤ ((L3332Hi i).toQ : ℝ) := by
  intro i
  have h : (L3332Cq i).toQ ≤ (L3332Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3332Hwlo : ∀ i, ((L3332Cq i).toQ : ℝ) - ((L3332Lo i).toQ : ℝ) ≤ ((L3332Wq i).toQ : ℝ) := by
  intro i
  have h : (L3332Cq i).toQ - (L3332Lo i).toQ ≤ (L3332Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3332Hwhi : ∀ i, ((L3332Hi i).toQ : ℝ) - ((L3332Cq i).toQ : ℝ) ≤ ((L3332Wq i).toQ : ℝ) := by
  intro i
  have h : (L3332Hi i).toQ - (L3332Cq i).toQ ≤ (L3332Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3332Ctx : NLCtx L3332Cert :=
  mkCtx L3332Cert L3332Hlo L3332Hhi L3332Hwlo L3332Hwhi

/-- **The packed terminal accepts `L3332`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3332Term : pCheckTerm L3332W L3332Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3332TermPos : ∀ x ∈ L3332Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3332Ctx) L3332W_le L3332W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3332Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3332Shape pshapes_len)
    L3332Shape hpos hfoldPS L3332Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3332Bank {x : Fin 6 → ℝ} (hx : x ∈ L3332Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3332TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3333 -/

def L3333Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3333Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3333Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3333Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3333Cert : NLICert6 := mkRad2Cert L3333Lo L3333Hi L3333Cq L3333Wq

def L3333W : Fin 6 → PInt := rad2W L3333Cert

theorem L3333W_le : ∀ i, (L3333Cert.wq i).toQ ≤ (L3333W i).toQ := rad2W_le _

theorem L3333W_nonneg : ∀ i, 0 ≤ (L3333Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3333Wq i).toQ := by fin_cases i <;> norm_num [L3333Wq, QR.toQ]
  exact h

theorem L3333Shape : L3333Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3333Hlo : ∀ i, ((L3333Lo i).toQ : ℝ) ≤ ((L3333Cq i).toQ : ℝ) := by
  intro i
  have h : (L3333Lo i).toQ ≤ (L3333Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3333Hhi : ∀ i, ((L3333Cq i).toQ : ℝ) ≤ ((L3333Hi i).toQ : ℝ) := by
  intro i
  have h : (L3333Cq i).toQ ≤ (L3333Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3333Hwlo : ∀ i, ((L3333Cq i).toQ : ℝ) - ((L3333Lo i).toQ : ℝ) ≤ ((L3333Wq i).toQ : ℝ) := by
  intro i
  have h : (L3333Cq i).toQ - (L3333Lo i).toQ ≤ (L3333Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3333Hwhi : ∀ i, ((L3333Hi i).toQ : ℝ) - ((L3333Cq i).toQ : ℝ) ≤ ((L3333Wq i).toQ : ℝ) := by
  intro i
  have h : (L3333Hi i).toQ - (L3333Cq i).toQ ≤ (L3333Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3333Ctx : NLCtx L3333Cert :=
  mkCtx L3333Cert L3333Hlo L3333Hhi L3333Hwlo L3333Hwhi

/-- **The packed terminal accepts `L3333`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3333Term : pCheckTerm L3333W L3333Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3333TermPos : ∀ x ∈ L3333Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3333Ctx) L3333W_le L3333W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3333Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3333Shape pshapes_len)
    L3333Shape hpos hfoldPS L3333Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3333Bank {x : Fin 6 → ℝ} (hx : x ∈ L3333Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3333TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3334 -/

def L3334Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3334Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3334Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3334Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3334Cert : NLICert6 := mkRad2Cert L3334Lo L3334Hi L3334Cq L3334Wq

def L3334W : Fin 6 → PInt := rad2W L3334Cert

theorem L3334W_le : ∀ i, (L3334Cert.wq i).toQ ≤ (L3334W i).toQ := rad2W_le _

theorem L3334W_nonneg : ∀ i, 0 ≤ (L3334Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3334Wq i).toQ := by fin_cases i <;> norm_num [L3334Wq, QR.toQ]
  exact h

theorem L3334Shape : L3334Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3334Hlo : ∀ i, ((L3334Lo i).toQ : ℝ) ≤ ((L3334Cq i).toQ : ℝ) := by
  intro i
  have h : (L3334Lo i).toQ ≤ (L3334Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3334Hhi : ∀ i, ((L3334Cq i).toQ : ℝ) ≤ ((L3334Hi i).toQ : ℝ) := by
  intro i
  have h : (L3334Cq i).toQ ≤ (L3334Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3334Hwlo : ∀ i, ((L3334Cq i).toQ : ℝ) - ((L3334Lo i).toQ : ℝ) ≤ ((L3334Wq i).toQ : ℝ) := by
  intro i
  have h : (L3334Cq i).toQ - (L3334Lo i).toQ ≤ (L3334Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3334Hwhi : ∀ i, ((L3334Hi i).toQ : ℝ) - ((L3334Cq i).toQ : ℝ) ≤ ((L3334Wq i).toQ : ℝ) := by
  intro i
  have h : (L3334Hi i).toQ - (L3334Cq i).toQ ≤ (L3334Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3334Ctx : NLCtx L3334Cert :=
  mkCtx L3334Cert L3334Hlo L3334Hhi L3334Hwlo L3334Hwhi

/-- **The packed terminal accepts `L3334`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3334Term : pCheckTerm L3334W L3334Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3334TermPos : ∀ x ∈ L3334Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3334Ctx) L3334W_le L3334W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3334Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3334Shape pshapes_len)
    L3334Shape hpos hfoldPS L3334Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3334Bank {x : Fin 6 → ℝ} (hx : x ∈ L3334Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3334TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3335 -/

def L3335Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3335Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3335Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3335Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3335Cert : NLICert6 := mkRad2Cert L3335Lo L3335Hi L3335Cq L3335Wq

def L3335W : Fin 6 → PInt := rad2W L3335Cert

theorem L3335W_le : ∀ i, (L3335Cert.wq i).toQ ≤ (L3335W i).toQ := rad2W_le _

theorem L3335W_nonneg : ∀ i, 0 ≤ (L3335Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3335Wq i).toQ := by fin_cases i <;> norm_num [L3335Wq, QR.toQ]
  exact h

theorem L3335Shape : L3335Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3335Hlo : ∀ i, ((L3335Lo i).toQ : ℝ) ≤ ((L3335Cq i).toQ : ℝ) := by
  intro i
  have h : (L3335Lo i).toQ ≤ (L3335Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3335Hhi : ∀ i, ((L3335Cq i).toQ : ℝ) ≤ ((L3335Hi i).toQ : ℝ) := by
  intro i
  have h : (L3335Cq i).toQ ≤ (L3335Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3335Hwlo : ∀ i, ((L3335Cq i).toQ : ℝ) - ((L3335Lo i).toQ : ℝ) ≤ ((L3335Wq i).toQ : ℝ) := by
  intro i
  have h : (L3335Cq i).toQ - (L3335Lo i).toQ ≤ (L3335Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3335Hwhi : ∀ i, ((L3335Hi i).toQ : ℝ) - ((L3335Cq i).toQ : ℝ) ≤ ((L3335Wq i).toQ : ℝ) := by
  intro i
  have h : (L3335Hi i).toQ - (L3335Cq i).toQ ≤ (L3335Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3335Ctx : NLCtx L3335Cert :=
  mkCtx L3335Cert L3335Hlo L3335Hhi L3335Hwlo L3335Hwhi

/-- **The packed terminal accepts `L3335`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3335Term : pCheckTerm L3335W L3335Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3335TermPos : ∀ x ∈ L3335Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3335Ctx) L3335W_le L3335W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3335Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3335Shape pshapes_len)
    L3335Shape hpos hfoldPS L3335Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3335Bank {x : Fin 6 → ℝ} (hx : x ∈ L3335Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3335TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3336 -/

def L3336Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3336Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3336Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3336Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3336Cert : NLICert6 := mkRad2Cert L3336Lo L3336Hi L3336Cq L3336Wq

def L3336W : Fin 6 → PInt := rad2W L3336Cert

theorem L3336W_le : ∀ i, (L3336Cert.wq i).toQ ≤ (L3336W i).toQ := rad2W_le _

theorem L3336W_nonneg : ∀ i, 0 ≤ (L3336Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3336Wq i).toQ := by fin_cases i <;> norm_num [L3336Wq, QR.toQ]
  exact h

theorem L3336Shape : L3336Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3336Hlo : ∀ i, ((L3336Lo i).toQ : ℝ) ≤ ((L3336Cq i).toQ : ℝ) := by
  intro i
  have h : (L3336Lo i).toQ ≤ (L3336Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3336Hhi : ∀ i, ((L3336Cq i).toQ : ℝ) ≤ ((L3336Hi i).toQ : ℝ) := by
  intro i
  have h : (L3336Cq i).toQ ≤ (L3336Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3336Hwlo : ∀ i, ((L3336Cq i).toQ : ℝ) - ((L3336Lo i).toQ : ℝ) ≤ ((L3336Wq i).toQ : ℝ) := by
  intro i
  have h : (L3336Cq i).toQ - (L3336Lo i).toQ ≤ (L3336Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3336Hwhi : ∀ i, ((L3336Hi i).toQ : ℝ) - ((L3336Cq i).toQ : ℝ) ≤ ((L3336Wq i).toQ : ℝ) := by
  intro i
  have h : (L3336Hi i).toQ - (L3336Cq i).toQ ≤ (L3336Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3336Ctx : NLCtx L3336Cert :=
  mkCtx L3336Cert L3336Hlo L3336Hhi L3336Hwlo L3336Hwhi

/-- **The packed terminal accepts `L3336`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3336Term : pCheckTerm L3336W L3336Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3336TermPos : ∀ x ∈ L3336Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3336Ctx) L3336W_le L3336W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3336Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3336Shape pshapes_len)
    L3336Shape hpos hfoldPS L3336Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3336Bank {x : Fin 6 → ℝ} (hx : x ∈ L3336Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3336TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3337 -/

def L3337Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3337Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3337Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3337Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3337Cert : NLICert6 := mkRad2Cert L3337Lo L3337Hi L3337Cq L3337Wq

def L3337W : Fin 6 → PInt := rad2W L3337Cert

theorem L3337W_le : ∀ i, (L3337Cert.wq i).toQ ≤ (L3337W i).toQ := rad2W_le _

theorem L3337W_nonneg : ∀ i, 0 ≤ (L3337Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3337Wq i).toQ := by fin_cases i <;> norm_num [L3337Wq, QR.toQ]
  exact h

theorem L3337Shape : L3337Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3337Hlo : ∀ i, ((L3337Lo i).toQ : ℝ) ≤ ((L3337Cq i).toQ : ℝ) := by
  intro i
  have h : (L3337Lo i).toQ ≤ (L3337Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3337Hhi : ∀ i, ((L3337Cq i).toQ : ℝ) ≤ ((L3337Hi i).toQ : ℝ) := by
  intro i
  have h : (L3337Cq i).toQ ≤ (L3337Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3337Hwlo : ∀ i, ((L3337Cq i).toQ : ℝ) - ((L3337Lo i).toQ : ℝ) ≤ ((L3337Wq i).toQ : ℝ) := by
  intro i
  have h : (L3337Cq i).toQ - (L3337Lo i).toQ ≤ (L3337Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3337Hwhi : ∀ i, ((L3337Hi i).toQ : ℝ) - ((L3337Cq i).toQ : ℝ) ≤ ((L3337Wq i).toQ : ℝ) := by
  intro i
  have h : (L3337Hi i).toQ - (L3337Cq i).toQ ≤ (L3337Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3337Ctx : NLCtx L3337Cert :=
  mkCtx L3337Cert L3337Hlo L3337Hhi L3337Hwlo L3337Hwhi

/-- **The packed terminal accepts `L3337`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3337Term : pCheckTerm L3337W L3337Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3337TermPos : ∀ x ∈ L3337Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3337Ctx) L3337W_le L3337W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3337Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3337Shape pshapes_len)
    L3337Shape hpos hfoldPS L3337Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3337Bank {x : Fin 6 → ℝ} (hx : x ∈ L3337Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3337TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3338 -/

def L3338Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3338Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3338Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3338Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3338Cert : NLICert6 := mkRad2Cert L3338Lo L3338Hi L3338Cq L3338Wq

def L3338W : Fin 6 → PInt := rad2W L3338Cert

theorem L3338W_le : ∀ i, (L3338Cert.wq i).toQ ≤ (L3338W i).toQ := rad2W_le _

theorem L3338W_nonneg : ∀ i, 0 ≤ (L3338Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3338Wq i).toQ := by fin_cases i <;> norm_num [L3338Wq, QR.toQ]
  exact h

theorem L3338Shape : L3338Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3338Hlo : ∀ i, ((L3338Lo i).toQ : ℝ) ≤ ((L3338Cq i).toQ : ℝ) := by
  intro i
  have h : (L3338Lo i).toQ ≤ (L3338Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3338Hhi : ∀ i, ((L3338Cq i).toQ : ℝ) ≤ ((L3338Hi i).toQ : ℝ) := by
  intro i
  have h : (L3338Cq i).toQ ≤ (L3338Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3338Hwlo : ∀ i, ((L3338Cq i).toQ : ℝ) - ((L3338Lo i).toQ : ℝ) ≤ ((L3338Wq i).toQ : ℝ) := by
  intro i
  have h : (L3338Cq i).toQ - (L3338Lo i).toQ ≤ (L3338Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3338Hwhi : ∀ i, ((L3338Hi i).toQ : ℝ) - ((L3338Cq i).toQ : ℝ) ≤ ((L3338Wq i).toQ : ℝ) := by
  intro i
  have h : (L3338Hi i).toQ - (L3338Cq i).toQ ≤ (L3338Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3338Ctx : NLCtx L3338Cert :=
  mkCtx L3338Cert L3338Hlo L3338Hhi L3338Hwlo L3338Hwhi

/-- **The packed terminal accepts `L3338`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3338Term : pCheckTerm L3338W L3338Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3338TermPos : ∀ x ∈ L3338Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3338Ctx) L3338W_le L3338W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3338Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3338Shape pshapes_len)
    L3338Shape hpos hfoldPS L3338Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3338Bank {x : Fin 6 → ℝ} (hx : x ∈ L3338Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3338TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3339 -/

def L3339Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3339Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3339Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3339Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3339Cert : NLICert6 := mkRad2Cert L3339Lo L3339Hi L3339Cq L3339Wq

def L3339W : Fin 6 → PInt := rad2W L3339Cert

theorem L3339W_le : ∀ i, (L3339Cert.wq i).toQ ≤ (L3339W i).toQ := rad2W_le _

theorem L3339W_nonneg : ∀ i, 0 ≤ (L3339Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3339Wq i).toQ := by fin_cases i <;> norm_num [L3339Wq, QR.toQ]
  exact h

theorem L3339Shape : L3339Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3339Hlo : ∀ i, ((L3339Lo i).toQ : ℝ) ≤ ((L3339Cq i).toQ : ℝ) := by
  intro i
  have h : (L3339Lo i).toQ ≤ (L3339Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3339Hhi : ∀ i, ((L3339Cq i).toQ : ℝ) ≤ ((L3339Hi i).toQ : ℝ) := by
  intro i
  have h : (L3339Cq i).toQ ≤ (L3339Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3339Hwlo : ∀ i, ((L3339Cq i).toQ : ℝ) - ((L3339Lo i).toQ : ℝ) ≤ ((L3339Wq i).toQ : ℝ) := by
  intro i
  have h : (L3339Cq i).toQ - (L3339Lo i).toQ ≤ (L3339Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3339Hwhi : ∀ i, ((L3339Hi i).toQ : ℝ) - ((L3339Cq i).toQ : ℝ) ≤ ((L3339Wq i).toQ : ℝ) := by
  intro i
  have h : (L3339Hi i).toQ - (L3339Cq i).toQ ≤ (L3339Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3339Ctx : NLCtx L3339Cert :=
  mkCtx L3339Cert L3339Hlo L3339Hhi L3339Hwlo L3339Hwhi

/-- **The packed terminal accepts `L3339`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3339Term : pCheckTerm L3339W L3339Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3339TermPos : ∀ x ∈ L3339Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3339Ctx) L3339W_le L3339W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3339Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3339Shape pshapes_len)
    L3339Shape hpos hfoldPS L3339Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3339Bank {x : Fin 6 → ℝ} (hx : x ∈ L3339Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3339TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3340 -/

def L3340Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3340Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3340Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3340Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3340Cert : NLICert6 := mkRad2Cert L3340Lo L3340Hi L3340Cq L3340Wq

def L3340W : Fin 6 → PInt := rad2W L3340Cert

theorem L3340W_le : ∀ i, (L3340Cert.wq i).toQ ≤ (L3340W i).toQ := rad2W_le _

theorem L3340W_nonneg : ∀ i, 0 ≤ (L3340Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3340Wq i).toQ := by fin_cases i <;> norm_num [L3340Wq, QR.toQ]
  exact h

theorem L3340Shape : L3340Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3340Hlo : ∀ i, ((L3340Lo i).toQ : ℝ) ≤ ((L3340Cq i).toQ : ℝ) := by
  intro i
  have h : (L3340Lo i).toQ ≤ (L3340Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3340Hhi : ∀ i, ((L3340Cq i).toQ : ℝ) ≤ ((L3340Hi i).toQ : ℝ) := by
  intro i
  have h : (L3340Cq i).toQ ≤ (L3340Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3340Hwlo : ∀ i, ((L3340Cq i).toQ : ℝ) - ((L3340Lo i).toQ : ℝ) ≤ ((L3340Wq i).toQ : ℝ) := by
  intro i
  have h : (L3340Cq i).toQ - (L3340Lo i).toQ ≤ (L3340Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3340Hwhi : ∀ i, ((L3340Hi i).toQ : ℝ) - ((L3340Cq i).toQ : ℝ) ≤ ((L3340Wq i).toQ : ℝ) := by
  intro i
  have h : (L3340Hi i).toQ - (L3340Cq i).toQ ≤ (L3340Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3340Ctx : NLCtx L3340Cert :=
  mkCtx L3340Cert L3340Hlo L3340Hhi L3340Hwlo L3340Hwhi

/-- **The packed terminal accepts `L3340`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3340Term : pCheckTerm L3340W L3340Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3340TermPos : ∀ x ∈ L3340Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3340Ctx) L3340W_le L3340W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3340Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3340Shape pshapes_len)
    L3340Shape hpos hfoldPS L3340Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3340Bank {x : Fin 6 → ℝ} (hx : x ∈ L3340Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3340TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3341 -/

def L3341Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3341Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3341Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3341Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3341Cert : NLICert6 := mkRad2Cert L3341Lo L3341Hi L3341Cq L3341Wq

def L3341W : Fin 6 → PInt := rad2W L3341Cert

theorem L3341W_le : ∀ i, (L3341Cert.wq i).toQ ≤ (L3341W i).toQ := rad2W_le _

theorem L3341W_nonneg : ∀ i, 0 ≤ (L3341Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3341Wq i).toQ := by fin_cases i <;> norm_num [L3341Wq, QR.toQ]
  exact h

theorem L3341Shape : L3341Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3341Hlo : ∀ i, ((L3341Lo i).toQ : ℝ) ≤ ((L3341Cq i).toQ : ℝ) := by
  intro i
  have h : (L3341Lo i).toQ ≤ (L3341Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3341Hhi : ∀ i, ((L3341Cq i).toQ : ℝ) ≤ ((L3341Hi i).toQ : ℝ) := by
  intro i
  have h : (L3341Cq i).toQ ≤ (L3341Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3341Hwlo : ∀ i, ((L3341Cq i).toQ : ℝ) - ((L3341Lo i).toQ : ℝ) ≤ ((L3341Wq i).toQ : ℝ) := by
  intro i
  have h : (L3341Cq i).toQ - (L3341Lo i).toQ ≤ (L3341Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3341Hwhi : ∀ i, ((L3341Hi i).toQ : ℝ) - ((L3341Cq i).toQ : ℝ) ≤ ((L3341Wq i).toQ : ℝ) := by
  intro i
  have h : (L3341Hi i).toQ - (L3341Cq i).toQ ≤ (L3341Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3341Ctx : NLCtx L3341Cert :=
  mkCtx L3341Cert L3341Hlo L3341Hhi L3341Hwlo L3341Hwhi

/-- **The packed terminal accepts `L3341`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3341Term : pCheckTerm L3341W L3341Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3341TermPos : ∀ x ∈ L3341Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3341Ctx) L3341W_le L3341W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3341Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3341Shape pshapes_len)
    L3341Shape hpos hfoldPS L3341Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3341Bank {x : Fin 6 → ℝ} (hx : x ∈ L3341Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3341TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3342 -/

def L3342Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3342Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3342Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3342Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3342Cert : NLICert6 := mkRad2Cert L3342Lo L3342Hi L3342Cq L3342Wq

def L3342W : Fin 6 → PInt := rad2W L3342Cert

theorem L3342W_le : ∀ i, (L3342Cert.wq i).toQ ≤ (L3342W i).toQ := rad2W_le _

theorem L3342W_nonneg : ∀ i, 0 ≤ (L3342Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3342Wq i).toQ := by fin_cases i <;> norm_num [L3342Wq, QR.toQ]
  exact h

theorem L3342Shape : L3342Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3342Hlo : ∀ i, ((L3342Lo i).toQ : ℝ) ≤ ((L3342Cq i).toQ : ℝ) := by
  intro i
  have h : (L3342Lo i).toQ ≤ (L3342Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3342Hhi : ∀ i, ((L3342Cq i).toQ : ℝ) ≤ ((L3342Hi i).toQ : ℝ) := by
  intro i
  have h : (L3342Cq i).toQ ≤ (L3342Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3342Hwlo : ∀ i, ((L3342Cq i).toQ : ℝ) - ((L3342Lo i).toQ : ℝ) ≤ ((L3342Wq i).toQ : ℝ) := by
  intro i
  have h : (L3342Cq i).toQ - (L3342Lo i).toQ ≤ (L3342Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3342Hwhi : ∀ i, ((L3342Hi i).toQ : ℝ) - ((L3342Cq i).toQ : ℝ) ≤ ((L3342Wq i).toQ : ℝ) := by
  intro i
  have h : (L3342Hi i).toQ - (L3342Cq i).toQ ≤ (L3342Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3342Ctx : NLCtx L3342Cert :=
  mkCtx L3342Cert L3342Hlo L3342Hhi L3342Hwlo L3342Hwhi

/-- **The packed terminal accepts `L3342`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3342Term : pCheckTerm L3342W L3342Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3342TermPos : ∀ x ∈ L3342Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3342Ctx) L3342W_le L3342W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3342Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3342Shape pshapes_len)
    L3342Shape hpos hfoldPS L3342Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3342Bank {x : Fin 6 → ℝ} (hx : x ∈ L3342Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3342TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3343 -/

def L3343Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3343Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3343Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3343Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3343Cert : NLICert6 := mkRad2Cert L3343Lo L3343Hi L3343Cq L3343Wq

def L3343W : Fin 6 → PInt := rad2W L3343Cert

theorem L3343W_le : ∀ i, (L3343Cert.wq i).toQ ≤ (L3343W i).toQ := rad2W_le _

theorem L3343W_nonneg : ∀ i, 0 ≤ (L3343Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3343Wq i).toQ := by fin_cases i <;> norm_num [L3343Wq, QR.toQ]
  exact h

theorem L3343Shape : L3343Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3343Hlo : ∀ i, ((L3343Lo i).toQ : ℝ) ≤ ((L3343Cq i).toQ : ℝ) := by
  intro i
  have h : (L3343Lo i).toQ ≤ (L3343Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3343Hhi : ∀ i, ((L3343Cq i).toQ : ℝ) ≤ ((L3343Hi i).toQ : ℝ) := by
  intro i
  have h : (L3343Cq i).toQ ≤ (L3343Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3343Hwlo : ∀ i, ((L3343Cq i).toQ : ℝ) - ((L3343Lo i).toQ : ℝ) ≤ ((L3343Wq i).toQ : ℝ) := by
  intro i
  have h : (L3343Cq i).toQ - (L3343Lo i).toQ ≤ (L3343Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3343Hwhi : ∀ i, ((L3343Hi i).toQ : ℝ) - ((L3343Cq i).toQ : ℝ) ≤ ((L3343Wq i).toQ : ℝ) := by
  intro i
  have h : (L3343Hi i).toQ - (L3343Cq i).toQ ≤ (L3343Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3343Ctx : NLCtx L3343Cert :=
  mkCtx L3343Cert L3343Hlo L3343Hhi L3343Hwlo L3343Hwhi

/-- **The packed terminal accepts `L3343`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3343Term : pCheckTerm L3343W L3343Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3343TermPos : ∀ x ∈ L3343Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3343Ctx) L3343W_le L3343W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3343Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3343Shape pshapes_len)
    L3343Shape hpos hfoldPS L3343Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3343Bank {x : Fin 6 → ℝ} (hx : x ∈ L3343Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3343TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
